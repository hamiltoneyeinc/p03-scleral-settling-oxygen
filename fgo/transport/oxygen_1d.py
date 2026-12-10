"""P3 steady 1D corneal oxygen transport: analytical series-resistance and independent 1D FV solver."""
from __future__ import annotations

import numpy as np
from scipy.linalg import solve_banded


def series_resistance_model(
    t_lens_cm: float,
    dk_lens: float,
    t_tear_cm: float,
    dk_tear: float,
    R_cornea: float,
    p_ext_mmHg: float = 155.0,
    p_base_mmHg: float = 0.0,
) -> dict[str, float]:
    """Lumped series-resistance oxygen flux with explicit corneal uptake resistance R_cornea."""
    R_lens = t_lens_cm / dk_lens
    R_tear = t_tear_cm / dk_tear
    R_ext = R_lens + R_tear
    T_eff = 1.0 / R_ext
    J = (p_ext_mmHg - p_base_mmHg) / (R_ext + R_cornea)
    p_surf = p_base_mmHg + J * R_cornea
    return {
        "R_lens": R_lens,
        "R_tear": R_tear,
        "R_ext": R_ext,
        "T_eff": T_eff,
        "flux_J": J,
        "p_surface_mmHg": p_surf,
    }


def _solve_tridiag(diag: np.ndarray, upper: np.ndarray, lower: np.ndarray, rhs: np.ndarray) -> np.ndarray:
    """Fast O(N) tridiagonal linear solver via LAPACK dgtsv (zero dense BLAS contention)."""
    n = diag.shape[0]
    ab = np.zeros((3, n), dtype=np.float64)
    ab[0, 1:] = upper
    ab[1, :] = diag
    ab[2, :-1] = lower
    return solve_banded((1, 1), ab, rhs)


def _tridiag_matvec(diag: np.ndarray, upper: np.ndarray, lower: np.ndarray, x: np.ndarray) -> np.ndarray:
    y = diag * x
    y[:-1] += upper * x[1:]
    y[1:] += lower * x[:-1]
    return y


def solve_oxygen_fv_1d(
    t_lens_cm: float,
    dk_lens: float,
    t_tear_cm: float,
    dk_tear: float,
    t_cornea_cm: float = 0.055,
    dk_cornea: float = 29.5,
    p_ext_mmHg: float = 155.0,
    p_aq_mmHg: float = 24.1,
    mode: str = "linear_uptake_boundary",
    R_cornea: float = 0.0020,
    q_max_scaled: float = 1.6e4,
    k_m_mmHg: float = 2.2,
    n_cells_per_layer: int = 40,
) -> dict[str, float | np.ndarray]:
    """Independent 1D conservative finite-volume solver for steady diffusion across lens + tear (+ cornea)."""
    nL = n_cells_per_layer
    nT = n_cells_per_layer
    dxL = t_lens_cm / nL
    dxT = t_tear_cm / nT

    if mode == "linear_uptake_boundary":
        N = nL + nT
        dx = np.concatenate([np.full(nL, dxL), np.full(nT, dxT)])
        dk = np.concatenate([np.full(nL, dk_lens), np.full(nT, dk_tear)])
        diag = np.zeros(N, dtype=np.float64)
        upper = np.zeros(N - 1, dtype=np.float64)
        lower = np.zeros(N - 1, dtype=np.float64)
        rhs = np.zeros(N, dtype=np.float64)
        t_left = dk[0] / (0.5 * dx[0])
        diag[0] += t_left
        rhs[0] += t_left * p_ext_mmHg
        t_faces = 1.0 / (0.5 * dx[:-1] / dk[:-1] + 0.5 * dx[1:] / dk[1:])
        diag[:-1] += t_faces
        diag[1:] += t_faces
        upper[:] = -t_faces
        lower[:] = -t_faces
        t_right = 1.0 / (0.5 * dx[N - 1] / dk[N - 1] + R_cornea)
        diag[N - 1] += t_right
        rhs[N - 1] += t_right * p_aq_mmHg
        p = _solve_tridiag(diag, upper, lower, rhs)
        j_left = t_left * (p_ext_mmHg - p[0])
        j_lt = t_faces[nL - 1] * (p[nL - 1] - p[nL])
        j_right = t_right * (p[N - 1] - p_aq_mmHg)
        p_surf = p_aq_mmHg + j_right * R_cornea
        return {
            "mode": mode,
            "flux_left": float(j_left),
            "flux_interface_lt": float(j_lt),
            "flux_right": float(j_right),
            "flux_imbalance_rel": float(abs(j_left - j_right) / max(abs(j_left), 1e-15)),
            "p_surface_mmHg": float(p_surf),
            "p_profile": p,
        }

    elif mode == "monod_cornea":
        nC = n_cells_per_layer
        dxC = t_cornea_cm / nC
        N = nL + nT + nC
        dx = np.concatenate([np.full(nL, dxL), np.full(nT, dxT), np.full(nC, dxC)])
        dk = np.concatenate([np.full(nL, dk_lens), np.full(nT, dk_tear), np.full(nC, dk_cornea)])
        is_cornea = np.zeros(N, dtype=np.float64)
        is_cornea[nL + nT :] = 1.0

        diag0 = np.zeros(N, dtype=np.float64)
        upper = np.zeros(N - 1, dtype=np.float64)
        lower = np.zeros(N - 1, dtype=np.float64)
        rhs_lin = np.zeros(N, dtype=np.float64)
        t_left = dk[0] / (0.5 * dx[0])
        diag0[0] += t_left
        rhs_lin[0] += t_left * p_ext_mmHg
        t_faces = 1.0 / (0.5 * dx[:-1] / dk[:-1] + 0.5 * dx[1:] / dk[1:])
        diag0[:-1] += t_faces
        diag0[1:] += t_faces
        upper[:] = -t_faces
        lower[:] = -t_faces
        t_right = dk[N - 1] / (0.5 * dx[N - 1])
        diag0[N - 1] += t_right
        rhs_lin[N - 1] += t_right * p_aq_mmHg

        p = np.linspace(p_ext_mmHg, p_aq_mmHg, N, dtype=np.float64)
        for _ in range(60):
            p_pos = np.maximum(p, 0.0)
            sink = is_cornea * dx * q_max_scaled * p_pos / (k_m_mmHg + p_pos)
            dsink = is_cornea * dx * q_max_scaled * k_m_mmHg / ((k_m_mmHg + p_pos) ** 2)
            res = _tridiag_matvec(diag0, upper, lower, p) + sink - rhs_lin
            if float(np.max(np.abs(res))) < 1e-11:
                break
            dp = _solve_tridiag(diag0 + dsink, upper, lower, -res)
            alpha = 1.0
            while alpha > 1e-4 and float(np.min(p + alpha * dp)) < -1e-9:
                alpha *= 0.5
            p = np.maximum(p + alpha * dp, 0.0)

        i_tc = nL + nT - 1
        r_t_half = 0.5 * dx[i_tc] / dk[i_tc]
        r_c_half = 0.5 * dx[i_tc + 1] / dk[i_tc + 1]
        j_tc = (p[i_tc] - p[i_tc + 1]) / (r_t_half + r_c_half)
        p_surf = p[i_tc] - j_tc * r_t_half
        j_left = t_left * (p_ext_mmHg - p[0])
        p_min_cornea = float(np.min(p[nL + nT :]))
        return {
            "mode": mode,
            "flux_anterior": float(j_left),
            "flux_tear_cornea": float(j_tc),
            "flux_imbalance_rel": float(abs(j_left - j_tc) / max(abs(j_left), 1e-15)),
            "p_surface_mmHg": float(p_surf),
            "p_min_cornea_mmHg": p_min_cornea,
            "p_profile": p,
        }
    else:
        raise ValueError(f"Unknown mode: {mode}")

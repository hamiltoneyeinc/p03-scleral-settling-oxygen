"""P3 scleral settling ODE closed forms, independent JAX float64 RK4, and SciPy cross-solver."""
from __future__ import annotations

import math
import jax
jax.config.update("jax_enable_x64", True)
import jax.numpy as jnp
import numpy as np
from scipy.integrate import solve_ivp


def stefan_gap_exact(h0: float, kappa: float, t: float) -> float:
    return h0 / math.sqrt(1.0 + 2.0 * kappa * (h0 ** 2) * t)


def conj_settle_exact(s_inf: float, tau: float, t: float) -> float:
    return s_inf * (1.0 - math.exp(-t / tau))


def vault_exact(h0: float, kappa: float, s_inf: float, tau: float, t: float) -> float:
    return stefan_gap_exact(h0, kappa, t) - conj_settle_exact(s_inf, tau, t)


def integrate_settling_jax_rk4(
    h0: float,
    kappa: float,
    s_inf: float,
    tau: float,
    T: float,
    n_steps: int,
) -> dict[str, np.ndarray | float]:
    """Integrate dh/dt = -kappa*h^3, ds/dt = (s_inf - s)/tau via float64 RK4 (does NOT use closed forms)."""
    dt = jnp.float64(T) / jnp.float64(n_steps)
    kap = jnp.float64(kappa)
    sinf = jnp.float64(s_inf)
    inv_tau = jnp.float64(1.0 / tau)

    def rhs(state: jnp.ndarray) -> jnp.ndarray:
        h, s = state[0], state[1]
        return jnp.array([-kap * h * h * h, (sinf - s) * inv_tau], dtype=jnp.float64)

    def step_fn(state: jnp.ndarray, _: None) -> tuple[jnp.ndarray, jnp.ndarray]:
        k1 = rhs(state)
        k2 = rhs(state + 0.5 * dt * k1)
        k3 = rhs(state + 0.5 * dt * k2)
        k4 = rhs(state + dt * k3)
        nxt = state + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        return nxt, nxt

    y0 = jnp.array([h0, 0.0], dtype=jnp.float64)
    _, traj = jax.lax.scan(step_fn, y0, None, length=n_steps)
    full = np.vstack([np.array([h0, 0.0], dtype=np.float64), np.asarray(traj, dtype=np.float64)])
    ts = np.linspace(0.0, T, n_steps + 1, dtype=np.float64)
    h_num = full[:, 0]
    s_num = full[:, 1]
    v_num = h_num - s_num
    h_ex = np.array([stefan_gap_exact(h0, kappa, float(t)) for t in ts])
    s_ex = np.array([conj_settle_exact(s_inf, tau, float(t)) for t in ts])
    return {
        "t": ts,
        "h": h_num,
        "s": s_num,
        "v": v_num,
        "max_h_err": float(np.max(np.abs(h_num - h_ex))),
        "max_s_err": float(np.max(np.abs(s_num - s_ex))),
        "final_h": float(h_num[-1]),
        "final_s": float(s_num[-1]),
        "final_v": float(v_num[-1]),
    }


def integrate_settling_scipy(
    h0: float,
    kappa: float,
    s_inf: float,
    tau: float,
    T: float,
    n_eval: int = 200,
) -> dict[str, np.ndarray | float]:
    """Independent SciPy DOP853 cross-solver for P3 settling ODE."""
    t_eval = np.linspace(0.0, T, n_eval)

    def rhs(_t: float, y: np.ndarray) -> list[float]:
        return [-kappa * (y[0] ** 3), (s_inf - y[1]) / tau]

    sol = solve_ivp(rhs, (0.0, T), [h0, 0.0], method="DOP853", t_eval=t_eval, rtol=1e-12, atol=1e-15)
    assert sol.success, sol.message
    return {
        "t": sol.t,
        "h": sol.y[0],
        "s": sol.y[1],
        "v": sol.y[0] - sol.y[1],
        "final_h": float(sol.y[0, -1]),
        "final_s": float(sol.y[1, -1]),
        "final_v": float(sol.y[0, -1] - sol.y[1, -1]),
    }

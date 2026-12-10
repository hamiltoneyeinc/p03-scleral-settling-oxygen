"""Axisymmetric CAX8 layered conjunctiva-over-sclera haptic landing-zone indentation model for P03."""
from __future__ import annotations

import math
from typing import Any

from .dome import _cax8_structured_grid, _format_nset


def generate_scleral_haptic_deck(
    r_inner_mm: float = 5.0,
    r_haptic_in_mm: float = 6.8,
    r_haptic_out_mm: float = 8.3,
    r_outer_mm: float = 10.0,
    t_sclera_mm: float = 0.65,
    t_conj_mm: float = 0.30,
    E_sclera_mpa: float = 2.50,
    nu_sclera: float = 0.45,
    E_conj_mpa: float = 0.08,
    nu_conj: float = 0.40,
    p_haptic_mpa: float = 0.004,
    ne_zone_r: int = 8,
    ne_t_sclera: int = 2,
    ne_t_conj: int = 2,
) -> tuple[str, dict[str, Any]]:
    """Build two-layer axisymmetric CAX8 mesh (conjunctiva/Tenon's over sclera) loaded on haptic annulus.

    Radial grid aligns exactly with r_haptic_in_mm and r_haptic_out_mm so uniform refinement
    (ne_zone_r = 4, 8, 16; ne_t = 1, 2, 4 -> 24, 96, 384 CAX8 elements) has exact r21 = r32 = 2.0
    without load-boundary aliasing.
    """
    r_coords: list[float] = []
    zones = [
        (r_inner_mm, r_haptic_in_mm, ne_zone_r),
        (r_haptic_in_mm, r_haptic_out_mm, ne_zone_r),
        (r_haptic_out_mm, r_outer_mm, ne_zone_r),
    ]
    for z_idx, (ra, rb, ne) in enumerate(zones):
        n_pts = 2 * ne if z_idx < 2 else 2 * ne + 1
        for k in range(n_pts):
            r_coords.append(ra + (rb - ra) * k / (2 * ne))

    z_coords: list[float] = []
    for k in range(2 * ne_t_sclera):
        z_coords.append(t_sclera_mm * k / (2 * ne_t_sclera))
    for k in range(2 * ne_t_conj + 1):
        z_coords.append(t_sclera_mm + t_conj_mm * k / (2 * ne_t_conj))

    grid = [[(r, z) for z in z_coords] for r in r_coords]
    nodes, elems, sets = _cax8_structured_grid(grid)

    ne_r_total = 3 * ne_zone_r
    ne_t_total = ne_t_sclera + ne_t_conj
    sclera_elems: list[int] = []
    conj_elems: list[int] = []
    haptic_top_elems: list[int] = []
    for em in range(ne_r_total):
        for et in range(ne_t_total):
            eid = em * ne_t_total + et + 1
            if et < ne_t_sclera:
                sclera_elems.append(eid)
            else:
                conj_elems.append(eid)
                if et == ne_t_total - 1 and ne_zone_r <= em < 2 * ne_zone_r:
                    haptic_top_elems.append(eid)

    # Nodes on top surface under haptic landing zone (r_haptic_in <= r <= r_haptic_out)
    coord_map = {nid: (r, z) for nid, r, z in nodes}
    haptic_top_nids = [
        nid for nid in sets["OUTER_SURF"]
        if r_haptic_in_mm - 1e-9 <= coord_map[nid][0] <= r_haptic_out_mm + 1e-9
    ]
    # Mid-haptic node closest to mean radius
    r_mid = 0.5 * (r_haptic_in_mm + r_haptic_out_mm)
    mid_nid = min(haptic_top_nids, key=lambda nid: abs(coord_map[nid][0] - r_mid))

    lines = ["*NODE"]
    for nid, r, z in nodes:
        lines.append(f"{nid}, {r:.10f}, {z:.10f}, 0.0")
    lines.append("*ELEMENT, TYPE=CAX8, ELSET=EALL")
    for eid, conn in elems:
        lines.append(f"{eid}, " + ", ".join(str(c) for c in conn))

    lines.extend(_format_nset("BOT", sets["INNER_SURF"]))
    lines.extend(_format_nset("HAPTIC_TOP", haptic_top_nids))
    lines.extend(_format_nset("HAPTIC_MID", [mid_nid]))
    lines.append("*ELSET, ELSET=ESCLERA")
    for k in range(0, len(sclera_elems), 10):
        lines.append(", ".join(str(x) for x in sclera_elems[k : k + 10]))
    lines.append("*ELSET, ELSET=ECONJ")
    for k in range(0, len(conj_elems), 10):
        lines.append(", ".join(str(x) for x in conj_elems[k : k + 10]))
    lines.append("*ELSET, ELSET=EHAPTIC_TOP")
    for k in range(0, len(haptic_top_elems), 10):
        lines.append(", ".join(str(x) for x in haptic_top_elems[k : k + 10]))

    lines.extend([
        "*MATERIAL, NAME=SCLERA",
        "*ELASTIC",
        f"{E_sclera_mpa:.8f}, {nu_sclera:.6f}",
        "*MATERIAL, NAME=CONJUNCTIVA",
        "*ELASTIC",
        f"{E_conj_mpa:.8f}, {nu_conj:.6f}",
        "*SOLID SECTION, ELSET=ESCLERA, MATERIAL=SCLERA",
        "*SOLID SECTION, ELSET=ECONJ, MATERIAL=CONJUNCTIVA",
        "*BOUNDARY",
        "BOT, 1, 2, 0.0",
        "*STEP",
        "*STATIC",
        "*DLOAD",
        f"EHAPTIC_TOP, P3, {p_haptic_mpa:.10e}",
        "*NODE PRINT, NSET=HAPTIC_TOP",
        "U",
        "*NODE PRINT, NSET=HAPTIC_MID",
        "U",
        "*NODE PRINT, NSET=BOT, TOTALS=ONLY",
        "RF",
        "*END STEP",
    ])
    haptic_area_mm2 = math.pi * (r_haptic_out_mm**2 - r_haptic_in_mm**2)
    exact_force_N = p_haptic_mpa * haptic_area_mm2
    return "\n".join(lines) + "\n", {
        "n_elems": len(elems),
        "haptic_area_mm2": haptic_area_mm2,
        "exact_force_N": exact_force_N,
        "exact_force_mN": exact_force_N * 1000.0,
        "haptic_top_nids": haptic_top_nids,
        "haptic_top_r": {nid: coord_map[nid][0] for nid in haptic_top_nids},
        "mid_nid": mid_nid,
    }

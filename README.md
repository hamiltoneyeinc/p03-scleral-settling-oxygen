# Formal Safe-Vault Window Laws for Scleral Contact Lenses: Coupled Settling Dynamics, Multi-Layer Oxygen Transport, and Nonlinear Monod Breakdown

> **Status: Preprint — not yet peer reviewed.** All formal Lean 4 theorems verify mathematical properties of the stated optical/physical models (`[propext, Classical.choice, Quot.sound]` only); numerical solvers and modeled witnesses are not clinical prescribing directives or regulatory clearances.

**Author:** Christopher Hamilton, O.D. (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`)  
**Scope:** Strictly **scleral-only** (explicitly excludes overnight orthokeratology epithelial remodeling).

[Paper (PDF)](paper/paper.pdf) · [Typst source](paper/paper.typ) · [Figure script](paper/make_figures.py) · [Results](evidence/results.json) · [Expected gates](evidence/expected.json) · [Historical receipt](evidence/receipt.json) · [Lean audit](evidence/lean_audit.json) · [Lean proofs](lean/) · [License](LICENSE)

- **Preprint PDF (9 pages, v1.1.0):** [`paper/paper.pdf`](paper/paper.pdf) (SHA-256 `cac37a0b972855f84f5b5168fccfeebe2ae73ce039b316c3f0c0f69ef47c750c`)
- **Zenodo DOI (`v1.1.0`):** [`10.5281/zenodo.25332124`](https://doi.org/10.5281/zenodo.25332124) (evergreen concept DOI: [`10.5281/zenodo.25052796`](https://doi.org/10.5281/zenodo.25052796); historical `v1.0.0`: [`10.5281/zenodo.25052797`](https://doi.org/10.5281/zenodo.25052797))

## Abstract
A scleral lens must vault the cornea all day, but a deep tear reservoir slows oxygen delivery. We ask when one initial vault can satisfy both a clearance floor and an oxygen floor. Lean 4 proofs linked to FormalGen show that, for monotone settling and linear oxygen uptake, both floors hold throughout wear exactly when the vault clears its floor at the end and does not exceed an oxygen ceiling at insertion. In a heavy 8-hour settling scenario, the initial vault must be at least about `305.4 µm` (`305.41 µm`). The linear ceiling of a thin, highly permeable lens (`250 µm`, Dk `160`) is only `207.6 µm`, so no vault works. If creep dominates, with an amplitude of `71.72 µm` from a finite-element haptic model, a window of `36.1 µm` opens. Replacing the lumped corneal resistance with a spatially resolved finite-volume cornea using saturating Monod uptake at matched aqueous tension changes the predicted surface oxygen tension by up to `17.6 mmHg`. With it, the same lens stays above the `76 mmHg` floor at `450 µm`, so the collapse depends on the linear criterion. In closed-eye wear, modeled interior oxygen falls to `1.25 mmHg`. Settling by `300 µm` on a steep cornea shifts tear-lens power by `-0.629 D` in air but only `-0.021 D` between lens and cornea. The models establish neither human edema thresholds nor patient settling curves; clinical use requires serial optical coherence tomography and pachymetry, and overnight orthokeratology is outside the scope.

## Verified Key Findings
- **Unmodified FormalGen Dynamical & Static Proof Artifacts (`84c9d2a5`):**
  - `continuous_chain` (`Dyn.lean`): 51 theorems and 96 audited declarations (including 14 imported FormalGen declarations; `accepted = True`, zero `sorry`, standard axioms only), proving the one-way nonlinear conjugacy `(h, s) -> (s_inf - s, 1/h^2)` for coupled Stefan squeeze-film + Kelvin-Voigt conjunctival settling.
  - `static_maps` (`Static.lean`): 38 theorems and 69 audited declarations (including 8 imported FormalGen declarations; `accepted = True`), computing `R_e` (`map_0`), flux `J` and in-air Gullstrand tear power `F_tear` (`map_1`), and surface tension `p_s` passing `F_tear` through (`map_2`) in exact SI units.
  - Companion `Projects.P03` (6 theorems: 5 direct FormalGen bridges + 1 corollary on real-valued inputs) plus shared `OptoFormalCore.ScleralTransport` (11 public theorems, 2 private lemmas) and `OptoFormalCore.TearLens` (7 theorems) proving `safe_vault_window_iff` and `corollary_safe_vault_window_collapse`.
- **Linear vs. Monod Safe-Vault Windows:** Under the zero-base linear oxygen criterion (`76 mmHg` floor), 4 of 18 lens designs (`250 µm` at Dk `140`/`160`/`180`, and `350 µm` at Dk `180`) have a positive safe initial-vault window under creep-dominated settling (rounded two-decimal floor `171.52 µm` vs. exact `171.5208... µm`, displayed as `171.5 µm`; `36.1 µm` window for `250 µm, Dk 160`), and 0 of 18 remain open under heavy settling (rounded two-decimal floor `305.41 µm` vs. exact `305.4074... µm`, displayed as `305.4 µm`; ceiling `207.6 µm`). All crossings and feasibility checks use full precision. Under spatially resolved Monod uptake at the same `76 mmHg` surface floor, ceilings rise sharply (`450–500 µm` for `250 µm, Dk 160` and `350–400 µm` for `350 µm, Dk 120`), so the heavy-settling collapse depends on the linear criterion.
- **Independent Multi-Physics Verification (`bwrap` sandbox):**
  - **Settling ODEs:** JAX float64 RK4 (800-step vault error `6.11e-10 µm`, 400-to-800 film-gap ratio `13.66`) and SciPy `DOP853` (`1.45e-09 µm`).
  - **CalculiX `CAX8` Layered Haptic Indentation (`24 → 96 → 384`, `r = 2.0`, linear static `*STEP`/`*STATIC`):** Difference of relaxed and instantaneous static solutions yields `s_inf = 71.72 µm` (`GCI_fine = 0.215%`, `AR = 1.0046`, reaction-force relative error `3.9e-08`, relaxed indentation `27.6%` of conjunctival layer thickness).
  - **1D Conservative FV Spatially Resolved Monod vs. Matched-Posterior Lumped Linear Oxygen (`40 → 80 → 160`, `r = 2.0`):** Open-eye surface `GCI_fine = 0.0002%`, linear flux imbalance `3.26e-13` (limit `1e-9`; 80 cells/layer benchmark), Monod flux imbalance `1.56e-13` across the 6 grid-refinement runs (`5.19e-13` max across the 40-case sweep; both well under the `1e-8` limit), contrasting lumped linear corneal resistance against spatially resolved corneal diffusion with saturating Monod kinetics up to `17.62 mmHg` (stored rounded as `17.6 mmHg`) closed-eye linear overestimation at `500 µm` (`17.61 mmHg` open-eye linear underestimation at `100 µm` for `250 µm, Dk 160`; `28.6 mmHg` vs. zero-base Holden–Mertz) and severe closed-eye interior cell-center hypoxia (`1.25 mmHg` min, medium-to-fine change `0.048%`). On replay of `fgo/transport/oxygen_1d.py`, all 40 Monod sweep cases reach the 60-iteration cap with residuals `7.45e-9` to `8.94e-8` while reproducing stored pressures within `7.5e-12 mmHg`.
  - **Independent JAX ABCD Gullstrand Settling Shift (In-Air vs. On-Eye):** In-air agreement approximately `7.36e-15 D` (under `7.4e-15 D`); `300 µm` settling shifts isolated in-air tear-slab equivalent power by `-0.417 D` (normal) to `-0.629 D` (steep), whereas index-matched on-eye GP/tear/cornea interfaces (`1.43 / 1.336 / 1.376`) reduce the two-interface shift to `-0.014 D` / `-0.021 D`.

## Verify Released Artifacts & Reproduce Figures/Paper (Offline)
To verify the integrity of the downloaded release files without rebuilding:

```bash
sha256sum -c SHA256SUMS
```

To regenerate the vector figures and manuscript PDF from source (requires Python 3.12+ with `numpy`, `matplotlib` — release PDFs were rendered with `matplotlib 3.11.2` and embed its producer string — the `Liberation Sans` system font, and `typst 0.15.1`):

```bash
python3 paper/make_figures.py
typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
```

*(Note on byte-for-byte regeneration: Using a different `matplotlib` version updates the PDF producer metadata inside `paper/figures/*.pdf` and therefore changes the SHA-256 digests of the regenerated PDFs relative to `SHA256SUMS`, even when plotted geometry matches. Rebuilding the Lean 4.12.0 proofs requires an external Lean project bundling Mathlib, an `OptoFormalCore` aggregate import module, and FormalGen's `Static` and `Dyn` modules; re-running `sim/run_p03_study.py` requires CalculiX `2.21`, JAX, SciPy, `fgo` package initializers, the unbundled modules `fgo.ocularfe.dome`, `fgo.ocularfe.runner`, and `fgo.jaxoptics`, the FormalGen driver summaries, and the `bwrap` sandbox runner. The preserved historical `evidence/receipt.json` records an intermediate build PDF digest `6e118532...`, distinct from the locked v1.0.0 PDF `c35999e5...` and the v1.1.0 PDF above.)*

## Release History
- **v1.1.0 (2026-12-17):** Rewrites the manuscript to Rule 18 house style with clickable links across all 10 references (eight DOIs, one PubMed URL, and one arXiv URL; historical PMIDs and Dhondt's ISBN are retained in `paper/refs.yml`), redraws Figures 1–2 as pure `Liberation Sans` vector PDFs (`paper/make_figures.py`, verifying 54 headline values against `evidence/results.json`), clarifies that heavy-settling window collapse depends on the linear oxygen criterion (while Monod keeps thin and standard lenses above `76 mmHg`), lists all 4 creep-feasible designs, distinguishes lumped linear resistance from spatially resolved Monod corneal diffusion, reports the 60-iteration replay cap of `oxygen_1d.py`, and documents exact Lean module attribution and missing rebuild inputs. All v1.0.0 Lean files, study scripts, and evidence receipts are preserved unchanged.
- **v1.0.0 (2026-12-09):** First public release (`10.5281/zenodo.25052797`).

## Clinical Scope Boundary
Formal mathematical and computational transport study; human corneal edema thresholds and patient-specific settling curves require prospective serial anterior-segment OCT and pachymetry validation.

## Citation
```bibtex
@misc{hamilton2026p03scleral,
  author    = {Hamilton, Christopher},
  title     = {Formal Safe-Vault Window Laws for Scleral Contact Lenses: Coupled Settling Dynamics, Multi-Layer Oxygen Transport, and Nonlinear Monod Breakdown},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  version   = {1.1.0},
  doi       = {10.5281/zenodo.25332124},
  url       = {https://doi.org/10.5281/zenodo.25332124}
}
```

---

## Licensing & Inquiries

Open-research repository (Apache-2.0). Commercial licensing inquiries: `christopherhamiltonresearch@gmail.com`.

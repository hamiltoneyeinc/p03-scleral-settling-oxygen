# Formal Safe-Vault Window Laws for Scleral Contact Lenses: Coupled Settling Dynamics, Multi-Layer Oxygen Transport, and Nonlinear Monod Breakdown

> **Status: Preprint — not yet peer reviewed.** All formal Lean 4 theorems verify mathematical properties of the stated optical/physical models (`[propext, Classical.choice, Quot.sound]` only); numerical solvers and modeled witnesses are not clinical prescribing directives or regulatory clearances.

**Author:** Christopher Hamilton, O.D. (ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615); `christopherhamiltonresearch@gmail.com`)  
**Scope:** Strictly **scleral-only** (explicitly excludes overnight orthokeratology epithelial remodeling).

[Paper (PDF)](paper/paper.pdf) · [Typst source](paper/paper.typ) · [Figure script](paper/make_figures.py) · [Results](evidence/results.json) · [Expected gates](evidence/expected.json) · [Historical receipt](evidence/receipt.json) · [Lean audit](evidence/lean_audit.json) · [Lean proofs](lean/) · [License](LICENSE)

- **Preprint PDF (9 pages, v1.1.0):** [`paper/paper.pdf`](paper/paper.pdf) (SHA-256 `2d02a18466a31eef2bc9e095e5436892315b53854f40c946f4801373c0a090fc`)
- **Zenodo DOI (`v1.1.0`):** [`10.5281/zenodo.25332124`](https://doi.org/10.5281/zenodo.25332124) (evergreen concept DOI: [`10.5281/zenodo.25052796`](https://doi.org/10.5281/zenodo.25052796); historical `v1.0.0`: [`10.5281/zenodo.25052797`](https://doi.org/10.5281/zenodo.25052797))

## Verified Key Findings
- **Unmodified FormalGen Dynamical & Static Proof Artifacts (`84c9d2a5`):**
  - `continuous_chain` (`Dyn.lean`): 51 theorems and 96 audited declarations (including 14 imported FormalGen declarations; `accepted = True`, zero `sorry`, standard axioms only), proving the one-way nonlinear conjugacy `(h, s) -> (s_inf - s, 1/h^2)` for coupled Stefan squeeze-film + Kelvin-Voigt conjunctival settling.
  - `static_maps` (`Static.lean`): 38 theorems and 69 audited declarations (including 8 imported FormalGen declarations; `accepted = True`), proving exact SI series oxygen resistance and in-air Gullstrand thick tear-lens optical power.
  - Companion `Projects.P03` (6 theorems: 5 direct FormalGen bridges + 1 corollary on real-valued inputs) plus shared `OptoFormalCore.ScleralTransport` (11 public theorems, 2 private lemmas) and `OptoFormalCore.TearLens` (7 theorems) proving `safe_vault_window_iff` and `corollary_safe_vault_window_collapse`.
- **Linear vs. Monod Safe-Vault Windows:** Under the zero-base linear oxygen criterion (`76 mmHg` floor), 4 of 18 lens designs (`250 µm` at Dk `140`/`160`/`180`, and `350 µm` at Dk `180`) have a positive safe initial-vault window under creep-dominated settling (`h0_min = 171.5 µm`; `36.1 µm` window for `250 µm, Dk 160`), and 0 of 18 remain open under heavy settling (`h0_min = 305.4 µm`; ceiling `207.6 µm`). Under saturating Monod uptake at the same `76 mmHg` surface floor, ceilings rise sharply (`450–500 µm` for `250 µm, Dk 160` and `350–400 µm` for `350 µm, Dk 120`), so the heavy-settling collapse depends on the linear criterion.
- **Independent Multi-Physics Verification (`bwrap` sandbox):**
  - **Settling ODEs:** JAX float64 RK4 (800-step vault error `6.11e-10 µm`, 400-to-800 film-gap ratio `13.66`) and SciPy `DOP853` (`1.45e-09 µm`).
  - **CalculiX `CAX8` Layered Haptic Indentation (`24 → 96 → 384`, `r = 2.0`, linear static `*STEP`/`*STATIC`):** Difference of relaxed and instantaneous static solutions yields `s_inf = 71.72 µm` (`GCI_fine = 0.215%`, `AR = 1.0046`, reaction-force relative error `3.9e-08`, relaxed indentation `27.6%` of conjunctival layer thickness).
  - **1D Conservative FV Nonlinear Monod vs. Matched-Posterior Linear Oxygen (`40 → 80 → 160`, `r = 2.0`):** Open-eye surface `GCI_fine = 0.0002%`, linear flux imbalance `3.26e-13` (limit `1e-9`), Monod flux imbalance `1.56e-13` (limit `1e-8`), exposing up to `17.62 mmHg` (stored rounded as `17.6 mmHg`) closed-eye linear overestimation at `500 µm` (`17.61 mmHg` open-eye linear underestimation at `100 µm` for `250 µm, Dk 160`; `28.6 mmHg` vs. zero-base Holden–Mertz) and severe closed-eye interior hypoxia (`1.25 mmHg` min, medium-to-fine change `0.048%`).
  - **Independent JAX ABCD Gullstrand Settling Shift (In-Air vs. On-Eye):** In-air agreement approximately `7.36e-15 D` (under `7.4e-15 D`); `300 µm` settling shifts isolated in-air tear-slab equivalent power by `-0.417 D` (normal) to `-0.629 D` (steep), whereas index-matched on-eye GP/tear/cornea interfaces (`1.43 / 1.336 / 1.376`) reduce the two-interface shift to `-0.014 D` / `-0.021 D`.

## Reproduce Figures & Paper (Offline)
Requires Python 3.12+ with `numpy`, `matplotlib`, and the `Liberation Sans` system font (for `paper/make_figures.py`), plus `typst` (`0.15.1`):

```bash
python3 paper/make_figures.py
typst compile --root . --creation-timestamp 1797465600 paper/paper.typ paper/paper.pdf
sha256sum -c SHA256SUMS
```

*(Note on full proof & simulation replay: Rebuilding the Lean 4.12.0 proofs requires an external Lean project bundling Mathlib, an `OptoFormalCore` aggregate import module, and FormalGen's `Static` and `Dyn` modules; re-running `sim/run_p03_study.py` requires CalculiX `2.21`, JAX, SciPy, `fgo` package initializers, the unbundled modules `fgo.ocularfe.dome`, `fgo.ocularfe.runner`, and `fgo.jaxoptics`, the FormalGen driver summaries, and the `bwrap` sandbox runner. The preserved historical `evidence/receipt.json` records an intermediate build PDF digest `6e118532...`, distinct from the locked v1.0.0 PDF `c35999e5...` and the v1.1.0 PDF above.)*

## Release History
- **v1.1.0 (2026-12-17):** Rewrites the manuscript to Rule 18 house style with clickable links across all 10 references (eight DOIs, one PubMed URL, and one arXiv URL; historical PMIDs and Dhondt's ISBN are retained in `paper/refs.yml`), redraws Figures 1–2 as pure `Liberation Sans` vector PDFs (`paper/make_figures.py`, verifying 54 headline values against `evidence/results.json`), clarifies that heavy-settling window collapse depends on the linear oxygen criterion (while Monod keeps thin and standard lenses above `76 mmHg`), lists all 4 creep-feasible designs, corrects closed-eye vs. open-eye uptake-law divergence attribution, and documents exact Lean module attribution and missing rebuild inputs. All v1.0.0 Lean files, study scripts, and evidence receipts are preserved unchanged.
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

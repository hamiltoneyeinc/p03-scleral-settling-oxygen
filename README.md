# Formal Safe-Vault Window Laws for Scleral Contact Lenses: Coupled Settling Dynamics, Multi-Layer Oxygen Transport, and Nonlinear Monod Breakdown

> **Status: Preprint — not yet peer reviewed.** All formal Lean 4 theorems verify mathematical properties of the stated optical/physical models (`[propext, Classical.choice, Quot.sound]` only); numerical solvers and modeled witnesses are not clinical prescribing directives or regulatory clearances.

**Author:** Christopher Hamilton, O.D. (`christopherhamiltonresearch@gmail.com`)  
**Scope:** Strictly **scleral-only** (explicitly excludes overnight orthokeratology epithelial remodeling).

## Verified Key Findings
- **Unmodified FormalGen Dynamical & Static Proof Artifacts (`84c9d2a5`):**
  - `continuous_chain` (`Dyn.lean`): 51 theorems, 96 audited declarations (`accepted = True`), proving exact nonlinear conjugacy `(h, s) -> (1/h^2, s_inf - s)` for coupled Stefan squeeze-film + Kelvin-Voigt conjunctival settling.
  - `static_maps` (`Static.lean`): 38 theorems, 69 audited declarations (`accepted = True`), proving exact SI series oxygen resistance + Gullstrand thick tear-lens optical power.
  - Direct Lean bridges (`Projects.P03`, 6 theorems) + `OptoFormalCore.ScleralTransport` (11 theorems) proving `safe_vault_window_iff` and `corollary_safe_vault_window_collapse`.
- **Independent Multi-Physics Verification (`bwrap` sandbox):**
  - **Settling ODEs:** JAX float64 RK4 (4th-order ratio `13.66`, error `6.11e-10 µm`) and SciPy `DOP853` (`1.45e-09 µm`).
  - **CalculiX `CAX8` Layered Haptic Indentation (`24 → 96 → 384`, `r = 2.0`):** Viscoelastic conjunctival creep `s_inf = 71.72 µm` (`GCI_fine = 0.215%`, `AR = 1.0046`, RF error `0.00000%`).
  - **1D Conservative FV Nonlinear Monod vs. Matched-Posterior Linear Oxygen (`40 → 80 → 160`, `r = 2.0`):** Open-eye surface `GCI_fine = 0.0002%`, linear flux imbalance `3.26e-13` (`<= 1e-9`), Monod flux imbalance `1.56e-13` (`<= 1e-8`), exposing up to `17.6 mmHg` matched-posterior uptake-law divergence (`28.6 mmHg` vs. zero-base Holden-Mertz) and severe closed-eye interior hypoxia (`1.25 mmHg` min, fine-to-medium change `0.048%`).
  - **Independent JAX ABCD Gullstrand Settling Shift (In-Air vs. On-Eye):** Exact in-air match (`7.36e-15 D`); `300 µm` settling shifts isolated in-air tear-slab equivalent power by `-0.417 D` (normal) to `-0.629 D` (steep), whereas index-matched on-eye GP/tear/cornea interfaces (`1.43 / 1.336 / 1.376`) reduce the two-interface shift to `-0.014 D` / `-0.021 D`.

## Clinical Scope Boundary
Formal mathematical and computational transport study; human corneal edema and patient-specific settling require prospective serial anterior-segment OCT and pachymetry validation.

---

## Licensing & Inquiries

Open-research repository (Apache-2.0). Commercial licensing inquiries: `christopherhamiltonresearch@gmail.com`.

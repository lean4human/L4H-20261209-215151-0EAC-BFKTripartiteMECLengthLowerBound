import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

/- Complex tensor coordinates and kernel dimensions from Appendix A, (A1)–(A6).
   Definition II.1 specifies the class. Equation (2) uses coordinate length. -/
abbrev BFKTripartiteMEC.State (d1 d2 d3 : ℕ) :=
  (Fin d1 × Fin d2 × Fin d3) → ℂ

noncomputable def BFKTripartiteMEC.flat1 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) :
    (Fin d1 → ℂ) →ₗ[ℂ] ((Fin d2 × Fin d3) → ℂ) :=
  LinearMap.pi fun (jk : Fin d2 × Fin d3) =>
    ∑ i : Fin d1,
      v (i, jk.1, jk.2) •
        (LinearMap.proj i : (Fin d1 → ℂ) →ₗ[ℂ] ℂ)

noncomputable def BFKTripartiteMEC.flat2 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) :
    (Fin d2 → ℂ) →ₗ[ℂ] ((Fin d1 × Fin d3) → ℂ) :=
  LinearMap.pi fun (ik : Fin d1 × Fin d3) =>
    ∑ j : Fin d2,
      v (ik.1, j, ik.2) •
        (LinearMap.proj j : (Fin d2 → ℂ) →ₗ[ℂ] ℂ)

noncomputable def BFKTripartiteMEC.flat3 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) :
    (Fin d3 → ℂ) →ₗ[ℂ] ((Fin d1 × Fin d2) → ℂ) :=
  LinearMap.pi fun (ij : Fin d1 × Fin d2) =>
    ∑ k : Fin d3,
      v (ij.1, ij.2, k) •
        (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ)

noncomputable def BFKTripartiteMEC.block1 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) :
    BFKTripartiteMEC.State d1 d2 d3 →ₗ[ℂ] ((Fin d1 × Fin d1) → ℂ) :=
  LinearMap.pi fun (ab : Fin d1 × Fin d1) =>
    ∑ j : Fin d2, ∑ k : Fin d3,
      v (ab.1, j, k) •
        (LinearMap.proj (ab.2, j, k) :
          BFKTripartiteMEC.State d1 d2 d3 →ₗ[ℂ] ℂ)

noncomputable def BFKTripartiteMEC.block2 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) :
    BFKTripartiteMEC.State d1 d2 d3 →ₗ[ℂ] ((Fin d2 × Fin d2) → ℂ) :=
  LinearMap.pi fun (ab : Fin d2 × Fin d2) =>
    ∑ i : Fin d1, ∑ k : Fin d3,
      v (i, ab.1, k) •
        (LinearMap.proj (i, ab.2, k) :
          BFKTripartiteMEC.State d1 d2 d3 →ₗ[ℂ] ℂ)

noncomputable def BFKTripartiteMEC.block3 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) :
    BFKTripartiteMEC.State d1 d2 d3 →ₗ[ℂ] ((Fin d3 × Fin d3) → ℂ) :=
  LinearMap.pi fun (ab : Fin d3 × Fin d3) =>
    ∑ i : Fin d1, ∑ j : Fin d2,
      v (i, j, ab.1) •
        (LinearMap.proj (i, j, ab.2) :
          BFKTripartiteMEC.State d1 d2 d3 →ₗ[ℂ] ℂ)

noncomputable def BFKTripartiteMEC.joint {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) :
    BFKTripartiteMEC.State d1 d2 d3 →ₗ[ℂ]
      (((Fin d1 × Fin d1) → ℂ) ×
        (((Fin d2 × Fin d2) → ℂ) ×
          ((Fin d3 × Fin d3) → ℂ))) :=
  (BFKTripartiteMEC.block1 v).prod ((BFKTripartiteMEC.block2 v).prod (BFKTripartiteMEC.block3 v))

noncomputable def BFKTripartiteMEC.n1 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (BFKTripartiteMEC.flat1 v))

noncomputable def BFKTripartiteMEC.n2 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (BFKTripartiteMEC.flat2 v))

noncomputable def BFKTripartiteMEC.n3 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (BFKTripartiteMEC.flat3 v))

noncomputable def BFKTripartiteMEC.n123 {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (BFKTripartiteMEC.joint v))

def BFKTripartiteMEC.InMEC {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) : Prop :=
  ∀ w : BFKTripartiteMEC.State d1 d2 d3,
    BFKTripartiteMEC.n1 v ≤ BFKTripartiteMEC.n1 w ∧
    BFKTripartiteMEC.n2 v ≤ BFKTripartiteMEC.n2 w ∧
    BFKTripartiteMEC.n3 v ≤ BFKTripartiteMEC.n3 w ∧
    BFKTripartiteMEC.n123 v ≤ BFKTripartiteMEC.n123 w

noncomputable def BFKTripartiteMEC.coordSupport {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) :
    Finset (Fin d1 × Fin d2 × Fin d3) := by
  classical
  exact Finset.univ.filter (fun p => v p ≠ 0)

noncomputable def BFKTripartiteMEC.length {d1 d2 d3 : ℕ} (v : BFKTripartiteMEC.State d1 d2 d3) : ℕ :=
  (BFKTripartiteMEC.coordSupport v).card

/-- Conjecture III.4, third clause, lower bound when all three dimensions are at least 3. -/
def wishpool_target_prop : Prop :=
  ∀ (d1 d2 d3 : ℕ),
    3 ≤ d1 →
    3 ≤ d2 →
    3 ≤ d3 →
    ∀ v : BFKTripartiteMEC.State d1 d2 d3,
      BFKTripartiteMEC.InMEC v →
      d1 + d2 + d3 - 2 ≤ BFKTripartiteMEC.length v

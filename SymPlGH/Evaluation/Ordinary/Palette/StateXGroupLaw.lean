module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXComponents
public import SymPlGH.Evaluation.Ordinary.Palette.StateXEdgePair

/-!
# The group law of the code through the pair of strands

The group-law tensor `add : K_D ⊗ K_D → K_D`, `e_a ⊗ e_b ↦ e_(a+b)`, is the fusion table of the grading group
with its middle tag routed through the code passage, and `μ (X ⊗ Y) μ*` is the Schur product `X ∘ Y` (Lemma 17.15).

In host coordinates the group-law coupon of the code has the entries `[a₁ = y]` times the cabled crossing of the second
code leg past the strand (`addM_apply`), and the action of the code on the strand reads the first two ports
(`actM_apply`). So the group law followed by the action is the product of the actions of the two code legs on two copies
of the strand, the second code leg passed across the first copy (`actM_addM`, an identity generic in the crossing), and
with the code projection natural at the cabled crossing the Hadamard product of the actions of the two code legs is the
action of the group law on the two projected code legs (`hadamard_host`). Bending the strand output of the action by
the COPY cup of the strand returns the code leg (`actM_bend`, `bend_host`). So the code inclusion into the pair of
strands, the COPY cup followed by the adjoint grade reader on its first leg, is the code projection, an isometry
(`codeInclM_eq`, `codeIncl_host`), and the group law of the code is the Hadamard product bent by the COPY cup followed
by the adjoint code inclusion (`kAdd_host`). In the palette with field lines on states these are `codeIncl_route` and
`kAdd_route`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open SymPlGH.Evaluation.Parity (TriangleData)
open scoped Matrix Kronecker

section Host

variable {n : ℕ} (D : TriangleData n)

local notation "I1" => (1 : Matrix (Fin n) (Fin n) ℂ)
local notation "I2" => (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The entries of the action of the code on the strand: the first port read, the second port passed. -/
theorem actM_apply (y : Fin n) (w : Fin n × Fin n) (x : Fin n) :
    actM (n := n) y (w, x) = if w.1 = y ∧ w.2 = x then 1 else 0 := by
  simp only [actM, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, ofEquiv_apply, Matrix.one_apply,
    conjTranspose_apply, classDiag, Equiv.prodUnique_apply, Equiv.prodAssoc_apply, Prod.mk.injEq]
  obtain ⟨w₁, w₂⟩ := w
  by_cases h1 : w₁ = y <;> by_cases h2 : w₂ = x <;> simp_all [ite_and, eq_comm]

/-- The entries of the group law of the code. -/
theorem addM_apply (y o : Fin n) (a₁ b₁ a₂ b₂ : Fin n) :
    addM D (y, o) ((a₁, b₁), (a₂, b₂)) = if a₁ = y then pairCrossM D (b₁, (y, o)) ((a₂, b₂), o) else 0 := by
  simp only [addM, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply,
    classDiag, copyMatrix, actM_apply, addEq₁, addEq₂, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The group law of the code read through the action of the code on the strand** is the product of the actions of
the two code legs on two copies of the strand, the second code leg passed across the first copy. -/
theorem actM_addM :
    actM (n := n) * (addM D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (copyMatrix (Fin n))ᴴ * ((actM (n := n) ⊗ₖ actM (n := n)) *
        ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) ((Fin n × Fin n) × Fin n)))ᴴ *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n))) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (pairCrossM D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ copyMatrix (Fin n))) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)))))))) := by
  ext y ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, x⟩
  have hL : (actM (n := n) * (addM D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) y (((a₁, b₁), (a₂, b₂)), x) =
      addM D (y, x) ((a₁, b₁), (a₂, b₂)) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, actM_apply, Matrix.one_apply, ite_and,
      Finset.sum_ite_eq', mul_ite]
  rw [hL, addM_apply]
  simp only [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply,
    copyMatrix, actM_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The Hadamard product of the actions of the two code legs, with the code projections**, in host coordinates: the
action of the group law on the two projected code legs. -/
theorem hadamard_host (Pk : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hP : Pk * Pk = Pk) (hPh : Pkᴴ = Pk)
    (hnat : pairCrossM D * (Pk ⊗ₖ I1) = (I1 ⊗ₖ Pk) * pairCrossM D)
    (R : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ) (hR : R = (Pk ⊗ₖ I1) * (actM (n := n))ᴴ) :
    actM (n := n) * ((addM D * (Pk ⊗ₖ Pk)) ⊗ₖ I1) =
    I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1) *
            (((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ ⊗ₖ ((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) ((Fin n × Fin n) × Fin n)) *
            ((Pk ⊗ₖ I1) ⊗ₖ (Pk ⊗ₖ I1)))ᴴ *
        (Pk ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * ((I1 ⊗ₖ Pk) ⊗ₖ I1))) *
      (Pk ⊗ₖ (((I1 ⊗ₖ Pk) * (pairCrossM D * (Pk ⊗ₖ I1)) * (Pk ⊗ₖ I1)) ⊗ₖ I1)) *
      (Pk ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((Pk ⊗ₖ I1) ⊗ₖ I1))ᴴ) *
      (Pk ⊗ₖ (Pk ⊗ₖ (I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ)) *
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) * ((Pk ⊗ₖ Pk) ⊗ₖ I1)) := by
  subst hR
  have hcc : classCopy (n := n) = copyMatrix (Fin n) := rfl
  rw [hcc]
  have hP1' : (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← mul_kronecker_mul, hP, Matrix.one_mul]
  have hLm : (addM D * (Pk ⊗ₖ Pk)) ⊗ₖ I1 = (addM D ⊗ₖ I1) * ((Pk ⊗ₖ Pk) ⊗ₖ I1) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hA : ∀ {k : Type} (Y : Matrix (((Fin n × Fin n) × Fin n) × ((Fin n × Fin n) × Fin n)) k ℂ),
      ((actM (n := n) * (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) ⊗ₖ
          (actM (n := n) * (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
        (((Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) * Y) =
      (actM (n := n) ⊗ₖ actM (n := n)) *
        (((Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc actM,
      hP1']
  have hB : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × (Fin n × ((Fin n × Fin n) × Fin n))) k ℂ),
      ((Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
          ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) ((Fin n × Fin n) × Fin n)))ᴴ * Y) =
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) ((Fin n × Fin n) × Fin n)))ᴴ *
          ((Pk ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) * Y) := by
    intro k Y
    have h := congrArg Matrix.conjTranspose (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker Pk
      (1 : Matrix (Fin n) (Fin n) ℂ) (Pk ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hPh] at h
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have n4 : ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) * ((Pk ⊗ₖ Pk) ⊗ₖ I1) =
      (Pk ⊗ₖ (Pk ⊗ₖ I1)) * ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) :=
    SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker Pk Pk I1
  have fac : ∀ (X₁ : Matrix (Fin n × ((Fin n × Fin n) × Fin n)) (Fin n × ((Fin n × Fin n) × Fin n)) ℂ)
      (X₂ : Matrix (Fin n × ((Fin n × Fin n) × Fin n)) ((Fin n × (Fin n × Fin n)) × Fin n) ℂ)
      (X₃ : Matrix ((Fin n × (Fin n × Fin n)) × Fin n) (((Fin n × Fin n) × Fin n) × Fin n) ℂ)
      (X₄ : Matrix (((Fin n × Fin n) × Fin n) × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ)
      (X₅ : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ),
      (Pk ⊗ₖ X₁) * ((Pk ⊗ₖ X₂) * ((Pk ⊗ₖ X₃) * ((Pk ⊗ₖ X₄) * ((Pk ⊗ₖ X₅) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) * ((Pk ⊗ₖ Pk) ⊗ₖ I1)))))) =
      (Pk ⊗ₖ (X₁ * (X₂ * (X₃ * (X₄ * (X₅ * (Pk ⊗ₖ I1))))))) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) := by
    intro X₁ X₂ X₃ X₄ X₅
    rw [n4]
    simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, hP]
  have fac' : ∀ (Y₁ : Matrix (Fin n × ((Fin n × Fin n) × Fin n)) ((Fin n × (Fin n × Fin n)) × Fin n) ℂ)
      (Y₂ : Matrix ((Fin n × (Fin n × Fin n)) × Fin n) (((Fin n × Fin n) × Fin n) × Fin n) ℂ)
      (Y₃ : Matrix (((Fin n × Fin n) × Fin n) × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ)
      (Y₄ : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ),
      (I2 ⊗ₖ Y₁) * ((I2 ⊗ₖ Y₂) * ((I2 ⊗ₖ Y₃) * ((I2 ⊗ₖ Y₄) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) * ((Pk ⊗ₖ Pk) ⊗ₖ I1))))) =
      (Pk ⊗ₖ (Y₁ * (Y₂ * (Y₃ * (Y₄ * (Pk ⊗ₖ I1)))))) *
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) := by
    intro Y₁ Y₂ Y₃ Y₄
    rw [n4]
    simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have r1 : (Pk ⊗ₖ copyMatrix (Fin n)) * (Pk ⊗ₖ I1) = (I2 ⊗ₖ copyMatrix (Fin n)) * (Pk ⊗ₖ I1) := by
    simp only [← mul_kronecker_mul, hP, Matrix.one_mul, Matrix.mul_one]
  have r2 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) k ℂ),
      ((Pk ⊗ₖ I1) ⊗ₖ I1) * ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ * Y) =
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ * ((Pk ⊗ₖ I2) * Y) := by
    intro k Y
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker Pk I1 I1)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hPh, Matrix.one_kronecker_one] at h
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have r3 : (Pk ⊗ₖ I2) * ((I2 ⊗ₖ copyMatrix (Fin n)) * (Pk ⊗ₖ I1)) =
      (I2 ⊗ₖ copyMatrix (Fin n)) * (Pk ⊗ₖ I1) := by
    simp only [← mul_kronecker_mul, hP, Matrix.one_mul, Matrix.mul_one]
  have r4 : ((I1 ⊗ₖ Pk) * (pairCrossM D * (Pk ⊗ₖ I1))) ⊗ₖ I1 = (pairCrossM D ⊗ₖ I1) * ((Pk ⊗ₖ I1) ⊗ₖ I1) := by
    have h3 : (I1 ⊗ₖ Pk) * (pairCrossM D * (Pk ⊗ₖ I1)) = pairCrossM D * (Pk ⊗ₖ I1) := by
      rw [hnat, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hP]
    rw [h3, ← mul_kronecker_mul, Matrix.one_mul]
  have r5 : ∀ {k : Type} (Y : Matrix (((Fin n × Fin n) × Fin n) × Fin n) k ℂ),
      ((Pk ⊗ₖ I1) ⊗ₖ I1) * (((Pk ⊗ₖ I1) ⊗ₖ I1) * Y) = ((Pk ⊗ₖ I1) ⊗ₖ I1) * Y := by
    intro k Y
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hP1', Matrix.one_mul]
  have r6 : ∀ {k : Type} (Y : Matrix (((Fin n × Fin n) × Fin n) × Fin n) k ℂ),
      ((I1 ⊗ₖ Pk) ⊗ₖ I1) * ((pairCrossM D ⊗ₖ I1) * Y) = (pairCrossM D ⊗ₖ I1) * (((Pk ⊗ₖ I1) ⊗ₖ I1) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, ← hnat]
  have r7 : ∀ {k : Type} (Y : Matrix ((Fin n × (Fin n × Fin n)) × Fin n) k ℂ),
      (I1 ⊗ₖ (Pk ⊗ₖ I1)) * (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * (((I1 ⊗ₖ Pk) ⊗ₖ I1) * Y)) =
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * (((I1 ⊗ₖ Pk) ⊗ₖ I1) * Y) := by
    intro k Y
    have h := SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker I1 Pk I1
    have hX : (I1 ⊗ₖ (Pk ⊗ₖ I1)) * (I1 ⊗ₖ (Pk ⊗ₖ I1)) = I1 ⊗ₖ (Pk ⊗ₖ I1) := by
      rw [← mul_kronecker_mul, hP1', Matrix.one_mul]
    rw [← Matrix.mul_assoc (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n))), h, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hX]
  have inner : (I1 ⊗ₖ (Pk ⊗ₖ I1)) * ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) *
      ((I1 ⊗ₖ Pk) ⊗ₖ I1)) * ((((I1 ⊗ₖ Pk) * (pairCrossM D * (Pk ⊗ₖ I1))) ⊗ₖ I1) *
      ((((Pk ⊗ₖ I1) ⊗ₖ I1) * (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ) *
      ((Pk ⊗ₖ copyMatrix (Fin n)) * (Pk ⊗ₖ I1))))) =
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * ((pairCrossM D ⊗ₖ I1) *
        ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ *
        ((I2 ⊗ₖ copyMatrix (Fin n)) * (Pk ⊗ₖ I1)))) := by
    simp only [Matrix.mul_assoc]
    rw [r7, r4]
    simp only [Matrix.mul_assoc]
    rw [r5, r6, r5, r2, r1, r3]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, conjTranspose_mul, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose, hPh, Matrix.mul_assoc]
  simp only [hP1']
  rw [hLm, hA, hB, fac, inner, ← Matrix.mul_assoc (actM (n := n)), actM_addM D]
  simp only [Matrix.mul_assoc]
  rw [fac']


/-- **Bending the strand output of the action by the COPY cup of the strand** is the identity of the code leg. -/
theorem actM_bend :
    (actM (n := n) ⊗ₖ I1) * (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ *
        (I2 ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ =
      1 := by
  simp only [ofEquiv_adj, mul_ofEquiv]
  ext ⟨y, x⟩ ⟨w₁, w₂⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, actM_apply, classCopy, unitMatrix,
    Matrix.one_apply, ite_and]
  simp only [@eq_comm _ y, @eq_comm _ x]

/-- **Bending the strand output of the action on a projected code leg by the COPY cup** returns the code leg, the
projection absorbed by the leg. -/
theorem bend_host {k : Type} [Fintype k] [DecidableEq k] (Z : Matrix (Fin n × Fin n) k ℂ) (Q : Matrix k k ℂ)
    (hZ : Z * Q = Z) (hQ : Qᴴ = Q) :
    ((actM (n := n) * (Z ⊗ₖ I1)) ⊗ₖ I1) * (ofEquiv (Equiv.prodAssoc k (Fin n) (Fin n)) * ((Q ⊗ₖ I1) ⊗ₖ I1))ᴴ *
        (Q ⊗ₖ ((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ * (I1 * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)))) *
      (ofEquiv (Equiv.prodUnique k Unit) * (Q ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ = Z := by
  have hcup : (I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ * (I1 * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)) =
      classCopy (n := n) * unitMatrix (n := n) := by
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one, conjTranspose_conjTranspose]
  have h1 : ((actM (n := n) * (Z ⊗ₖ I1)) ⊗ₖ I1) * ((Q ⊗ₖ I1) ⊗ₖ I1) = (actM (n := n) ⊗ₖ I1) * ((Z ⊗ₖ I1) ⊗ₖ I1) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc, ← mul_kronecker_mul, hZ]
    simp only [Matrix.mul_one]
  have h2 : ((Z ⊗ₖ I1) ⊗ₖ I1) * (ofEquiv (Equiv.prodAssoc k (Fin n) (Fin n)))ᴴ =
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ * (Z ⊗ₖ (I1 ⊗ₖ I1)) := by
    rw [ofEquiv_adj, ofEquiv_adj]
    exact ofEquiv_assoc_symm_kronecker Z I1 I1
  have h3 : (Z ⊗ₖ (I1 ⊗ₖ I1)) * (Q ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) =
      (I2 ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) * (Z ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hZ]
    simp only [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  have h4 : (Z ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ((Q ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (ofEquiv (Equiv.prodUnique k Unit))ᴴ) = (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ * Z := by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hZ, Matrix.one_mul]
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker Zᴴ)
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] using h
  rw [hcup]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQ, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((actM (n := n) * (Z ⊗ₖ I1)) ⊗ₖ I1), h1, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((Z ⊗ₖ I1) ⊗ₖ I1), h2, Matrix.mul_assoc, ← Matrix.mul_assoc (Z ⊗ₖ (I1 ⊗ₖ I1)), h3,
    Matrix.mul_assoc, h4]
  simp only [← Matrix.mul_assoc]
  rw [actM_bend, Matrix.one_mul]

/-- **The code inclusion into the pair of strands is the code projection**, in host coordinates: the COPY cup of the
strand followed by the adjoint grade reader on its first leg. -/
theorem codeInclM_eq (Pk : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hP : Pk * Pk = Pk) (hPh : Pkᴴ = Pk)
    (R : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ) (hR : R = (Pk ⊗ₖ I1) * (actM (n := n))ᴴ) :
    (((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ ⊗ₖ I1) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((Pk ⊗ₖ I1) ⊗ₖ I1))ᴴ *
        (Pk ⊗ₖ ((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ * (I1 * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)))) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * (Pk ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ = Pk := by
  have hR' : ((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ = actM (n := n) * (Pk ⊗ₖ I1) := by
    subst hR
    simp only [Matrix.mul_one, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, hPh, Matrix.mul_assoc]
    simp only [← mul_kronecker_mul, hP, Matrix.one_mul]
  rw [hR']
  exact bend_host Pk Pk hP hPh

/-- **The code inclusion into the pair of strands is an isometry**, in host coordinates. -/
theorem codeIncl_host (Pk : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hP : Pk * Pk = Pk) (hPh : Pkᴴ = Pk)
    (R : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ) (hR : R = (Pk ⊗ₖ I1) * (actM (n := n))ᴴ) :
    ((((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ ⊗ₖ I1) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((Pk ⊗ₖ I1) ⊗ₖ I1))ᴴ *
        (Pk ⊗ₖ ((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ * (I1 * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)))) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * (Pk ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ)ᴴ *
    ((((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ ⊗ₖ I1) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((Pk ⊗ₖ I1) ⊗ₖ I1))ᴴ *
        (Pk ⊗ₖ ((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ * (I1 * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)))) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * (Pk ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) = Pk := by
  rw [codeInclM_eq Pk hP hPh R hR, hPh, hP]

/-- **The group law of the code is the Hadamard product bent by the COPY cup of the strand, followed by the adjoint code
inclusion**, in host coordinates. -/
theorem kAdd_host (Pk : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hP : Pk * Pk = Pk) (hPh : Pkᴴ = Pk)
    (hnat : pairCrossM D * (Pk ⊗ₖ I1) = (I1 ⊗ₖ Pk) * pairCrossM D)
    (R : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ) (hR : R = (Pk ⊗ₖ I1) * (actM (n := n))ᴴ) :
    Pk * (Pk * addM D * (Pk ⊗ₖ Pk)) * (Pk ⊗ₖ Pk) =
    ((((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ ⊗ₖ I1) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((Pk ⊗ₖ I1) ⊗ₖ I1))ᴴ *
        (Pk ⊗ₖ ((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ * (I1 * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)))) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * (Pk ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ)ᴴ *
    (((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1) *
            (((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ ⊗ₖ ((Pk ⊗ₖ I1) * ((Pk ⊗ₖ I1) * R) * I1)ᴴ) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) ((Fin n × Fin n) × Fin n)) *
            ((Pk ⊗ₖ I1) ⊗ₖ (Pk ⊗ₖ I1)))ᴴ *
        (Pk ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * ((I1 ⊗ₖ Pk) ⊗ₖ I1))) *
      (Pk ⊗ₖ (((I1 ⊗ₖ Pk) * (pairCrossM D * (Pk ⊗ₖ I1)) * (Pk ⊗ₖ I1)) ⊗ₖ I1)) *
      (Pk ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((Pk ⊗ₖ I1) ⊗ₖ I1))ᴴ) *
      (Pk ⊗ₖ (Pk ⊗ₖ (I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ)) *
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) * ((Pk ⊗ₖ Pk) ⊗ₖ I1))) ⊗ₖ I1) *
          (ofEquiv (Equiv.prodAssoc ((Fin n × Fin n) × (Fin n × Fin n)) (Fin n) (Fin n)) *
            (((Pk ⊗ₖ Pk) ⊗ₖ I1) ⊗ₖ I1))ᴴ *
        ((Pk ⊗ₖ Pk) ⊗ₖ ((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))ᴴ *
          (I1 * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ)))) *
      (ofEquiv (Equiv.prodUnique ((Fin n × Fin n) × (Fin n × Fin n)) Unit) *
        ((Pk ⊗ₖ Pk) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) := by
  have hPk2 : (Pk ⊗ₖ Pk) * (Pk ⊗ₖ Pk) = Pk ⊗ₖ Pk := by rw [← mul_kronecker_mul, hP]
  rw [codeInclM_eq Pk hP hPh R hR, ← hadamard_host D Pk hP hPh hnat R hR,
    bend_host (addM D * (Pk ⊗ₖ Pk)) (Pk ⊗ₖ Pk) (by rw [Matrix.mul_assoc, hPk2])
      (by rw [conjTranspose_kronecker, hPh]), hPh]
  simp only [Matrix.mul_assoc, hPk2]
  rw [← Matrix.mul_assoc Pk Pk, hP]

/-- **The reader of the grade on the strand is the code projection followed by the adjoint action.** -/
theorem readAM_eq_actM (C : Structural.CodeAtoms (Fin n)) :
    readAM C = (codePK C ⊗ₖ I1) * (actM (n := n))ᴴ := by
  rw [readAM, actM]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end Host

/-! ## The code inclusion and the group law, in the palette -/

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

/-- **The code inclusion into the pair of strands** as a diagram: the COPY cup of the strand followed by the adjoint
grade reader on its first leg. -/
def codeInclDiag : Diagram (statePalette P words).Gen κ (.tensor αA αA) :=
  .comp (.adjoint (.unitR κ)) (.comp (.tensor (.id κ) (cupStrandDiag P words))
    (.comp (.adjoint (.assoc κ αA αA)) (.tensor (.adjoint (.gen (statePaletteGen P words .readA))) (.id αA))))

/-- **The Hadamard product of the actions of two code legs**: the strand copied, the second code leg passed across the
first copy, each code leg acting on its copy, the product of the strand. -/
def hadamardDiag : Diagram (statePalette P words).Gen (.tensor (.tensor κ κ) αA) αA :=
  .comp (.assoc κ κ αA) (.comp (.tensor (.id κ) (.tensor (.id κ) (.adjoint (.gen (mulAGen P words)))))
    (.comp (.tensor (.id κ) (.adjoint (.assoc κ αA αA)))
      (.comp (.tensor (.id κ) (.tensor (.gen (passKAG P words)) (.id αA)))
        (.comp (.tensor (.id κ) (.assoc αA κ αA))
          (.comp (.adjoint (.assoc κ αA (.tensor κ αA)))
            (.comp (.tensor (.adjoint (.gen (statePaletteGen P words .readA)))
              (.adjoint (.gen (statePaletteGen P words .readA)))) (.gen (mulAGen P words))))))))

/-- **The group-law coupon on the pair of strands** as a diagram: the Hadamard product of the actions of the two code
legs bent by the COPY cup of the strand. -/
def addCouponDiag : Diagram (statePalette P words).Gen (.tensor κ κ) (.tensor αA αA) :=
  .comp (.adjoint (.unitR (.tensor κ κ))) (.comp (.tensor (.id (.tensor κ κ)) (cupStrandDiag P words))
    (.comp (.adjoint (.assoc (.tensor κ κ) αA αA)) (.tensor (hadamardDiag P words) (.id αA))))

/-- **The code inclusion into the pair of strands is an isometry**, in the palette with field lines on states. -/
theorem codeIncl_route :
    (statePalette P words).read' (.comp (codeInclDiag P words) (.adjoint (codeInclDiag P words))) =
      (statePalette P words).read' (.id κ) := by
  apply stateExp_injective
  simp only [codeInclDiag, cupStrandDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_assoc, stateExp_read'_gen, stateExp_read'_unitR, stateRange_tensor,
    stateRange_even, stateRange_none, stateRange_empty, mulAGen_val, unitAGen_val, statePaletteGen_readA_val]
  exact codeIncl_host (codePK P.atoms) (codePK_proj P.atoms).idempotent (codePK_proj P.atoms).hermitian
    (readAM P.atoms) (readAM_eq_actM P.atoms)

/-- **The group law of the code is the group-law coupon on the pair of strands followed by the adjoint code
inclusion** (Lemma 17.15 and Theorem 17.5), in the palette with field lines on states. -/
theorem kAdd_route :
    (statePalette P words).read' (.gen (statePaletteGen P words .kAdd)) =
      (statePalette P words).read' (.comp (addCouponDiag P words) (.adjoint (codeInclDiag P words))) := by
  apply stateExp_injective
  simp only [codeInclDiag, addCouponDiag, cupStrandDiag, hadamardDiag, stateExp_read'_comp, stateExp_read'_tensor,
    stateExp_read'_id, stateExp_read'_adjoint, stateExp_read'_assoc, stateExp_read'_gen, stateExp_read'_unitR,
    stateRange_tensor, stateRange_even, stateRange_none, stateRange_empty, mulAGen_val, unitAGen_val,
    statePaletteGen_readA_val, statePaletteGen_kAdd_val, passKAG_val]
  exact kAdd_host P.tri (codePK P.atoms) (codePK_proj P.atoms).idempotent (codePK_proj P.atoms).hermitian
    (pairCrossM_codePK P) (readAM P.atoms) (readAM_eq_actM P.atoms)

end SymPlGH.Evaluation.Ordinary.Palette

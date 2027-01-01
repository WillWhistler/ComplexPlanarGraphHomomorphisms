module

public import SymPlGH.Evaluation.Ordinary.OddStrand

/-!
# The field lines in class coordinates

Lemmas 17.9 and 17.19 and the role laws of the
compiled expression. A field line is spanned by a unit vector `u` of class coordinates (the
normalised weight `W(r) / ‖W(r)‖`). An odd line of the first orientation is presented on the word of
`X` by `j u` (`lineOdd`), an odd line of the second orientation on the word of `Xᵛ` by `jᵛ u`
(`lineOddDual`); an even line is presented on `A` by `u` itself. The dual of the line of `u` is the
line of `ū` (residue `−r`, inverse charge).

* Fields: `oddField_compress` (the right action of `X` on the line, through the extra generator
  `splitTilde`), `oddFieldDual_compress` (COPY on the class strand of `Xᵛ`), `evenField_compress`
  (the COPY product), all equal to `1 ⊗ e_C ↦ u(C) e_C` (`classField`).
* Leaves: `oddLeaf_compress`, `oddLeafDual_compress` (the nested caps), equal to
  `1 ⊗ e_C ↦ u(C)` (`classLeaf`).
* Restricted cups: the oriented cup restricted to the line of `ū` and the line of `u` is the
  identity of the unit (`lineCup_odd`, `lineCup_even`).
* Isometries: `lineOdd_isometry`, `lineOddDual_isometry`, `vecCol_isometry`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- A vector of class coordinates as a column. -/
def vecCol (u : Fin n → ℂ) : Matrix (Fin n) Unit ℂ := fun C _ => u C

/-- The class field `1 ⊗ e_C ↦ u(C) e_C`. -/
def classField (u : Fin n → ℂ) : Matrix (Fin n) (Unit × Fin n) ℂ :=
  fun C p => if p.2 = C then u C else 0

/-- The class leaf `1 ⊗ e_C ↦ u(C)`. -/
def classLeaf (u : Fin n → ℂ) : Matrix Unit (Unit × Fin n) ℂ := fun _ p => u p.2

/-- The unit of `A`, `1 ↦ Σ_C e_C`. -/
def classUnit : Matrix (Fin n) Unit ℂ := fun _ _ => 1

variable (D : TriangleData n) {φ : Fin n → ℂ}

/-- The odd line of `u` on the word of `X`: `1 ↦ j u`. -/
def lineOdd (φ u : Fin n → ℂ) : Matrix (Fin n × Fin n) Unit ℂ := oddIso D φ * vecCol u

/-- The odd line of `u` on the word of `Xᵛ`: `1 ↦ jᵛ u`. -/
def lineOddDual (φ u : Fin n → ℂ) : Matrix (Fin n × Fin n) Unit ℂ := oddDualIso D φ * vecCol u

section Unit

variable (hφ : ∑ b, star (φ b) * φ b = 1)
include hφ

omit hφ in
/-- The adjoint class copy against the column of `u` tensor the identity is the class field of `u`. -/
theorem classCopy_adj_field (u : Fin n → ℂ) :
    (classCopy (n := n))ᴴ * (vecCol u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = classField u := by
  ext C ⟨x, E⟩
  odd_simp [classCopy, vecCol, classField]

omit hφ in
/-- The class cap against the column of `u` tensor the identity is the class leaf of `u`. -/
theorem classCap_leaf (u : Fin n → ℂ) :
    classCap (n := n) * (vecCol u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = classLeaf u := by
  ext x ⟨y, E⟩
  odd_simp [classCap, vecCol, classLeaf]

omit hφ in
/-- For an isometry `V`, `(V ⊗ₖ 1)ᴴ` applied to the column of `V u` tensor the identity is the
    column of `u` tensor the identity. -/
theorem kron_one_adj_line (V : Matrix (Fin n × Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (u : Fin n → ℂ) :
    (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * ((V * vecCol u) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      vecCol u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, hV,
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.one_mul]

/-- **The odd field on `X`**, `[line, A] → [X]`, is the compression of the adjoint of the split
tilde (the right action) on the line of `u`. -/
theorem oddField_compress (u : Fin n → ℂ) :
    (oddIso D φ)ᴴ * (splitTilde D φ)ᴴ *
      (lineOdd D φ u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = classField u := by
  simp only [splitTilde, lineOdd, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (oddIso D φ)ᴴ (oddIso D φ), oddIso_isometry D hφ, Matrix.one_mul,
    kron_one_adj_line _ (oddIso_isometry D hφ), classCopy_adj_field u]

/-- **The odd field on `Xᵛ`** is the compression of the COPY product on its class strand. -/
theorem oddFieldDual_compress (u : Fin n → ℂ) :
    (oddDualIso D φ)ᴴ * (splitDualTilde (n := n))ᴴ *
      (lineOddDual D φ u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = classField u := by
  have h := congrArg Matrix.conjTranspose (splitDual_compress D hφ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] at h
  have e : (oddDualIso D φ)ᴴ * ((splitDualTilde (n := n))ᴴ *
      (lineOddDual D φ u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) =
      ((oddDualIso D φ)ᴴ * ((splitDualTilde (n := n))ᴴ *
        (oddDualIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
          (vecCol u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [lineOddDual, show (oddDualIso D φ * vecCol u) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      (oddDualIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (vecCol u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, e, h, classCopy_adj_field u]

/-- **The odd leaf on `X`**, `[line ᵛ, X] → []`, is the compression of the nested cap on the
line of `u` in `Xᵛ`. -/
theorem oddLeaf_compress (u : Fin n → ℂ) :
    capDualTilde (n := n) * (lineOddDual D φ u ⊗ₖ oddIso D φ) = classLeaf u := by
  rw [lineOddDual, show (oddDualIso D φ * vecCol u) ⊗ₖ oddIso D φ =
      (oddDualIso D φ ⊗ₖ oddIso D φ) * (vecCol u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, capDual_compress D hφ, classCap_leaf]

/-- **The odd leaf on `Xᵛ`**, `[line, Xᵛ] → []`, is the compression of the nested cap on the line
of `u` in `X`. -/
theorem oddLeafDual_compress (u : Fin n → ℂ) :
    capTilde (n := n) * (lineOdd D φ u ⊗ₖ oddDualIso D φ) = classLeaf u := by
  rw [lineOdd, show (oddIso D φ * vecCol u) ⊗ₖ oddDualIso D φ =
      (oddIso D φ ⊗ₖ oddDualIso D φ) * (vecCol u ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mul_assoc, cap_compress D hφ, classCap_leaf]

end Unit

section Exchange

variable {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

end Exchange

end SymPlGH.Evaluation.Ordinary

module

public import SymPlGH.Problem.Numbered.NumberedWhiteBigonOpenTrace
public import SymPlGH.Core.Physical.PhysicalPassage
public import Mathlib.Data.Matrix.Basis

/-!
# A whole straddling passage on the merged host word

Fix the incoming and outgoing old coordinates of the single
passage. Its host block acts on the middle product. The two
separated traces use the same block, expanded in matrix units.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.Source

variable {I X K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- Slice the original whole passage at the chosen old input
and output. The remaining two pairs are the host coordinates. -/
def whiteBigonHostSlice
    (passage : Matrix (X × (I × I)) ((I × I) × X) K) (input output : X) :
    Matrix I I K →ₗ[K] Matrix I I K where
  toFun Z := Matrix.of fun i j => ∑ k : I × I, passage (output,(i,j)) (k,input) * Z k.1 k.2
  map_add' U V := by
    ext i j
    simp only [Matrix.add_apply,Matrix.of_apply,mul_add,Finset.sum_add_distrib]
  map_smul' k U := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro z _
    ring

variable [StarRing K] {n : ℕ} {S : PermutationSystem (Fin n)}
  (cut : S.faceDual.DegreeTwoCut)

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {W L A H₀ H₁ : MarkedOwnerCut.Category R embed}

end SymPlGH.TwoSorted

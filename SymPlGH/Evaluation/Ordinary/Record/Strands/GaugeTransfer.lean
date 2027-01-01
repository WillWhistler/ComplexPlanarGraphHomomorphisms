module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedFibreFacts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreGauge

/-!
# The tags of the letters carried along a gauge of the fibre

See Lemma 17.27. A gauge of the regular fibre conjugates the fibre of every map by the unitaries
of its words (`gauge_map`). The families of the tags conjugated by the unitaries of the letters (`gaugeTf`) are again
families of the tags (`TagFamilies.gauge`): complete orthogonal projections of the same ranks, supported where the
labels step by the grades; the fibre of a map which is the sum of the tags of a grade stays so (`gauge_map_eq_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Transfer

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀}
  (g : FibreGauge R) {Gy : L → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- **The tags in a gauge**: the tags conjugated by the unitaries of the letters. -/
def gaugeTf : ∀ y, Gy y → ∀ a b, Matrix ((R.gauge g).Idx (.letter y) a b) ((R.gauge g).Idx (.letter y) a b) ℂ :=
  fun y t a b => g.U (.letter y) a b * Tf y t a b * (g.U (.letter y) a b)ᴴ

omit [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- A conjugate by the unitary of a letter vanishes only where the matrix does. -/
theorem gaugeTf_ne_zero (y : L) (t : Gy y) (a b : J₀) (h : gaugeTf g Tf y t a b ≠ 0) : Tf y t a b ≠ 0 := by
  intro h0
  apply h
  simp only [gaugeTf, h0, Matrix.mul_zero, Matrix.zero_mul]

/-- **The tags in a gauge are families of the tags** (Lemma 17.27): conjugation by a unitary keeps complete families of
orthogonal projections, their ranks, and their label supports. -/
theorem TagFamilies.gauge {G : Type} [_root_.Group G] [MulAction G J₀] {M : L → ℕ} {grOf : ∀ y, Gy y → G}
    {tagged : L → Prop} (TF : TagFamilies R Gy Tf M grOf tagged) :
    TagFamilies (R.gauge g) Gy (gaugeTf g Tf) M grOf tagged where
  adjoint y t a b := by
    simp only [gaugeTf, conjTranspose_mul, conjTranspose_conjTranspose, TF.adjoint, Matrix.mul_assoc]
  idem y t a b := by
    simp only [gaugeTf, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g.U (.letter y) a b)ᴴ, (g.U_unitary _ a b).1, Matrix.one_mul,
      ← Matrix.mul_assoc (Tf y t a b), TF.idem]
  orth y t h a b hth := by
    simp only [gaugeTf, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g.U (.letter y) a b)ᴴ, (g.U_unitary _ a b).1, Matrix.one_mul,
      ← Matrix.mul_assoc (Tf y t a b), TF.orth y t h a b hth, Matrix.zero_mul, Matrix.mul_zero]
  sum y a b := by
    simp only [gaugeTf]
    rw [← Finset.sum_mul, ← Finset.mul_sum, TF.sum, Matrix.mul_one, (g.U_unitary _ a b).2]
  rank y t a b := by
    simp only [gaugeTf]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (TF.rank y t a b))
  shift y hy t a b h := TF.shift y hy t a b (gaugeTf_ne_zero g Tf y t a b h)

end Transfer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

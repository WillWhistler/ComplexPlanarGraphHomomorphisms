module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairFields
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeData

/-!
# Matrix units on the fibre over the pairs

See Lemmas 17.19 and 17.16.

Matrix units of the blocks acting on the fibres of a letter at every pair of labels of the regular fibre with the
move of a fermion, read block by block in the exponent of the right label, act on the fibre over the pairs
(`pair_matrixUnitActs`), and so do units resolving a projection read block by block (`pair_matrixUnitActsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : J₀ × Bool,
    Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}

/-- A product rule of matrix units at all labels, read block by block. -/
theorem liftPair_unit_mul {W : Word L} {H K G : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ} {P : Prop}
    [Decidable P] (h : ∀ a c, H a c * K a c = if P then G a c else 0) (a c : J₀) :
    R.liftPair H a c * R.liftPair K a c = if P then R.liftPair G a c else 0 := by
  rw [← R.liftPair_mul, R.liftPair_congr _ _ h]
  split_ifs
  · rfl
  · exact R.liftPair_zero a c

/-- A resolution by matrix units at all labels, read block by block. -/
theorem liftPair_unit_sum {W : Word L} {H : Blk → Fin B → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ}
    {G : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ} (h : ∀ a c, ∑ i, ∑ p, H i p a c = G a c)
    (a c : J₀) : ∑ i, ∑ p, R.liftPair (H i p) a c = R.liftPair G a c := by
  have e : ∀ i, ∑ p, R.liftPair (H i p) a c = R.liftPair (fun a c => ∑ p, H i p a c) a c := fun i =>
    (R.liftPair_sum _ _ a c).symm
  rw [Finset.sum_congr rfl fun i _ => e i, ← R.liftPair_sum]
  exact R.liftPair_congr _ _ h a c

/-- **Matrix units resolving a projection at all labels resolve it, read block by block, on the fibre over the
pairs.** -/
theorem pair_matrixUnitActsP {y : L} {Pr : ∀ l m : J₀ × Bool, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
    (h : MatrixUnitActsP (R := R.toRegularFibre) ML MR y Pr) :
    MatrixUnitActsP (R := R.pairFibre) (fun y i p q => R.liftPair (ML y i p q))
      (fun y i p q => R.liftPair (MR y i p q)) y (R.liftPair Pr) where
  mulL l m i p q i' p' q' := liftPair_unit_mul R (fun a c => h.mulL a c i p q i' p' q') l m
  mulR l m i p q i' p' q' := liftPair_unit_mul R (fun a c => h.mulR a c i p q i' p' q') l m
  adjL l m i p q := by
    rw [← R.liftPair_conjTranspose]
    exact R.liftPair_congr _ _ (fun a c => h.adjL a c i p q) l m
  adjR l m i p q := by
    rw [← R.liftPair_conjTranspose]
    exact R.liftPair_congr _ _ (fun a c => h.adjR a c i p q) l m
  sumL l m := liftPair_unit_sum R (fun a c => h.sumL a c) l m
  sumR l m := liftPair_unit_sum R (fun a c => h.sumR a c) l m
  commLR l m i p q i' p' q' := R.liftPair_mul_eq (fun a c => h.commLR a c i p q i' p' q') l m

/-- **Matrix units at all labels act, read block by block, on the fibre over the pairs.** -/
theorem pair_matrixUnitActs {y : L} (h : MatrixUnitActs (R := R.toRegularFibre) ML MR y) :
    MatrixUnitActs (R := R.pairFibre) (fun y i p q => R.liftPair (ML y i p q))
      (fun y i p q => R.liftPair (MR y i p q)) y := by
  have hP := pair_matrixUnitActsP R h.toP
  exact ⟨hP.mulL, hP.mulR, hP.adjL, hP.adjR, fun l m => (hP.sumL l m).trans (R.liftPair_one l m),
    fun l m => (hP.sumR l m).trans (R.liftPair_one l m), hP.commLR⟩

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

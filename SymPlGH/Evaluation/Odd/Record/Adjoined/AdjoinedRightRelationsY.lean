module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresent
public import SymPlGH.Evaluation.Odd.Record.FullPowerRep
public import SymPlGH.Evaluation.Odd.Record.FrobFusedTies
public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage

/-!
# The pairs passing the extra word, and carriers read on new coordinates (Section 15)

Lemma 15.17 (the projection rule: the representative commutes with the right action of the
frame through the passage of the frame through the carrier of the word), Lemma 15.17 (the images of
the pairs), Lemma 13.19 (the passage of a frame through a carrier; the right action through the passage).

For a family `F` of COPY codes on two sorts, a family `G` of new codes with the mixed crossings `M`, maps `rel t` from
the pairs to the new codes, a word `Wl` of letters with carriers `Pcar`, and a carrier `V` of the codes of `F` and `G`
on the coordinates of `Wl`:

* `FrameChain.RelPassYOld`: the old codes pass `V` as they pass the carrier of the word `Wl`;
* `FrameChain.RelPassY`: the image under `rel t` of the pair passing `V` through the new code `t` is the pair passing
  the carrier of `Wl`;
* `FrobCodeFamily.Coords.framePass_ofEquiv`: the passage of the frame through a carrier read on new coordinates is the
  passage read on them;
* `Record.FullPowerRep.reindexCarrier`: a full-power representative, read on new coordinates of the carrier, is a
  full-power representative for the passage read on them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section RelationsY

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) (Wl : Word L)
  (V : (F.toFrob.sum G M).Carrier (Fine.wordTy Yl Wl))

/-- **The old codes passing the extra word**: every old code passes the carrier `V` on the coordinates of the word
`Wl` as it passes the carrier of the word. -/
def RelPassYOld : Prop :=
  ∀ s : Bool, V.pass (Sum.inl s) = (Fine.wordCar Pcar Wl).pass s

/-- The crossing relation, the extra word: the image of the pair passing the carrier `V` through a new code is the pair
passing the carrier of the word `Wl`, `V_t (rel t ⊗ 1) = (1 ⊗ rel t) (P_false ⋆ P_true)`. -/
def RelPassY : Prop :=
  ∀ t, MatrixPassNatural (slotPairPass (Fine.wordCar Pcar Wl)) (V.pass (Sum.inr t)) (rel t)

end RelationsY

end FrameChain

namespace FrobCodeFamily.Coords

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords) {Y Y' : Type} [Fintype Y]
  [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The passage of the frame through a carrier read on new coordinates is the passage read on them.** -/
theorem framePass_ofEquiv (e : Y' ≃ Y) (V : F.Carrier Y) :
    C.framePass (V.ofEquiv e) = reindexCarrierPassage e (C.framePass V) :=
  V.cable_ofEquiv e C.frameWord

end FrobCodeFamily.Coords

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Reindex

variable {H K Y Y' : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- A map beside the identity of new coordinates is the map beside the identity read on them. -/
theorem kronecker_one_submatrix_equiv {X X' : Type} (A : Matrix X X' ℂ) (e : Y' ≃ Y) :
    A ⊗ₖ (1 : Matrix Y' Y' ℂ) =
      (A ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix ((Equiv.refl X).prodCongr e) ((Equiv.refl X').prodCongr e) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

/-- The identity of new coordinates beside a map is the identity read on them beside the map. -/
theorem one_kronecker_submatrix_equiv {X X' : Type} (B : Matrix X X' ℂ) (e : Y' ≃ Y) :
    (1 : Matrix Y' Y' ℂ) ⊗ₖ B =
      ((1 : Matrix Y Y ℂ) ⊗ₖ B).submatrix (e.prodCongr (Equiv.refl X)) (e.prodCongr (Equiv.refl X')) := by
  ext ⟨y, x⟩ ⟨y', x'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

/-- **A full-power representative read on new coordinates of the carrier** is a full-power representative for the
passage read on them (Section 15). -/
theorem FullPowerRep.reindexCarrier {m : Matrix H (H × H) ℂ} {c : Matrix (Y × H) (H × Y) ℂ} {ι : Matrix H K ℂ}
    {J : Matrix (K × Y) (K × Y) ℂ} {G : Matrix (H × Y) (H × Y) ℂ} (e : Y' ≃ Y) (h : FullPowerRep m c ι J G) :
    FullPowerRep m (reindexCarrierPassage e c) ι
      (J.submatrix ((Equiv.refl K).prodCongr e) ((Equiv.refl K).prodCongr e))
      (G.submatrix ((Equiv.refl H).prodCongr e) ((Equiv.refl H).prodCongr e)) where
  idem := by rw [submatrix_mul_equiv, h.idem]
  left x := by
    rw [kronecker_one_submatrix_equiv (leftMulM m x) e, submatrix_mul_equiv, submatrix_mul_equiv, h.left x]
  right z := by
    simp only [reindexCarrierPassage, conjTranspose_submatrix, one_kronecker_submatrix_equiv (rightMulM m z) e,
      submatrix_mul_equiv]
    rw [h.right z]
  proj := by
    rw [kronecker_one_submatrix_equiv (ι * ιᴴ) e, submatrix_mul_equiv, submatrix_mul_equiv, h.proj]
  restrict := by
    rw [kronecker_one_submatrix_equiv ιᴴ e, kronecker_one_submatrix_equiv ι e, submatrix_mul_equiv,
      submatrix_mul_equiv, h.restrict]

end Reindex

end SymPlGH.Evaluation.Odd.Record

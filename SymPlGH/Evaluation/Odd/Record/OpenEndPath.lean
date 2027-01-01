module

public import SymPlGH.Evaluation.Odd.Record.PathMul

@[expose] public section

attribute [local simp] Function.swap

/-!
# The faithfulness of the action on right-linear states of a path

Lemma 15.24 (at a cut, a spanning list of values in the supported neutral space keeping both end indices, a
value `x` represented by the right module map `X(r) = x r`, since a bimodule state at every factor could miss a
return through a different block; the action chart is faithful).

The open-end elements of a word are left-linear, right-linear states, fixed by the range projection, whose values need
not commute with the left action of the coefficient algebra. In the calculus of the action of the whole lifts a state
only ever sits below the other maps of an interchange `(g ⊗ g')(f ⊗ f') = g f ⊗ g' f'`, which needs the right-linearity
of the lower first factor `f` and the left commutation of the upper second factor `g'`; so the laws of the action hold
for right-linear states (`bend_unbendMap_of_olin`, `bendMap_nest_of_olin`, `WholeLifts.olin_act`,
`WholeLifts.act_stateMul_of_olin`, `WholeLifts.unbendMap_act_of_olin`, `WholeLifts.act_readerWord_of_olin`, with the
bimodule forms their instances). Here:

* `eq_zero_of_mul_rightLinVec`: a left-linear map killing every right-linear column is zero.
* `WholeLifts.eq_zero_of_act_eq_zero`: at an atom from which the path is live, a right-linear state cut by the atom and
  fixed by the range projection acts as zero only if it is zero.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### Maps killing the right-linear columns -/

/-- **A left-linear map killing every right-linear column is zero**: the right-linear columns `extend v` reach every
value `v`, and the value of `F X` is `F` applied to the value of `X`. -/
theorem eq_zero_of_mul_rightLinVec {u v : List (Fin R.letters)} {F : R.OMap u v} (hF : R.LeftLinear F)
    (h : ∀ X : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × Unit) L.K, R.RightLinVec laws X →
      atUnit (R.regAlgebra laws) F * X = 0) : F = 0 := by
  have hval : ∀ (M : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
      (X : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × Unit) L.K),
      RightLinVec.value (M * X) = M *ᵥ RightLinVec.value X := by
    intro M X
    funext q
    simp only [RightLinVec.value, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h0 : atUnit (R.regAlgebra laws) F = 0 := by
    ext q c
    have hX := h (RightLinVec.extend laws (wordPassage (R.refPassage laws) u) (Pi.single c 1))
      (RightLinVec.rightLin_extend laws _ _)
    have hv := congrFun (hval (atUnit (R.regAlgebra laws) F)
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) u) (Pi.single c 1))) q
    rw [hX, RightLinVec.value_extend] at hv
    simp only [RightLinVec.value, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, Matrix.mulVec_single] at hv
    simpa using hv.symm
  rw [R.eq_leftExtend_atUnit laws hF, h0]
  ext q c
  simp [leftExtend]

namespace WholeLifts

variable {W : R.WholeLifts laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd}

/-! ### Faithfulness on right-linear states -/

/-- **At an atom from which the path is live, a right-linear state cut by the atom and fixed by the range projection
acts as zero only if it is zero** (Lemma 15.24, the action chart is faithful; OE5 at the whole lifts): the bend of its
action is the adjoint chart on its chart, the identity of the neutral range at the atom. -/
theorem eq_zero_of_act_eq_zero (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake)
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (U : List (Fin p)) {e k : W.Atom} (he : W.trm rd e U = some k) {x : R.OMap [] (W.wword (U.map Ch.ty))}
    (hx : R.OLin laws x) (hxπ : ocomp laws (W.projWord (U.map Ch.ty)) x = x) (hxe : ocut R e.1 x = x)
    (h0 : W.act Ch U x = 0) : x = 0 := by
  have hb : W.bend Ch U (W.act Ch U x) = ocomp laws (oadj laws (W.pathChart Ch U)) (ocomp laws (W.pathChart Ch U) x) :=
    by unfold bend; rw [unbendMap_act_of_olin hW hC snake U hx]
  have h1 : ocut R e.1 (W.bend Ch U (W.act Ch U x)) = x := by
    rw [hb, ocomp_assoc, ocut_ocomp, pathChart_isom hW hC hrb snake hri hlsupp U e k he, ← ocut_ocomp, hxπ, hxe]
  have hz : W.bend Ch U (0 : R.OMap (U.map base) (U.map base)) = 0 := by
    unfold bend unbendMap
    rw [otensor_zero_left, ocomp_zero_left, ocast_zero, ocomp_zero_right]
  rw [← h1, h0, hz, ocut_zero]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

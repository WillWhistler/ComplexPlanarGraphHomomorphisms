module

public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.WordSnake

/-!
# The nested form of the unit state

Lemma 15.24 (the unit of the product of neutral algebras `H_T = T T^v` is the
identity of `T`), Lemma 15.17 (the projection rule), Lemma 13.25 (cups).

* `VerificationData.unitState U`: the tensor product of the letter units, an actual state of `H_U`.
* `VerificationData.nest_cons_state`: the induction step of the nested form of a state whose first letter
  is a cup: the later letters pass the dual letter by the adjoint passages, which are natural
  (`passWord_adj_natural`), for a neutral state, uncut.
* `VerificationData.act_of_nest_cup`: a state whose nested form is the nested cup cut by a central `z` at the
  left end acts as the identity cut by `z`; no passing of a physical letter is used.
* `VerificationData.comp_passes_nil`: the cut by `e` passes the empty word; it need not pass a physical letter
  (Lemma 15.17: through a piece it is carried to the transported support).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The cut respects heterogeneous equality along equalities of words. -/
theorem heq_ocut {u v u' v' : List (Fin R.letters)} (z : R.Reg → L.K) (hu : u = u') (hv : v = v')
    {f : R.OMap u v} {f' : R.OMap u' v'} (hf : HEq f f') : HEq (ocut R z f) (ocut R z f') := by
  subst hu hv
  cases eq_of_heq hf
  rfl

/-- The action of a state, up to the transport of its target word. -/
theorem act_heq {p : ℕ} {base : Fin p → Fin R.letters} (pass : R.Passages base) (U : List (Fin p))
    (y : R.OMap [] (R.jflat base U)) :
    HEq (act laws pass U y)
      (ocomp laws (otensor laws (oid laws (U.map base)) (capWord laws (U.map base)))
        (ocast R rfl (by simp [nflat]) (otensor laws (ocomp laws (nest laws pass U) y) (oid laws (U.map base))))) := by
  unfold act
  exact heq_ocast _ _ _

/-- The letters of `U` followed by their reversed duals are the nested word of `U`. -/
theorem nflat_map {p : ℕ} (base : Fin p → Fin R.letters) (U : List (Fin p)) :
    U.map base ++ R.revDual (U.map base) = R.nflat base U := rfl

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The unit state of a word**: the letter units, tensored. -/
def unitState : ∀ U : List (Fin V.pieces), V.NMor [] U
  | [] => NMor.id V []
  | a :: U => (NMor.unit V a).tensor (unitState U)

/-- The cut `e` passes the empty word. -/
theorem comp_passes_nil : Passes (R.leftMul V.comp) (wordPassage (R.refPassage laws) []) :=
  passes_trivial _

/-- The cut by `e` absorbs a second cut by `e`. -/
theorem ocut_comp_comp {u v : List (Fin R.letters)} (f : R.OMap u v) :
    ocut R V.comp (ocut R V.comp f) = ocut R V.comp f := by
  rw [ocut_ocut laws, V.comp_idem]

/-- The unit state of `a :: U` is the unit of `a` tensored with the unit state of `U`. -/
theorem unitState_cons_heq (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (V.unitState (a :: U)).1 (otensor laws (NMor.unit V a).1 (V.unitState U).1) :=
  heq_ocast (jflat_append V.base [] []).symm (jflat_append V.base [a] U).symm _

/-- The adjoint passages carry a neutral state of `H_U` past a letter. -/
theorem passWord_adj_state {U : List (Fin V.pieces)} (s : R.OMap [] (R.jflat V.base U))
    (hs : s ∈ V.neutral [] U) (b : Fin R.letters) :
    ocomp laws (oadj laws (passWord laws V.pass b U)) (otensor laws (oid laws [b]) s) =
      otensor laws s (oid laws [b]) := by
  have h := V.passWord_adj_natural (U := []) s b hs
  have e2 : oadj laws (passWord laws V.pass b ([] : List (Fin V.pieces))) =
      oid laws (R.jflat V.base [] ++ [b]) := oadj_oid _
  rw [e2] at h
  exact h.trans (ocomp_oid_right laws _)

end VerificationData

end SymPlGH.Evaluation.Odd.Record

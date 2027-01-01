module

public import SymPlGH.Evaluation.Odd.Record.MateMate
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws

/-!
# The right Gram of a reader is the left Gram of its mate

Lemma 15.17 (the genuine dual readers); the reader Grams are `N_Y d = b p d` and `N_Yᵗ d = b q d`, the two results
being interchanged for the genuine mate.

With the snake identities, standard and pivotal bends, for a self-adjoint bimodule map `Θ` on a letter the adjoint of
its left bend `cap (1 ⊗ Θ)` is the bend `(Θ^∨ ⊗ 1) cup` of its mate on the dual letter, up to the identification of
the double dual (`heq_oadj_pieceCap_letterBend_mate`); so the Gram of the one is the Gram of the other
(`gramValue_oadj_pieceCap_eq_mate`): the right support of a reader is the left support of its mate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- Maps from the empty word identified along an equality of their target words have one Gram. -/
theorem gramValue_heq {w w' : List (Fin R.letters)} (h : w = w') {f : R.OMap [] w} {f' : R.OMap [] w'}
    (hf : HEq f f') :
    R.gramValue (atUnit (R.regAlgebra laws) f) = R.gramValue (atUnit (R.regAlgebra laws) f') := by
  subst h
  cases eq_of_heq hf
  rfl

/-- **The adjoint of the left bend of a reader is the bend of its mate** (pivotal bends), up to the double dual. -/
theorem heq_oadj_pieceCap_letterBend_mate (snake : R.Snake) (hsb : R.StandardBends) (hp : R.PivotalBends')
    {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) (hΘs : oadj laws Θ = Θ) :
    HEq (letterBend laws (R.dual b) (mateLetter laws b Θ))
      (oadj laws (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) Θ))) := by
  have hM := obimod_mateLetter (laws := laws) hΘ
  have hdd : R.dual (R.dual b) = b := hp.1 b
  have hI := obimod_oid laws [R.dual b]
  rw [← otensor_oid_mateLetter_ocup snake hM, oadj_ocomp, oadj_otensor laws _ _ hI.2.2 hΘ.2.1, oadj_oid, hΘs]
  have h2 : ([R.dual b, R.dual (R.dual b)] : List (Fin R.letters)) = [R.dual b, b] := by rw [hdd]
  have h1 : ([R.dual (R.dual b)] : List (Fin R.letters)) = [b] := by rw [hdd]
  exact heq_ocomp rfl h2 h2
    (heq_otensor rfl rfl h1 h1 HEq.rfl (heq_mateLetter_mateLetter_of_adj laws snake hsb hp hΘ hΘs))
    (heq_ocup_dual laws hp b)

/-- **The right Gram of a reader is the left Gram of its mate** (Section 15). -/
theorem gramValue_oadj_pieceCap_eq_mate (snake : R.Snake) (hsb : R.StandardBends) (hp : R.PivotalBends')
    {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) (hΘs : oadj laws Θ = Θ) :
    R.gramValue (atUnit (R.regAlgebra laws)
        (oadj laws (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) Θ)))) =
      R.gramValue (atUnit (R.regAlgebra laws) (letterBend laws (R.dual b) (mateLetter laws b Θ))) :=
  (gramValue_heq laws (by rw [hp.1 b]; rfl) (heq_oadj_pieceCap_letterBend_mate laws snake hsb hp hΘ hΘs)).symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

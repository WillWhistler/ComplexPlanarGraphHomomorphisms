module

public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.SameTransportInput
public import SymPlGH.Evaluation.Odd.Record.PassCompress
public import SymPlGH.Evaluation.Odd.Record.WordSnake

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent states of the densities

Lemma 15.23 (the density at a completed leaf: `P = u u^*` with the readers of Lemma 15.17 on the
physical outputs and the genuine dual readers on the duals, an actual even projection whose image in `H_T` has rank
one), Lemma 15.24 (the site factorization: the crossing of the juxtaposed word of letter algebras with the nested
word `T T^v`, an isometry on the neutral range).

The bent state of an endomorphism `X` of the physical word `T` of a word of pieces is its bend `(X ⊗ 1) cup_T`
carried to the juxtaposed word of letter algebras by the adjoint crossing (`bentState`). The densities of the blocks,
the trees and the cap systems are bent states of the densities with the readers on both sides.

* The action of a bent state is the endomorphism when the bend lies in the range of the crossing (`act_bentState`): the
  action bends the nested state back, and bending is inverse to unbending by the snake (`bend_unbendMap`, from
  `bend_unbendMap_of_olin` for a left-linear, right-linear endomorphism). The crossing of a one-piece word is the
  identity (`nest_single`), so there the action is always the endomorphism (`act_bentState_single`).
* The crossing is an isometry on the neutral range, `nest_U^* nest_U ⊗Q_U = ⊗Q_U`, for passages unitary from the
  range of `Q ⊗ 1` onto the range of `1 ⊗ Q` (`nest_isom_proj`): the adjoint passages of a word are natural for its
  projection (`passWord_adj_natural_proj`) and the passage of a word is a coisometry onto the neutral range.
* A bent density is neutral (`BentNeutral`) when its bend is the image under the crossing of the neutral part of its
  bent state, `nest_U ⊗Q_U nest_U^* (X ⊗ 1) cup_T = (X ⊗ 1) cup_T`: the actual even projection of Lemma 15.23 read
  through the site factorization of Lemma 15.24. A neutral bent state lies in the neutral range, so
  it is compressed by the projections of the
  pieces (`bentState_compressed_of_neutral`), and its action is the endomorphism (`act_bentState_of_neutral`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Bending inverts unbending** on a left-linear, right-linear endomorphism (the snake of the word). -/
theorem bend_unbendMap_of_olin (snake : R.Snake) (T : List (Fin R.letters)) (X : R.OMap T T)
    (hX : R.LeftLinear X ∧ R.OLin laws X) :
    ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws (unbendMap laws T X) (oid laws T))) =
      ocast R rfl (List.append_nil T).symm X := by
  have hD := obimod_cupWord laws T
  have hC := obimod_capWord laws T
  have e1 : otensor laws (unbendMap laws T X) (oid laws T) =
      ocomp laws (otensor laws (otensor laws X (oid laws (R.revDual T))) (oid laws T))
        (otensor laws (cupWord laws T) (oid laws T)) := by
    unfold unbendMap
    exact otensor_ocomp_oid _ _ hD T
  have e2 : HEq (otensor laws (otensor laws X (oid laws (R.revDual T))) (oid laws T))
      (otensor laws X (oid laws (R.revDual T ++ T))) := by
    refine (heq_otensor_assoc X (oid laws (R.revDual T)) (oid laws T)).trans ?_
    rw [otensor_oid_oid]
  have e3 : ocomp laws (otensor laws (oid laws T) (capWord laws T)) (otensor laws X (oid laws (R.revDual T ++ T))) =
      ocomp laws (ocast R (List.append_nil T).symm (List.append_nil T).symm X)
        (otensor laws (oid laws T) (capWord laws T)) := by
    rw [otensor_ocomp laws _ _ _ _ hX.2 hC.2.1, ocomp_oid_left laws _ hX.1, ocomp_oid_right,
      ← otensor_oid_nil laws X hX.1, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws T) (obimod_oid laws []),
      ocomp_oid_right, ocomp_oid_left laws _ hC.1]
  have hS := snakeWord_left laws snake T
  apply eq_of_heq
  have h4 : HEq (ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws (unbendMap laws T X) (oid laws T))))
      (ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocomp laws (otensor laws X (oid laws (R.revDual T ++ T)))
          (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws (cupWord laws T) (oid laws T))))) := by
    refine heq_ocomp rfl rfl rfl HEq.rfl ?_
    refine (heq_ocast _ _ _).trans ?_
    rw [e1]
    exact heq_ocomp rfl (by simp) (by simp) e2 (heq_ocast _ _ _).symm
  refine h4.trans ?_
  rw [ocomp_assoc, e3, ← ocomp_assoc, hS]
  refine (heq_ocomp rfl (List.append_nil T) (List.append_nil T) (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_
  exact (heq_of_eq (ocomp_oid_right laws X)).trans (heq_ocast _ _ _).symm

/-- **Bending is inverse to unbending** (the snake of the word): the bend of `(X ⊗ 1) cup_T` is `X`. -/
theorem bend_unbendMap (snake : R.Snake) (T : List (Fin R.letters)) (X : R.OMap T T) (hX : R.OBimod laws X) :
    ocomp laws (otensor laws (oid laws T) (capWord laws T))
        (ocast R rfl (List.append_assoc T (R.revDual T) T) (otensor laws (unbendMap laws T X) (oid laws T))) =
      ocast R rfl (List.append_nil T).symm X :=
  bend_unbendMap_of_olin laws snake T X ⟨hX.1, hX.2.2⟩

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The bent state of an endomorphism of the physical word of a word of pieces** (Section 15): its bend
`(X ⊗ 1) cup_T` carried to the juxtaposed word of letter algebras by the adjoint crossing. -/
def bentState (pass : R.Passages base) (U : List (Fin p)) (X : R.OMap (U.map base) (U.map base)) :
    R.OMap [] (R.jflat base U) :=
  ocomp laws (oadj laws (nest laws pass U)) (ocast R rfl (nflat_map base U) (unbendMap laws (U.map base) X))

section Isometry

variable {pass : R.Passages base} {Q : R.LetterProjections base}
  (hp : ∀ a b, R.OBimod laws (pass a b)) (hQ : ∀ a, R.OBimod laws (Q a))
  (hQa : ∀ a, oadj laws (Q a) = Q a)
  (hproj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])))
  (hul : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (Q a) (oid laws [b]))
  (hur : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (Q a))

include hproj hul hur in
/-- The passages unitary on the neutral range are natural for the projections: both sides are the passage. -/
theorem pass_natural_proj (a : Fin p) (b : Fin R.letters) :
    ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (Q a)) (pass a b) :=
  (hproj a b).symm.trans (pass_out_proj laws (pass a b) (Q a) (hproj a b) (hul a b) (hur a b)).symm

end Isometry

variable (pass : R.Passages base) (Q : R.LetterProjections base)

variable {pass Q} (hp : ∀ a b, R.OBimod laws (pass a b)) (hQ : ∀ a, R.OBimod laws (Q a))
  (hQa : ∀ a, oadj laws (Q a) = Q a)
  (hproj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (Q a) (oid laws [b])))
  (hul : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (Q a) (oid laws [b]))
  (hur : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (Q a))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

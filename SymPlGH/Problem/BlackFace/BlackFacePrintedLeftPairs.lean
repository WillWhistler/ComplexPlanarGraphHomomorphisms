module

public import SymPlGH.Problem.BlackFace.BlackFacePrintedSiteOrder
public import SymPlGH.Problem.BlackFace.BlackFacePublicSitePermutation

/-!
# Pair a left signed arm with its next leaf in the printed row

The inverse public rotation preserves the original site and
flips the black bit. On the left its restriction is a bijection
from signed arms to black corners. Mapping this permutation
through the actual origin tags preserves the successive slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source
open SymPlGH.TwoSorted PlanarHom.PlanarityLRRealization

variable (input : PlaneInput)
abbrev BlackFacePrintedLeftPairs.code := publicBlockFaceMap input
open BlackFacePrintedLeftPairs

/-- An original corner of this site with the prescribed face bit. -/
abbrev CheckerboardSiteCorners (v : PublicExteriorSite input) (black : Bool) :=
  {d : Fin (code input).dartCount //
    d ∈ checkerboardOriginalSiteRow input v ∧ computedCheckerboardBit (code input) d = black}

variable (well : (code input).WellFormed)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (code input))).1 = true)

private theorem checkerboardBit_inverseRotation (map : MapCode) (wf : map.WellFormed)
    (ok : (numberedCheckerboardProgram.run (numericCheckerboardTables map)).1 = true) (d : Fin map.dartCount) :
    computedCheckerboardBit map ((map.rotationPermutation wf).symm d) = !computedCheckerboardBit map d := by
  let turn := map.rotationPermutation wf
  let prev := turn.symm d
  have flip := computedCheckerboardBit_rotation_flip map wf ok prev
  change computedCheckerboardBit map (turn prev) = !computedCheckerboardBit map prev at flip
  change computedCheckerboardBit map prev = !computedCheckerboardBit map d
  rw [show turn prev = d from turn.apply_symm_apply d] at flip
  exact (Bool.not_not _).symm.trans (congrArg Bool.not flip).symm

include well success in
set_option maxHeartbeats 385000 in
theorem checkerboardOriginalSiteRow_flip
    (v : PublicExteriorSite input) (d : Fin (code input).dartCount)
    (listed : d ∈ checkerboardOriginalSiteRow input v) :
    computedCheckerboardBit (code input) ((checkerboardOriginalSiteRow input v).formPerm d) =
      !computedCheckerboardBit (code input) d := by
  let turn := (code input).rotationPermutation well
  have read := (mem_publicSiteDartRow input.toOrdinaryInput (finSumFinEquiv v) d).mp listed
  have dir : (checkerboardOriginalSiteRow input v).formPerm d = turn.symm d :=
    publicSiteDartRow_formPerm input.toOrdinaryInput (finSumFinEquiv v) well d read
  exact (congrArg (computedCheckerboardBit (code input)) dir).trans
    (checkerboardBit_inverseRotation (code input) well success d)

def whiteBlackSuccessor {A : Type} [DecidableEq A] (row : List A) (bit : A → Bool)
    (flip : ∀ d ∈ row, bit (row.formPerm d) = !bit d) :
    {d // d ∈ row ∧ bit d = false} ≃ {d // d ∈ row ∧ bit d = true} := by
  let step := row.formPerm
  have carry (d : A) (member : d ∈ row) : step d ∈ row :=
    List.formPerm_apply_mem_of_mem member
  have back (d : A) (member : d ∈ row) : step.symm d ∈ row := by
    apply List.mem_of_formPerm_apply_mem (l := row)
    change step (step.symm d) ∈ row
    rwa [step.apply_symm_apply]
  refine
    { toFun := fun d => ⟨step d.val,carry d.val d.property.1,?_⟩
      invFun := fun d => ⟨step.symm d.val,back d.val d.property.1,?_⟩
      left_inv := fun d => Subtype.ext (step.symm_apply_apply d.val)
      right_inv := fun d => Subtype.ext (step.apply_symm_apply d.val) }
  · change bit (row.formPerm d.val) = true
    rw [flip d.val d.property.1,d.property.2]
    rfl
  · have complement := flip (step.symm d.val) (back d.val d.property.1)
    change bit (step (step.symm d.val)) = !bit (step.symm d.val) at complement
    rw [step.apply_symm_apply,d.property.2] at complement
    exact Bool.eq_false_of_not_eq_true (fun bad => by simp [bad] at complement)

/-- Pair each white dart with its next black dart around the
original site. This uses the whole original cycle, including a
pair that crosses the first printed position. -/
def checkerboardSiteWhiteBlackNext (v : PublicExteriorSite input) :
    CheckerboardSiteCorners input v false ≃ CheckerboardSiteCorners input v true :=
  whiteBlackSuccessor (checkerboardOriginalSiteRow input v) (computedCheckerboardBit (code input))
    (checkerboardOriginalSiteRow_flip input well success v)

set_option maxHeartbeats 260000 in
/-- The left raw site's next output after an arm is exactly the
leaf paired with it by the original site's inverse rotation. -/
theorem checkerboardPrintedLeftSite_arm_next (v : Fin input.val.leftVertices)
    (d : CheckerboardSiteCorners input (.inl v) false) :
    (checkerboardPrintedSiteRow input (.inl v)).formPerm (checkerboardArmAt input d.val) =
      checkerboardLeafAt input ((checkerboardSiteWhiteBlackNext input well success (.inl v)) d).val := by
  let next := (checkerboardSiteWhiteBlackNext input well success (.inl v)) d
  have oldTag : checkerboardLeftSiteFlag input d.val = checkerboardArmAt input d.val := by
    simp [checkerboardLeftSiteFlag,d.property.2]
  have newTag : checkerboardLeftSiteFlag input next.val = checkerboardLeafAt input next.val := by
    simp [checkerboardLeftSiteFlag,next.property.2]
  have step : (checkerboardOriginalSiteRow input (.inl v)).formPerm d.val = next.val := rfl
  calc
    _ = ((checkerboardOriginalSiteRow input (.inl v)).map (checkerboardLeftSiteFlag input)).formPerm
          (checkerboardLeftSiteFlag input d.val) :=
      congrArg₂ (fun row tag => (row : List ExteriorSiteFlag).formPerm tag)
        (checkerboardPrintedSiteRow_left input success v) oldTag.symm
    _ = checkerboardLeftSiteFlag input ((checkerboardOriginalSiteRow input (.inl v)).formPerm d.val) :=
      map_formPerm_apply (checkerboardLeftSiteFlag input) (checkerboardLeftSiteFlag_injective input) _
        (checkerboardOriginalSiteRow_nodup input _) d.property.1
    _ = _ := (congrArg (checkerboardLeftSiteFlag input) step).trans newTag

end SymPlGH.Record

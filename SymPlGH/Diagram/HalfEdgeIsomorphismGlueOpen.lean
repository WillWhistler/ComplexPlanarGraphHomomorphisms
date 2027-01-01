module

public import SymPlGH.Diagram.HalfEdgeIsomorphismGlueClosed

/-!
# Open-edge gluing preserves ordered half-edge isomorphisms

Removing boundary flags on distinct edges reconnects their partners.
The rewiring is natural under an isomorphism that preserves pairing
and ordered boundary flags.
-/

@[expose] public section

namespace SymPlGH.Diagram.HalfEdge.Isomorphism

universe u

variable {R : Type u} {d : ℕ}
variable {B C : Type}
variable [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]
variable {first : HalfEdge R d B} {second : HalfEdge R d C}

/-- An isomorphism also preserves the open-edge branch condition. -/
theorem openPair_iff
    (iso : Isomorphism first second) (left right : B) :
    first.pairing (first.boundaryFlag left) ≠
        first.boundaryFlag right ↔
      second.pairing
          (second.boundaryFlag (iso.boundaryEquiv left)) ≠
        second.boundaryFlag (iso.boundaryEquiv right) :=
  (iso.closedPair_iff left right).not

/-- Restricted flag equivalences commute with the rewiring in the
open-edge branch. -/
theorem rewire_commutes
    (iso : Isomorphism first second) (left right : B)
    (hopen : first.pairing (first.boundaryFlag left) ≠
      first.boundaryFlag right)
    (flag : SurvivingFlag first left right) :
    survivingFlagEquiv iso left right (HalfEdge.rewire hopen flag) =
      HalfEdge.rewire ((iso.openPair_iff left right).mp hopen)
        (survivingFlagEquiv iso left right flag) := by
  let targetHopen := (iso.openPair_iff left right).mp hopen
  have hfirst :
      first.pairing flag.val = first.boundaryFlag left ↔
        second.pairing (survivingFlagEquiv iso left right flag).val =
          second.boundaryFlag (iso.boundaryEquiv left) := by
    rw [survivingFlagEquiv_val, iso.pairing_commutes flag.val,
      iso.boundaryFlag_commutes left]
    exact iso.flagEquiv.injective.eq_iff.symm
  have hsecond :
      first.pairing flag.val = first.boundaryFlag right ↔
        second.pairing (survivingFlagEquiv iso left right flag).val =
          second.boundaryFlag (iso.boundaryEquiv right) := by
    rw [survivingFlagEquiv_val, iso.pairing_commutes flag.val,
      iso.boundaryFlag_commutes right]
    exact iso.flagEquiv.injective.eq_iff.symm
  apply Subtype.ext
  change iso.flagEquiv (HalfEdge.rewire hopen flag).val =
    (HalfEdge.rewire targetHopen
      (survivingFlagEquiv iso left right flag)).val
  by_cases hf : first.pairing flag.val = first.boundaryFlag left
  · have htf := hfirst.mp hf
    simp only [HalfEdge.rewire, dite_eq_left hf, dite_eq_left htf]
    simpa only [iso.boundaryFlag_commutes right] using
      (iso.pairing_commutes (first.boundaryFlag right)).symm
  · have htf := mt hfirst.mpr hf
    by_cases hs : first.pairing flag.val = first.boundaryFlag right
    · have hts := hsecond.mp hs
      simp only [HalfEdge.rewire, dite_eq_right hf, dite_eq_right htf,
        dite_eq_left hs, dite_eq_left hts]
      simpa only [iso.boundaryFlag_commutes left] using
        (iso.pairing_commutes (first.boundaryFlag left)).symm
    · have hts := mt hsecond.mpr hs
      simp only [HalfEdge.rewire, dite_eq_right hf, dite_eq_right htf,
        dite_eq_right hs, dite_eq_right hts]
      simp only [survivingFlagEquiv_val]
      exact (iso.pairing_commutes flag.val).symm

/-- Gluing two boundary labels on distinct edges preserves the
complete ordered half-edge isomorphism. -/
noncomputable def gluePairOpen
    (iso : Isomorphism first second) (left right : B)
    (hdistinct : left ≠ right)
    (hopen : first.pairing (first.boundaryFlag left) ≠
      first.boundaryFlag right) :
    Isomorphism (first.gluePairOpen left right hdistinct hopen)
      (second.gluePairOpen
        (iso.boundaryEquiv left) (iso.boundaryEquiv right)
        (fun h => hdistinct (iso.boundaryEquiv.injective h))
        ((iso.openPair_iff left right).mp hopen)) where
  flagEquiv := survivingFlagEquiv iso left right
  vertexEquiv := iso.vertexEquiv
  boundaryEquiv := survivingBoundaryEquiv iso left right
  attach_commutes := glueAttach_commutes iso left right
  pairing_commutes := by
    intro flag
    exact (rewire_commutes iso left right hopen flag).symm
  arity_eq := iso.arity_eq
  signature_eq := iso.signature_eq
  portFlag_commutes := by
    intro vertex port
    apply Subtype.ext
    exact iso.portFlag_commutes vertex port
  boundaryFlag_commutes := by
    intro boundary
    exact (glueBoundaryFlag_commutes iso left right boundary).symm
  circles_eq := iso.circles_eq

/-- Ordered isomorphisms survive pair gluing in both the closed-edge
and open-edge branches. -/
noncomputable def gluePair
    (iso : Isomorphism first second) (left right : B)
    (hdistinct : left ≠ right) :
    Isomorphism (first.gluePair left right hdistinct)
      (second.gluePair
        (iso.boundaryEquiv left) (iso.boundaryEquiv right)
        (fun h => hdistinct (iso.boundaryEquiv.injective h))) := by
  unfold HalfEdge.gluePair
  split
  · rename_i hclosed
    split
    · exact iso.gluePairClosed left right hclosed
    · rename_i htarget
      exact (htarget ((iso.closedPair_iff left right).mp hclosed)).elim
  · rename_i hopen
    split
    · rename_i htarget
      exact (hopen ((iso.closedPair_iff left right).mpr htarget)).elim
    · exact iso.gluePairOpen left right hdistinct hopen

end SymPlGH.Diagram.HalfEdge.Isomorphism

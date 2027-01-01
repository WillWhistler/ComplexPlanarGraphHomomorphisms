module

public import SymPlGH.Problem.BlackFace.BlackFacePrintedLeftPairs
public import SymPlGH.Problem.BlackFace.BlackFacePublicOccurrences
public import SymPlGH.Problem.BlackFace.BlackFaceSignedEdgeRank
public import SymPlGH.Problem.Local.LocalPeriodRawType
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

/-!
# Signed incidences of a public checkerboard site

Each original incident edge contributes one dart on the given
shore. The alternating site rotation pairs the two corner colours,
so exactly half of the old incidences are negative on either shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceSignedDegree.map := publicBlockFaceMap input
open BlackFaceSignedDegree
abbrev BlackFaceSignedDegree.Edge := Fin input.val.edges.length
abbrev BlackFaceSignedDegree.Site := PublicExteriorSite input
private abbrev dart := Fin (map input).dartCount
abbrev BlackFaceSignedDegree.g := input.val.toGraph (Classical.choose input.property)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

/-- Locate an original edge at the shore of the given site. -/
def checkerboardShoreEnd (v : Site input) (e : Edge input) : Site input :=
  if shoreSide v then (g input).dst e else (g input).src e

private abbrev siteEdges (v : Site input) := {e : Edge input // checkerboardShoreEnd input v e = v}
private abbrev siteDarts (v : Site input) := {d : dart input // d ∈ checkerboardOriginalSiteRow input v}

attribute [local irreducible] numberedCheckerboardProgram checkerboardOriginalSiteRow

private theorem edgeDart_recover (d : dart input) :
    publicBlockEdgeDart input (publicBlockFaceEdge input d) (decide (d.val % 2 = 1)) = d := by
  apply Fin.ext
  rw [publicBlockEdgeDart_val]
  change 2*(d.val/2)+(decide (d.val % 2 = 1)).toNat = d.val
  by_cases odd : d.val % 2 = 1 <;> simp only [odd,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem siteDart_direction (v : Site input) (d : dart input)
    (listed : d ∈ checkerboardOriginalSiteRow input v) : decide (d.val % 2 = 1) = !shoreSide v := by
  have host := (mem_checkerboardOriginalSiteRow input v d).mp listed
  have direction := publicBlockEdgeDart_host input (publicBlockFaceEdge input d) (decide (d.val % 2 = 1))
  dsimp only at direction
  rw [edgeDart_recover,host] at direction
  cases v <;> by_cases odd : d.val % 2 = 1 <;> simp_all [shoreSide,GraphCode.toGraph]

private theorem siteEdge_host (v : Site input) (e : Edge input) :
    publicBlockFaceHost input (publicBlockEdgeDart input e (!shoreSide v)) = checkerboardShoreEnd input v e := by
  have host := publicBlockEdgeDart_host input e (!shoreSide v)
  cases v <;> simpa [checkerboardShoreEnd,shoreSide] using host

private def siteIncidences (v : Site input) : siteEdges input v ≃ siteDarts input v where
  toFun e := ⟨publicBlockEdgeDart input e.val (!shoreSide v),
    (mem_checkerboardOriginalSiteRow input v _).mpr ((siteEdge_host input v e.val).trans e.property)⟩
  invFun d := ⟨publicBlockFaceEdge input d.val,by
    have address := edgeDart_recover input d.val
    rw [siteDart_direction input v d.val d.property] at address
    rw [← siteEdge_host, address]
    exact (mem_checkerboardOriginalSiteRow input v d.val).mp d.property⟩
  left_inv e := Subtype.ext (publicBlockFaceEdge_edgeDart input e.val (!shoreSide v))
  right_inv d := Subtype.ext (by
    change publicBlockEdgeDart input (publicBlockFaceEdge input d.val) (!shoreSide v) = d.val
    rw [← siteDart_direction input v d.val d.property]
    exact edgeDart_recover input d.val)

private theorem siteBit_iff_negative (v : Site input) (e : Edge input) :
    computedPublicNegativeEdge input success e = true ↔
      computedCheckerboardBit (map input) (publicBlockEdgeDart input e (!shoreSide v)) = shoreSide v := by
  rw [computedPublicNegativeEdge_eq_bit]
  cases v with
  | inl v =>
    change computedCheckerboardBit (map input) (publicBlockEdgeDart input e false) = true ↔
      computedCheckerboardBit (map input) (publicBlockEdgeDart input e true) = false
    have opposite := (computedCheckerboardBit_sound (map input) success).2 (publicBlockEdgeDart input e false)
    rw [publicBlockEdgeDart_pairing] at opposite
    rw [show computedCheckerboardBit (map input) (publicBlockEdgeDart input e true) =
      !computedCheckerboardBit (map input) (publicBlockEdgeDart input e false) from Bool.eq_not_of_ne opposite]
    cases computedCheckerboardBit (map input) (publicBlockEdgeDart input e false) <;> simp
  | inr v => rfl

private def signedIncidences (v : Site input) :
    {e : PublicNegativeEdge input success // checkerboardShoreEnd input v e.val = v} ≃
      CheckerboardSiteCorners input v (shoreSide v) :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
    ((Equiv.subtypeEquivRight (fun _ => and_comm)).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
        (((siteIncidences input v).subtypeEquiv (fun e => siteBit_iff_negative input success v e.val)).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter _ _))))

include success in
private theorem corners_half (well : (map input).WellFormed) (v : Site input) (bit : Bool) :
    Fintype.card (CheckerboardSiteCorners input v bit) = Fintype.card (siteDarts input v) / 2 := by
  let p (d : dart input) := d ∈ checkerboardOriginalSiteRow input v
  let white (d : dart input) := p d ∧ computedCheckerboardBit (map input) d = false
  let black (d : dart input) := p d ∧ computedCheckerboardBit (map input) d = true
  have casesOf (d : dart input) : p d ↔ white d ∨ black d := by
    unfold white black
    cases computedCheckerboardBit (map input) d <;> simp
  have disjoint : Disjoint white black := by
    refine Pi.disjoint_iff.mpr fun d => Prop.disjoint_iff.mpr fun h => ?_
    exact Bool.false_ne_true (h.1.2.symm.trans h.2.2)
  have total : Fintype.card (siteDarts input v) =
      Fintype.card (CheckerboardSiteCorners input v false) + Fintype.card (CheckerboardSiteCorners input v true) :=
    (Fintype.card_congr (Equiv.subtypeEquivRight casesOf)).trans (Fintype.card_subtype_or_disjoint white black disjoint)
  have paired := Fintype.card_congr (checkerboardSiteWhiteBlackNext input well success v)
  cases bit <;> omega

private theorem halfDegree_at (well : (map input).WellFormed) (v : Site input) :
    Fintype.card {e : PublicNegativeEdge input success // checkerboardShoreEnd input v e.val = v} =
      Fintype.card (siteEdges input v) / 2 := by
  rw [Fintype.card_congr (signedIncidences input success v),corners_half input success well,
    Fintype.card_congr (siteIncidences input v)]

private theorem oldWell : (map input).WellFormed := by
  let original := input.toOrdinaryInput
  exact (original.val.computedMap_isPlanar (Classical.choose original.property)
    (Classical.choose_spec original.property)).1

/-- The count of original negative edge occurrences at a site is
half its original incidence count, including for an isolated site. -/
theorem checkerboardSignedDegree_eq_half (v : Site input) :
    (Finset.univ.filter (fun e : PublicNegativeEdge input success => checkerboardShoreEnd input v e.val = v)).card =
      (v.elim input.val.leftDegree input.val.rightDegree) / 2 := by
  have half := halfDegree_at input success (oldWell input) v
  cases v <;> simpa [Fintype.card_subtype,checkerboardShoreEnd,shoreSide,GraphCode.toGraph,
    GraphCode.leftDegree,GraphCode.rightDegree,Fin.ext_iff] using half

include success in
/-- The exact number of corners of either colour on one shore. -/
theorem checkerboardSiteCorners_card (v : Site input) (side : Bool) :
    Fintype.card (CheckerboardSiteCorners input v side) =
      (v.elim input.val.leftDegree input.val.rightDegree) / 2 := by
  rw [corners_half input success (oldWell input) v,← Fintype.card_congr (siteIncidences input v)]
  cases v <;> simp [Fintype.card_subtype,checkerboardShoreEnd,shoreSide,GraphCode.toGraph,
    GraphCode.leftDegree,GraphCode.rightDegree,Fin.ext_iff]

end SymPlGH.Record

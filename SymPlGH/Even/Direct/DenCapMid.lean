module

public import SymPlGH.Even.Direct.Route.RouteSplitAligned
public import SymPlGH.Even.Direct.DenCapTurns

/-!
# The aligned midpoints of the compact values at the read caps without rails

Lemmas 14.22, 14.23 and 14.37 (decision of the split at the letter midpoint). At a key whose pieces carry
no rail over the replay program, the moved pieces carry none over the compressed program
(`any_pieceHasRail_movePiece`), so the merged value of the entry is its compact value placed after the compressed
program (`routeMerged_free`). The midpoint does not see the members nor the placement (`midAligned_map`,
`aligned_of_shiftRefs_map`), so an aligned merged value has an aligned compact value (`aligned_of_routeMerged_free`):
the premise `hmid` of `routeWalk_capHalves` from the split condition of `routeSplit_route`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Mid

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A key without rails over the replay program has its moved pieces without rails over the compressed program**,
the moved pieces lying on nodes with the same words. -/
theorem railFree_moveOrigins (S : SharedPositions R₀) {P₀ Pc : DecoProgram} (tab : List (ℕ × ℕ))
    (rail : Letter → Bool) (origs : List (ℕ × List (KeyPiece R₀))) {off : ℕ}
    (hmv : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ (origs.lookup off).getD [] →
      w < P₀.length ∧ KeyRuns.phiOf tab w < Pc.length ∧ Pc.word (KeyRuns.phiOf tab w) = P₀.word w)
    (hrf : ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P₀) rail) = false) :
    (((moveOrigins tab origs).lookup off).getD []).any (pieceHasRail (compactProg S Pc) rail) = false := by
  have hl : ((moveOrigins tab origs).lookup off).getD [] =
      ((origs.lookup off).getD []).map (movePiece (KeyRuns.phiOf tab)) := by
    unfold moveOrigins
    rw [lookup_map_snd]
    cases origs.lookup off <;> rfl
  rw [hl, any_pieceHasRail_movePiece (KeyRuns.phiOf tab) rail _
    (piecesMoved_compactProg S (KeyRuns.phiOf tab) _ hmv)]
  exact hrf

/-- **At a key without rails an aligned merged value of an entry has an aligned compact value**
(Lemmas 14.22, 14.23 and 14.37): the merged value is the compact value placed after the compressed
program, its members read
(`routeMerged_free`), and the midpoint sees neither (`midAligned_map`, `aligned_of_shiftRefs_map`). -/
theorem aligned_of_routeMerged_free (S : SharedPositions R₀) {P₀ Pc : DecoProgram} (tab : List (ℕ × ℕ))
    (rail : Letter → Bool) (origs : List (ℕ × List (KeyPiece R₀))) (hbase : S.words[0]? = some .one) {off : ℕ}
    (hmv : ∀ w b s e p, (.inr (w, b, s, e, p) : KeyPiece R₀) ∈ (origs.lookup off).getD [] →
      w < P₀.length ∧ KeyRuns.phiOf tab w < Pc.length ∧ Pc.word (KeyRuns.phiOf tab w) = P₀.word w)
    (hrf : ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P₀) rail) = false)
    (hmid : MidAligned (compactProg S Pc) ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit []))) :
    2 * ((((S.turns.lookup off).getD (.lit [])).refs.take (midRefs S.extra.len ((S.turns.lookup off).getD
        (.lit [])))).map fun r => S.extra.len r.1).sum =
      (((S.turns.lookup off).getD (.lit [])).refs.map fun r => S.extra.len r.1).sum := by
  have hr := railFree_moveOrigins S tab rail origs hmv hrf
  have h1 := (midAligned_map (compactProg S Pc)
    (groupWordValue (routeMerged S Pc tab rail S.turns origs).2 fun _ => (1 : Unit)) _).mpr hmid
  rw [routeMerged_free S Pc tab rail origs hbase hr] at h1
  unfold MidAligned at h1
  exact aligned_of_shiftRefs_map Pc.length (len_compactProg S Pc) _ _ h1

end Mid

end SymPlGH.Record.Direct

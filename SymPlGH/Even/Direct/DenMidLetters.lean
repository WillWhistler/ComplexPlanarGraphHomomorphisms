module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreReadRouteE

/-!
# The letters of the split values at aligned midpoints

Lemmas 14.22, 14.23 and 14.37 (decision of the split at the letter midpoint). A term along one path whose
letter midpoint lies on a reference boundary reads two halves of one length, the letters of the references before and
after the midpoint (`midHalves_of_aligned`). Two such terms, over two programs, with the same letters have the same
halves (`midHalves_congr`), so their splits at a read cup or at a read cap read the same letters
(`decoSelLetters_cupNorm_congr`, `decoSelLetters_capNorm_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Halves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G G' : Type} {lo : Letter → Fin R.letters}
  {P P' : DecoProgram}

/-- **A term along one path whose letter midpoint is aligned reads two halves of one length**: the letters of the
references before the midpoint, then those after it. -/
theorem midHalves_of_aligned {σ : DecoSel R G} (hσ : PathTerm σ) (ha : MidAligned P σ) :
    decoSelLetters lo P σ = ((σ.refs.take (midRefs P.len σ)).map (selRefLetters lo P)).flatten ++
        ((σ.refs.drop (midRefs P.len σ)).map (selRefLetters lo P)).flatten ∧
      ((σ.refs.take (midRefs P.len σ)).map (selRefLetters lo P)).flatten.length =
        ((σ.refs.drop (midRefs P.len σ)).map (selRefLetters lo P)).flatten.length := by
  refine ⟨by rw [decoSelLetters_of_pathTerm lo P σ hσ, ← List.flatten_append, ← List.map_append,
    List.take_append_drop], ?_⟩
  have hall : (σ.refs.map fun r => P.len r.1).sum = ((σ.refs.take (midRefs P.len σ)).map fun r => P.len r.1).sum +
      ((σ.refs.drop (midRefs P.len σ)).map fun r => P.len r.1).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [length_flatten_selRefLetters, length_flatten_selRefLetters]
  unfold MidAligned at ha
  omega

/-- **Two terms along one path with aligned midpoints and the same letters have the same halves**, over any two
programs. -/
theorem midHalves_congr {σ : DecoSel R G} {σ' : DecoSel R G'} (hσ : PathTerm σ) (ha : MidAligned P σ)
    (hσ' : PathTerm σ') (ha' : MidAligned P' σ') (hl : decoSelLetters lo P σ = decoSelLetters lo P' σ') :
    ((σ.refs.take (midRefs P.len σ)).map (selRefLetters lo P)).flatten =
        ((σ'.refs.take (midRefs P'.len σ')).map (selRefLetters lo P')).flatten ∧
      ((σ.refs.drop (midRefs P.len σ)).map (selRefLetters lo P)).flatten =
        ((σ'.refs.drop (midRefs P'.len σ')).map (selRefLetters lo P')).flatten := by
  obtain ⟨h1, h2⟩ := midHalves_of_aligned (lo := lo) hσ' ha'
  exact midLetters_of_aligned hσ ha h2 (hl.trans h1)

/-- **Two read cup values along one path with aligned midpoints and the same letters, split at their midpoints, read
the same letters**, over any two programs. -/
theorem decoSelLetters_cupNorm_congr (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) {σ : DecoSel R G}
    {σ' : DecoSel R G'} (hσ : PathTerm σ) (ha : MidAligned P σ) (hσ' : PathTerm σ') (ha' : MidAligned P' σ')
    (hl : decoSelLetters lo P σ = decoSelLetters lo P' σ') :
    decoSelLetters lo P (cupNorm P.len σ) = decoSelLetters lo P' (cupNorm P'.len σ') := by
  rw [decoSelLetters_cupNorm P hdual, decoSelLetters_cupNorm P' hdual, (midHalves_congr hσ ha hσ' ha' hl).1]

/-- **Two read cap values along one path with aligned midpoints and the same letters, split at their midpoints, read
the same letters**, over any two programs. -/
theorem decoSelLetters_capNorm_congr (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) {σ : DecoSel R G}
    {σ' : DecoSel R G'} (hσ : PathTerm σ) (ha : MidAligned P σ) (hσ' : PathTerm σ') (ha' : MidAligned P' σ')
    (hl : decoSelLetters lo P σ = decoSelLetters lo P' σ') :
    decoSelLetters lo P (capNorm P.len σ) = decoSelLetters lo P' (capNorm P'.len σ') := by
  rw [decoSelLetters_capNorm P hdual, decoSelLetters_capNorm P' hdual, (midHalves_congr hσ ha hσ' ha' hl).2]

end Halves

end SymPlGH.Record.Direct

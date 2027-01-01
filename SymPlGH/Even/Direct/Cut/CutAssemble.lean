module

public import SymPlGH.Even.Direct.Cut.CutPiecesB1

/-!
# The band system of the cut graph

See Lemma 14.34. The missing partner of the starting end gets its specified constant and every other missing
partner the identity. The pieces of the steps through the joins (on `[0, N)`) and across the letters (on `[N, 2N)`,
`aPieces`) tile the step of the cut graph; at the two coordinates whose step arrives at a starting end the code is set
to the starting value (`startOverrides`, `overrideAll`). When the pieces through the joins carry at every coordinate the
code of the step at its end (`joinCodeAt`), the system realizes the cut graph (`realizes_assembled`), so that the values
of operation 2 on it solve the equations of the cut graph (`pathSol_opVals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)

/-- **The code of a starting value**: the letter of the decorated program at the end with its start. -/
def startCode (s : CEnd) : CutCode := .const (endLetter Dd p s).1 (endLetter Dd p s).2.1

/-- **The codes at the steps arriving at the starting ends**: at the state of kind `true` of the partner through the
join, and at the state of kind `false` of the partner across the letter, of every starting end. -/
def startOverrides (ss : List CEnd) : List (ℕ × CutCode) :=
  ss.flatMap fun s =>
    [(endPos rail p ((bPartner NT Dd listOne tsrc p s).getD s), startCode Dd p s),
      (endTotal rail p + endPos rail p ((aPartner listOne tsrc rail p s).getD s), startCode Dd p s)]

/-- **The band pieces of the cut graph**: the pieces through the joins and across the letters, with the codes at the
steps arriving at the starting ends set. -/
def cutPieces (ss : List CEnd) (bps : List (CPiece CutCode)) : List (CPiece CutCode) :=
  overrideAll (startOverrides NT Dd rail listOne tsrc p ss) (bps ++ aPieces rail listOne tsrc p)

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc p}

/-- The start code evaluates to the start value. -/
theorem eval_startCode {G : Type} [Group G] (leaf : ℕ → G) (s : CEnd) (w : CutValG G) :
    (startCode Dd p s).eval leaf w = startValue Dd p s := rfl

/-- In a tiling the piece containing a coordinate is unique. -/
theorem tiling_piece_unique {B : Type} {M : ℕ} {F : ℕ → ℕ} {ps : List (CPiece B)} (h : Tiling M F ps)
    {q q' : CPiece B} (hq : q ∈ ps) (hq' : q' ∈ ps) {x : ℕ} (hx : InIv x (cdom q)) (hx' : InIv x (cdom q')) :
    q = q' := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq'
  by_contra hne
  have hij : i ≠ j := fun h => hne (by subst h; rfl)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact List.pairwise_iff_getElem.mp h.dom_disj i j hi hj hlt x ⟨hx, hx'⟩
  · exact List.pairwise_iff_getElem.mp h.dom_disj j i hj hi hlt x ⟨hx', hx⟩

variable (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
  (hE : PartnersClosed NT Dd rail listOne tsrc p)
  (hnd : (recipeAddrsOf p.1.2.2).Nodup)

omit [Field K] [StarRing K] in
/-- The coordinates with a code set: the steps arriving at the starting ends. -/
theorem mem_startOverrides {ss : List CEnd}
    (hss : ∀ s, s ∈ ss ↔ s ∈ endsOf rail p ∧ CutStart NT Dd rail listOne tsrc p s) {x : ℕ} {c : CutCode} (h : (x, c) ∈
        startOverrides NT Dd rail listOne tsrc p ss) :
    ∃ s, s ∈ endsOf rail p ∧ CutStart NT Dd rail listOne tsrc p s ∧ c = startCode Dd p s ∧
      (x = endPos rail p ((bPartner NT Dd listOne tsrc p s).getD s) ∨
        x = endTotal rail p + endPos rail p ((aPartner listOne tsrc rail p s).getD s)) := by
  unfold startOverrides at h
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨hse, hst⟩ := (hss s).mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨s, hse, hst, rfl, Or.inl rfl⟩
  · exact ⟨s, hse, hst, rfl, Or.inr rfl⟩

include hC hE hnd in
/-- **The band pieces of the cut graph realize it**, when the pieces through the joins tile the step on `[0, N)`
with the code of the step at the end of every coordinate, and the starting ends are those listed. -/
theorem realizes_assembled {ss : List CEnd}
    (hss : ∀ s, s ∈ ss ↔ s ∈ endsOf rail p ∧ CutStart NT Dd rail listOne tsrc p s) {bps : List (CPiece CutCode)}
    (hB : TilingOn 0 (endTotal rail p) (cutStep NT Dd rail listOne tsrc p) bps)
    (hBc : ∀ q ∈ bps, ∀ x, InIv x (cdom q) →
      q.2 = joinCodeAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (endOfPos rail p x)) :
    Realizes X NT T Dd hpos transportLabel coreOf rail listOne tsrc p
      (ofCoded (cutPieces NT Dd rail listOne tsrc p ss bps)) (cutCoord rail p) := by
  obtain ⟨hA, hAc⟩ := tilingOn_aPieces (rail := rail) (listOne := listOne) (tsrc := tsrc) hnd NT Dd
  have hT := tiling_of_on (by omega) hB hA
  obtain ⟨hT', hcodes⟩ := tiling_overrideAll (startOverrides NT Dd rail listOne tsrc p ss) hT
  refine realizes_of_tiling hC hE hnd hT' ?_
  intro q hq x hx G _ leaf w
  have hx2 : x < 2 * endTotal rail p := by
    have := hT'.dom_le q hq; have := inIv_cdom.mp hx; omega
  -- the piece of the coordinate before the codes were set, and its code
  obtain ⟨q₀, hq₀, hxq₀⟩ := hT.cover x hx2
  obtain ⟨q₁, hq₁, hxq₁, hc₁⟩ := hcodes q₀ hq₀ x hxq₀
  have hq1 : q = q₁ := tiling_piece_unique hT' hq hq₁ hx hxq₁
  subst hq1
  rw [hc₁]
  -- the end of the coordinate
  have hstate : ∃ e ∈ endsOf rail p, ∃ u, cutCoord rail p e u = x := by
    by_cases hlo : x < endTotal rail p
    · obtain ⟨e, he, rfl⟩ := exists_endPos hnd hlo
      exact ⟨e, he, true, rfl⟩
    · obtain ⟨e, he, he'⟩ := exists_endPos (rail := rail) hnd (y := x - endTotal rail p) (by omega)
      exact ⟨e, he, false, by unfold cutCoord; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  obtain ⟨e, he, u, rfl⟩ := hstate
  -- the step from the state arrives at the state of the partner
  set t := if u then (bPartner NT Dd listOne tsrc p e).getD e else (aPartner listOne tsrc rail p e).getD e with htdef
  have hte : t ∈ endsOf rail p := by
    rw [htdef]; split_ifs
    · exact getD_bPartner_mem hE he
    · exact getD_aPartner_mem hE he
  -- the coordinates set for a starting end are exactly the steps arriving at it
  have hover : ∀ c, (cutCoord rail p e u, c) ∈ startOverrides NT Dd rail listOne tsrc p ss →
      CutStart NT Dd rail listOne tsrc p t ∧ c = startCode Dd p t := by
    intro c hc
    obtain ⟨s, hs, hst, rfl, hxs⟩ := mem_startOverrides hss hc
    have hpos1 := endPos_lt hnd he
    cases u
    · simp only [cutCoord, Bool.false_eq_true, ↓reduceIte] at hxs htdef
      rcases hxs with hxs | hxs
      · have := endPos_lt hnd (getD_bPartner_mem hE hs); omega
      · have heq := endPos_inj hnd he (getD_aPartner_mem hE hs) (by omega)
        have hts : t = s := by rw [htdef, heq, getD_aPartner_invol hC hs]
        rw [hts]
        exact ⟨hst, rfl⟩
    · simp only [cutCoord, ↓reduceIte] at hxs htdef
      rcases hxs with hxs | hxs
      · have heq := endPos_inj hnd he (getD_bPartner_mem hE hs) hxs
        have hts : t = s := by rw [htdef, heq, getD_bPartner_invol hC hs]
        rw [hts]
        exact ⟨hst, rfl⟩
      · have := endPos_lt hnd (getD_aPartner_mem hE hs); omega
  -- every starting end at the arrival of the step has its code set
  have hset : CutStart NT Dd rail listOne tsrc p t →
      (cutCoord rail p e u, startCode Dd p t) ∈ startOverrides NT Dd rail listOne tsrc p ss := by
    intro hst
    have hts := (hss t).mpr ⟨hte, hst⟩
    refine List.mem_flatMap.mpr ⟨t, hts, ?_⟩
    cases u
    · simp only [cutCoord, Bool.false_eq_true, ↓reduceIte] at htdef ⊢
      rw [htdef, getD_aPartner_invol hC he]
      simp
    · simp only [cutCoord, ↓reduceIte] at htdef ⊢
      rw [htdef, getD_bPartner_invol hC he]
      simp
  -- the value of the step at the coordinate
  have hval : cutStepVal X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf (cutCoord rail p e u) w =
      if u then stepValB X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf e w
      else stepValA NT Dd rail listOne tsrc p e w := by
    unfold cutStepVal cutCoord
    have := endPos_lt hnd he
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, endOfPos_endPos hnd he]
    · simp only [↓reduceIte]
      rw [ite_eq_left this, endOfPos_endPos hnd he]
  rw [hval]
  by_cases hst : CutStart NT Dd rail listOne tsrc p t
  · -- the code set for the starting end
    have hmem := hset hst
    have hlast : (((startOverrides NT Dd rail listOne tsrc p ss).filter
        fun zc => zc.1 = cutCoord rail p e u).getLast?.map Prod.snd).getD q₀.2 = startCode Dd p t := by
      cases hl : ((startOverrides NT Dd rail listOne tsrc p ss).filter
          fun zc => zc.1 = cutCoord rail p e u).getLast? with
      | none =>
          rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hl
          exact absurd (hl _ hmem) (by simp)
      | some zc =>
          have hz := List.mem_of_getLast? hl
          obtain ⟨hzm, hz1⟩ := List.mem_filter.mp hz
          simp only [decide_eq_true_eq] at hz1
          rw [Option.map_some, Option.getD_some]
          obtain ⟨-, hc⟩ := hover zc.2 (by rw [← hz1]; exact hzm)
          exact hc
    rw [hlast, eval_startCode]
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte] at htdef ⊢
      unfold stepValA
      rw [← htdef, ite_eq_left hst]
    · simp only [↓reduceIte] at htdef ⊢
      unfold stepValB
      rw [← htdef, ite_eq_left hst]
  · -- no code set: the code of the piece
    have hlast : (((startOverrides NT Dd rail listOne tsrc p ss).filter
        fun zc => zc.1 = cutCoord rail p e u).getLast?.map Prod.snd).getD q₀.2 = q₀.2 := by
      cases hl : ((startOverrides NT Dd rail listOne tsrc p ss).filter
          fun zc => zc.1 = cutCoord rail p e u).getLast? with
      | none => rfl
      | some zc =>
          have hz := List.mem_of_getLast? hl
          obtain ⟨hzm, hz1⟩ := List.mem_filter.mp hz
          simp only [decide_eq_true_eq] at hz1
          exact absurd (hover zc.2 (by rw [← hz1]; exact hzm)).1 hst
    rw [hlast]
    rcases List.mem_append.mp hq₀ with hq₀ | hq₀
    · -- a step through a join
      have hlo : cutCoord rail p e u < endTotal rail p := by
        have := (hB.dom_in q₀ hq₀).2; have := inIv_cdom.mp hxq₀; omega
      have hu : u = true := by
        cases u
        · simp only [cutCoord, Bool.false_eq_true, ↓reduceIte] at hlo; omega
        · rfl
      subst hu
      simp only [↓reduceIte] at htdef ⊢
      rw [hBc q₀ hq₀ _ hxq₀]
      simp only [cutCoord, ↓reduceIte]
      rw [endOfPos_endPos hnd he]
      unfold stepValB joinCodeAt
      rw [← htdef, ite_eq_right hst]
      cases hb : bPartner NT Dd listOne tsrc p e with
      | none => exact eval_idCode leaf w
      | some e' => rfl
    · -- a step across a letter
      have hhi : endTotal rail p ≤ cutCoord rail p e u := by
        have := (hA.dom_in q₀ hq₀).1; have := inIv_cdom.mp hxq₀; omega
      have hu : u = false := by
        cases u
        · rfl
        · have := endPos_lt hnd he
          simp only [cutCoord, ↓reduceIte] at hhi; omega
      subst hu
      simp only [Bool.false_eq_true, ↓reduceIte] at htdef ⊢
      rw [hAc q₀ hq₀, eval_idCode]
      unfold stepValA
      rw [← htdef, ite_eq_right hst]

end State

end CutGraph

end SymPlGH.Record.Direct

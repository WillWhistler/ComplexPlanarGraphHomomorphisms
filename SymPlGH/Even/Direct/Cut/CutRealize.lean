module

public import SymPlGH.Even.Direct.Cut.CutCoords
public import SymPlGH.Algorithm.Bands.CodedPieces

/-!
# A tiling of the cut graph realizes it

See Section 14. The states of the cut graph are the pairs `(e, u)` of an end `e` and the kind `u` of its
next step; the two copies of the list of ends are stored consecutively, and the bands with the identity on the remaining
gaps give a two-line interval description. With `N` the number of ends of the state, the state of an end with a next
step through a join has the coordinate of the end (`cutCoord e true = endPos e`), the state with a next step across the
letter `N` more. The step of the cut graph on these coordinates (`cutStep`) sends a state to the state of the partner
(or of the end itself at a missing partner) of the other kind; the value of the step (`cutStepVal`) is `stepValB` or
`stepValA` at the end of the coordinate.

Coded pieces tiling the step on `[0, 2N)`, each with a code giving the value of the step at every coordinate of its
domain, make a band system realizing the cut graph (`realizes_of_tiling`).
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

/-- **The coordinate of a state** of an end: the coordinate of the end for a next step through a join, `N` more for a
next step across the letter. -/
def cutCoord (e : CEnd) (u : Bool) : ℕ := if u then endPos rail p e else endTotal rail p + endPos rail p e

open Classical in
/-- The end of the state at a coordinate below the number of ends. -/
def endOfPos (y : ℕ) : CEnd := if h : ∃ e ∈ endsOf rail p, endPos rail p e = y then h.choose else .term 0 0 0

/-- **The step of the cut graph on the coordinates of the states.** -/
def cutStep (x : ℕ) : ℕ :=
  if x < endTotal rail p then
    endTotal rail p + endPos rail p ((bPartner NT Dd listOne tsrc p (endOfPos rail p x)).getD (endOfPos rail p x))
  else
    endPos rail p ((aPartner listOne tsrc rail p (endOfPos rail p (x - endTotal rail p))).getD
      (endOfPos rail p (x - endTotal rail p)))

/-- **The value of the step at a coordinate**: through the join of its end below `N`, across the letter above. -/
def cutStepVal {G : Type} [Group G] (leaf : ℕ → G) (x : ℕ) (w : CutValG G) : CutValG G :=
  if x < endTotal rail p then
    stepValB X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf (endOfPos rail p x) w
  else stepValA NT Dd rail listOne tsrc p (endOfPos rail p (x - endTotal rail p)) w

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc p}

/-- The end at the coordinate of an end is that end, when recipe addresses are distinct. -/
theorem endOfPos_endPos (hnd : (recipeAddrsOf p.1.2.2).Nodup) {e : CEnd} (he : e ∈ endsOf rail p) :
    endOfPos rail p (endPos rail p e) = e := by
  have h : ∃ e' ∈ endsOf rail p, endPos rail p e' = endPos rail p e := ⟨e, he, rfl⟩
  unfold endOfPos
  rw [dite_eq_left h]
  exact endPos_inj hnd h.choose_spec.1 he h.choose_spec.2

/-- Every coordinate below the total is the coordinate of an end of the state. -/
theorem endOfPos_mem {y : ℕ} (hnd : (recipeAddrsOf p.1.2.2).Nodup) (hy : y < endTotal rail p) :
    endOfPos rail p y ∈ endsOf rail p ∧ endPos rail p (endOfPos rail p y) = y := by
  have h := exists_endPos hnd hy
  unfold endOfPos
  rw [dite_eq_left h]
  exact h.choose_spec

variable (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
  (hE : PartnersClosed NT Dd rail listOne tsrc p) (hnd : (recipeAddrsOf p.1.2.2).Nodup)

include hC in
/-- The partner through a join, or the end itself, is an involution on the ends of the state. -/
theorem getD_bPartner_invol {e : CEnd} (he : e ∈ endsOf rail p) :
    (bPartner NT Dd listOne tsrc p ((bPartner NT Dd listOne tsrc p e).getD e)).getD
      ((bPartner NT Dd listOne tsrc p e).getD e) = e := by
  cases h : bPartner NT Dd listOne tsrc p e with
  | none => rw [Option.getD_none, h, Option.getD_none]
  | some e' => rw [Option.getD_some, hC.inv_b e (mem_endsOf_all he) e' h, Option.getD_some]

include hC in
/-- The partner across a letter, or the end itself, is an involution on the ends of the state. -/
theorem getD_aPartner_invol {e : CEnd} (he : e ∈ endsOf rail p) :
    (aPartner listOne tsrc rail p ((aPartner listOne tsrc rail p e).getD e)).getD
      ((aPartner listOne tsrc rail p e).getD e) = e := by
  cases h : aPartner listOne tsrc rail p e with
  | none => rw [Option.getD_none, h, Option.getD_none]
  | some e' => rw [Option.getD_some, hC.inv_a e (mem_endsOf_all he) e' h, Option.getD_some]

include hnd in
/-- The cut step at the coordinate of an end goes to the upper copy of its `B` partner. -/
theorem cutStep_lo {e : CEnd} (he : e ∈ endsOf rail p) :
    cutStep NT Dd rail listOne tsrc p (endPos rail p e) =
      endTotal rail p + endPos rail p ((bPartner NT Dd listOne tsrc p e).getD e) := by
  unfold cutStep
  rw [ite_eq_left (endPos_lt hnd he), endOfPos_endPos hnd he]

include hnd in
/-- The cut step at the upper coordinate of an end goes to the coordinate of its `A` partner. -/
theorem cutStep_hi {e : CEnd} (he : e ∈ endsOf rail p) :
    cutStep NT Dd rail listOne tsrc p (endTotal rail p + endPos rail p e) =
      endPos rail p ((aPartner listOne tsrc rail p e).getD e) := by
  unfold cutStep
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, endOfPos_endPos hnd he]

include hC hE hnd in
/-- **The step of the cut graph is a permutation of the coordinates of the states.** -/
theorem permOn_cutStep : PermOn (cutStep NT Dd rail listOne tsrc p) (2 * endTotal rail p) := by
  have hmemB := fun {e} (he : e ∈ endsOf rail p) => getD_bPartner_mem hE he
  have hmemA := fun {e} (he : e ∈ endsOf rail p) => getD_aPartner_mem hE he
  -- every coordinate is a state of an end
  have hstate : ∀ x < 2 * endTotal rail p, ∃ e ∈ endsOf rail p, ∃ u, cutCoord rail p e u = x := by
    intro x hx
    by_cases hlo : x < endTotal rail p
    · obtain ⟨e, he, rfl⟩ := exists_endPos hnd hlo
      exact ⟨e, he, true, rfl⟩
    · obtain ⟨e, he, he'⟩ := exists_endPos (rail := rail) hnd (y := x - endTotal rail p) (by omega)
      exact ⟨e, he, false, by unfold cutCoord; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  have hstep : ∀ e ∈ endsOf rail p, ∀ u, cutStep NT Dd rail listOne tsrc p (cutCoord rail p e u) =
      cutCoord rail p (if u then (bPartner NT Dd listOne tsrc p e).getD e else (aPartner listOne tsrc rail p e).getD e)
        (!u) := by
    intro e he u
    cases u
    · simp only [cutCoord, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact cutStep_hi hnd he
    · simp only [cutCoord, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact cutStep_lo hnd he
  have hlt : ∀ e ∈ endsOf rail p, ∀ u, cutCoord rail p e u < 2 * endTotal rail p := by
    intro e he u
    have := endPos_lt hnd he
    unfold cutCoord
    split_ifs <;> omega
  have hinj : ∀ e ∈ endsOf rail p, ∀ e' ∈ endsOf rail p, ∀ u u', cutCoord rail p e u = cutCoord rail p e' u' →
      e = e' ∧ u = u' := by
    intro e he e' he' u u' h
    have h1 := endPos_lt hnd he
    have h2 := endPos_lt hnd he'
    cases u <;> cases u' <;> simp only [cutCoord, Bool.false_eq_true, ↓reduceIte] at h
    · exact ⟨endPos_inj hnd he he' (by omega), rfl⟩
    · omega
    · omega
    · exact ⟨endPos_inj hnd he he' h, rfl⟩
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨e, he, u, rfl⟩ := hstate x hx
    rw [hstep e he u]
    cases u
    · exact hlt _ (hmemA he) _
    · exact hlt _ (hmemB he) _
  · obtain ⟨e, he, u, rfl⟩ := hstate x hx
    obtain ⟨e', he', u', rfl⟩ := hstate y hy
    rw [hstep e he u, hstep e' he' u'] at hxy
    cases u <;> cases u'
    · obtain ⟨h1, -⟩ := hinj _ (hmemA he) _ (hmemA he') _ _ hxy
      have := congrArg (fun t => (aPartner listOne tsrc rail p t).getD t) h1
      rw [getD_aPartner_invol hC he, getD_aPartner_invol hC he'] at this
      rw [this]
    · exact absurd (hinj _ (hmemA he) _ (hmemB he') _ _ hxy).2 (by simp)
    · exact absurd (hinj _ (hmemB he) _ (hmemA he') _ _ hxy).2 (by simp)
    · obtain ⟨h1, -⟩ := hinj _ (hmemB he) _ (hmemB he') _ _ hxy
      have := congrArg (fun t => (bPartner NT Dd listOne tsrc p t).getD t) h1
      rw [getD_bPartner_invol hC he, getD_bPartner_invol hC he'] at this
      rw [this]

include hC hE hnd in
/-- **Coded pieces tiling the step of the cut graph, with codes giving the value of the step, realize the cut
graph.** -/
theorem realizes_of_tiling {ps : List (CPiece CutCode)}
    (hT : Tiling (2 * endTotal rail p) (cutStep NT Dd rail listOne tsrc p) ps)
    (hcode : ∀ q ∈ ps, ∀ x, InIv x (cdom q) → ∀ {G : Type} [Group G] (leaf : ℕ → G) (w : CutValG G),
      q.2.eval leaf w = cutStepVal X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf x w) :
    Realizes X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (ofCoded ps) (cutCoord rail p) := by
  obtain ⟨hwf, hsize, hperm, hcodeAt⟩ := ofCoded_spec (permOn_cutStep hC hE hnd) hT
  have hlt : ∀ e ∈ endsOf rail p, ∀ u, cutCoord rail p e u < 2 * endTotal rail p := by
    intro e he u
    have := endPos_lt hnd he
    unfold cutCoord
    split_ifs <;> omega
  have hcodeOf : ∀ x < 2 * endTotal rail p, ∃ c, (ofCoded ps).codeAt x = some c ∧
      ∀ {G : Type} [Group G] (leaf : ℕ → G) (w : CutValG G),
        c.eval leaf w = cutStepVal X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf x w := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := hT.cover x hx
    exact ⟨q.2, hcodeAt q hq x hxq, hcode q hq x hxq⟩
  refine ⟨hwf, fun e he u => by rw [hsize]; exact hlt e he u, fun e he e' he' u u' h => ?_, fun x hx => ?_,
    fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · have h1 := endPos_lt hnd he
    have h2 := endPos_lt hnd he'
    cases u <;> cases u' <;> simp only [cutCoord, Bool.false_eq_true, ↓reduceIte] at h
    · exact ⟨endPos_inj hnd he he' (by omega), rfl⟩
    · omega
    · omega
    · exact ⟨endPos_inj hnd he he' h, rfl⟩
  · rw [hsize] at hx
    by_cases hlo : x < endTotal rail p
    · obtain ⟨e, he, rfl⟩ := exists_endPos hnd hlo
      exact ⟨e, he, true, rfl⟩
    · obtain ⟨e, he, he'⟩ := exists_endPos (rail := rail) hnd (y := x - endTotal rail p) (by omega)
      exact ⟨e, he, false, by unfold cutCoord; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  · rw [hperm _ (hlt e he false)]
    simp only [cutCoord, Bool.false_eq_true, ↓reduceIte]
    exact cutStep_hi hnd he
  · rw [hperm _ (hlt e he true)]
    simp only [cutCoord, ↓reduceIte, Bool.false_eq_true]
    exact cutStep_lo hnd he
  · obtain ⟨c, hc, hcv⟩ := hcodeOf _ (hlt e he false)
    refine ⟨c, hc, ?_⟩
    intro G _ leaf w
    rw [hcv]
    unfold cutStepVal cutCoord
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, endOfPos_endPos hnd he]
  · obtain ⟨c, hc, hcv⟩ := hcodeOf _ (hlt e he true)
    refine ⟨c, hc, ?_⟩
    intro G _ leaf w
    rw [hcv]
    unfold cutStepVal cutCoord
    simp only [↓reduceIte]
    rw [ite_eq_left (endPos_lt hnd he), endOfPos_endPos hnd he]

end State

end CutGraph

end SymPlGH.Record.Direct

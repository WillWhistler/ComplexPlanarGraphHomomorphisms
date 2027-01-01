module

public import SymPlGH.Even.Direct.Cut.CutGraph
public import SymPlGH.Algorithm.Bands.CodedPieces

/-!
# The values of the cut graph from operation 2

See Lemma 14.34. The values of the cut graph come from operation 2 on its permutation: the specified
constant at the missing partner of the starting end, the identity at the other missing partners, and on each internal
transition the rule of its join, with the inverse group weight on the reverse traversal; both copies of an end get the
same value.

The states of the cut graph are the ends with the kind of their next step (`false` across the letter, `true` through a
join); a state steps to the partner of its kind, or to itself at a missing partner, and switches its kind. A band system
**realizes** the cut graph (`Realizes`) when its coordinates are the states, its permutation is this step, and the code
of each step (`CutCode`) sets the starting value when the step arrives at a starting end and otherwise keeps the value
across a letter and at a missing partner and applies the transition of a join (`stepValA`, `stepValB`), with the
members in every group.

The system is built on the ends off the rails (`endsOf rail`), which the partners keep (`PartnersClosed`: deletion
respects every pairing). On a correct cut graph the values of operation 2 on such a system, read at the first state of
every end off the rails, are those of a solution of the equations of the cut graph on all ends (`pathSol_opVals`). The
argument follows no path: a solution of the equations exists (`CutGraphCorrect.sol`); doubled onto the two states of
every end off the rails it solves the equations of operation 2 (`solves_doubled`); every orbit passes a step arriving at
a starting end (`constMet_of_realizes`, from the linking of every end to a start, which stays off the rails, and the
involutions); so it is the only solution of operation 2 (`valueWord_eq_of_solves`). The same holds at a leaf
assignment in any group with a solution of the cut graph (`opValAt_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- **The code of a transition of the cut graph**: toggle the letter when flagged and multiply the member on the
left by a group term, or set a decorated letter with its start and the unit member. -/
inductive CutCode where
  | act (toggle : Bool) (w : AccTerm)
  | const (a : Letter) (st : ℕ × ℕ)

section Values

variable {G : Type} [Group G]

/-- The transition of a code at a leaf assignment in a group. -/
def CutCode.eval (leaf : ℕ → G) : CutCode → CutValG G → CutValG G
  | .act t w, v => (if t then dualLetter v.1 else v.1, v.2.1, w.eval leaf (fun _ => 1) * v.2.2)
  | .const a st, _ => (a, st, 1)

/-- **The values of operation 2** on a band system of codes at a leaf assignment, in coordinate order. -/
def opVals (S : System CutCode) (leaf : ℕ → G) : List (CutValG G) :=
  WProg.word (fun _ => ((0, false), (0, 0), 1)) (fnEval (CutCode.eval leaf) (valueWord S).2.2) (valueWord S).1
    (valueWord S).2.1

end Values

/-- A reflexive transitive closure of a symmetric relation is symmetric. -/
theorem reflTransGen_symm_of {α : Type} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

open Classical in
/-- **The value after a step across the letter** of an end: the starting value at a starting end, else kept (across
the letter, or at a missing partner back to the end itself). -/
def stepValA {G : Type} [Group G] (p : MacroState) (e : CEnd) (w : CutValG G) : CutValG G :=
  if CutStart NT Dd rail listOne tsrc p ((aPartner listOne tsrc rail p e).getD e) then
    startValue Dd p ((aPartner listOne tsrc rail p e).getD e)
  else w

open Classical in
/-- **The value after a step through a join** of an end: the starting value at a starting end, else the transition of
the join (the letter toggled when the end bits agree, the member multiplied by the weight), or kept at a missing
partner. -/
def stepValB {G : Type} [Group G] (p : MacroState) (leaf : ℕ → G) (e : CEnd) (w : CutValG G) : CutValG G :=
  if CutStart NT Dd rail listOne tsrc p ((bPartner NT Dd listOne tsrc p e).getD e) then
    startValue Dd p ((bPartner NT Dd listOne tsrc p e).getD e)
  else
    match bPartner NT Dd listOne tsrc p e with
    | some e' => (if endBit e == endBit e' then dualLetter w.1 else w.1, w.2.1,
        (joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p e).eval leaf (fun _ => 1) * w.2.2)
    | none => w

/-- **A band system realizes the cut graph** of a state at the coordinates `coord e u` of the states of the ends: well
formed; one coordinate for each state, and every coordinate a state; the step of kind `false` goes across the letter,
that of kind `true` through the join, to the partner or back to the end at a missing partner, switching the kind; the
code of each step is the step of the values (`stepValA`, `stepValB`) at every leaf assignment in every group. -/
structure Realizes (p : MacroState) (S : System CutCode) (coord : CEnd → Bool → ℕ) : Prop where
  wf : S.WF
  lt : ∀ e ∈ endsOf rail p, ∀ u, coord e u < S.size
  inj : ∀ e ∈ endsOf rail p, ∀ e' ∈ endsOf rail p, ∀ u u', coord e u = coord e' u' → e = e' ∧ u = u'
  onto : ∀ x < S.size, ∃ e ∈ endsOf rail p, ∃ u, coord e u = x
  stepA : ∀ e ∈ endsOf rail p, S.perm (coord e false) = coord ((aPartner listOne tsrc rail p e).getD e) true
  stepB : ∀ e ∈ endsOf rail p, S.perm (coord e true) = coord ((bPartner NT Dd listOne tsrc p e).getD e) false
  codeA : ∀ e ∈ endsOf rail p, ∃ c, S.codeAt (coord e false) = some c ∧
    ∀ {G : Type} [Group G] (leaf : ℕ → G) (w : CutValG G), c.eval leaf w = stepValA NT Dd rail listOne tsrc p e w
  codeB : ∀ e ∈ endsOf rail p, ∃ c, S.codeAt (coord e true) = some c ∧
    ∀ {G : Type} [Group G] (leaf : ℕ → G) (w : CutValG G),
      c.eval leaf w = stepValB X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf e w

/-- The step of the linking of ends: from an end of the state to a partner. -/
def LinkStep (p : MacroState) (e e' : CEnd) : Prop :=
  e ∈ endsOf rail p ∧ (aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e')

/-- **The ends off the rails are kept by the partners** (deletion respects every pairing). -/
def PartnersClosed (p : MacroState) : Prop :=
  ∀ e ∈ endsOf rail p, ∀ e', aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e' →
    e' ∈ endsOf rail p

/-- An end off the rails is an end of the state. -/
theorem mem_endsOf_all {rl : Letter → Bool} {p : MacroState} {e : CEnd} (he : e ∈ endsOf rl p) :
    e ∈ endsOf (fun _ => false) p := by
  unfold endsOf at he ⊢
  simp only [List.mem_flatMap, List.mem_range] at he ⊢
  obtain ⟨v, hv, hm⟩ := he
  refine ⟨v, hv, ?_⟩
  split at hm
  · simp only [List.mem_flatMap, List.mem_filter, Bool.not_false, and_true] at hm ⊢
    obtain ⟨x, ⟨hx, -⟩, hm⟩ := hm
    exact ⟨x, hx, hm⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.not_false, and_true] at hm ⊢
    obtain ⟨k, hk, i, ⟨hi, -⟩, hm⟩ := hm
    exact ⟨k, hk, i, hi, hm⟩

open Classical in
/-- The end of a coordinate: an end of the state with a state there, if any. -/
def endAt (p : MacroState) (coord : CEnd → Bool → ℕ) (x : ℕ) : CEnd :=
  if h : ∃ e ∈ endsOf rail p, ∃ u, coord e u = x then h.choose else .term 0 0 0

/-- **A value on the ends doubled onto the states**, in coordinate order. -/
def doubled {G : Type} (S : System CutCode) (p : MacroState) (coord : CEnd → Bool → ℕ) (v : CEnd → CutValG G) :
    List (CutValG G) :=
  List.ofFn fun x : Fin S.size => v (endAt rail p coord x)

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc}

/-- The doubled values have one entry per coordinate of the band system. -/
theorem length_doubled {G : Type} {S : System CutCode} {p : MacroState} {coord : CEnd → Bool → ℕ}
    (v : CEnd → CutValG G) :
    (doubled rail S p coord v).length = S.size := by
  simp [doubled]

/-! ## The partner steps -/

variable {p : MacroState}
  (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
  (hE : PartnersClosed NT Dd rail listOne tsrc p)

include hE in
/-- The partner of an end off the rails across the letter, or the end itself, is an end off the rails. -/
theorem getD_aPartner_mem {e : CEnd} (he : e ∈ endsOf rail p) :
    (aPartner listOne tsrc rail p e).getD e ∈ endsOf rail p := by
  cases h : aPartner listOne tsrc rail p e with
  | none => exact he
  | some e' => exact hE e he e' (Or.inl h)

include hE in
/-- The partner of an end off the rails through a join, or the end itself, is an end off the rails. -/
theorem getD_bPartner_mem {e : CEnd} (he : e ∈ endsOf rail p) :
    (bPartner NT Dd listOne tsrc p e).getD e ∈ endsOf rail p := by
  cases h : bPartner NT Dd listOne tsrc p e with
  | none => exact he
  | some e' => exact hE e he e' (Or.inr h)

include hC hE in
/-- **The steps of the linking are symmetric**, the partner maps being involutions on the ends of the state. -/
theorem linkStep_symm {e e' : CEnd} (h : LinkStep NT Dd rail listOne tsrc p e e') :
    LinkStep NT Dd rail listOne tsrc p e' e := by
  obtain ⟨he, ha | hb⟩ := h
  · exact ⟨hE e he e' (Or.inl ha), Or.inl (hC.inv_a e (mem_endsOf_all he) e' ha)⟩
  · exact ⟨hE e he e' (Or.inr hb), Or.inr (hC.inv_b e (mem_endsOf_all he) e' hb)⟩

include hC hE in
/-- **Linked ends are both off the rails or both on them, and off the rails joined by a chain of partner steps.** -/
theorem linked_offRail {e s : CEnd} (h : Linked NT Dd rail listOne tsrc p e s) :
    (e ∈ endsOf rail p ↔ s ∈ endsOf rail p) ∧
      (e ∈ endsOf rail p → Relation.ReflTransGen (LinkStep NT Dd rail listOne tsrc p) e s) := by
  unfold Linked at h
  induction h with
  | rel x y hxy =>
      obtain ⟨hx, hxy⟩ := hxy
      refine ⟨⟨fun hxE => hE x hxE y hxy, fun hyE => ?_⟩, fun hxE => Relation.ReflTransGen.single ⟨hxE, hxy⟩⟩
      rcases hxy with ha | hb
      · exact hE y hyE x (Or.inl (hC.inv_a x hx y ha))
      · exact hE y hyE x (Or.inr (hC.inv_b x hx y hb))
  | refl x => exact ⟨Iff.rfl, fun _ => Relation.ReflTransGen.refl⟩
  | symm x y _ ih =>
      exact ⟨ih.1.symm, fun hyE =>
        reflTransGen_symm_of (fun a b hab => linkStep_symm hC hE hab) (ih.2 (ih.1.mpr hyE))⟩
  | trans x y z _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, fun hxE => (ih₁.2 hxE).trans (ih₂.2 (ih₁.1.mp hxE))⟩

variable {S : System CutCode} {coord : CEnd → Bool → ℕ}
  (hR : Realizes X NT T Dd hpos transportLabel coreOf rail listOne tsrc p S coord)

include hC hE hR in
/-- **A partner step is followed by the orbits**: from a state of an end, the orbit reaches a state of every partner. -/
theorem reach_step {t t' : CEnd} (h : LinkStep NT Dd rail listOne tsrc p t t') (u : Bool) :
    ∃ u' k, S.perm^[k] (coord t u) = coord t' u' := by
  have hP := System.perm_on hR.wf
  obtain ⟨ht, ha | hb⟩ := h
  · have ht' := hE t ht t' (Or.inl ha)
    cases u with
    | false => exact ⟨true, 1, by rw [Function.iterate_one, hR.stepA t ht, ha, Option.getD_some]⟩
    | true =>
        have e1 : S.perm (coord t' false) = coord t true := by
          rw [hR.stepA t' ht', hC.inv_a t (mem_endsOf_all ht) t' ha, Option.getD_some]
        obtain ⟨m, hm⟩ := Orbit.symm hP (hR.lt t' ht' false) ⟨1, by rw [Function.iterate_one, e1]⟩
        exact ⟨false, m, hm⟩
  · have ht' := hE t ht t' (Or.inr hb)
    cases u with
    | true => exact ⟨false, 1, by rw [Function.iterate_one, hR.stepB t ht, hb, Option.getD_some]⟩
    | false =>
        have e1 : S.perm (coord t' true) = coord t false := by
          rw [hR.stepB t' ht', hC.inv_b t (mem_endsOf_all ht) t' hb, Option.getD_some]
        obtain ⟨m, hm⟩ := Orbit.symm hP (hR.lt t' ht' true) ⟨1, by rw [Function.iterate_one, e1]⟩
        exact ⟨true, m, hm⟩

include hC hE hR in
/-- **The orbit of a state of an end off the rails reaches a state of every end linked to it.** -/
theorem reach_of_linked {e s : CEnd} (he : e ∈ endsOf rail p) (h : Linked NT Dd rail listOne tsrc p e s) (u : Bool) :
    ∃ u' k, S.perm^[k] (coord e u) = coord s u' := by
  have hr := (linked_offRail hC hE h).2 he
  clear h
  induction hr with
  | refl => exact ⟨u, 0, rfl⟩
  | tail _ hst ih =>
      obtain ⟨u₁, k₁, h₁⟩ := ih
      obtain ⟨u₂, k₂, h₂⟩ := reach_step hC hE hR hst u₁
      exact ⟨u₂, k₂ + k₁, by rw [Function.iterate_add_apply, h₁, h₂]⟩

/-! ## Every orbit passes a starting end -/

include hC hE hR in
/-- **Every orbit passes a constant transition**: the step arriving at the starting end linked to any of its ends. -/
theorem constMet_of_realizes {G : Type} [Group G] (leaf : ℕ → G) : S.ConstMet (CutCode.eval leaf) := by
  intro x hx
  have hP := System.perm_on hR.wf
  obtain ⟨e, he, u, rfl⟩ := hR.onto x hx
  obtain ⟨s, -, hst, hlink, -⟩ := hC.starts e (mem_endsOf_all he)
  have hs : s ∈ endsOf rail p := ((linked_offRail hC hE hlink).1).mp he
  obtain ⟨u', k, hk⟩ := reach_of_linked hC hE hR he hlink u
  have hj : ∃ j, S.perm^[j + 1] (coord e u) = coord s u' := by
    cases k with
    | succ j => exact ⟨j, hk⟩
    | zero =>
        obtain ⟨n, hn, hper⟩ := hP.exists_period hx
        refine ⟨n - 1, ?_⟩
        rw [Nat.sub_add_cancel hn, hper]
        exact hk
  obtain ⟨j, hjs⟩ := hj
  have hy : S.perm^[j] (coord e u) < S.size := hP.iterate_lt hx j
  obtain ⟨e₁, he₁, u₁, hy₁⟩ := hR.onto _ hy
  rw [Function.iterate_succ_apply', ← hy₁] at hjs
  cases u₁ with
  | false =>
      obtain ⟨c, hc, hcv⟩ := hR.codeA e₁ he₁
      rw [hR.stepA e₁ he₁] at hjs
      obtain ⟨ht, -⟩ := hR.inj _ (getD_aPartner_mem hE he₁) s hs _ _ hjs
      obtain ⟨i, hi, hci⟩ := System.exists_band_of_codeAt hc
      refine ⟨j, i, c, startValue Dd p s, by rw [← hy₁]; exact hi, hci, fun w => ?_⟩
      rw [hcv, stepValA, ht, ite_eq_left hst]
  | true =>
      obtain ⟨c, hc, hcv⟩ := hR.codeB e₁ he₁
      rw [hR.stepB e₁ he₁] at hjs
      obtain ⟨ht, -⟩ := hR.inj _ (getD_bPartner_mem hE he₁) s hs _ _ hjs
      obtain ⟨i, hi, hci⟩ := System.exists_band_of_codeAt hc
      refine ⟨j, i, c, startValue Dd p s, by rw [← hy₁]; exact hi, hci, fun w => ?_⟩
      rw [hcv, stepValB, ht, ite_eq_left hst]

/-! ## A solution doubled onto the states -/

include hR in
/-- The end at the coordinate of an end is that end. -/
theorem endAt_coord {e : CEnd} (he : e ∈ endsOf rail p) (u : Bool) : endAt rail p coord (coord e u) = e := by
  have h : ∃ e' ∈ endsOf rail p, ∃ u', coord e' u' = coord e u := ⟨e, he, u, rfl⟩
  unfold endAt
  rw [dite_eq_left h]
  obtain ⟨hm, u', hu'⟩ := h.choose_spec
  exact (hR.inj _ hm e he u' u hu').1

include hR in
/-- The doubled values at the coordinate of an end are the value of the end. -/
theorem doubled_coord {G : Type} (v : CEnd → CutValG G) {e : CEnd} (he : e ∈ endsOf rail p) (u : Bool) :
    (doubled rail S p coord v)[coord e u]? = some (v e) := by
  unfold doubled
  rw [List.getElem?_ofFn, dite_eq_left (hR.lt e he u)]
  exact congrArg some (congrArg v (endAt_coord hR he u))

include hE hR in
/-- **A solution of the cut graph, doubled onto the states, solves operation 2.** -/
theorem solves_doubled {G : Type} [Group G] {leaf : ℕ → G} {v : CEnd → CutValG G}
    (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) :
    S.Solves (CutCode.eval leaf) (doubled rail S p coord v) := by
  intro x hx i c hi hc
  obtain ⟨e, he, u, rfl⟩ := hR.onto x hx
  have hcode := System.codeAt_of_band hi hc
  rw [doubled_coord hR v he u, Option.map_some]
  cases u with
  | false =>
      obtain ⟨c', hc', hcv⟩ := hR.codeA e he
      rw [hcode, Option.some.injEq] at hc'
      subst hc'
      rw [hR.stepA e he, doubled_coord hR v (getD_aPartner_mem hE he) true, hcv,
        Option.some.injEq, stepValA]
      split_ifs with hst
      · exact hv.start _ (mem_endsOf_all (getD_aPartner_mem hE he)) hst
      · cases ha : aPartner listOne tsrc rail p e with
        | none => rfl
        | some e' => exact hv.letter e (mem_endsOf_all he) e' ha
  | true =>
      obtain ⟨c', hc', hcv⟩ := hR.codeB e he
      rw [hcode, Option.some.injEq] at hc'
      subst hc'
      rw [hR.stepB e he, doubled_coord hR v (getD_bPartner_mem hE he) false, hcv,
        Option.some.injEq, stepValB]
      split_ifs with hst
      · exact hv.start _ (mem_endsOf_all (getD_bPartner_mem hE he)) hst
      · cases hb : bPartner NT Dd listOne tsrc p e with
        | none => rfl
        | some e' => exact hv.join e (mem_endsOf_all he) e' hb

/-! ## The values of operation 2 solve the cut graph -/

end State

end CutGraph

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.Tag3.Tag3Names

@[expose] public section

attribute [local simp] Function.swap

/-!
# The names of the move of tag 3: the record, the gather and the chord

Lemma 14.23 (the count). An event of a step touches ribbons the step
reads, which are names of its drawing or of its written data, and auxiliary ribbons in the slots of the step; so the
names of the record of the clearing and the gather have every property of the names of `DataNamesIn` that the slots have
(`tag3ClearD_namesIn`, `tag3Gathered_namesIn`), and are below the bound of `NamesBelow` (`tag3ClearD_names`,
`tag3Gathered_names`). The chord renames the leg of every corner of the segment by a name above the base of the
gathered state and writes its new ribbons there (`tag3WriteChord_names_in`, `tag3StateChord_names`). So the largest name
after the move is at most nine times the largest name before, up to a square of the black darts, the stems and the
fringe leaves (`tag3State_names`), and every ribbon after the move is a ribbon of the state or a slot of the move,
`2 (mod 3)` (`tag3State_ribbons`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- Data names below `B` are below any larger bound. -/
theorem NamesBelow.mono {M : LiveMap} {B B' : ℕ} {D : ClearData} (h : NamesBelow M B D) (hB : B ≤ B') :
    NamesBelow M B' D where
  ribbons := fun e he => (h.ribbons e he).trans hB
  hostIn := fun i hi => (h.hostIn i hi).trans hB
  root := fun i hi => (h.root i hi).trans hB
  legs := fun i hi x hx => (h.legs i hi x hx).trans hB
  stem := fun i hi l hl =>
    ⟨(h.stem i hi l hl).1.trans hB, (h.stem i hi l hl).2.1.trans hB, (h.stem i hi l hl).2.2.trans hB⟩
  fringe := fun i hi f hf => by
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h.fringe i hi f hf
    exact ⟨a₁.trans hB, a₂.trans hB, a₃.trans hB, a₄.trans hB,
      fun l hl => ⟨(a₅ l hl).1.trans hB, (a₅ l hl).2.1.trans hB, (a₅ l hl).2.2.trans hB⟩⟩
  names := fun i hi => ⟨(h.names i hi).1.trans hB, (h.names i hi).2.trans hB⟩

/-- The maximum of names at most `B` is at most `B`. -/
theorem foldrMax_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
      simp only [List.foldr_cons]
      exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The name bound of a state whose names are at most `B` is at most `B`. -/
theorem nameBound_le_of {s : MacroState} {B : ℕ} (h : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ B)
    (h' : ∀ e ∈ recordNames s.wiring, e ≤ B) : s.nameBound ≤ B := by
  unfold MacroState.nameBound
  refine foldrMax_le fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-! ## The names of the events -/

/-- The record names of a concatenation are the concatenated names. -/
theorem recordNames_append (E E' : List WiringEvent) : recordNames (E ++ E') = recordNames E ++ recordNames E' := by
  simp only [recordNames, List.flatMap_append]

/-- The empty record has its names in `P`. -/
theorem names_in_nil {P : ℕ → Prop} : ∀ e ∈ recordNames [], P e := by
  intro e he
  simp [recordNames] at he

/-- The empty record has its names at most `X`. -/
theorem names_le_nil {X : ℕ} : ∀ e ∈ recordNames [], e ≤ X :=
  names_in_nil (P := (· ≤ X))

/-- Concatenated records with names in `P` have names in `P`. -/
theorem names_in_append {P : ℕ → Prop} {E E' : List WiringEvent} (h : ∀ e ∈ recordNames E, P e)
    (h' : ∀ e ∈ recordNames E', P e) : ∀ e ∈ recordNames (E ++ E'), P e := by
  intro e he
  rw [recordNames_append] at he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · exact h' e he

/-- Concatenated records with names at most `X` have names at most `X`. -/
theorem names_le_append {E E' : List WiringEvent} {X : ℕ} (h : ∀ e ∈ recordNames E, e ≤ X)
    (h' : ∀ e ∈ recordNames E', e ≤ X) : ∀ e ∈ recordNames (E ++ E'), e ≤ X :=
  names_in_append (P := (· ≤ X)) h h'

/-- A record headed by an event with names in `P` has names in `P`. -/
theorem names_in_cons {P : ℕ → Prop} {ev : WiringEvent} {E : List WiringEvent} (h : ∀ iv ∈ ev.2, P iv.1)
    (h' : ∀ e ∈ recordNames E, P e) : ∀ e ∈ recordNames (ev :: E), P e := by
  intro e he
  simp only [recordNames, List.flatMap_cons, List.mem_append, List.mem_map] at he
  rcases he with ⟨iv, hiv, rfl⟩ | he
  · exact h iv hiv
  · exact h' e he

/-- A record headed by an event with names at most `X` has names at most `X`. -/
theorem names_le_cons {ev : WiringEvent} {E : List WiringEvent} {X : ℕ} (h : ∀ iv ∈ ev.2, iv.1 ≤ X)
    (h' : ∀ e ∈ recordNames E, e ≤ X) : ∀ e ∈ recordNames (ev :: E), e ≤ X :=
  names_in_cons (P := (· ≤ X)) h h'

/-- A turn part with names in `P` has names in `P`. -/
theorem turnPart_names_in (len tmp : ℕ → ℕ) (i : ℕ) (p : ℕ × Bool) {P : ℕ → Prop} (hp : P p.1)
    (ht : P (tmp (2 * i))) : ∀ e ∈ recordNames (turnPart len tmp i p), P e := by
  unfold turnPart
  split_ifs
  · exact names_in_nil
  · refine names_in_cons (fun iv hiv => ?_) names_in_nil
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
    rcases hiv with rfl | rfl
    · exact hp
    · exact ht

/-- A crossing piece with names in `P` is in `P`. -/
theorem crossPiece_in (tmp : ℕ → ℕ) (i : ℕ) (p : ℕ × Bool) {P : ℕ → Prop} (hp : P p.1) (ht : P (tmp (2 * i))) :
    P (crossPiece tmp i p) := by
  unfold crossPiece
  split_ifs
  · exact hp
  · exact ht

/-- The crossing steps with names in `P` have names in `P`. -/
theorem crossSteps_names_in (len tmp : ℕ → ℕ) (B : ℕ) {P : ℕ → Prop} (hB : P B) :
    ∀ (ξ : List (ℕ × Bool)) (i acc c : ℕ), P acc → (∀ p ∈ ξ, P p.1) → (∀ j < 2 * (i + ξ.length), P (tmp j)) →
      ∀ e ∈ recordNames (crossSteps len tmp B i acc c ξ), P e
  | [], _, acc, c, hacc, _, _ => by
      simp only [crossSteps]
      refine names_in_cons (fun iv hiv => ?_) names_in_nil
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl
      · exact hacc
      · exact hB
  | p :: ξ, i, acc, c, hacc, hξ, ht => by
      have hp : P p.1 := hξ p List.mem_cons_self
      have t₀ : P (tmp (2 * i)) := ht _ (by simp only [List.length_cons]; omega)
      have t₁ : P (tmp (2 * i + 1)) := ht _ (by simp only [List.length_cons]; omega)
      simp only [crossSteps]
      refine names_in_append (names_in_append (turnPart_names_in len tmp i p hp t₀)
        (names_in_cons (fun iv hiv => ?_) names_in_nil))
        (crossSteps_names_in len tmp B hB ξ (i + 1) (tmp (2 * i + 1)) (c + len p.1) t₁
          (fun q hq => hξ q (List.mem_cons_of_mem _ hq))
          (fun j hj => ht j (by simp only [List.length_cons]; omega)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl | rfl
      · exact hacc
      · exact crossPiece_in tmp i p hp t₀
      · exact t₁

/-- The bundle events with names in `P` have names in `P`. -/
theorem bundleEvents_names_in (len tmp : ℕ → ℕ) (B : ℕ) {P : ℕ → Prop} (hB : P B) (ξ : List (ℕ × Bool))
    (hξ : ∀ p ∈ ξ, P p.1) (ht : ∀ j < 2 * ξ.length, P (tmp j)) :
    ∀ e ∈ recordNames (bundleEvents len tmp B ξ), P e := by
  cases ξ with
  | nil => exact names_in_nil
  | cons p ξ =>
      have hp : P p.1 := hξ p List.mem_cons_self
      have t₀ : P (tmp (2 * 0)) := ht _ (by simp only [List.length_cons]; omega)
      simp only [bundleEvents]
      exact names_in_append (turnPart_names_in len tmp 0 p hp t₀)
        (crossSteps_names_in len tmp B hB ξ 1 (crossPiece tmp 0 p) (len p.1) (crossPiece_in tmp 0 p hp t₀)
          (fun q hq => hξ q (List.mem_cons_of_mem _ hq))
          (fun j hj => ht j (by simp only [List.length_cons]; omega)))

/-- The continuation events with names in `P` have names in `P`. -/
theorem contEvents_names_in (src n : ℕ) (outs : List ℕ) {P : ℕ → Prop} (hs : P src) (ho : ∀ w ∈ outs, P w) :
    ∀ e ∈ recordNames (contEvents src n outs), P e := by
  induction outs with
  | nil => exact names_in_nil
  | cons w outs ih =>
      have e₁ : contEvents src n (w :: outs) =
          (WiringEvent.continuation, [(src, 0, n), (w, 0, n)]) :: contEvents src n outs := rfl
      rw [e₁]
      refine names_in_cons (fun iv hiv => ?_) (ih fun x hx => ho x (List.mem_cons_of_mem _ hx))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl
      · exact hs
      · exact ho w List.mem_cons_self

/-- The continuation events with names at most `X` have names at most `X`. -/
theorem contEvents_names_le (src n : ℕ) (outs : List ℕ) {X : ℕ} (hs : src ≤ X) (ho : ∀ w ∈ outs, w ≤ X) :
    ∀ e ∈ recordNames (contEvents src n outs), e ≤ X :=
  contEvents_names_in (P := (· ≤ X)) src n outs hs ho

/-- The copy events with names in `P` have names in `P`. -/
theorem copyEvents_names_in (len σ : ℕ → ℕ) (es : List ℕ) {P : ℕ → Prop} (h : ∀ e ∈ es, P e ∧ P (σ e)) :
    ∀ e ∈ recordNames (es.map fun e => (WiringEvent.continuation, [(e, 0, len e), (σ e, 0, len e)])), P e := by
  induction es with
  | nil => exact names_in_nil
  | cons e es ih =>
      rw [List.map_cons]
      refine names_in_cons (fun iv hiv => ?_) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
      rcases hiv with rfl | rfl
      · exact (h e List.mem_cons_self).1
      · exact (h e List.mem_cons_self).2

/-- The outer end of a link with names in `P` is in `P`. -/
theorem linkOuter_in {l : StripLink} {P : ℕ → Prop} (h : P l.1 ∧ P l.2.1) : P (linkOuter l) := by
  unfold linkOuter
  split_ifs
  · exact h.2
  · exact h.1

/-- The clearing events with names in `P` have names in `P`. -/
theorem clearEvents_names_in (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ)
    {P : ℕ → Prop} (hB : P B) (hB' : P B') (hl : ∀ l ∈ links, P l.1 ∧ P l.2.1)
    (ht : ∀ j < 2 * links.length, P (tmp j)) (hm : ∀ x ∈ chainMiddles ts, P x) :
    ∀ e ∈ recordNames (clearEvents len tmp links ts B B'), P e := by
  unfold clearEvents
  refine names_in_append (bundleEvents_names_in len tmp B hB _ (fun p hp => ?_) (fun j hj => ht j ?_))
    (contEvents_names_in _ _ _ hB fun w hw => ?_)
  · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hp
    exact linkOuter_in (hl l hl')
  · rw [chainCross, List.length_map] at hj
    exact hj
  · rcases List.mem_append.mp hw with hw | hw
    · exact hm w hw
    · rw [List.mem_singleton] at hw
      rw [hw]
      exact hB'

/-- The clearing events with names at most `X` have names at most `X`. -/
theorem clearEvents_names_le (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ) {X : ℕ}
    (hB : B ≤ X) (hB' : B' ≤ X) (hl : ∀ l ∈ links, l.1 ≤ X ∧ l.2.1 ≤ X) (ht : ∀ j < 2 * links.length, tmp j ≤ X)
    (hm : ∀ x ∈ chainMiddles ts, x ≤ X) : ∀ e ∈ recordNames (clearEvents len tmp links ts B B'), e ≤ X :=
  clearEvents_names_in (P := (· ≤ X)) len tmp links ts B B' hB hB' hl ht hm

/-- The pass events with names in `P` have names in `P`. -/
theorem passEvents_names_in (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) {P : ℕ → Prop} (hB : P B)
    (hB' : P B') (hold : ∀ e ∈ fs.flatMap leafOld, P e ∧ P (σ e))
    (ht : ∀ j < 2 * (pathCrossings fs).length, P (tmp j)) :
    ∀ e ∈ recordNames (passEvents len tmp σ fs B B'), P e := by
  unfold passEvents
  refine names_in_append (names_in_append (bundleEvents_names_in len tmp B hB _ (fun p hp => ?_) ht)
    (contEvents_names_in _ _ _ hB fun w hw => ?_)) (copyEvents_names_in len σ _ hold)
  · exact (hold p.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hp))).1
  · rw [List.mem_singleton] at hw
    rw [hw]
    exact hB'

/-- The pass events with names at most `X` have names at most `X`. -/
theorem passEvents_names_le (len tmp σ : ℕ → ℕ) (fs : List FringeLeaf) (B B' : ℕ) {X : ℕ} (hB : B ≤ X)
    (hB' : B' ≤ X) (hold : ∀ e ∈ fs.flatMap leafOld, e ≤ X ∧ σ e ≤ X)
    (ht : ∀ j < 2 * (pathCrossings fs).length, tmp j ≤ X) :
    ∀ e ∈ recordNames (passEvents len tmp σ fs B B'), e ≤ X :=
  passEvents_names_in (P := (· ≤ X)) len tmp σ fs B B' hB hB' hold ht

/-- **The names of the events of a corner pass** are names of its fringe leaves and slots of its step. -/
theorem passEventsD_names_in (D : ClearData) (i b kk : ℕ) {M : LiveMap} {P : ℕ → Prop} (h : DataNamesIn M P D)
    (hi : i ∈ M.blackDarts) (hs : ∀ j ≤ 3 + 6 * ((D.fringe i).map fun f => f.links.length + 2).sum,
      P (sweepName b kk j)) : ∀ e ∈ recordNames (passEventsD D i b kk), P e := by
  unfold passEventsD
  split_ifs
  · exact names_in_nil
  · have o₁ := length_leafOld_le_sum (D.fringe i)
    have o₂ := length_flatMap_leafOld (D.fringe i)
    have o₃ := length_pathCrossings (D.fringe i)
    refine passEvents_names_in _ _ _ _ _ _ (hs 1 (by omega)) (hs 2 (by omega)) (fun e he => ⟨?_, ?_⟩)
      (fun j hj => hs _ (by omega))
    · obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp he
      obtain ⟨a₁, -, -, -, a₅⟩ := h.fringe i hi f hf
      rcases leafOld_names f e he' with rfl | ⟨l, hl, rfl | rfl⟩
      · exact a₁
      · exact (a₅ l hl).1
      · exact (a₅ l hl).2.1
    · have := List.idxOf_le_length (l := (D.fringe i).flatMap leafOld) (a := e)
      exact hs _ (by omega)

/-- **The names of the events of a clearing step** are names of the cleared chain and slots of its step. -/
theorem clearStepEvents_names_in (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) {P : ℕ → Prop}
    (hl : ∀ l ∈ links, P l.1 ∧ P l.2.1) (hs : ∀ j ≤ 2 * os.length + 2 * links.length, P (sweepName base k j)) :
    ∀ e ∈ recordNames (clearStepEvents m base k os links), P e := by
  unfold clearStepEvents
  split_ifs
  · exact names_in_nil
  · have slot : ∀ t ∈ clearChain base k os 0, P t.2.2 := fun t ht => by
      obtain ⟨-, -, ⟨j, hj, e⟩⟩ := clearChain_mem_names base k os 0 t ht
      rw [e]
      exact hs j (by omega)
    refine clearEvents_names_in _ _ _ _ _ _ (hs 0 (by omega)) ?_ hl (fun j hj => hs _ (by omega)) (fun x hx => ?_)
    · rcases chainOut_eq_or_mem (sweepName base k 0) (clearChain base k os 0) with e | e
      · rw [e]
        exact hs 0 (by omega)
      · obtain ⟨t, ht, e'⟩ := List.mem_map.mp e
        rw [← e']
        exact slot t ht
    · obtain ⟨t, ht, e'⟩ := List.mem_map.mp (chainMiddles_mem _ x hx)
      rw [← e']
      exact slot t ht

/-- **The names of the events of a clearing step** are names of the cleared chain and slots of its step. -/
theorem clearStepEvents_names_le (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) {X : ℕ}
    (hl : ∀ l ∈ links, l.1 ≤ X ∧ l.2.1 ≤ X) (hs : ∀ j ≤ 2 * os.length + 2 * links.length, sweepName base k j ≤ X) :
    ∀ e ∈ recordNames (clearStepEvents m base k os links), e ≤ X :=
  clearStepEvents_names_in (P := (· ≤ X)) m base k os links hl hs

/-- **The names of the events of a bundling** are names of the bundled chain and slots of its step. -/
theorem bundleEventsD_names_in (m : Macro) (links : List StripLink) (b kk : ℕ) {P : ℕ → Prop}
    (hl : ∀ l ∈ links, P l.1 ∧ P l.2.1) (hs : ∀ j ≤ 4 + 2 * links.length, P (sweepName b kk j)) :
    ∀ e ∈ recordNames (bundleEventsD m links b kk), P e :=
  clearEvents_names_in _ _ _ _ _ _ (hs 3 (by omega)) (hs 4 (by omega)) hl (fun j hj => hs _ (by omega))
    (fun x hx => absurd hx (by simp [chainMiddles]))

/-! ## The names of the written data -/

/-- Every next leg of a chain is a leg. -/
alias mem_linkLegs_of_mem := SymPlGH.Record.Direct.ReplayTable.link_next_mem

/-- The end of a chain with names in `P` is in `P`. -/
theorem linkEnd_in {P : ℕ → Prop} : ∀ (prev : ℕ) (links : List StripLink), P prev → (∀ l ∈ links, P l.2.2.1) →
    P (linkEnd prev links)
  | _, [], hp, _ => hp
  | _, (y₁, y₂, nx, fr) :: rest, _, hl => by
      simp only [linkEnd]
      exact linkEnd_in nx rest (hl _ List.mem_cons_self) fun l h => hl l (List.mem_cons_of_mem _ h)

/-- The end of a chain with names at most `X` is at most `X`. -/
theorem linkEnd_le {X : ℕ} : ∀ (prev : ℕ) (links : List StripLink), prev ≤ X → (∀ l ∈ links, l.2.2.1 ≤ X) →
    linkEnd prev links ≤ X :=
  linkEnd_in (P := (· ≤ X))

section Written

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The names of the written data are names of the drawing**: so they have every property of the names of the
drawing. -/
theorem WrittenData.namesIn {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {P : ℕ → Prop}
    (hm : ∀ e ∈ m.2.1.map Prod.fst, P e) (D : ClearData) (hD : ∀ e ∈ D.m.2.1.map Prod.fst, P e)
    (eh : D.hostIn = hostIn) (el : D.legs = legs) (er : D.root = root) (es : D.stem = stem)
    (ef : D.fringe = fringe) : DataNamesIn M P D := by
  obtain ⟨Dm, Dh, Dl, Dr, Ds, Df, Do, Drf⟩ := D
  dsimp only at eh el er es ef hD ⊢
  subst eh el er es ef
  have col := W.coloured
  refine ⟨hD, fun i hi => ?_, fun i hi => ?_, fun i hi x hx => ?_, fun i hi l hl => ?_, fun i hi f hf => ?_,
    fun i hi => ⟨hm _ (W.names_of_black T hi).1, hm _ (W.names_of_black T hi).2⟩⟩
  · have mem : M.cornerOf T.L Dh i ∈ m.2.2 := W.nodes.symm.subset (by
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi)))))
    exact hm _ (W.wf.ports _ mem (Dh i, false) (by simp [LiveMap.cornerOf, cornerNode]))
  · exact hm _ (W.stemNames hi _ (List.mem_append_left _ (head_mem_linkLegs _ _)))
  · exact hm _ (W.copy_leg_names (col.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1) x hx)
  · refine ⟨hm _ (W.stemNames hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩))),
      hm _ (W.stemNames hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩))),
      hm _ (W.stemNames hi _ (List.mem_append_left _ (mem_linkLegs_of_mem _ _ l hl)))⟩
  · have rib : ∀ x ∈ leafRibbons f, P x := fun x hx => hm _ (W.fringe_names hi x (List.mem_flatMap.mpr ⟨f, hf, hx⟩))
    have node : cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut ∈ m.2.2 :=
      W.nodeIn hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, by simp [FringeLeaf.nodes]⟩))
    refine ⟨rib _ (by simp [leafRibbons]), rib _ (by simp [leafRibbons, head_mem_linkLegs]),
      hm _ (W.wf.ports _ node (f.hostIn, false) (by simp [cornerNode])), rib _ (by simp [leafRibbons]),
      fun l hl => ⟨rib _ ?_, rib _ ?_, rib _ ?_⟩⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (mem_linkLegs_of_mem _ _ l hl)))

/-- **The names of the written data are names of the drawing**: so they are below every bound of the names of the
drawing. -/
theorem WrittenData.namesBelow {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {B : ℕ} (hm : ∀ e ∈ m.2.1.map Prod.fst, e ≤ B)
    (D : ClearData) (hD : ∀ e ∈ D.m.2.1.map Prod.fst, e ≤ B) (eh : D.hostIn = hostIn) (el : D.legs = legs)
    (er : D.root = root) (es : D.stem = stem) (ef : D.fringe = fringe) : NamesBelow M B D :=
  (W.namesIn (P := (· ≤ B)) hm D hD eh el er es ef).toBelow

end Written

/-- The darts after a black dart around its vertex are black. -/
theorem vertexAfter_black {M : LiveMap} {legs : ℕ → List ℕ} {root : ℕ → ℕ} (h : M.CopyRot legs root)
    (col : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts) : ∀ k ∈ M.vertexAfter i, k ∈ M.blackDarts := by
  obtain ⟨-, ds, -, -, hds, adj, -⟩ := LiveMap.CopyRot.order h col hi
  obtain rfl := LiveMap.eq_vertexAfter hds adj
  intro k hk
  exact (List.mem_filter.mp (hds.subset (List.mem_cons_of_mem _ hk))).1

/-- The legs rotated to the root have names in `P`. -/
theorem rotateAt_in {M : LiveMap} {P : ℕ → Prop} {D : ClearData} (h : DataNamesIn M P D) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∀ x ∈ rotateAt (D.root i) (D.legs (M.vertex i)), P x := fun x hx =>
  h.legs i hi x ((rotateAt_perm _ _).subset hx)

/-- The roots of black darts have names in `P`. -/
theorem map_root_in {M : LiveMap} {P : ℕ → Prop} {D : ClearData} (h : DataNamesIn M P D) {ks : List ℕ}
    (hk : ∀ k ∈ ks, k ∈ M.blackDarts) : ∀ x ∈ ks.map D.root, P x := by
  intro x hx
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hx
  exact h.root k (hk k hk')

/-! ## The clearing -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The bundle events of the preparation have names in `P`. -/
theorem tag3BundleEventsP_names_in (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b e₀ : ℕ)
    {P : ℕ → Prop} (h : DataNamesIn M P D) (hs : ∀ k ≤ 5, ∀ j ≤ 6 + 2 * (D.stem i).length, P (sweepName b k j)) :
    ∀ e ∈ recordNames (T.tag3BundleEventsP M D i b e₀), P e := by
  unfold tag3BundleEventsP
  split_ifs with hst
  · have n₁ := T.insertRootD_namesIn M (T.rotateD D (M.vertex i) (rotateAt (D.root i) (D.legs (M.vertex i)))) hi
      (rotateAt (D.root i) (D.legs (M.vertex i))).tail b 4 e₀
      (fun x hx => rotateAt_in h hi x (List.mem_of_mem_tail hx))
      (T.rotateD_namesIn h _ _ (rotateAt_in h hi)) (fun j hj => hs 4 (by omega) j (by omega))
    have len : ((T.insertRootD M (T.rotateD D (M.vertex i) (rotateAt (D.root i) (D.legs (M.vertex i)))) i
        (rotateAt (D.root i) (D.legs (M.vertex i))).tail b 4 e₀).stem i).length = 1 := by
      simp [insertRootD, rotateD, hst]
    exact bundleEventsD_names_in _ _ b 5 (fun l hl => ⟨(n₁.stem i hi l hl).1, (n₁.stem i hi l hl).2.1⟩)
      (fun j hj => hs 5 (by omega) j (by omega))
  · exact bundleEventsD_names_in _ _ b 5 (fun l hl => ⟨(h.stem i hi l hl).1, (h.stem i hi l hl).2.1⟩)
      (fun j hj => hs 5 (by omega) j (by omega))

omit [Field K] [StarRing K] in
/-- The second bundle events have names in `P`. -/
theorem tag3BundleEventsQ_names_in (M : LiveMap) (D : ClearData) {i : ℕ} (hi : i ∈ M.blackDarts) (b : ℕ)
    {P : ℕ → Prop} (h : DataNamesIn M P D) (hs : ∀ j ≤ 4 + 2 * (D.stem i).length, P (sweepName b 7 j)) :
    ∀ e ∈ recordNames (tag3BundleEventsQ D i b), P e := by
  unfold tag3BundleEventsQ
  split_ifs
  · exact names_in_nil
  · refine bundleEventsD_names_in _ _ b 7 (fun l hl => ?_) (fun j hj => hs j (by rw [length_revLinks] at hj; exact hj))
    obtain ⟨l₀, hl₀, e₁, e₂, -⟩ := mem_revLinks _ _ l hl
    rw [e₁, e₂]
    exact ⟨(h.stem i hi l₀ hl₀).1, (h.stem i hi l₀ hl₀).2.1⟩

/-- **The names of the passes, the clearings and the bundling of the stem of `pD`, and of their events**, have every
property of the names of the data that the slots of the steps have. -/
theorem tag3ClearP_namesIn (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (dsx dsy : List ℕ) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (pSB : M.face (M.bigonQ d) ∈ M.blackDarts) (qSB : M.face (M.bigonP d) ∈ M.blackDarts)
    (hdx : ∀ k ∈ dsx, k ∈ M.blackDarts) (hdy : ∀ k ∈ dsy, k ∈ M.blackDarts)
    (hx : dsx.length ≤ M.blackDarts.length) (hy : dsy.length ≤ M.blackDarts.length) {P : ℕ → Prop} {J : ℕ}
    (hJ : 10 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 10) ≤ J)
    (hs : ∀ k ≤ 15, ∀ j ≤ J, P (sweepName b k j)) (h : DataNamesIn M P D₀) :
    DataNamesIn M P (T.tag3ClearP M D₀ d b e₀ dsx dsy) ∧
      ∀ e ∈ recordNames (T.tag3ClearEventsP M D₀ d b e₀ dsx dsy), P e := by
  unfold tag3ClearP tag3ClearEventsP
  dsimp only
  -- the pass at `pD`
  have L₀ := leaves_le_leafTotal M D₀.fringe (· + 2) pDB
  have o₀ := length_leafOld_le_sum (D₀.fringe (M.bigonP d))
  have ev₁ := passEventsD_names_in D₀ (M.bigonP d) b 0 h pDB (fun j hj => hs 0 (by omega) j (by omega))
  have n₁ := T.clearPassD_namesIn M col D₀ pDB b 0 e₀ h (fun j hj => hs 0 (by omega) j (by omega))
  have s₁ := T.clearPassD_stemTotal M D₀ pDB b 0 e₀
  have f₁ := T.clearPassD_leafTotal M col sh D₀ pDB b 0 e₀ (· + 2)
  generalize T.clearPassD M D₀ (M.bigonP d) b 0 e₀ = D₁ at n₁ s₁ f₁ ⊢
  -- the pass at `qD`
  have L₁ := leaves_le_leafTotal M D₁.fringe (· + 2) qDB
  rw [f₁] at L₁
  have o₁ := length_leafOld_le_sum (D₁.fringe (M.bigonQ d))
  have ev₂ := passEventsD_names_in D₁ (M.bigonQ d) b 1 n₁ qDB (fun j hj => hs 1 (by omega) j (by omega))
  have n₂ := T.clearPassD_namesIn M col D₁ qDB b 1 e₀ n₁ (fun j hj => hs 1 (by omega) j (by omega))
  have s₂ := T.clearPassD_stemTotal M D₁ qDB b 1 e₀
  generalize T.clearPassD M D₁ (M.bigonQ d) b 1 e₀ = D₂ at n₂ s₂ ⊢
  -- the clearing at `pS`
  have n₂r := T.rotateD_namesIn n₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root)
    (map_root_in n₂ fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ pSB) (hdx k))
  have r₂ : (T.rotateD D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root)).stem =
    D₂.stem := rfl
  have st₂ : ((T.rotateD D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root)).stem
      (M.face (M.bigonQ d))).length ≤ stemTotal M D₂.stem := stem_le_stemTotal M D₂.stem pSB
  generalize T.rotateD D₂ (M.vertex (M.face (M.bigonQ d))) ((M.face (M.bigonQ d) :: dsx).map D₂.root) = R₂
    at n₂r r₂ st₂ ⊢
  have ev₃ := clearStepEvents_names_in R₂.m b 2 (dsx.map R₂.root) (R₂.stem (M.face (M.bigonQ d)))
    (fun l hl => ⟨(n₂r.stem _ pSB l hl).1, (n₂r.stem _ pSB l hl).2.1⟩)
    (fun j hj => hs 2 (by omega) j (by rw [List.length_map] at hj; omega))
  have n₃ := T.clearRootD_namesIn M R₂ pSB dsx hdx b 2 e₀ n₂r (fun j hj => hs 2 (by omega) j (by omega))
  have s₃ := T.clearRootD_stemTotal M R₂ (M.face (M.bigonQ d)) dsx b 2 e₀
  rw [r₂] at s₃
  generalize T.clearRootD M R₂ (M.face (M.bigonQ d)) dsx b 2 e₀ = D₃ at n₃ s₃ ⊢
  -- the clearing at `qS`
  have n₃r := T.rotateD_namesIn n₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root)
    (map_root_in n₃ fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ qSB) (hdy k))
  have r₃ : (T.rotateD D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root)).stem =
    D₃.stem := rfl
  have st₃ : ((T.rotateD D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root)).stem
      (M.face (M.bigonP d))).length ≤ stemTotal M D₃.stem := stem_le_stemTotal M D₃.stem qSB
  generalize T.rotateD D₃ (M.vertex (M.face (M.bigonP d))) ((M.face (M.bigonP d) :: dsy).map D₃.root) = R₃
    at n₃r r₃ st₃ ⊢
  have ev₄ := clearStepEvents_names_in R₃.m b 3 (dsy.map R₃.root) (R₃.stem (M.face (M.bigonP d)))
    (fun l hl => ⟨(n₃r.stem _ qSB l hl).1, (n₃r.stem _ qSB l hl).2.1⟩)
    (fun j hj => hs 3 (by omega) j (by rw [List.length_map] at hj; omega))
  have n₄ := T.clearRootD_namesIn M R₃ qSB dsy hdy b 3 e₀ n₃r (fun j hj => hs 3 (by omega) j (by omega))
  have s₄ := T.clearRootD_stemTotal M R₃ (M.face (M.bigonP d)) dsy b 3 e₀
  rw [r₃] at s₄
  generalize T.clearRootD M R₃ (M.face (M.bigonP d)) dsy b 3 e₀ = D₄ at n₄ s₄ ⊢
  -- the bundling of the stem of `pD`
  have st₄ := stem_le_stemTotal M D₄.stem pDB
  have ev₅ := T.tag3BundleEventsP_names_in M D₄ pDB b e₀ n₄ (fun k hk j hj => hs k (by omega) j (by omega))
  refine ⟨?_, names_in_append (names_in_append (names_in_append (names_in_append ev₁ ev₂) ev₃) ev₄) ev₅⟩
  split_ifs
  · exact T.bundleRootD_namesIn M _ pDB b 5 e₀
      (T.insertRootD_namesIn M _ pDB _ b 4 e₀ (fun x hx => rotateAt_in n₄ pDB x (List.mem_of_mem_tail hx))
        (T.rotateD_namesIn n₄ _ _ (rotateAt_in n₄ pDB)) (fun j hj => hs 4 (by omega) j (by omega)))
      (fun j hj => hs 5 (by omega) j (by omega))
  · exact T.bundleRootD_namesIn M D₄ pDB b 5 e₀ n₄ (fun j hj => hs 5 (by omega) j (by omega))

/-- **The names of the clearing of a white bigon and of its events** (Section 14) have every property
of the names of the data that the slots of the eight steps have. -/
theorem tag3ClearD_namesIn (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (dsx dsy : List ℕ) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (pSB : M.face (M.bigonQ d) ∈ M.blackDarts) (qSB : M.face (M.bigonP d) ∈ M.blackDarts)
    (hdx : ∀ k ∈ dsx, k ∈ M.blackDarts) (hdy : ∀ k ∈ dsy, k ∈ M.blackDarts)
    (hx : dsx.length ≤ M.blackDarts.length) (hy : dsy.length ≤ M.blackDarts.length) {P : ℕ → Prop} {J : ℕ}
    (hJ : 10 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 10) ≤ J)
    (hs : ∀ k ≤ 15, ∀ j ≤ J, P (sweepName b k j)) (h : DataNamesIn M P D₀) :
    DataNamesIn M P (T.tag3ClearD M D₀ d b e₀ dsx dsy) ∧
      ∀ e ∈ recordNames (T.tag3ClearEvents M D₀ d b e₀ dsx dsy), P e := by
  obtain ⟨n₅, ev⟩ := T.tag3ClearP_namesIn M col sh D₀ d b e₀ dsx dsy pDB qDB pSB qSB hdx hdy hx hy hJ hs h
  have S := T.tag3ClearP_stemTotal M D₀ d b e₀ dsx dsy pDB qDB
  have st := stem_le_stemTotal M (T.tag3ClearP M D₀ d b e₀ dsx dsy).stem qDB
  unfold tag3ClearD tag3ClearEvents
  dsimp only
  refine ⟨?_, names_in_append ev (tag3BundleEventsQ_names_in M _ qDB b n₅ (fun j hj => hs 7 (by omega) j (by omega)))⟩
  generalize T.tag3ClearP M D₀ d b e₀ dsx dsy = D₅ at n₅ S st ⊢
  split_ifs
  · exact T.insertRootD_namesIn M _ qDB _ b 6 e₀ (fun x hx => rotateAt_in n₅ qDB x (List.mem_of_mem_tail hx))
      (T.rotateD_namesIn n₅ _ _ (rotateAt_in n₅ qDB)) (fun j hj => hs 6 (by omega) j (by omega))
  · exact T.bundleCornerD_namesIn M D₅ qDB b 7 e₀ n₅ (fun j hj => hs 7 (by omega) j (by omega))

end ReplayTable

/-! ## The gather -/

/-- The first `y`-name of the last link is in `P`. -/
theorem lastLinkY₁_in {L : List StripLink} {P : ℕ → Prop} (h0 : L ≠ [] ∨ P 0) (h : ∀ l ∈ L, P l.1) :
    P (lastLinkY₁ L) := by
  unfold lastLinkY₁
  cases hL : L.getLast? with
  | none =>
      rcases h0 with h0 | h0
      · exact absurd (List.getLast?_eq_none_iff.mp hL) h0
      · simpa using h0
  | some l => simpa using h l (List.mem_of_getLast? hL)

/-- The second `y`-name of the last link is in `P`. -/
theorem lastLinkY₂_in {L : List StripLink} {P : ℕ → Prop} (h0 : L ≠ [] ∨ P 0) (h : ∀ l ∈ L, P l.2.1) :
    P (lastLinkY₂ L) := by
  unfold lastLinkY₂
  cases hL : L.getLast? with
  | none =>
      rcases h0 with h0 | h0
      · exact absurd (List.getLast?_eq_none_iff.mp hL) h0
      · simpa using h0
  | some l => simpa using h l (List.mem_of_getLast? hL)

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The owner gather uses at most two more steps. -/
theorem ownerGatherD_step (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : (X.ownerGatherD M D d b kk O rest IO Bd).2 ≤ kk + 2 := by
  unfold ownerGatherD
  split
  · exact Nat.le_add_right kk 2
  · exact Nat.le_refl _

/-- The gather of one owner keeps a stem of `Q` that is not bare: the fusion keeps it and the exit ends it with two
links. -/
theorem ownerGatherD_stemQ (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (h : D.stem (M.bigonQ d) ≠ []) :
    (X.ownerGatherD M D d b kk O rest IO Bd).1.stem (M.bigonQ d) ≠ [] := by
  unfold ownerGatherD
  split
  · exact h
  · simp [ReplayTable.exitD, exitStem]

/-- The owner gather keeps the data names in `P`. -/
theorem ownerGatherD_namesIn (M : LiveMap) (D : ClearData) (d b kk : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (qB : M.bigonQ d ∈ M.blackDarts) {P : ℕ → Prop} (h : DataNamesIn M P D)
    (hQ : D.stem (M.bigonQ d) ≠ [] ∨ P 0)
    (s₀ : P (sweepName b kk 0)) (s₁ : P (sweepName b (kk + 1) 0)) (s₂ : P (sweepName b (kk + 1) 1)) :
    DataNamesIn M P (X.ownerGatherD M D d b kk O rest IO Bd).1 := by
  unfold ownerGatherD
  split
  · exact X.fuseD_namesIn h O rest IO Bd
  · exact T.exitD_namesIn M _ qB _ (fun l hl => List.dropLast_subset _ hl) _ _ _ _ _ _
      (unglueD_namesIn (X.fuseD_namesIn h O rest IO Bd) _ _ _ _ _ _ _ _ _ _ s₀)
      (lastLinkY₁_in hQ fun l hl => (h.stem _ qB l hl).1) (lastLinkY₂_in hQ fun l hl => (h.stem _ qB l hl).2.1)
      s₀ s₁ s₂

/-- The preparation of the chord gather uses at most twelve steps. -/
theorem chordGatherPre_step (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) : (X.chordGatherPre M D d b u w O rest IO).2.1 ≤ 12 := by
  unfold chordGatherPre
  split_ifs
  · exact (X.ownerGatherD_step M D d b 8 O rest IO _).trans (by omega)
  · unfold chordGatherTwo
    dsimp only
    refine (X.ownerGatherD_step M _ d b _ _ _ _ _).trans ?_
    have := X.ownerGatherD_step M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
      [(w, true)]
    omega

/-- The preparation of the chord gather keeps the data names in `P`. -/
theorem chordGatherPre_namesIn (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex)
    (IO : List ℕ) (qB : M.bigonQ d ∈ M.blackDarts) {P : ℕ → Prop} (h : DataNamesIn M P D)
    (hQ : D.stem (M.bigonQ d) ≠ [] ∨ P 0) (hs : ∀ k ≤ 11, ∀ j ≤ 1, P (sweepName b k j)) :
    DataNamesIn M P (X.chordGatherPre M D d b u w O rest IO).1 := by
  unfold chordGatherPre
  split_ifs
  · exact X.ownerGatherD_namesIn M D d b 8 O rest IO _ qB h hQ (hs 8 (by omega) 0 (by omega))
      (hs 9 (by omega) 0 (by omega)) (hs 9 (by omega) 1 (by omega))
  · unfold chordGatherTwo
    dsimp only
    have k₁ := X.ownerGatherD_step M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
      [(w, true)]
    have hQ' : (X.ownerGatherD M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
        [(w, true)]).1.stem (M.bigonQ d) ≠ [] ∨ P 0 :=
      hQ.imp_left (X.ownerGatherD_stemQ M D d b 8 _ _ _ _)
    exact X.ownerGatherD_namesIn M _ d b _ _ _ _ _ qB
      (X.ownerGatherD_namesIn M D d b 8 _ _ _ _ qB h hQ (hs 8 (by omega) 0 (by omega))
        (hs 9 (by omega) 0 (by omega)) (hs 9 (by omega) 1 (by omega)))
      hQ' (hs _ (by omega) 0 (by omega)) (hs _ (by omega) 0 (by omega)) (hs _ (by omega) 1 (by omega))

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The stem of the deleted `Q` after the clearing of a white bigon is not bare: a strip on the empty word or the
bundled strip. -/
theorem tag3ClearD_stemQ (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ) :
    (T.tag3ClearD M D₀ d b e₀ dsx dsy).stem (M.bigonQ d) ≠ [] := by
  unfold tag3ClearD
  dsimp only
  split_ifs
  · simp [insertRootD]
  · simp [bundleCornerD, bundledStem]

/-- **The names of the clearing and the gather of a white bigon and of their events** (Section 14) have
every property of the names of the data that the slots of the steps have; so do the inner ribbons of the stem of `Q`
before its bundling, and the bundling is at a step at most `12`. -/
theorem tag3Gathered_namesIn (X : T.FoldedExtraction) (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (rest : List MacroVertex) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (pSB : M.face (M.bigonQ d) ∈ M.blackDarts) (qSB : M.face (M.bigonP d) ∈ M.blackDarts)
    (hdx : ∀ k ∈ M.vertexAfter (M.face (M.bigonQ d)), k ∈ M.blackDarts)
    (hdy : ∀ k ∈ M.vertexAfter (M.face (M.bigonP d)), k ∈ M.blackDarts) {P : ℕ → Prop} {J : ℕ}
    (hJ : 10 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 10) ≤ J)
    (hs : ∀ k ≤ 15, ∀ j ≤ J, P (sweepName b k j)) (h : DataNamesIn M P D₀) :
    DataNamesIn M P (T.tag3Gathered X M D₀ d b e₀ rest) ∧
      (∀ e ∈ recordNames (T.tag3GatherEvents X M D₀ d b e₀ rest), P e) ∧
      (∀ e ∈ T.tag3GatherIO X M D₀ d b e₀ rest, P e) ∧ (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 ≤ 12 := by
  obtain ⟨n₁, ev₁⟩ := T.tag3ClearD_namesIn M col sh D₀ d b e₀ _ _ pDB qDB pSB qSB hdx hdy
    (length_vertexAfter_le M _) (length_vertexAfter_le M _) hJ hs h
  have ev₂ : ∀ e ∈ recordNames (T.tag3InteriorEvents X M D₀ d b e₀ rest), P e := by
    intro e he
    simp only [recordNames, List.mem_flatMap, List.mem_map] at he
    obtain ⟨ev, hev, iv, hiv, rfl⟩ := he
    obtain ⟨k, hk, j, hj, e'⟩ := X.chordEvents_names M _ d b _ _ _ rest _ ev hev iv hiv
    rw [e']
    exact hs k (by omega) j (by omega)
  have n₂ := X.chordGatherPre_namesIn M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
    (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)) qDB n₁
    (Or.inl (T.tag3ClearD_stemQ M D₀ d b e₀ _ _)) (fun k hk j hj => hs k (by omega) j (by omega))
  have k₂ := X.chordGatherPre_step M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4)
    (T.tag3ClearedW M D₀ d b e₀) (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))
  have io := T.tag3GatherIO_length_le X M D₀ d b e₀ rest pDB qDB
  unfold tag3GatherIO at io ⊢
  rw [List.length_map] at io
  unfold tag3Gathered tag3GatherEvents
  unfold tag3GatherPre at io k₂ ⊢
  refine ⟨T.bundleCornerD_namesIn M _ qDB b _ e₀ n₂ (fun j hj => hs _ (by omega) j (by omega)),
    names_in_append (names_in_append ev₁ ev₂) (bundleEventsD_names_in _ _ b _ (fun l hl => ?_)
      (fun j hj => hs _ (by omega) j ?_)),
    fun e he => ?_, k₂⟩
  · obtain ⟨l₀, hl₀, e₁, e₂, -⟩ := mem_revLinks _ _ l hl
    rw [e₁, e₂]
    exact ⟨(n₂.stem _ qDB l₀ hl₀).1, (n₂.stem _ qDB l₀ hl₀).2.1⟩
  · rw [length_revLinks] at hj
    omega
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    exact (n₂.stem _ qDB l hl).1

/-- **The names of the clearing and the gather of a white bigon and of their events** (Section 14) are
below a bound of the names of the data and of the slots of the steps; so are the inner ribbons of the stem of `Q`
before its bundling, and the bundling is at a step at most `12`. -/
theorem tag3Gathered_names (X : T.FoldedExtraction) (M : LiveMap) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) (D₀ : ClearData)
    (d b e₀ : ℕ) (rest : List MacroVertex) (pDB : M.bigonP d ∈ M.blackDarts) (qDB : M.bigonQ d ∈ M.blackDarts)
    (pSB : M.face (M.bigonQ d) ∈ M.blackDarts) (qSB : M.face (M.bigonP d) ∈ M.blackDarts)
    (hdx : ∀ k ∈ M.vertexAfter (M.face (M.bigonQ d)), k ∈ M.blackDarts)
    (hdy : ∀ k ∈ M.vertexAfter (M.face (M.bigonP d)), k ∈ M.blackDarts) {B J : ℕ}
    (hJ : 10 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 10) ≤ J)
    (hs : ∀ k ≤ 15, ∀ j ≤ J, sweepName b k j ≤ B) (h : NamesBelow M B D₀) :
    NamesBelow M B (T.tag3Gathered X M D₀ d b e₀ rest) ∧
      (∀ e ∈ recordNames (T.tag3GatherEvents X M D₀ d b e₀ rest), e ≤ B) ∧
      (∀ e ∈ T.tag3GatherIO X M D₀ d b e₀ rest, e ≤ B) ∧ (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 ≤ 12 :=
  let r := T.tag3Gathered_namesIn (P := (· ≤ B)) X M col sh D₀ d b e₀ rest pDB qDB pSB qSB hdx hdy hJ hs h.toIn
  ⟨r.1.toBelow, r.2⟩

/-- The names of the state after the clearing and the gather are below the bound of the names of the gathered data, of
the events and of the born wires, when it bounds the names of the state before. -/
theorem tag3GatherState_nameBound (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d : ℕ)
    (rest : List MacroVertex) (s : MacroState) {B : ℕ}
    (hG : NamesBelow M B (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest))
    (hE : ∀ e ∈ recordNames (T.tag3GatherEvents X M D₀ d s.freshBase s.1.1.length rest), e ≤ B)
    (hB : ∀ p ∈ T.tag3Born X M D₀ d s.freshBase s.1.1.length rest, p.1 ≤ B)
    (hN : s.nameBound ≤ B) : (T.tag3GatherState X M D₀ d rest s).nameBound ≤ B :=
  nameBound_le_of hG.ribbons
    (names_le_append (names_le_append (fun _ he => (mem_le_foldr_max (List.mem_append_right _ he)).trans hN) hE)
      (bornEvents_names_le hB))

end ReplayTable

/-! ## The chord -/

/-- The pair swap of names in `P` keeps a name in `P`. -/
theorem pairSwap_in {pairs : List (ℕ × ℕ)} {P : ℕ → Prop} {e : ℕ} (hp : ∀ p ∈ pairs, P p.1 ∧ P p.2) (he : P e) :
    P (pairSwap pairs e) := by
  unfold pairSwap
  split
  · rename_i c h₁
    exact (hp _ (lookup_mem' h₁)).2
  · split
    · rename_i a h₂
      obtain ⟨⟨p₁, p₂⟩, hp', hpe⟩ := List.mem_map.mp (lookup_mem' h₂)
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hpe
      rw [← hpe.2]
      exact (hp _ hp').1
    · exact he

/-- The leg pairs of a chord have names in `P`. -/
theorem chordLegPairs_in (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) {P : ℕ → Prop} :
    ∀ (j : ℕ) (D : List ℕ), (∀ o ∈ D, P (legName (M.name o))) →
      (∀ j' < j + (chordTerms M fringe base j D).length, P (chordFresh base j' 4)) →
      ∀ p ∈ chordLegPairs M fringe base j D, P p.1 ∧ P p.2
  | _, [], _, _, p, hp => absurd hp List.not_mem_nil
  | j, o :: D, hD, hf, p, hp => by
      have hlen : (chordTerms M fringe base j (o :: D)).length =
          1 + (fringe o).length + (chordTerms M fringe base (j + 1 + (fringe o).length) D).length := by
        simp only [chordTerms, List.length_cons, List.length_append, length_fringeTerms]
        omega
      simp only [chordLegPairs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hD o List.mem_cons_self, hf j (by omega)⟩
      · exact chordLegPairs_in M fringe base (j + 1 + (fringe o).length) D
          (fun o' ho' => hD o' (List.mem_cons_of_mem _ ho')) (fun j' hj' => hf j' (by omega)) p hp

/-- The fringe terms have names in `P`. -/
theorem fringeTerms_names_in (base : ℕ) {P : ℕ → Prop} : ∀ (j : ℕ) (fs : List FringeLeaf),
    (∀ f ∈ fs, P f.hostOut ∧ P (linkEnd f.leg f.links)) →
      (∀ j' < j + fs.length, ∀ k ≤ 4, P (chordFresh base j' k)) →
      ∀ t ∈ fringeTerms base j fs, ∀ e ∈ t.names, P e
  | _, [], _, _, t, ht => absurd ht List.not_mem_nil
  | j, f :: fs, hf, hc, t, ht => by
      simp only [fringeTerms, List.mem_cons] at ht
      rcases ht with rfl | ht
      · intro e he
        simp only [SegTerm.names, fringeTerm, List.mem_cons, List.not_mem_nil, or_false] at he
        have h₀ := hc j (by simp only [List.length_cons]; omega)
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hf f List.mem_cons_self).2
        · exact h₀ 0 (by omega)
        · exact h₀ 1 (by omega)
        · exact h₀ 2 (by omega)
        · exact h₀ 3 (by omega)
        · exact (hf f List.mem_cons_self).1
      · exact fringeTerms_names_in base (j + 1) fs (fun g hg => hf g (List.mem_cons_of_mem _ hg))
          (fun j' hj' k hk => hc j' (by simp only [List.length_cons]; omega) k hk) t ht

/-- The chord terms have names in `P`. -/
theorem chordTerms_names_in (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) {P : ℕ → Prop} :
    ∀ (j : ℕ) (D : List ℕ), (∀ o ∈ D, P (legName (M.name o)) ∧ P (hostName (M.name o)) ∧
        ∀ f ∈ fringe o, P f.hostOut ∧ P (linkEnd f.leg f.links)) →
      (∀ j' < j + (chordTerms M fringe base j D).length, ∀ k ≤ 4, P (chordFresh base j' k)) →
      ∀ t ∈ chordTerms M fringe base j D, ∀ e ∈ t.names, P e
  | _, [], _, _, t, ht => absurd ht List.not_mem_nil
  | j, o :: D, hD, hc, t, ht => by
      have hlen : (chordTerms M fringe base j (o :: D)).length =
          1 + (fringe o).length + (chordTerms M fringe base (j + 1 + (fringe o).length) D).length := by
        simp only [chordTerms, List.length_cons, List.length_append, length_fringeTerms]
        omega
      simp only [chordTerms, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht | ht
      · intro e he
        simp only [SegTerm.names, liveTerm, List.mem_cons, List.not_mem_nil, or_false] at he
        have h₀ := hc j (by omega)
        obtain ⟨a₁, a₂, -⟩ := hD o List.mem_cons_self
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h₀ 4 (by omega)
        · exact a₁
        · exact h₀ 1 (by omega)
        · exact h₀ 2 (by omega)
        · exact h₀ 3 (by omega)
        · exact a₂
      · exact fringeTerms_names_in base (j + 1) (fringe o) (hD o List.mem_cons_self).2.2
          (fun j' hj' k hk => hc j' (by omega) k hk) t ht
      · exact chordTerms_names_in M fringe base (j + 1 + (fringe o).length) D
          (fun o' ho' => hD o' (List.mem_cons_of_mem _ ho')) (fun j' hj' k hk => hc j' (by omega) k hk) t ht

/-- The chord terms have names at most `X`. -/
theorem chordTerms_names (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) {X : ℕ} :
    ∀ (j : ℕ) (D : List ℕ), (∀ o ∈ D, legName (M.name o) ≤ X ∧ hostName (M.name o) ≤ X ∧
        ∀ f ∈ fringe o, f.hostOut ≤ X ∧ linkEnd f.leg f.links ≤ X) →
      (∀ j' < j + (chordTerms M fringe base j D).length, ∀ k ≤ 4, chordFresh base j' k ≤ X) →
      ∀ t ∈ chordTerms M fringe base j D, ∀ e ∈ t.names, e ≤ X :=
  chordTerms_names_in (P := (· ≤ X)) M fringe base

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The names of the drawing after the chord** have every property of the names of the drawing before, of the
corners of the segment and of the names of the move. -/
theorem tag3WriteChord_names_in (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (base : ℕ) (m : Macro)
    {P : ℕ → Prop} (hm : ∀ e ∈ m.2.1.map Prod.fst, P e)
    (hD : ∀ o ∈ M.chordDarts d, P (legName (M.name o)) ∧ P (hostName (M.name o)) ∧
      ∀ f ∈ fringe o, P f.hostOut ∧ P (linkEnd f.leg f.links))
    (hc : P (hostIn (M.bigonQ d))) (hw : P w) (hIO : ∀ e ∈ IO, P e)
    (hf : ∀ j' < (chordSeg M fringe base d).length, ∀ k ≤ 4, P (chordFresh base j' k)) :
    ∀ e ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.1.map Prod.fst, P e := by
  have segN : ∀ t ∈ chordSeg M fringe base d, ∀ e ∈ t.names, P e :=
    chordTerms_names_in M fringe base 0 (M.chordDarts d) hD
      (fun j' hj' k hk => hf j' (by unfold chordSeg; omega) k hk)
  have σin : ∀ e, P e → P (chordRename M fringe base d e) := fun e he =>
    pairSwap_in (chordLegPairs_in M fringe base 0 (M.chordDarts d) (fun o ho => (hD o ho).1)
      (fun j' hj' => hf j' (by unfold chordSeg; omega) 4 le_rfl)) he
  unfold tag3WriteChord tag3WriteChordSeg
  refine names_replaceRegion_in (names_extendWords_in (names_rename_in hm σin)) fun p hp => ?_
  simp only [chordSegFresh, List.mem_append, List.mem_cons, List.mem_map, List.mem_singleton, List.not_mem_nil,
    or_false] at hp
  rcases hp with (rfl | ⟨e, he, rfl⟩) | rfl | hp
  · exact hw
  · exact hIO e he
  · exact hc
  · have hp' : p.1 ∈ unfoldInner ((liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d).map
        SegTerm.xOut) := by
      rw [← unfoldFresh_fst]
      exact List.mem_map_of_mem hp
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp (names_xOut_sub _ _ (unfoldInner_sub _ _ hp'))
    rw [← chordSeg_eq] at ht
    exact segN t ht _ he

/-- **The names of the drawing after the chord** are below every bound of the names of the drawing before, of the
corners of the segment and of the names of the move. -/
theorem tag3WriteChord_names (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (base : ℕ) (m : Macro)
    {X : ℕ} (hm : ∀ e ∈ m.2.1.map Prod.fst, e ≤ X)
    (hD : ∀ o ∈ M.chordDarts d, legName (M.name o) ≤ X ∧ hostName (M.name o) ≤ X ∧
      ∀ f ∈ fringe o, f.hostOut ≤ X ∧ linkEnd f.leg f.links ≤ X)
    (hc : hostIn (M.bigonQ d) ≤ X) (hw : w ≤ X) (hIO : ∀ e ∈ IO, e ≤ X)
    (hf : ∀ j' < (chordSeg M fringe base d).length, ∀ k ≤ 4, chordFresh base j' k ≤ X) :
    ∀ e ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.1.map Prod.fst, e ≤ X :=
  T.tag3WriteChord_names_in (P := (· ≤ X)) M hostIn root legs fringe d e₁ u w e₃ IO Oold base m hm hD hc hw hIO hf

/-- **The ribbons of the state after the chord** have every property of the ribbons of the state before, of the corners
of the segment and of the names of the move. -/
theorem tag3StateChord_ribbons_in (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (s : MacroState)
    {P : ℕ → Prop} (hm : ∀ e ∈ s.1.2.1.map Prod.fst, P e)
    (hD : ∀ o ∈ M.chordDarts d, P (legName (M.name o)) ∧ P (hostName (M.name o)) ∧
      ∀ f ∈ fringe o, P f.hostOut ∧ P (linkEnd f.leg f.links))
    (hc : P (hostIn (M.bigonQ d))) (hw : P w) (hIO : ∀ e ∈ IO, P e)
    (hf : ∀ j' < (chordSeg M fringe s.freshBase d).length, ∀ k ≤ 4, P (chordFresh s.freshBase j' k)) :
    ∀ e ∈ (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).1.2.1.map Prod.fst, P e :=
  T.tag3WriteChord_names_in M hostIn root legs fringe d e₁ u w e₃ IO Oold s.freshBase s.1 hm hD hc hw hIO hf

/-- **The names of the state after the chord** are below every bound of the names of the state before, of the corners
of the segment and of the names of the move. -/
theorem tag3StateChord_names (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ)
    (fringe : ℕ → List FringeLeaf) (d e₁ u w e₃ : ℕ) (IO : List ℕ) (Oold : List MacroVertex) (s : MacroState)
    {X : ℕ} (hm : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ X) (hr : ∀ e ∈ recordNames s.wiring, e ≤ X)
    (hD : ∀ o ∈ M.chordDarts d, legName (M.name o) ≤ X ∧ hostName (M.name o) ≤ X ∧
      ∀ f ∈ fringe o, f.hostOut ≤ X ∧ linkEnd f.leg f.links ≤ X)
    (hc : hostIn (M.bigonQ d) ≤ X) (hw : w ≤ X) (he₃ : e₃ ≤ X) (hIO : ∀ e ∈ IO, e ≤ X)
    (hf : ∀ j' < (chordSeg M fringe s.freshBase d).length, ∀ k ≤ 4, chordFresh s.freshBase j' k ≤ X) :
    (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).nameBound ≤ X := by
  have segN : ∀ t ∈ chordSeg M fringe s.freshBase d, ∀ e ∈ t.names, e ≤ X :=
    chordTerms_names M fringe s.freshBase 0 (M.chordDarts d) hD
      (fun j' hj' k hk => hf j' (by unfold chordSeg; omega) k hk)
  unfold tag3StateChord
  dsimp only
  refine nameBound_le_of (T.tag3WriteChord_names M hostIn root legs fringe d e₁ u w e₃ IO Oold _ s.1 hm hD hc hw
    hIO hf) (names_le_append hr (contEvents_names_le _ _ _ he₃ fun y hy => ?_))
  unfold chordNewYs at hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact segN t ht _ (by simp [SegTerm.names])
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact segN t (List.dropLast_subset _ ht) _ (by simp [SegTerm.names])

end ReplayTable

/-- The leaf total is monotone in the weight. -/
theorem leafTotal_mono (M : LiveMap) (fringe : ℕ → List FringeLeaf) {g g' : ℕ → ℕ} (h : ∀ n, g n ≤ g' n) :
    leafTotal M fringe g ≤ leafTotal M fringe g' := by
  unfold leafTotal
  exact List.sum_le_sum fun _ _ => List.sum_le_sum fun _ _ => h _

/-- An arithmetic bound used for the names of the move of tag 3. -/
theorem names_arith {U B N b J L S nb n seg : ℕ} (hU : U ≤ 3 * B + 23 + 15 * seg) (hB : B = b + 3 * (J + 16) ^ 2)
    (hb : b = 3 * (N + 1) + 2) (hJ : J = 10 * (L + S + nb + 10)) (hnb : nb ≤ n) (hseg : seg ≤ nb + L) :
    U + 1 ≤ 9 * (N + 1) + 130000 * (L + S + n + 1) ^ 2 := by
  have h₁ : J + 16 ≤ 116 * (L + S + n + 1) := by omega
  have h₂ : (J + 16) ^ 2 ≤ 13456 * (L + S + n + 1) ^ 2 := by
    calc (J + 16) ^ 2 ≤ (116 * (L + S + n + 1)) ^ 2 := Nat.pow_le_pow_left h₁ 2
      _ = 13456 * (L + S + n + 1) ^ 2 := by ring
  have h₃ : L + S + n + 1 ≤ (L + S + n + 1) ^ 2 := by nlinarith
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The names of the move of tag 3** (Theorem 14.10 and Lemma 14.23): at the drawing data of a
written state, the largest name after
the move is at most nine times the largest name before, up to a square of the fringe leaves, the stems and the darts of
the live map. -/
theorem tag3State_names (X : T.FoldedExtraction) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ}
    (bg : M.WhiteBigonAt d) :
    (T.tag3State X M hostIn legs root stem fringe d s).nameBound + 1 ≤ 9 * (s.nameBound + 1) +
      130000 * (leafTotal M fringe (· + 2) + stemTotal M stem + M.count + 1) ^ 2 := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨⟨pDB, qDB, qSB, pSB⟩, -, -, -⟩ := bg.byShore col sh
  obtain ⟨-, -, -, -, -, DB, -, -, -⟩ := chordDarts_facts col sh bg
  have hdx := vertexAfter_black (legs := legs) (root := root) W.copy_rot col pSB
  have hdy := vertexAfter_black (legs := legs) (root := root) W.copy_rot col qSB
  obtain ⟨J, hJ⟩ : ∃ J, J = 10 * (leafTotal M fringe (· + 2) + stemTotal M stem + M.blackDarts.length + 10) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s.freshBase + 3 * (J + 16) ^ 2 := ⟨_, rfl⟩
  have hs : ∀ k ≤ 15, ∀ j ≤ J, sweepName s.freshBase k j ≤ B := fun k hk j hj => by
    rw [hB]
    exact sweepName_le_bound hk hj
  have hNB : s.nameBound ≤ B := by
    have : s.freshBase = 3 * (s.nameBound + 1) + 2 := rfl
    omega
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = clearData₀ s hostIn legs [] root stem fringe (fun _ => 0) := ⟨_, rfl⟩
  have eF : D₀.fringe = fringe := by subst hD₀; rfl
  have eS : D₀.stem = stem := by subst hD₀; rfl
  have h₀ : NamesBelow M B D₀ := by
    rw [hD₀]
    exact (W.namesBelow (fun _ he => mem_le_foldr_max (List.mem_append_left _ he)) _
      (fun _ he => mem_le_foldr_max (List.mem_append_left _ he)) rfl rfl rfl rfl rfl).mono hNB
  obtain ⟨nG, evG, ioG, kG⟩ := T.tag3Gathered_names X M col sh D₀ d s.freshBase s.1.1.length [] pDB qDB pSB qSB
    hdx hdy (by rw [eF, eS, hJ]) hs h₀
  have bG : ∀ p ∈ T.tag3Born X M D₀ d s.freshBase s.1.1.length [], p.1 ≤ B := fun p hp => by
    obtain ⟨k, hk, j, hj, e⟩ := T.tag3Born_names X M D₀ d s.freshBase s.1.1.length [] p hp
    rw [e]
    exact hs k (by omega) j (by omega)
  have n₂ := T.tag3GatherState_nameBound X M D₀ d [] s nG evG bG hNB
  have seg := chordSeg_le col sh bg (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).fringe
    (T.tag3GatherState X M D₀ d [] s).freshBase
  have lt := T.tag3Gathered_leafTotal X M col sh D₀ d s.freshBase s.1.1.length [] pDB qDB (fun _ => 1)
  have lm := leafTotal_mono M D₀.fringe (g := fun _ => 1) (g' := (· + 2)) (fun n => by omega)
  rw [eF] at lt lm
  have fb : (T.tag3GatherState X M D₀ d [] s).freshBase =
      3 * ((T.tag3GatherState X M D₀ d [] s).nameBound + 1) + 2 := rfl
  have hu := T.tag3StateChord_names M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).hostIn
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).root
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).legs
    (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).fringe d (sweepName s.freshBase 5 3)
    (sweepName s.freshBase 5 4) (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length []).2.1 3)
    (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length []).2.1 4)
    (T.tag3GatherIO X M D₀ d s.freshBase s.1.1.length [])
    (T.tag3GatherInterior X M D₀ d s.freshBase s.1.1.length []) (T.tag3GatherState X M D₀ d [] s)
    (X := 3 * B + 23 + 15 * (chordSeg M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).fringe
      (T.tag3GatherState X M D₀ d [] s).freshBase d).length)
    (fun e he => (nG.ribbons e he).trans (by omega))
    (fun _ he => (mem_le_foldr_max (List.mem_append_right _ he)).trans (n₂.trans (by omega)))
    (fun o ho => by
      exact ⟨((nG.names o (DB o ho)).1).trans (by omega), ((nG.names o (DB o ho)).2).trans (by omega),
        fun f hf => ⟨((nG.fringe o (DB o ho) f hf).2.2.2.1).trans (by omega),
          (linkEnd_le _ _ (nG.fringe o (DB o ho) f hf).2.1
            fun l hl => ((nG.fringe o (DB o ho) f hf).2.2.2.2 l hl).2.2).trans (by omega)⟩⟩)
    ((nG.hostIn _ qDB).trans (by omega)) ((hs _ (by omega) 3 (by omega)).trans (by omega))
    ((hs _ (by omega) 4 (by omega)).trans (by omega)) (fun e he => (ioG e he).trans (by omega))
    (fun j' hj' k hk => by unfold chordFresh; omega)
  unfold tag3State tag3StateFrom
  rw [← hD₀]
  exact names_arith hu hB rfl hJ (length_blackDarts_le M) (by omega)

/-- **After the move of tag 3 every ribbon is a ribbon of the state or `2 (mod 3)`** (Theorem 14.10
and Lemma 14.23): the move writes
names of its written data, which are ribbons of the state, and slots above the bases of the state and of the state
after the gather, which are `2 (mod 3)`. -/
theorem tag3State_ribbons (X : T.FoldedExtraction) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ}
    (bg : M.WhiteBigonAt d) :
    ∀ e ∈ (T.tag3State X M hostIn legs root stem fringe d s).1.2.1.map Prod.fst,
      e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, P = fun e => e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2 := ⟨_, rfl⟩
  have col := W.coloured
  have sh := W.shored
  obtain ⟨⟨pDB, qDB, qSB, pSB⟩, -, -, -⟩ := bg.byShore col sh
  obtain ⟨-, -, -, -, -, DB, -, -, -⟩ := chordDarts_facts col sh bg
  have hdx := vertexAfter_black (legs := legs) (root := root) W.copy_rot col pSB
  have hdy := vertexAfter_black (legs := legs) (root := root) W.copy_rot col qSB
  have fresh : ∀ b, b % 3 = 2 → ∀ k j, P (sweepName b k j) := fun b hb k j => by
    rw [hP]
    exact Or.inr (by unfold sweepName; omega)
  have oldR : ∀ e ∈ s.1.2.1.map Prod.fst, P e := fun e he => by
    rw [hP]
    exact Or.inl he
  have fb : s.freshBase % 3 = 2 := s.freshBase_mod
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = clearData₀ s hostIn legs [] root stem fringe (fun _ => 0) := ⟨_, rfl⟩
  have h₀ : DataNamesIn M P D₀ := by
    rw [hD₀]
    exact W.namesIn oldR _ oldR rfl rfl rfl rfl rfl
  obtain ⟨J, hJ⟩ : ∃ J, J = 10 * (leafTotal M D₀.fringe (· + 2) + stemTotal M D₀.stem + M.blackDarts.length + 10) :=
    ⟨_, rfl⟩
  obtain ⟨nG, -, ioG, -⟩ := T.tag3Gathered_namesIn X M col sh D₀ d s.freshBase s.1.1.length [] pDB qDB pSB qSB
    hdx hdy hJ.ge (fun k _ j _ => fresh _ fb k j) h₀
  have cf : ∀ b, b % 3 = 2 → ∀ j' k, P (chordFresh b j' k) := fun b hb j' k => by
    rw [hP]
    exact Or.inr (by unfold chordFresh; omega)
  have hfc : ∀ j' k, P (chordFresh (T.tag3GatherState X M D₀ d [] s).freshBase j' k) :=
    cf _ (T.tag3GatherState X M D₀ d [] s).freshBase_mod
  have e₂ : (T.tag3GatherState X M D₀ d [] s).1 = (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).m := by
    unfold ReplayTable.tag3GatherState MacroState.afterBorn
    rfl
  have hm : ∀ e ∈ (T.tag3GatherState X M D₀ d [] s).1.2.1.map Prod.fst, P e := by
    rw [e₂]
    exact nG.ribbons
  have hu : ∀ e ∈ (T.tag3StateChord M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).hostIn
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).root
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).legs
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length []).fringe d (sweepName s.freshBase 5 3)
      (sweepName s.freshBase 5 4) (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length []).2.1 3)
      (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length []).2.1 4)
      (T.tag3GatherIO X M D₀ d s.freshBase s.1.1.length [])
      (T.tag3GatherInterior X M D₀ d s.freshBase s.1.1.length []) (T.tag3GatherState X M D₀ d [] s)).1.2.1.map
        Prod.fst, P e := by
    refine T.tag3StateChord_ribbons_in M _ _ _ _ d _ _ _ _ _ _ _ hm ?_ ?_ ?_ ?_ ?_
    · exact fun o ho => ⟨(nG.names o (DB o ho)).1, (nG.names o (DB o ho)).2,
        fun f hf => ⟨(nG.fringe o (DB o ho) f hf).2.2.2.1,
          linkEnd_in _ _ (nG.fringe o (DB o ho) f hf).2.1
            fun l hl => ((nG.fringe o (DB o ho) f hf).2.2.2.2 l hl).2.2⟩⟩
    · exact nG.hostIn _ qDB
    · exact fresh _ fb _ 3
    · exact ioG
    · exact fun j' _ k _ => hfc j' k
  unfold tag3State tag3StateFrom
  rw [← hD₀]
  intro e he
  have h := hu e he
  rw [hP] at h
  exact h

end ReplayTable

end SymPlGH.Record.Direct

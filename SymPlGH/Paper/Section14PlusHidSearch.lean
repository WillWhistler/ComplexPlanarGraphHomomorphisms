module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSeedWalk
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLetterChains

/-!
# The search for the start of the run of a letter from the readers of the text (Lemma 14.55 (b), Lemma 14.23)

The name of the run at a turn coordinate is the slot of a variable of the text moved along a chain of letters from its
reader to the letter carrying the coordinate. The search below finds such a chain: from every letter of a reader of a
variable in turn (`varLetters`), it walks along the graph of the listed neighbours (`walkNbrs`) from each first step
out of that letter, and from the passage of a free selection of one letter, until it meets the letter
(`hidWalk`). What it returns is a variable with a chain of letters from its reader to the letter (`hidWalk_sound`).
At a closed record, when some reader of a variable is joined to the letter by a chain, the search with enough fuel
returns a chain (`hidWalk_complete`): a chain from the last reader on it, without repeated letters, is a path of
listed neighbours in a graph of degree two (`joinAdjD_deg`), which the walk follows (`degWalk_path`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Lists -/

section Lists

variable {α : Type}

theorem isChain_right {R : α → α → Prop} {x u : α} {as bs : List α} (h : (x :: (as ++ u :: bs)).IsChain R) :
    (u :: bs).IsChain R := by
  have e : x :: (as ++ u :: bs) = (x :: as) ++ (u :: bs) := rfl
  rw [e, List.isChain_append] at h
  exact h.2.1

theorem getLast_right {x u : α} {as bs : List α} :
    (x :: (as ++ u :: bs)).getLast (List.cons_ne_nil _ _) = (u :: bs).getLast (List.cons_ne_nil _ _) := by
  have e : x :: (as ++ u :: bs) = (x :: as) ++ (u :: bs) := rfl
  simp only [e]
  exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil u bs)

/-- **A chain reaches its last element from the last element of the chain with a property**: a chain from an element
with the property has a suffix from an element with the property, with the same last element, none of whose later
elements has the property. -/
theorem isChain_last_sat {R : α → α → Prop} (P : α → Prop) [DecidablePred P] (l : List α) (x : α) (hx : P x)
    (hch : (x :: l).IsChain R) :
    ∃ y l', P y ∧ (y :: l').IsChain R ∧ (y :: l').getLast (List.cons_ne_nil _ _) =
      (x :: l).getLast (List.cons_ne_nil _ _) ∧ (∀ u ∈ l', ¬ P u) ∧ ∀ u ∈ l', u ∈ l := by
  by_cases hl : ∃ u ∈ l, P u
  · obtain ⟨u, hu, hPu⟩ := hl
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem hu
    have : bs.length < (as ++ u :: bs).length := by simp; omega
    obtain ⟨y, l', hy, h1, h2, h3, h4⟩ := isChain_last_sat P bs u hPu (isChain_right hch)
    refine ⟨y, l', hy, h1, by rw [h2, getLast_right], h3, fun v hv => ?_⟩
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (h4 v hv))
  · push Not at hl
    exact ⟨x, l, hx, hch, rfl, hl, fun u hu => hu⟩
termination_by l.length

/-- **A chain without repeated elements with the same ends**, among the elements of a chain. -/
theorem isChain_nodup [DecidableEq α] {R : α → α → Prop} : ∀ (l : List α) (x : α), (x :: l).IsChain R →
    ∃ l', (x :: l').Nodup ∧ (x :: l').IsChain R ∧ (x :: l').getLast (List.cons_ne_nil _ _) =
      (x :: l).getLast (List.cons_ne_nil _ _) ∧ ∀ u ∈ l', u ∈ l
  | [], x, _ => ⟨[], by simp, List.isChain_singleton _, rfl, by simp⟩
  | z :: l₁, x, hch => by
      by_cases hx : x ∈ z :: l₁
      · obtain ⟨as, bs, hab⟩ := List.append_of_mem hx
        have hlt : bs.length < l₁.length + 1 := by
          have := congrArg List.length hab; simp at this; omega
        rw [hab] at hch ⊢
        obtain ⟨l', h1, h2, h3, h4⟩ := isChain_nodup bs x (isChain_right hch)
        refine ⟨l', h1, h2, by rw [h3, getLast_right], fun v hv => ?_⟩
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (h4 v hv))
      · have hxz : R x z := (List.isChain_cons_cons.mp hch).1
        obtain ⟨l₁', h1, h2, h3, h4⟩ := isChain_nodup l₁ z (List.isChain_cons_cons.mp hch).2
        have hsub : ∀ u ∈ z :: l₁', u ∈ z :: l₁ := fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h4 u hu)
        refine ⟨z :: l₁', List.nodup_cons.mpr ⟨fun h => hx (hsub x h), h1⟩,
          List.isChain_cons_cons.mpr ⟨hxz, h2⟩, ?_, hsub⟩
        simp only [List.getLast_cons (List.cons_ne_nil _ _)]
        exact h3
termination_by l => l.length
decreasing_by all_goals simp_wf; all_goals omega

end Lists

/-! ## The search -/

section Search

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

/-- Whether an expression is a selection of one letter. -/
def isSelOne : CExpr R₀.signature → Bool
  | .select [_] => true
  | _ => false

/-- **The target letter of a free selection of one letter**, as a test. -/
def isFreeRead (c : CExpr R₀.signature) (x : ℕ × ℕ) : Bool :=
  x.2 == 1 && (freeSelects c 0).any fun e => e.1 == x.1 && isSelOne e.2

/-- **The first steps of the search from a letter**: to each listed neighbour, and through a free selection of one
letter from its target letter. -/
def hidSeeds (c : CExpr R₀.signature) (x₀ : ℕ × ℕ) : List ((ℕ × ℕ) × List StartStep) :=
  (walkNbrs ws c x₀).map (fun e => (e.1, [e.2])) ++
    (if isFreeRead c x₀ then [((x₀.1, 0), [StartStep.read x₀.1])] else [])

/-- **The search for a chain from a reader of a variable to the letter `x₁`**: from the letters of the readers of the
variables in turn, the letter itself or a walk from a first step; the variable with the steps of the chain. -/
def hidWalk (c : CExpr R₀.signature) (fuel : ℕ) (x₁ : ℕ × ℕ) : Option (ℕ × List StartStep) :=
  (varLetters c 0 0).findSome? fun p =>
    if p.1 = x₁ then some (p.2, []) else
      (hidSeeds ws c p.1).findSome? fun sd =>
        (degWalk (walkNbrs ws c) (stopAt x₁) fuel p.1 sd.1).map fun ls => (p.2, sd.2 ++ ls)

/-- **The step of a chain of letters of a step of a chain from a start** (a ribbon edge has none). -/
def StartStep.flow : StartStep → FlowStep × Bool
  | .step st dir => (st, dir)
  | .read o => (.read o, true)
  | .ribbon _ _ _ => (.read 0, true)

/-- A chain of listed neighbours is a chain of letters. -/
theorem letterChainOK_of_listed (c : CExpr R₀.signature) :
    ∀ {x y : ℕ × ℕ} {ls : List StartStep}, ListedChain (walkNbrs ws c) x ls y →
      LetterChainOK ws (plusPasses ws) c x (ls.map StartStep.flow) y
  | x, y, [], h => h
  | x, y, s :: ls, ⟨z, hz, h⟩ => by
      have ih := letterChainOK_of_listed c h
      obtain ⟨⟨z', st⟩, hm, he⟩ := List.mem_map.mp hz
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hn := spanNbrs_sound ws hm
      rcases st with _ | ⟨st, _ | _⟩
      · obtain ⟨⟨a, ha⟩, h1, h2⟩ := hn
        refine ⟨z', ⟨⟨a, Or.inl ha⟩, by ext <;> simp [h1], h2⟩, ih⟩
      · exact ⟨z', hn, ih⟩
      · exact ⟨z', hn, ih⟩

theorem isFreeRead_spec {c : CExpr R₀.signature} {x : ℕ × ℕ} (h : isFreeRead c x = true) :
    x = (x.1, 1) ∧ ∃ a, (x.1, CExpr.select [a]) ∈ freeSelects c 0 := by
  simp only [isFreeRead, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨h1, e, he, he1, he2⟩ := h
  refine ⟨by ext <;> simp [h1], ?_⟩
  obtain ⟨o, d⟩ := e
  simp only at he1
  subst he1
  cases d with
  | select ls =>
      rcases ls with _ | ⟨a, _ | _⟩ <;> simp [isSelOne] at he2
      exact ⟨a, he⟩
  | _ => simp [isSelOne] at he2

/-- **A first step of the search is a chain of letters.** -/
theorem hidSeeds_chain {c : CExpr R₀.signature} {x₀ : ℕ × ℕ} {sd : (ℕ × ℕ) × List StartStep}
    (h : sd ∈ hidSeeds ws c x₀) : LetterChainOK ws (plusPasses ws) c x₀ (sd.2.map StartStep.flow) sd.1 := by
  simp only [hidSeeds, List.mem_append, List.mem_map] at h
  rcases h with ⟨e, he, rfl⟩ | h
  · exact letterChainOK_of_listed ws c ⟨e.1, he, rfl⟩
  · split at h
    · rename_i hf
      simp only [List.mem_singleton] at h
      subst h
      obtain ⟨hx, a, ha⟩ := isFreeRead_spec hf
      exact ⟨(x₀.1, 0), ⟨⟨a, Or.inr ha⟩, hx, rfl⟩, rfl⟩
    · simp at h

/-- **What the search returns is a variable with a chain of letters from its reader to the letter.** -/
theorem hidWalk_sound {c : CExpr R₀.signature} {fuel : ℕ} {x₁ : ℕ × ℕ} {v : ℕ} {steps : List StartStep}
    (h : hidWalk ws c fuel x₁ = some (v, steps)) :
    ∃ x₀, (x₀, v) ∈ varLetters c 0 0 ∧ LetterChainOK ws (plusPasses ws) c x₀ (steps.map StartStep.flow) x₁ := by
  obtain ⟨p, hp, hpv⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨p.1, ?_⟩
  split at hpv
  · rename_i he
    simp only [Option.some.injEq, Prod.mk.injEq] at hpv
    obtain ⟨rfl, rfl⟩ := hpv
    exact ⟨hp, he⟩
  · obtain ⟨sd, hsd, hw⟩ := List.exists_of_findSome?_eq_some hpv
    obtain ⟨ls, hls, he⟩ := Option.map_eq_some_iff.mp hw
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨hp, ?_⟩
    obtain ⟨ls₁, w, tail, rfl, hc, hs⟩ := degWalk_sound (stopAt x₁) fuel p.1 sd.1 ls hls
    unfold stopAt at hs
    split_ifs at hs with hw'
    simp only [Option.some.injEq] at hs
    subst hs hw'
    rw [List.append_nil, List.map_append]
    exact letterChainOK_append (plusPasses ws) c _ _ _ _ _ (hidSeeds_chain ws hsd) (letterChainOK_of_listed ws c hc)

end Search

/-! ## Completeness at a closed record -/

section Complete

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- Two letters joined by a step of a chain of letters, in either direction. -/
def StepAdj (ws : WordProgram) (c : CExpr P.R.signature) (a b : ℕ × ℕ) : Prop :=
  ∃ st, StepJoins ws (plusPasses ws) c st a b ∨ StepJoins ws (plusPasses ws) c st b a

/-- **The letters of a chain of letters**, a chain of steps from its first letter to its last. -/
theorem letterChainOK_verts (ws : WordProgram) (c : CExpr P.R.signature) :
    ∀ (s : List (FlowStep × Bool)) (x y : ℕ × ℕ), LetterChainOK ws (plusPasses ws) c x s y →
      ∃ l, (x :: l).IsChain (StepAdj ws c) ∧ (x :: l).getLast (List.cons_ne_nil _ _) = y
  | [], x, y, h => ⟨[], List.isChain_singleton _, h⟩
  | (st, true) :: s, x, y, h => by
      obtain ⟨z, hz, hr⟩ := h
      obtain ⟨l, hc, hl⟩ := letterChainOK_verts ws c s z y hr
      exact ⟨z :: l, List.isChain_cons_cons.mpr ⟨⟨st, Or.inl hz⟩, hc⟩, by rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hl⟩
  | (st, false) :: s, x, y, h => by
      obtain ⟨z, hz, hr⟩ := h
      obtain ⟨l, hc, hl⟩ := letterChainOK_verts ws c s z y hr
      exact ⟨z :: l, List.isChain_cons_cons.mpr ⟨⟨st, Or.inr hz⟩, hc⟩, by rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hl⟩

/-- **A step joins its letters.** -/
theorem joinAdjD_of_step {st : FlowStep} {a b : ℕ × ℕ}
    (hs : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st a b) :
    JoinAdjD Cat K r a b := by
  cases st with
  | band i k =>
      obtain ⟨T, Sr, hi, ha, hb⟩ := hs
      obtain ⟨φ, h⟩ := runJoins_of_compPairs _ _ 0 (List.mem_of_getElem? hi) ha hb
      exact ⟨φ, Or.inl h⟩
  | cross o j =>
      obtain ⟨l, s, t, he, hj, -, rfl, rfl⟩ := hs
      exact ⟨false, Or.inr (runJoins_of_leaf _ _ 0 he ⟨j, hj, rfl, rfl, rfl⟩)⟩
  | read o =>
      obtain ⟨⟨a, ha | ha⟩, rfl, rfl⟩ := hs
      · exact ⟨false, Or.inl (runJoins_of_mem_leaf _ _ 0 ha ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨false, Or.inl (runJoins_of_mem_leaf _ _ 0 (freeSelects_sub _ 0 _ ha) ⟨0, by simp, rfl, rfl, rfl⟩)⟩

theorem joinAdjD_of_stepAdj {a b : ℕ × ℕ} (h : StepAdj (Record.tws Cat K r) (Record.plusD Cat K r) a b) :
    JoinAdjD Cat K r a b := by
  obtain ⟨st, h | h⟩ := h
  · exact joinAdjD_of_step h
  · obtain ⟨φ, h'⟩ := joinAdjD_of_step h
    exact ⟨φ, h'.symm⟩

/-- The source letter of a reader step carries a variable. -/
theorem read_src_var {o : ℕ} {a b : ℕ × ℕ}
    (hs : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) (.read o) a b) :
    ∃ v, (a, v) ∈ varLetters (Record.plusD Cat K r) 0 0 := by
  obtain ⟨⟨x, hx | hx⟩, rfl, rfl⟩ := hs
  · exact ⟨_, mem_varLetters_read hx⟩
  · exact ⟨_, by simpa using mem_varLetters_select (freeSelects_sub _ 0 _ hx) (j := 0) (by simp)⟩

/-- **A step between two letters carrying no variable is listed.** -/
theorem listed_of_stepAdj {a b : ℕ × ℕ} (h : StepAdj (Record.tws Cat K r) (Record.plusD Cat K r) a b)
    (ha : ∀ v, (a, v) ∉ varLetters (Record.plusD Cat K r) 0 0)
    (hb : ∀ v, (b, v) ∉ varLetters (Record.plusD Cat K r) 0 0) :
    ∃ s, (b, s) ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) a := by
  obtain ⟨st, h | h⟩ := h
  · cases st with
    | band i k => exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_band (Record.tws Cat K r) h).1, rfl⟩⟩
    | cross o j => exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_cross (Record.tws Cat K r) h).1, rfl⟩⟩
    | read o => obtain ⟨v, hv⟩ := read_src_var h; exact absurd hv (ha v)
  · cases st with
    | band i k => exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_band (Record.tws Cat K r) h).2, rfl⟩⟩
    | cross o j => exact ⟨_, List.mem_map.mpr ⟨_, (spanNbrs_cross (Record.tws Cat K r) h).2, rfl⟩⟩
    | read o => obtain ⟨v, hv⟩ := read_src_var h; exact absurd hv (hb v)

/-- **A first step from a letter to a letter carrying no variable is a first step of the search.** -/
theorem seed_of_stepAdj {a b : ℕ × ℕ} (h : StepAdj (Record.tws Cat K r) (Record.plusD Cat K r) a b)
    (hb : ∀ v, (b, v) ∉ varLetters (Record.plusD Cat K r) 0 0) :
    ∃ pre, (b, pre) ∈ hidSeeds (Record.tws Cat K r) (Record.plusD Cat K r) a := by
  have hmem : ∀ s, (b, s) ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) a →
      ∃ pre, (b, pre) ∈ hidSeeds (Record.tws Cat K r) (Record.plusD Cat K r) a := fun s hs =>
    ⟨[s], List.mem_append_left _ (List.mem_map.mpr ⟨(b, s), hs, rfl⟩)⟩
  obtain ⟨st, h | h⟩ := h
  · cases st with
    | band i k => exact hmem _ (List.mem_map.mpr ⟨_, (spanNbrs_band (Record.tws Cat K r) h).1, rfl⟩)
    | cross o j => exact hmem _ (List.mem_map.mpr ⟨_, (spanNbrs_cross (Record.tws Cat K r) h).1, rfl⟩)
    | read o =>
        obtain ⟨⟨x, hx | hx⟩, rfl, rfl⟩ := h
        · exact hmem _ (List.mem_map.mpr ⟨_, spanNbrs_read (Record.tws Cat K r) hx, rfl⟩)
        · refine ⟨[StartStep.read o], List.mem_append_right _ ?_⟩
          have hf : isFreeRead (Record.plusD Cat K r) (o, 1) = true := by
            simp only [isFreeRead, beq_self_eq_true, Bool.true_and, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            exact ⟨_, hx, rfl, rfl⟩
          simp [hf]
  · cases st with
    | band i k => exact hmem _ (List.mem_map.mpr ⟨_, (spanNbrs_band (Record.tws Cat K r) h).2, rfl⟩)
    | cross o j => exact hmem _ (List.mem_map.mpr ⟨_, (spanNbrs_cross (Record.tws Cat K r) h).2, rfl⟩)
    | read o => obtain ⟨v, hv⟩ := read_src_var h; exact absurd hv (hb v)

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

theorem runLetter_of_stepAdj {a b : ℕ × ℕ} (h : StepAdj (Record.tws Cat K r) (Record.plusD Cat K r) a b) :
    RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) a ∧ RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) b := by
  obtain ⟨φ, h | h⟩ := joinAdjD_of_stepAdj h
  · exact runLetter_of_joinsD htr hcov h
  · exact (runLetter_of_joinsD htr hcov h).symm

theorem isChain_runLetter : ∀ (l : List (ℕ × ℕ)) (x : ℕ × ℕ),
    (x :: l).IsChain (StepAdj (Record.tws Cat K r) (Record.plusD Cat K r)) →
    ∀ u ∈ l, RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) u
  | [], _, _, u, hu => by simp at hu
  | z :: l, x, h, u, hu => by
      have h1 := (List.isChain_cons_cons.mp h).1
      have h2 := (List.isChain_cons_cons.mp h).2
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (runLetter_of_stepAdj htr hcov h1).2
      · exact isChain_runLetter l z h2 u hu


/-- **The search finds a chain to a letter joined to a reader of a variable**, with more fuel than any list of distinct
letters of the expression has entries. -/
theorem hidWalk_complete {fuel : ℕ}
    (hfuel : ∀ l : List (ℕ × ℕ), l.Nodup → (∀ v ∈ l, RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) v) →
      l.length < fuel)
    {x₀ x₁ : ℕ × ℕ} {v : ℕ} {s : List (FlowStep × Bool)} (hv : (x₀, v) ∈ varLetters (Record.plusD Cat K r) 0 0)
    (hs : LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x₁) :
    (hidWalk (Record.tws Cat K r) (Record.plusD Cat K r) fuel x₁).isSome := by
  classical
  obtain ⟨l, hc, hl⟩ := letterChainOK_verts _ _ s x₀ x₁ hs
  obtain ⟨y, l', ⟨w, hw⟩, hc', hl', hnon, -⟩ := isChain_last_sat (fun a => ∃ v, (a, v) ∈ varLetters
    (Record.plusD Cat K r) 0 0) l x₀ ⟨v, hv⟩ hc
  obtain ⟨l'', hnd, hc'', hl'', hsub⟩ := isChain_nodup l' y hc'
  have hnon' : ∀ u ∈ l'', ∀ v, (u, v) ∉ varLetters (Record.plusD Cat K r) 0 0 := fun u hu v hv =>
    hnon u (hsub u hu) ⟨v, hv⟩
  have hlast : (y :: l'').getLast (List.cons_ne_nil _ _) = x₁ := by rw [hl'', hl', hl]
  -- the search succeeds at the reader `y`
  have key : ((fun p : (ℕ × ℕ) × ℕ => if p.1 = x₁ then some (p.2, ([] : List StartStep)) else
      (hidSeeds (Record.tws Cat K r) (Record.plusD Cat K r) p.1).findSome? fun sd =>
        (degWalk (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r)) (stopAt x₁) fuel p.1 sd.1).map
          fun ls => (p.2, sd.2 ++ ls)) (y, w)).isSome := by
    simp only
    split_ifs with hyx
    · rfl
    rcases l'' with _ | ⟨v₁, path⟩
    · exact absurd hlast hyx
    have hadj : StepAdj (Record.tws Cat K r) (Record.plusD Cat K r) y v₁ := (List.isChain_cons_cons.mp hc'').1
    have hch : (v₁ :: path).IsChain (StepAdj (Record.tws Cat K r) (Record.plusD Cat K r)) :=
      (List.isChain_cons_cons.mp hc'').2
    obtain ⟨pre, hpre⟩ := seed_of_stepAdj hadj (hnon' v₁ List.mem_cons_self)
    have hnd' : (v₁ :: path).Nodup := (List.nodup_cons.mp hnd).2
    have hyp : y ∉ v₁ :: path := (List.nodup_cons.mp hnd).1
    -- the path is a path of listed neighbours
    have hlisted : ∀ (l : List (ℕ × ℕ)) (a : ℕ × ℕ), (a :: l).IsChain (StepAdj (Record.tws Cat K r)
        (Record.plusD Cat K r)) → (∀ u ∈ a :: l, ∀ v, (u, v) ∉ varLetters (Record.plusD Cat K r) 0 0) →
        (a :: l).IsChain (fun x y => ∃ s, (y, s) ∈ walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) x) := by
      intro l
      induction l with
      | nil => intro a _ _; exact List.isChain_singleton _
      | cons b l ih =>
          intro a h hn
          refine List.isChain_cons_cons.mpr ⟨listed_of_stepAdj (List.isChain_cons_cons.mp h).1
            (hn a List.mem_cons_self) (hn b (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
          exact ih b (List.isChain_cons_cons.mp h).2 fun u hu => hn u (List.mem_cons_of_mem _ hu)
    have hlc := hlisted path v₁ hch (fun u hu => hnon' u hu)
    have hlast' : (v₁ :: path).getLast (List.cons_ne_nil _ _) = x₁ := by
      rw [← hlast, List.getLast_cons (List.cons_ne_nil _ _)]
    have hsil : ∀ u ∈ (v₁ :: path).dropLast, stopAt x₁ u = none := by
      intro u hu
      unfold stopAt
      split_ifs with hux
      swap
      · rfl
      subst hux
      have hx := List.dropLast_append_getLast (List.cons_ne_nil v₁ path)
      rw [hlast'] at hx
      have : ((v₁ :: path).dropLast ++ [u]).Nodup := by rw [hx]; exact hnd'
      exact (List.nodup_append.mp this).2.2 u hu u List.mem_cons_self rfl
    have hstop : stopAt x₁ x₁ = some [] := by simp [stopAt]
    have hfu : path.length < fuel := by
      have := hfuel (v₁ :: path) hnd' (isChain_runLetter htr hcov (v₁ :: path) y hc'')
      simp only [List.length_cons] at this
      omega
    obtain ⟨ls, hls, -, -⟩ := degWalk_path (JoinAdjD Cat K r) (fun a b h => by
        obtain ⟨φ, h⟩ := h; exact ⟨φ, h.symm⟩) (fun a b s h => walkNbrs_adj h)
      (fun x y₁ y₂ y₃ h₁ h₂ h₃ => joinAdjD_deg htr hcov x y₁ y₂ y₃ h₁ h₂ h₃) (stopAt x₁) [] path y v₁ x₁ fuel
      hnd' (fun h => hyp (List.mem_cons_of_mem _ (List.mem_of_mem_take h))) (joinAdjD_of_stepAdj hadj) hlc hlast'
      hsil hstop hfu
    rw [List.findSome?_isSome_iff]
    exact ⟨(v₁, pre), hpre, by simp [hls]⟩
  unfold hidWalk
  rw [List.findSome?_isSome_iff]
  exact ⟨(y, w), hw, key⟩

end Complete

end SymPlGH.Paper.Section14Record

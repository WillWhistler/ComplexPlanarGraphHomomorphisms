module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandChainValues
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpanNbrs
public import SymPlGH.Paper.Section14RecordPlusRunsChainWalk

/-!
# The search for the start of a letter of an expression with share steps (Section 14.10, Lemma 14.47;
Lemma 14.37)

The neighbours of a letter of an expression (`shareNbrs`): along a band, across a crossing of a table that passes the
letter (by a test `pass`), through a reader, and by a share step to a letter carrying a turn coordinate that it
carries, both read unsummed. The search from a letter (`startWalk`) walks along the neighbours until it reaches a letter
of a reader of a text variable, first without share steps, then from the letters sharing a coordinate with it. What
the search returns is a chain of letters with share steps from the start that it reaches to the letter
(`startWalk_sound`), labelled by the variable of the start (`walkStartVar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-! ## The neighbours -/

/-- **The neighbours of a letter inside its leaf**, with the steps to them: across a crossing of a table that passes
the letter, both ways; through a reader, both ways. -/
def leafNbrsS (x : ℕ × ℕ) : CExpr R₀.signature → List ((ℕ × ℕ) × (Option FlowStep × Bool))
  | .table l s t =>
      (if (portWordAt ws s).length ≤ x.2 ∧ x.2 < (portWordAt ws s).length + (portWordAt ws t).length ∧
          pass l s t (x.2 - (portWordAt ws s).length) = true then
        [((x.1, tableCont ws s (portWordAt ws s).length (x.2 - (portWordAt ws s).length)),
          (some (FlowStep.cross x.1 (x.2 - (portWordAt ws s).length)), false))] else []) ++
      ((List.range (portWordAt ws t).length).filter fun j =>
          pass l s t j && tableCont ws s (portWordAt ws s).length j == x.2).map fun j =>
        ((x.1, (portWordAt ws s).length + j), (some (FlowStep.cross x.1 j), true))
  | .read _ => if x.2 = 1 then [((x.1, 0), (some (FlowStep.read x.1), true))]
      else if x.2 = 0 then [((x.1, 1), (some (FlowStep.read x.1), false))] else []
  | _ => []

/-- **A letter read unsummed**, as a test. -/
def runLetterUB (c : CExpr R₀.signature) (x : ℕ × ℕ) : Bool :=
  (leavesFrom c 0).any (fun e => (List.range (outLettersC X ws e.2).length).any fun k =>
      ((runTgt ws e.2 e.1).getD k letDflt).1 == x && ((outLettersC X ws e.2)[k]?.map fun a => !sm a).getD false) ||
    (leavesFrom c 0).any (fun e => (List.range (inLettersC X ws e.2).length).any fun k =>
      ((runSrc ws e.2 e.1).getD k letDflt).1 == x && ((inLettersC X ws e.2)[k]?.map fun a => !sm a).getD false)

/-- **The letters sharing a turn coordinate with a letter**, both read unsummed. -/
def sharePartners (c : CExpr R₀.signature) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  if runLetterUB X ws sm c x then
    ((turnLetters X ws letterCup tabTurns c 0 0).filter fun p => p.1 == x).flatMap fun p =>
      (((turnLetters X ws letterCup tabTurns c 0 0).filter fun q => q.2 == p.2 && runLetterUB X ws sm c q.1).map
        Prod.fst)
  else []

/-- **The neighbours of a letter without share steps**: along a band, and inside its leaf. -/
def flowNbrsS (c : CExpr R₀.signature) (x : ℕ × ℕ) : List ((ℕ × ℕ) × (Option FlowStep × Bool)) :=
  ((bandNbrs ws c 0 0 x).map fun e => (e.1, (some (FlowStep.band e.2.1 e.2.2.1), e.2.2.2))) ++
    (((leavesFrom c 0).find? fun e => e.1 == x.1).map fun e => leafNbrsS ws pass x e.2).getD []

/-- **The stopping test at a letter of a reader of a text variable.** -/
def varStop (c : CExpr R₀.signature) (x : ℕ × ℕ) : Option (List ((ℕ × ℕ) × (Option FlowStep × Bool))) :=
  if (varLetters c 0 0).any (fun p => p.1 == x) then some [] else none

/-- **The fuel of the search**: the number of letters of the leaves, and two. -/
def walkFuel (c : CExpr R₀.signature) : ℕ :=
  ((leavesFrom c 0).map fun e => (inLettersC X ws e.2).length + (outLettersC X ws e.2).length).sum + 2

/-- **The walk from a letter to a start along the flow**, recording the letters reached with the steps. -/
def flowWalk (c : CExpr R₀.signature) (x : ℕ × ℕ) : Option (List ((ℕ × ℕ) × (Option FlowStep × Bool))) :=
  degWalk (fun z => (flowNbrsS ws pass c z).map fun e => (e.1, e)) (varStop c) (walkFuel X ws c) x x

/-- **The search for the start of a letter**: the walk along the flow, or else a share step to a letter sharing a turn
coordinate with it and the walk from there. -/
def startWalk (c : CExpr R₀.signature) (x : ℕ × ℕ) : Option (List ((ℕ × ℕ) × (Option FlowStep × Bool))) :=
  (flowWalk X ws pass c x).orElse fun _ =>
    (sharePartners X ws sm letterCup tabTurns c x).findSome? fun z =>
      (flowWalk X ws pass c z).map fun ls => (z, (none, true)) :: ls

/-- **The start reached by a walk** from `x`: its last letter. -/
def walkEnd (x : ℕ × ℕ) (ls : List ((ℕ × ℕ) × (Option FlowStep × Bool))) : ℕ × ℕ := (ls.getLast?.map Prod.fst).getD x

/-- **The variable of the start reached by a walk.** -/
def walkStartVar (c : CExpr R₀.signature) (x : ℕ × ℕ) (ls : List ((ℕ × ℕ) × (Option FlowStep × Bool))) : ℕ :=
  (((varLetters c 0 0).find? fun p => p.1 == walkEnd x ls).map Prod.snd).getD 0

/-- **The steps of a chain taken backwards**: in the reverse order, each step of the flow in the other direction. -/
def revStepsS (s : List (Option FlowStep × Bool)) : List (Option FlowStep × Bool) :=
  (s.map fun st => (st.1, !st.2)).reverse

/-- **The chain from the start reached by a walk to the letter.** -/
def walkChain (ls : List ((ℕ × ℕ) × (Option FlowStep × Bool))) : List (Option FlowStep × Bool) :=
  revStepsS (ls.map Prod.snd)

/-! ## Soundness -/

/-- **A listed step**: a step of the flow forwards or backwards, or a share step. -/
def StepS (c : CExpr R₀.signature) (x y : ℕ × ℕ) : Option FlowStep × Bool → Prop
  | (some st, true) => StepJoins ws (fun l s t j => pass l s t j = true) c st x y
  | (some st, false) => StepJoins ws (fun l s t j => pass l s t j = true) c st y x
  | (none, _) => ShareJoins sm X ws letterCup tabTurns c x y

theorem leafNbrsS_sound {c : CExpr R₀.signature} {x y : ℕ × ℕ} {st : Option FlowStep × Bool} {e : ℕ × CExpr R₀.signature}
    (he : e ∈ leavesFrom c 0) (hex : e.1 = x.1) (h : (y, st) ∈ leafNbrsS ws pass x e.2) :
    StepS X ws sm letterCup pass tabTurns c x y st := by
  obtain ⟨o, d⟩ := e
  simp only at hex
  subst hex
  obtain ⟨x1, x2⟩ := x
  cases d with
  | table l s t =>
      simp only [leafNbrsS, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
        beq_iff_eq] at h
      rcases h with h | ⟨j, ⟨hj, hp, hc⟩, he'⟩
      · split at h
        · rename_i hc
          simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h1, h2, h3⟩ := hc
          exact ⟨l, s, t, he, by omega, h3, rfl, by congr 1; omega⟩
        · simp at h
      · simp only [Prod.mk.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        exact ⟨l, s, t, he, hj, hp, by rw [hc], rfl⟩
  | read a =>
      simp only [leafNbrsS] at h
      split_ifs at h with h1 h0
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst h1
        exact ⟨⟨a, Or.inl he⟩, rfl, rfl⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst h0
        exact ⟨⟨a, Or.inl he⟩, rfl, rfl⟩
      · simp at h
  | _ => simp [leafNbrsS] at h

theorem flowNbrsS_sound {c : CExpr R₀.signature} {x y : ℕ × ℕ} {st : Option FlowStep × Bool}
    (h : (y, st) ∈ flowNbrsS ws pass c x) : StepS X ws sm letterCup pass tabTurns c x y st := by
  simp only [flowNbrsS, List.mem_append, List.mem_map] at h
  rcases h with ⟨⟨y', i, k, d⟩, he, hst⟩ | h
  · simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨-, Tl, Sr, hi, hd⟩ := bandNbrs_sound ws c 0 0 x y' i k d he
    rw [Nat.sub_zero] at hi
    cases d with
    | true => exact ⟨Tl, Sr, hi, hd.1, hd.2⟩
    | false => exact ⟨Tl, Sr, hi, hd.1, hd.2⟩
  · cases hf : (leavesFrom c 0).find? (fun e => e.1 == x.1) with
    | none => rw [hf] at h; simp at h
    | some e =>
        rw [hf] at h
        simp only [Option.map_some, Option.getD_some] at h
        obtain ⟨he, hex⟩ := find?_leaf hf
        exact leafNbrsS_sound X ws sm letterCup pass tabTurns he hex h

theorem runLetterUB_sound {c : CExpr R₀.signature} {x : ℕ × ℕ} (h : runLetterUB X ws sm c x = true) :
    RunLetterU sm X ws c x := by
  simp only [runLetterUB, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, he, k, hk, hx, hs⟩ | ⟨e, he, k, hk, hx, hs⟩
  · refine Or.inl ⟨e, he, k, hk, hx, ?_⟩
    rw [List.getElem?_eq_getElem hk] at hs
    simpa using hs
  · refine Or.inr ⟨e, he, k, hk, hx, ?_⟩
    rw [List.getElem?_eq_getElem hk] at hs
    simpa using hs

theorem sharePartners_sound {c : CExpr R₀.signature} {x z : ℕ × ℕ}
    (h : z ∈ sharePartners X ws sm letterCup tabTurns c x) : ShareJoins sm X ws letterCup tabTurns c x z := by
  unfold sharePartners at h
  split_ifs at h with hx
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_map, beq_iff_eq, Bool.and_eq_true] at h
    obtain ⟨p, ⟨hp, hpx⟩, q, ⟨hq, hqp, hqu⟩, rfl⟩ := h
    refine ⟨p.2, ?_, ?_, runLetterUB_sound X ws sm hx, runLetterUB_sound X ws sm hqu⟩
    · rw [← hpx]; exact hp
    · rw [← hqp]; exact hq
  · simp at h

theorem shareJoins_symm {c : CExpr R₀.signature} {x z : ℕ × ℕ} (h : ShareJoins sm X ws letterCup tabTurns c x z) :
    ShareJoins sm X ws letterCup tabTurns c z x := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h
  exact ⟨k, h2, h1, h4, h3⟩

/-- **A chain of listed steps from `x` to `y` is a chain of letters with share steps.** -/
theorem letterChainS_of_steps {c : CExpr R₀.signature} :
    ∀ (ls : List ((ℕ × ℕ) × (Option FlowStep × Bool))) (x y : ℕ × ℕ),
      ListedChain (fun z => (flowNbrsS ws pass c z).map fun e => (e.1, e)) x ls y →
      LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c x (ls.map Prod.snd) y ∧
        walkEnd x ls = y
  | [], x, y, h => by
      have e : x = y := h
      subst e
      exact ⟨rfl, by simp [walkEnd]⟩
  | e :: ls, x, y, h => by
      obtain ⟨z, hz, hr⟩ := h
      simp only [List.mem_map] at hz
      obtain ⟨e', he', he''⟩ := hz
      simp only [Prod.mk.injEq] at he''
      obtain ⟨rfl, rfl⟩ := he''
      obtain ⟨ih1, ih2⟩ := letterChainS_of_steps ls e'.1 y hr
      have hs := flowNbrsS_sound X ws sm letterCup pass tabTurns (x := x) (y := e'.1) (st := e'.2)
        (by simpa using he')
      refine ⟨?_, ?_⟩
      · obtain ⟨y', st, b⟩ := e'
        simp only [List.map_cons]
        rcases st with _ | st
        · exact ⟨y', hs, ih1⟩
        · cases b
          · exact ⟨y', hs, ih1⟩
          · exact ⟨y', hs, ih1⟩
      · rw [← ih2]
        unfold walkEnd
        cases ls with
        | nil => simp
        | cons e₂ ls =>
            rw [List.getLast?_cons_cons]
            cases h' : (e₂ :: ls).getLast? with
            | none => simp at h'
            | some w => rfl

theorem letterChainS_rev {c : CExpr R₀.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} :
    ∀ (s : List (Option FlowStep × Bool)) (x y : ℕ × ℕ),
      LetterChainS sm X ws letterCup passes tabTurns c x s y →
      LetterChainS sm X ws letterCup passes tabTurns c y (revStepsS s) x
  | [], x, y, h => by
      have e : x = y := h
      subst e
      rfl
  | (st, b) :: rest, x, y, h => by
      have hrev : revStepsS ((st, b) :: rest) = revStepsS rest ++ [(st, !b)] := by
        simp [revStepsS]
      rw [hrev]
      rcases st with _ | st
      · obtain ⟨z, hz, hr⟩ := h
        exact letterChainS_append sm X ws letterCup passes tabTurns c _ _ y z x
          (letterChainS_rev rest z y hr) ⟨x, shareJoins_symm X ws sm letterCup tabTurns hz, rfl⟩
      · cases b
        · obtain ⟨z, hz, hr⟩ := h
          exact letterChainS_append sm X ws letterCup passes tabTurns c _ _ y z x
            (letterChainS_rev rest z y hr) ⟨x, hz, rfl⟩
        · obtain ⟨z, hz, hr⟩ := h
          exact letterChainS_append sm X ws letterCup passes tabTurns c _ _ y z x
            (letterChainS_rev rest z y hr) ⟨x, hz, rfl⟩

theorem flowWalk_sound {c : CExpr R₀.signature} {x : ℕ × ℕ} {ls : List ((ℕ × ℕ) × (Option FlowStep × Bool))}
    (h : flowWalk X ws pass c x = some ls) :
    LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c x (ls.map Prod.snd) (walkEnd x ls) ∧
      ∃ v, (walkEnd x ls, v) ∈ varLetters c 0 0 := by
  obtain ⟨ls₁, v, tail, hls, hc, hv⟩ := degWalk_sound _ _ _ _ _ h
  unfold varStop at hv
  split_ifs at hv with hvar
  simp only [Option.some.injEq] at hv
  subst hv
  rw [List.append_nil] at hls
  subst hls
  obtain ⟨h1, h2⟩ := letterChainS_of_steps X ws sm letterCup pass tabTurns _ x v hc
  rw [h2]
  refine ⟨h1, ?_⟩
  simp only [List.any_eq_true, beq_iff_eq] at hvar
  obtain ⟨p, hp, rfl⟩ := hvar
  exact ⟨p.2, hp⟩

/-- **What the search returns is a chain from a start to the letter** (Lemma 14.47): the letter `v` it reaches
carries the variable `walkStartVar`, and the steps `walkChain` taken from `v` reach the letter. -/
theorem startWalk_sound {c : CExpr R₀.signature} {x : ℕ × ℕ} {ls : List ((ℕ × ℕ) × (Option FlowStep × Bool))}
    (h : startWalk X ws sm letterCup pass tabTurns c x = some ls) :
    (walkEnd x ls, walkStartVar c x ls) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c (walkEnd x ls) (walkChain ls) x := by
  have key : LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c x (ls.map Prod.snd)
      (walkEnd x ls) ∧ ∃ v, (walkEnd x ls, v) ∈ varLetters c 0 0 := by
    unfold startWalk at h
    cases hf : flowWalk X ws pass c x with
    | some ls' =>
        rw [hf] at h
        simp only [Option.orElse_some, Option.some.injEq] at h
        subst h
        exact flowWalk_sound X ws sm letterCup pass tabTurns hf
    | none =>
        rw [hf] at h
        simp only [Option.orElse_none] at h
        obtain ⟨z, hz, hzs⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨ls', hls', rfl⟩ := Option.map_eq_some_iff.mp hzs
        obtain ⟨h1, h2⟩ := flowWalk_sound X ws sm letterCup pass tabTurns hls'
        have hend : walkEnd x ((z, (none, true)) :: ls') = walkEnd z ls' := by
          unfold walkEnd
          cases ls' with
          | nil => simp
          | cons e ls' =>
            rw [List.getLast?_cons_cons]
            cases h' : (e :: ls').getLast? with
            | none => simp at h'
            | some w => rfl
        rw [hend]
        exact ⟨⟨z, sharePartners_sound X ws sm letterCup tabTurns hz, h1⟩, h2⟩
  obtain ⟨hch, v, hv⟩ := key
  refine ⟨?_, letterChainS_rev X ws sm letterCup tabTurns _ x _ hch⟩
  unfold walkStartVar
  cases hf : (varLetters c 0 0).find? (fun p => p.1 == walkEnd x ls) with
  | none =>
      have := List.find?_eq_none.mp hf _ hv
      simp at this
  | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hp1 : p.1 = walkEnd x ls := by simpa using List.find?_some hf
      simp only [Option.map_some, Option.getD_some]
      rw [← hp1]
      exact hp

end SymPlGH.Paper.Section14Record

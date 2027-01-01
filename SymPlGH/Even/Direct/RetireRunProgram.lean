module

public import SymPlGH.Even.Direct.RetireStepDispatch

/-!
# The retirement of a move, as a program

Lemmas 14.22 and 14.34: the retirement after a move
repeats the retirement step at most as often as the drawing has nodes, stopping when no detached COPY node is left
(`ReplayTable.retireAll`). As a program it is a bounded fold over the nodes of the drawing, used as fuel, whose state is
the replay state and whether the run has stopped (`retireRunProgram`); where every state of the run fits the cap of the
fold, the fold computes the retirement (`retireRunP_run`). The retirement of the design (`retireProgram`) runs it on the
program of the direct state and keeps the ledger.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (optCaseE optCaseE_run boundedFold boundedFold_run)
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The state of the retirement run: the replay state and whether the run has stopped. -/
abbrev RunSt := MacroState × Bool
/-- The bit encoding of the retirement run state. -/
abbrev runStB : BitEncoding RunSt := prodBitEncoding macroStateBits BB

/-- **One entry of the retirement run**: a retirement step, unless the run has stopped; the run stops at the first
state with no step. -/
def runClientProgram (C : CoreLabels) (R : RetireTabs) (A : Bool → RayTabs) :
    Program (RunSt × MacroVertex) RunSt (prodBitEncoding runStB VB) runStB :=
  let st : Program (RunSt × MacroVertex) RunSt (prodBitEncoding runStB VB) runStB := projectFirst runStB VB
  let s : Program (RunSt × MacroVertex) MacroState (prodBitEncoding runStB VB) macroStateBits :=
    (projectFirst macroStateBits BB).comp st
  let done : Program (RunSt × MacroVertex) Bool (prodBitEncoding runStB VB) BB :=
    (projectSecond macroStateBits BB).comp st
  ifProgram done st (optCaseE ((retireStepProgram C R A).comp s)
    ((projectFirst macroStateBits (prodBitEncoding runStB VB)).fanout (constant _ BB false))
    (s.fanout (constant _ BB true)))

/-- The retirement run on the client: a step unless stopped. -/
def runStep {K : Type} [Field K] [StarRing K] [DecidableEq K] (T : ReplayTable K) (X : T.FoldedExtraction)
    (I : ∀ b, T.IslandCompletion X b) (x : RunSt) : RunSt :=
  if x.2 then x else
    match T.retireStep X I x.1 with
    | some s' => (s', false)
    | none => (x.1, true)

/-- The cap of the fold: its constant and its exponent. -/
structure RunCap where
  c : ℕ
  e : ℕ

/-- **The retirement run**: the bounded fold of the client over the nodes of the drawing. -/
def retireRunProgram (C : CoreLabels) (R : RetireTabs) (A : Bool → RayTabs) (cap : RunCap) :
    Program MacroState MacroState macroStateBits macroStateBits :=
  (projectFirst macroStateBits BB).comp ((boundedFold runStB VB (runClientProgram C R A) default cap.c cap.e).comp
    (((Program.identity macroStateBits).fanout (constant _ BB false)).fanout sNodes))

/-- **The retirement of the design**: the retirement run on the program of the direct state, the ledger kept. -/
def retireProgram {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (C : CoreLabels) (R : RetireTabs)
    (A : Bool → RayTabs) (cap : RunCap) :
    Program (DirectState MacroState G k × FieldedCheckerboardStep) (DirectState MacroState G k)
      (prodBitEncoding (directStateBits macroStateBits G k) fieldedCheckerboardStepBits)
      (directStateBits macroStateBits G k) :=
  let ds : Program (DirectState MacroState G k × FieldedCheckerboardStep) (DirectState MacroState G k)
      (prodBitEncoding (directStateBits macroStateBits G k) fieldedCheckerboardStepBits)
      (directStateBits macroStateBits G k) := projectFirst _ _
  ((retireRunProgram C R A cap).comp ((projectFirst macroStateBits _).comp ds)).fanout ((projectSecond _ _).comp ds)

variable {K : Type} [Field K] [StarRing K] [DecidableEq K] (T : ReplayTable K)

/-- A stopped run stays. -/
theorem runStep_done (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (s : MacroState) :
    ∀ n : ℕ, (runStep T X I)^[n] (s,true) = (s,true)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact runStep_done X I s n

/-- **The run of the client is the retirement run**, until it stops. -/
theorem runStep_iterate (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) :
    ∀ (n : ℕ) (s : MacroState), ((runStep T X I)^[n] (s,false)).1 = T.retireRun X I n s
  | 0, s => rfl
  | n + 1, s => by
      rw [Function.iterate_succ_apply]
      unfold ReplayTable.retireRun
      cases h : T.retireStep X I s with
      | none =>
          have e : runStep T X I (s,false) = (s,true) := by simp [runStep, h]
          rw [e, runStep_done T X I s n]
      | some s' =>
          have e : runStep T X I (s,false) = (s',false) := by simp [runStep, h]
          rw [e]
          exact runStep_iterate X I n s'

/-- Folding the run step over a list iterates it as often as the list is long. -/
theorem foldl_runStep (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) {α : Type} :
    ∀ (l : List α) (x : RunSt), l.foldl (fun y _ => runStep T X I y) x = (runStep T X I)^[l.length] x
  | [], _ => rfl
  | _ :: l, x => by
      rw [List.foldl_cons, foldl_runStep X I l, List.length_cons, Function.iterate_succ_apply]

/-- **The client computes a step of the run** on every state of the run whose step the program computes. -/
theorem runClientProgram_run (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (A : Bool → RayTabs)
    (x : RunSt) (v : MacroVertex)
    (step : x.2 = false → (retireStepProgram (ofTable T) (retireTabsOf T X I) A).run x.1 = T.retireStep X I x.1) :
    (runClientProgram (ofTable T) (retireTabsOf T X I) A).run (x,v) = runStep T X I x := by
  obtain ⟨s,done⟩ := x
  cases done
  · simp only [runClientProgram, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, Bool.false_eq_true,
      ↓reduceIte]
    rw [optCaseE_run]
    simp only [Program.comp_run, projectFirst_run]
    rw [step rfl]
    unfold runStep
    cases T.retireStep X I s <;> rfl
  · simp [runClientProgram, ifProgram_run, runStep]

/-- The fold of the client is the run, where the step program computes every step of the run. -/
theorem foldl_runClientP (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (A : Bool → RayTabs) :
    ∀ (l : List MacroVertex) (x : RunSt), (∀ n < l.length, ((runStep T X I)^[n] x).2 = false →
      (retireStepProgram (ofTable T) (retireTabsOf T X I) A).run ((runStep T X I)^[n] x).1 =
        T.retireStep X I ((runStep T X I)^[n] x).1) →
      l.foldl (fun y v => (runClientProgram (ofTable T) (retireTabsOf T X I) A).run (y,v)) x = (runStep T X I)^[l.length] x
  | [], _, _ => rfl
  | v :: l, x, step => by
      rw [List.foldl_cons, runClientProgram_run T X I A x v (step 0 (Nat.succ_pos _)), List.length_cons,
        Function.iterate_succ_apply]
      refine foldl_runClientP X I A l (runStep T X I x) fun n hn => ?_
      rw [← Function.iterate_succ_apply]
      exact step (n + 1) (Nat.succ_lt_succ hn)

/-- **The retirement run computes the retirement** (for Lemma 14.13) on a state along whose run the step program
computes every step and every state fits the cap of the fold. -/
theorem retireRunP_run (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (A : Bool → RayTabs) (cap : RunCap)
    (s : MacroState)
    (step : ∀ n < s.1.2.2.length, ((runStep T X I)^[n] (s,false)).2 = false →
      (retireStepProgram (ofTable T) (retireTabsOf T X I) A).run ((runStep T X I)^[n] (s,false)).1 =
        T.retireStep X I ((runStep T X I)^[n] (s,false)).1)
    (fits : ∀ n ≤ s.1.2.2.length, runStB.size ((runStep T X I)^[n] (s,false)) ≤
      cap.c * ((prodBitEncoding runStB (listBitEncoding VB)).size ((s,false), s.1.2.2) + 1) ^ cap.e) :
    (retireRunProgram (ofTable T) (retireTabsOf T X I) A cap).run s = T.retireAll X I s := by
  have hbound : ∀ consumed remaining, s.1.2.2 = consumed ++ remaining →
      runStB.size (stateAfter (runClientProgram (ofTable T) (retireTabsOf T X I) A).run (s,false) consumed) ≤
        cap.c * ((prodBitEncoding runStB (listBitEncoding VB)).size ((s,false), s.1.2.2) + 1) ^ cap.e := by
    intro consumed remaining e
    have hlen : consumed.length ≤ s.1.2.2.length := by rw [e, List.length_append]; omega
    unfold stateAfter
    rw [foldl_runClientP T X I A consumed (s,false) fun n hn => step n (by omega)]
    exact fits _ hlen
  simp only [retireRunProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, sNodes_run]
  rw [boundedFold_run _ _ _ _ _ _ _ _ hbound, foldl_runClientP T X I A _ _ step, projectFirst_run,
    runStep_iterate]
  rfl

/-! ## The steps of the run on a state that writes the live map -/

section Shapes

variable {T} {entrance : MacroState} {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}

omit [DecidableEq K] in
/-- **The tree at a detached COPY node with legs is good** (for Lemma 14.13): the node is the COPY
node of a detached vertex,
and the tree read there is the root tree of its grafts. -/
theorem shape_good_at_detached {s : MacroState} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M s hostIn legs detached physical old) (col : M.Coloured)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {u : MacroVertex}
    (hu : s.1.2.2.find? (T.isDetachedCopy s.1.2.2) = some u) (hne : u.2 ≠ []) :
    (T.readTree s.1.2.2 u).Good T (macroWord s.1) := by
  obtain ⟨root,stem,fringe,items,grafts,rf,D⟩ := shape.physicalClause
  have uIn := List.mem_of_find?_eq_some hu
  have hd : T.isDetachedCopy s.1.2.2 u = true := List.find?_some hu
  obtain ⟨ls,hls,rfl⟩ := List.mem_map.mp ((D.isDetachedCopy_iff shape col apart uIn).mp hd)
  have ne : ls ≠ [] := by
    rintro rfl
    exact hne rfl
  rw [D.readTree_eq shape apart hls]
  exact (D.ofGrafts_good shape hls ne).1

/-- **Every state of the retirement run writes the live map** (for Lemma 14.13): each step deletes a
bare COPY node or retires a
root tree, keeping a shape. -/
theorem retireRun_shape_any {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) (col : M.Coloured) :
    ∀ (k : ℕ) (detached : List (List ℕ)) (s : MacroState) (physical old : List MacroVertex),
      Shape T entrance M s hostIn legs detached physical old →
      ∃ detached' physical' old', Shape T entrance M (T.retireRun X I k s) hostIn legs detached' physical' old'
  | 0, detached, _, physical, old, shape => ⟨detached,physical,old,shape⟩
  | k + 1, detached, s, physical, old, shape => by
      rcases ReplayTable.retireStep_spec ι hι I cand apart col shape with
        ⟨rfl,step⟩ | ⟨hnil,step⟩ | ⟨t,ω,ℓ,tLegs,hℓ,good,sub,hω,range,step⟩
      · refine ⟨[],physical,old,?_⟩
        simp only [ReplayTable.retireRun,step]
        exact shape
      · obtain ⟨shape',-⟩ := T.deleteBare_shape entrance M s hostIn legs detached physical old shape hnil
        simp only [ReplayTable.retireRun,step]
        exact retireRun_shape_any ι hι I cand cubes apart col k _ _ _ _ shape'
      · obtain ⟨shape',-⟩ := T.retireState_shape entrance M s hostIn legs detached physical old shape t (I _)
          cubes tLegs good sub hℓ hω range
        simp only [ReplayTable.retireRun,step]
        exact retireRun_shape_any ι hι I cand cubes apart col k _ _ _ _ shape'

/-- **The step program computes every step of the run** of a state that writes the live map, the vacua chosen by the
ray tables of the two shores. -/
theorem retireRunProgram_step {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) (col : M.Coloured)
    {Act : Bool → Set (GramMsg T.q K)} (F : ∀ b, T.RayFamily b (Act b)) (typeWord : Bool → ℕ → Word)
    (offType : ∀ b, ∀ dec ∈ T.decoders b, ∀ Z : Word, Z ≠ typeWord b dec → T.decoderRay b dec Z = none)
    {s : MacroState} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M s hostIn legs detached physical old) (n : ℕ) :
    (retireStepProgram (ofTable T) (retireTabsOf T X I) fun b => (F b).rayTabs I (typeWord b)).run
        ((runStep T X I)^[n] (s,false)).1 = T.retireStep X I ((runStep T X I)^[n] (s,false)).1 := by
  rw [runStep_iterate]
  obtain ⟨d',p',o',shape'⟩ := retireRun_shape_any ι hι I cand cubes apart col n detached s physical old shape
  exact retireStepP_run T X I F typeWord offType _ fun u hu hne => shape_good_at_detached shape' col apart hu hne

end Shapes

end SymPlGH.Record.Direct.CoreProg

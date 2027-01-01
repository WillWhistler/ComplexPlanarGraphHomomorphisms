module

public import SymPlGH.Even.Direct.RetireRead
public import SymPlGH.Even.Direct.Core.CoreIslandWords
public import SymPlGH.Even.Direct.Core.CoreRayProgram
public import SymPlGH.Even.Direct.Core.CoreOps
public import SymPlGH.Even.Direct.Core.CoreSound

/-!
# The reading of a detached tree, as a program

Lemmas 14.22, 14.23 and 14.34: the
retirement reads the first detached COPY node of the drawing and the tree of the grafts at its legs. The chain of strips
from a leg is a walk with one step per node (`ReplayTable.chainStep`, `ReplayTable.followChain_eq_foldl`); every node
and number of its states is one of the drawing or of its start, so the bounded fold computes it on every input
(`CoreProg.followChainProgram_run`). The graft at a leg, the test of a detached COPY node, the first detached COPY node and
the tree read at it follow (`CoreProg.readGraftProgram_run`, `CoreProg.isDetachedCopyProgram_run`, `CoreProg.findDetachedProgram_run`,
`CoreProg.readTreeProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The walk along a chain, step by step -/

section Spec

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The state of the walk along a chain of strips: the node left and the ribbon crossed, the links passed, the end node
met and whether the walk has stopped. -/
abbrev ChainState := (MacroVertex × ℕ) × (List StripLink × (Option MacroVertex × Bool))

/-- **One step of the walk along a chain of strips** (Section 14): across the current ribbon, a strip of either shore
entered at a leg gives its link and the walk goes on at its other leg; another node ends the walk. -/
def ReplayTable.chainStep (V : List MacroVertex) (st : ChainState) : ChainState :=
  if st.2.2.2 then st else
  match acrossRibbon V st.1.1 st.1.2 with
  | none => (st.1,(st.2.1,(none,true)))
  | some w =>
    if w.1 = .inl (T.strip false) ∨ w.1 = .inl (T.strip true) then
      match stripLinkAt st.1.2 w.2 with
      | some l => ((w,l.2.2.1),(st.2.1 ++ [l],(none,false)))
      | none => (st.1,(st.2.1,(none,true)))
    else (st.1,(st.2.1,(some w,true)))

/-- Iterating the chain step on a stopped state leaves it unchanged. -/
theorem ReplayTable.chainStep_stopped (V : List MacroVertex) {st : ChainState} (h : st.2.2.2 = true) (n : ℕ) :
    (T.chainStep V)^[n] st = st := by
  have fix : T.chainStep V st = st := by simp [ReplayTable.chainStep, h]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, fix, ih]

/-- **The walk along a chain computes the chain** (Section 14): after `n` steps from a node and a
ribbon, the links passed
are those of the chain read with at most `n` strips, and the end node met is its end. -/
theorem ReplayTable.chainStep_iterate (V : List MacroVertex) (n : ℕ) :
    ∀ (u : MacroVertex) (x : ℕ) (acc : List StripLink),
      ((T.chainStep V)^[n] ((u,x),(acc,(none,false)))).2.1 = acc ++ (T.followChain V n u x).1 ∧
        ((T.chainStep V)^[n] ((u,x),(acc,(none,false)))).2.2.1 = (T.followChain V n u x).2 := by
  induction n with
  | zero => intro u x acc; simp [ReplayTable.followChain]
  | succ n ih =>
    intro u x acc
    rw [Function.iterate_succ_apply]
    cases ha : acrossRibbon V u x with
    | none =>
        have hs : T.chainStep V ((u,x),(acc,(none,false))) = ((u,x),(acc,(none,true))) := by
          simp [ReplayTable.chainStep, ha]
        rw [hs, T.chainStep_stopped V rfl]
        simp [ReplayTable.followChain, ha]
    | some w =>
        by_cases hw : w.1 = .inl (T.strip false) ∨ w.1 = .inl (T.strip true)
        · cases hl : stripLinkAt x w.2 with
          | none =>
              have hs : T.chainStep V ((u,x),(acc,(none,false))) = ((u,x),(acc,(none,true))) := by
                simp [ReplayTable.chainStep, ha, hw, hl]
              rw [hs, T.chainStep_stopped V rfl]
              simp [ReplayTable.followChain, ha, hw, hl]
          | some l =>
              have hs : T.chainStep V ((u,x),(acc,(none,false))) = ((w,l.2.2.1),(acc ++ [l],(none,false))) := by
                simp [ReplayTable.chainStep, ha, hw, hl]
              rw [hs]
              obtain ⟨h1,h2⟩ := ih w l.2.2.1 (acc ++ [l])
              rw [h1, h2]
              simp [ReplayTable.followChain, ha, hw, hl]
        · have hs : T.chainStep V ((u,x),(acc,(none,false))) = ((u,x),(acc,(some w,true))) := by
            simp [ReplayTable.chainStep, ha, hw]
          rw [hs, T.chainStep_stopped V rfl]
          simp [ReplayTable.followChain, ha, hw]

/-- Folding a step that ignores the entries iterates it as often as the list is long. -/
theorem foldl_ignore_iterate {α β : Type} (f : α → α) : ∀ (l : List β) (a : α),
    l.foldl (fun x _ => f x) a = f^[l.length] a
  | [], _ => rfl
  | _ :: l, a => by
      rw [List.foldl_cons, foldl_ignore_iterate f l (f a), List.length_cons, Function.iterate_succ_apply]

/-- **The chain read at a leg is the walk with one step per node.** -/
theorem ReplayTable.followChain_eq_foldl (V : List MacroVertex) (u : MacroVertex) (x : ℕ) :
    T.followChain V V.length u x =
      ((V.foldl (fun st _ => T.chainStep V st) ((u,x),([],(none,false)))).2.1,
        (V.foldl (fun st _ => T.chainStep V st) ((u,x),([],(none,false)))).2.2.1) := by
  rw [foldl_ignore_iterate]
  obtain ⟨h1,h2⟩ := T.chainStep_iterate V V.length u x []
  rw [h1, h2, List.nil_append]

end Spec

/-! ## The programs -/

namespace CoreProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run notP notP_run consP consP_run
  singleProgram singleProgram_run appP appP_run optCaseE optCaseE_run boundedFold boundedFold_run)

/-- The tables a reading of a detached tree uses besides the labels of the corners, COPY and the strips: the decoders
of both shores. -/
structure ReadTabs where
  decF : List ℕ
  decT : List ℕ

/-- The decoders of a replay table. -/
def readTabsOf {K : Type} [Field K] [StarRing K] (T : ReplayTable K) : ReadTabs := ⟨T.decoders false, T.decoders true⟩

/-- The encoding of the state of the walk along a chain. -/
abbrev chainSB : BitEncoding ChainState :=
  prodBitEncoding (prodBitEncoding VB NB) (prodBitEncoding linksB (prodBitEncoding (optionBitEncoding VB) BB))

/-- The input of the step of the walk along a chain: the nodes of the drawing and the state. -/
abbrev CIB : BitEncoding (List MacroVertex × ChainState) := prodBitEncoding VsB chainSB

section Chain

variable {I : Type} {eI : BitEncoding I}

/-- A state of the walk along a chain from its fields. -/
def mkCP (u : Program I MacroVertex eI VB) (x : Program I ℕ eI NB) (acc : Program I (List StripLink) eI linksB)
    (e : Program I (Option MacroVertex) eI (optionBitEncoding VB)) (done : Program I Bool eI BB) :
    Program I ChainState eI chainSB :=
  (u.fanout x).fanout (acc.fanout (e.fanout done))

/-- Running the program `mkCP u x acc e done` on `i` returns `((u.run i, x.run i), (acc.run i,
(e.run i, done.run i)))`. -/
@[simp] theorem mkCP_run (u : Program I MacroVertex eI VB) (x : Program I ℕ eI NB)
    (acc : Program I (List StripLink) eI linksB) (e : Program I (Option MacroVertex) eI (optionBitEncoding VB))
    (done : Program I Bool eI BB) (i : I) :
    (mkCP u x acc e done).run i = ((u.run i, x.run i), (acc.run i, (e.run i, done.run i))) := rfl

end Chain

/-- The node left by the walk. -/
def cU : Program (List MacroVertex × ChainState) MacroVertex CIB VB :=
  (projectFirst VB NB).comp ((projectFirst _ _).comp (projectSecond VsB chainSB))
/-- The ribbon crossed by the walk. -/
def cX : Program (List MacroVertex × ChainState) ℕ CIB NB :=
  (projectSecond VB NB).comp ((projectFirst _ _).comp (projectSecond VsB chainSB))
/-- The links passed by the walk. -/
def cAcc : Program (List MacroVertex × ChainState) (List StripLink) CIB linksB :=
  (projectFirst linksB _).comp ((projectSecond _ _).comp (projectSecond VsB chainSB))
/-- The end node met by the walk. -/
def cEnd : Program (List MacroVertex × ChainState) (Option MacroVertex) CIB (optionBitEncoding VB) :=
  (projectFirst (optionBitEncoding VB) BB).comp ((projectSecond linksB _).comp ((projectSecond _ _).comp
    (projectSecond VsB chainSB)))
/-- Whether the walk has stopped. -/
def cDone : Program (List MacroVertex × ChainState) Bool CIB BB :=
  (projectSecond (optionBitEncoding VB) BB).comp ((projectSecond linksB _).comp ((projectSecond _ _).comp
    (projectSecond VsB chainSB)))

/-- Running the program `cU` on `(V,st)` returns `st.1.1`. -/
@[simp] theorem cU_run (V : List MacroVertex) (st : ChainState) : cU.run (V,st) = st.1.1 := rfl
/-- Running the program `cX` on `(V,st)` returns `st.1.2`. -/
@[simp] theorem cX_run (V : List MacroVertex) (st : ChainState) : cX.run (V,st) = st.1.2 := rfl
/-- Running the program `cAcc` on `(V,st)` returns `st.2.1`. -/
@[simp] theorem cAcc_run (V : List MacroVertex) (st : ChainState) : cAcc.run (V,st) = st.2.1 := rfl
/-- Running the program `cEnd` on `(V,st)` returns `st.2.2.1`. -/
@[simp] theorem cEnd_run (V : List MacroVertex) (st : ChainState) : cEnd.run (V,st) = st.2.2.1 := rfl
/-- Running the program `cDone` on `(V,st)` returns `st.2.2.2`. -/
@[simp] theorem cDone_run (V : List MacroVertex) (st : ChainState) : cDone.run (V,st) = st.2.2.2 := rfl

/-- The test of the node across a ribbon: the ribbon is at one of its ports. -/
def acrossTestProgram : Program ((ℕ × MacroVertex) × ℕ) Bool (prodBitEncoding iVB NB) BB :=
  memP (projectSecond iVB NB) (portNamesProgram.comp ((projectSecond NB VB).comp (projectFirst iVB NB)))

/-- Running the program `acrossTestProgram` on `(p,x)` returns `decide (x ∈ p.2.2.map Prod.fst)`. -/
@[simp] theorem acrossTestProgram_run (p : ℕ × MacroVertex) (x : ℕ) :
    acrossTestProgram.run (p,x) = decide (x ∈ p.2.2.map Prod.fst) := by
  simp [acrossTestProgram]

/-- **The node across a ribbon**, one occurrence of the node left removed. -/
def acrossProgram : Program (List MacroVertex × (MacroVertex × ℕ)) (Option MacroVertex)
    (prodBitEncoding VsB (prodBitEncoding VB NB)) (optionBitEncoding VB) :=
  let rest : Program (List MacroVertex × (MacroVertex × ℕ)) (List MacroVertex)
      (prodBitEncoding VsB (prodBitEncoding VB NB)) VsB :=
    eraseOneProgram.comp ((projectFirst VsB _).fanout ((projectFirst VB NB).comp (projectSecond VsB _)))
  let x : Program (List MacroVertex × (MacroVertex × ℕ)) ℕ (prodBitEncoding VsB (prodBitEncoding VB NB)) NB :=
    (projectSecond VB NB).comp (projectSecond VsB _)
  (mapOptionProgram (projectSecond NB VB) (0,(.inl 0,[]))).comp ((firstWithProgram acrossTestProgram).comp (rest.fanout x))

/-- The head of the filtered indexed list projects to the first member satisfying the predicate. -/
theorem indexed_filter_head_map (vs : List MacroVertex) (q : MacroVertex → Bool) :
    ((indexed vs).filter fun p => q p.2).head?.map Prod.snd = vs.find? q := by
  rw [← List.head?_map, ← List.head?_filter]
  congr 1
  have h := List.filter_map (f := Prod.snd) (p := q) (l := indexed vs)
  rw [indexed_map_snd] at h
  rw [h]
  rfl

/-- Running the program `acrossProgram` on `(V,(u,x))` returns `acrossRibbon V u x`. -/
@[simp] theorem acrossProgram_run (V : List MacroVertex) (u : MacroVertex) (x : ℕ) :
    acrossProgram.run (V,(u,x)) = acrossRibbon V u x := by
  have hp : (projectSecond NB VB).run = Prod.snd := funext fun _ => rfl
  simp only [acrossProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, eraseOneProgram_run,
    firstWithProgram_run, acrossTestProgram_run, mapOptionProgram_run, hp]
  rw [← erase_beq_eq]
  unfold acrossRibbon
  exact indexed_filter_head_map (V.erase u) (fun w => decide (x ∈ w.2.map Prod.fst))

/-- The strip test of a node: a strip of either shore. -/
def stripTestProgram (C : CoreLabels) : Program MacroVertex Bool VB BB := borProgram (labelP C.stripF) (labelP C.stripT)

/-- Running the program `stripTestProgram (ofTable T)` on `w` returns `decide (w.1 = .inl (T.strip false)
∨ w.1 = .inl (T.strip true))`. -/
theorem stripTestProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (w : MacroVertex) :
    (stripTestProgram (ofTable T)).run w = decide (w.1 = .inl (T.strip false) ∨ w.1 = .inl (T.strip true)) := by
  simp [stripTestProgram, ofTable, hasLabel, Bool.decide_or]

/-- **The link of a strip met at a leg ribbon.** -/
def stripLinkAtProgram : Program (ℕ × List (ℕ × Bool)) (Option StripLink) (prodBitEncoding NB (listBitEncoding PortB))
    (optionBitEncoding LinkB) :=
  let I := prodBitEncoding NB (listBitEncoding PortB)
  let x : Program (ℕ × List (ℕ × Bool)) ℕ I NB := projectFirst NB _
  let ps : Program (ℕ × List (ℕ × Bool)) (List (ℕ × Bool)) I (listBitEncoding PortB) := projectSecond NB _
  let p : ℕ → Program (ℕ × List (ℕ × Bool)) ℕ I NB := fun j =>
    (projectFirst NB BB).comp (getDP (constant I NB j) ps (0,false))
  let none' : Program (ℕ × List (ℕ × Bool)) (Option StripLink) I (optionBitEncoding LinkB) :=
    constant I (optionBitEncoding LinkB) none
  ifProgram (isNatProgram ((lengthFramedList PortB).comp ps) 4)
    (ifProgram (eqP (p 0) x) ((optionSome LinkB).comp (mkLinkProgram (p 1) (p 3) (p 2) (constant I BB true)))
      (ifProgram (eqP (p 2) x) ((optionSome LinkB).comp (mkLinkProgram (p 1) (p 3) (p 0) (constant I BB false))) none'))
    none'

/-- Running the program `stripLinkAtProgram` on `(x,ps)` returns `stripLinkAt x ps`. -/
theorem stripLinkAtProgram_run (x : ℕ) (ps : List (ℕ × Bool)) : stripLinkAtProgram.run (x,ps) = stripLinkAt x ps := by
  rcases ps with _ | ⟨⟨a,fa⟩, _ | ⟨⟨b,fb⟩, _ | ⟨⟨c,fc⟩, _ | ⟨⟨d,fd⟩, _ | ⟨e, rest⟩⟩⟩⟩⟩
  all_goals simp [stripLinkAtProgram, stripLinkAt, getDP_run, isNatProgram_run, eqP_run, constant_run]

/-- The stopped state of the walk with an end node. -/
def cStopProgram (e : Program (List MacroVertex × ChainState) (Option MacroVertex) CIB (optionBitEncoding VB)) :
    Program (List MacroVertex × ChainState) ChainState CIB chainSB :=
  mkCP cU cX cAcc e (constant _ BB true)

/-- The step of the walk at the node found across the current ribbon. -/
def chainFoundProgram (C : CoreLabels) : Program (MacroVertex × (List MacroVertex × ChainState)) ChainState
    (prodBitEncoding VB CIB) chainSB :=
  let I := prodBitEncoding VB CIB
  let w : Program (MacroVertex × (List MacroVertex × ChainState)) MacroVertex I VB := projectFirst VB CIB
  let st : Program (MacroVertex × (List MacroVertex × ChainState)) (List MacroVertex × ChainState) I CIB :=
    projectSecond VB CIB
  let link : Program (MacroVertex × (List MacroVertex × ChainState)) (Option StripLink) I (optionBitEncoding LinkB) :=
    stripLinkAtProgram.comp ((cX.comp st).fanout
      ((projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).comp w))
  let go : Program (StripLink × (MacroVertex × (List MacroVertex × ChainState))) ChainState
      (prodBitEncoding LinkB I) chainSB :=
    let l : Program (StripLink × (MacroVertex × (List MacroVertex × ChainState))) StripLink (prodBitEncoding LinkB I)
        LinkB := projectFirst LinkB I
    let rest := projectSecond LinkB I
    mkCP (w.comp rest) ((projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp l)))
      (appP (cAcc.comp (st.comp rest)) (singleProgram l)) (constant _ (optionBitEncoding VB) none) (constant _ BB false)
  ifProgram ((stripTestProgram C).comp w)
    (optCaseE link go ((cStopProgram (constant _ (optionBitEncoding VB) none)).comp st))
    (mkCP (cU.comp st) (cX.comp st) (cAcc.comp st) ((optionSome VB).comp w) (constant _ BB true))

/-- **The step of the walk along a chain of strips.** -/
def chainStepProgram (C : CoreLabels) : Program (List MacroVertex × ChainState) ChainState CIB chainSB :=
  ifProgram cDone (projectSecond VsB chainSB)
    (optCaseE (acrossProgram.comp ((projectFirst VsB chainSB).fanout (cU.fanout cX))) (chainFoundProgram C)
      (cStopProgram (constant _ (optionBitEncoding VB) none)))

/-- Running the program `chainStepProgram (ofTable T)` on `(V,st)` returns `T.chainStep V st`. -/
theorem chainStepProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (V : List MacroVertex)
    (st : ChainState) : (chainStepProgram (ofTable T)).run (V,st) = T.chainStep V st := by
  obtain ⟨⟨u,x⟩,acc,e,done⟩ := st
  cases done
  · simp only [chainStepProgram, ifProgram_run, cDone_run, Bool.false_eq_true, ↓reduceIte, optCaseE_run, Program.comp_run,
      Program.fanout_run, projectFirst_run, cU_run, cX_run, acrossProgram_run, ReplayTable.chainStep]
    cases ha : acrossRibbon V u x with
    | none => simp [cStopProgram]
    | some w =>
        simp only [chainFoundProgram, ifProgram_run, Program.comp_run, projectFirst_run, stripTestProgram_run]
        by_cases hw : w.1 = .inl (T.strip false) ∨ w.1 = .inl (T.strip true)
        · simp only [hw, decide_true, ↓reduceIte, optCaseE_run, Program.comp_run, Program.fanout_run, cX_run,
            projectSecond_run, stripLinkAtProgram_run]
          cases hl : stripLinkAt x w.2 with
          | none => simp [hl, cStopProgram]
          | some l => simp [hl, appP_run, singleProgram_run]
        · simp [hw]
  · simp [chainStepProgram, ReplayTable.chainStep]

/-- The client of the walk fold: the nodes are kept, the state takes one step. -/
def chainClientProgram (C : CoreLabels) : Program ((List MacroVertex × ChainState) × MacroVertex)
    (List MacroVertex × ChainState) (prodBitEncoding CIB VB) CIB :=
  ((projectFirst VsB chainSB).comp (projectFirst CIB VB)).fanout ((chainStepProgram C).comp (projectFirst CIB VB))

/-- Folding the chain client is folding the chain step. -/
theorem chainClient_foldl {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (V : List MacroVertex) :
    ∀ (es : List MacroVertex) (st : ChainState),
      es.foldl (fun s x => (chainClientProgram (ofTable T)).run (s,x)) (V,st) =
        (V, es.foldl (fun st _ => T.chainStep V st) st)
  | [], _ => rfl
  | e :: es, st => by
      rw [List.foldl_cons, List.foldl_cons]
      simp only [chainClientProgram, Program.fanout_run, Program.comp_run, projectFirst_run, chainStepProgram_run]
      exact chainClient_foldl T V es _

/-- The nodes and numbers of a state of the walk are bounded by `S`. -/
def ChainSmall (S : ℕ) (st : ChainState) : Prop :=
  VB.size st.1.1 ≤ S ∧ Nat.size st.1.2 ≤ S ∧
    (∀ l ∈ st.2.1, Nat.size l.1 ≤ S ∧ Nat.size l.2.1 ≤ S ∧ Nat.size l.2.2.1 ≤ S) ∧
      ∀ w, st.2.2.1 = some w → VB.size w ≤ S

/-- The size of a port of a node is at most the size of the node list. -/
theorem natSize_port_le {vs : List MacroVertex} {v : MacroVertex} (hv : v ∈ vs) {q : ℕ × Bool} (hq : q ∈ v.2) :
    Nat.size q.1 ≤ VsB.size vs := by
  have h1 : VB.size v ≤ VsB.size vs := elementSize_le_listBitEncodingSize VB hv
  have h2 : PortB.size q ≤ (listBitEncoding PortB).size v.2 := elementSize_le_listBitEncodingSize PortB hq
  have e1 := prodBitEncoding_size (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB) v
  have e2 := prodBitEncoding_size natBitEncoding boolBitEncoding q
  rw [natBitEncoding_size_eq_natSize] at e2
  change VB.size v = _ at e1
  change PortB.size q = _ at e2
  omega

/-- A strip link found at a port has its names among the ports. -/
theorem stripLinkAt_small {x : ℕ} {ps : List (ℕ × Bool)} {l : StripLink} (h : stripLinkAt x ps = some l) :
    (∃ q ∈ ps, q.1 = l.1) ∧ (∃ q ∈ ps, q.1 = l.2.1) ∧ (∃ q ∈ ps, q.1 = l.2.2.1) := by
  rcases ps with _ | ⟨⟨a,fa⟩, _ | ⟨⟨b,fb⟩, _ | ⟨⟨c,fc⟩, _ | ⟨⟨d,fd⟩, _ | ⟨e, rest⟩⟩⟩⟩⟩
  all_goals simp only [stripLinkAt, reduceCtorEq] at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact ⟨⟨(b,fb),by simp,rfl⟩,⟨(d,fd),by simp,rfl⟩,⟨(c,fc),by simp,rfl⟩⟩
  · obtain rfl := Option.some.inj h
    exact ⟨⟨(b,fb),by simp,rfl⟩,⟨(d,fd),by simp,rfl⟩,⟨(a,fa),by simp,rfl⟩⟩

/-- A chain step keeps the state small and adds at most one link. -/
theorem chainStep_small {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {V : List MacroVertex} {S : ℕ}
    (hS : VsB.size V ≤ S) {st : ChainState} (hst : ChainSmall S st) :
    ChainSmall S (T.chainStep V st) ∧ (T.chainStep V st).2.1.length ≤ st.2.1.length + 1 := by
  obtain ⟨⟨u,x⟩,acc,e,done⟩ := st
  obtain ⟨hu,hx,ha,he⟩ := hst
  cases done
  · simp only [ReplayTable.chainStep, Bool.false_eq_true, ↓reduceIte]
    cases hw : acrossRibbon V u x with
    | none => exact ⟨⟨hu,hx,ha,fun w h => by simp at h⟩,by simp⟩
    | some w =>
        have wV : w ∈ V := List.mem_of_mem_erase (List.mem_of_find?_eq_some hw)
        have hwS : VB.size w ≤ S := (elementSize_le_listBitEncodingSize VB wV).trans hS
        simp only
        split_ifs with hs
        · cases hl : stripLinkAt x w.2 with
          | none => exact ⟨⟨hu,hx,ha,fun w h => by simp at h⟩,by simp⟩
          | some l =>
              dsimp only
              obtain ⟨⟨q1,hq1,e1⟩,⟨q2,hq2,e2⟩,⟨q3,hq3,e3⟩⟩ := stripLinkAt_small hl
              have s1 := natSize_port_le wV hq1
              have s2 := natSize_port_le wV hq2
              have s3 := natSize_port_le wV hq3
              rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
              refine ⟨⟨hwS,by dsimp only; omega,fun l' hl' => ?_,fun w h => by simp at h⟩,by simp⟩
              rcases List.mem_append.mp hl' with hl' | hl'
              · exact ha l' hl'
              · rw [List.mem_singleton] at hl'
                subst hl'
                exact ⟨by omega,by omega,by omega⟩
        · exact ⟨⟨hu,hx,ha,fun w' h => by
            simp only [Option.some.injEq] at h
            subst h
            exact hwS⟩,by simp⟩
  · exact ⟨⟨hu,hx,ha,he⟩,by simp [ReplayTable.chainStep]⟩

/-- Folding the chain step keeps the state small. -/
theorem chain_small {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {V : List MacroVertex} {S : ℕ}
    (hS : VsB.size V ≤ S) : ∀ (es : List MacroVertex) (st : ChainState), ChainSmall S st →
      ChainSmall S (es.foldl (fun st _ => T.chainStep V st) st) ∧
        (es.foldl (fun st _ => T.chainStep V st) st).2.1.length ≤ st.2.1.length + es.length
  | [], _, h => ⟨h, by simp⟩
  | e :: es, st, h => by
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := chainStep_small T hS h
      obtain ⟨h3, h4⟩ := chain_small T hS es _ h1
      exact ⟨h3, by simp only [List.length_cons]; omega⟩

/-- The bit size of a small chain state is linear in its length. -/
theorem chainState_size_le {S : ℕ} {st : ChainState} (h : ChainSmall S st) :
    chainSB.size st ≤ 2 * (2 * S + 1 + S) + 1 +
      (2 * (2 * (st.2.1.length * (6 * S + 6) + 1)) + 1 + (2 * (S + 1) + 1 + 1)) := by
  obtain ⟨⟨u,x⟩,acc,e,done⟩ := st
  obtain ⟨hu,hx,ha,he⟩ := h
  have hacc : linksB.size acc ≤ 2 * (acc.length * (6 * S + 5 + 1) + 1) := by
    refine listBitEncoding_size_le LinkB acc (6 * S + 5) fun l hl => ?_
    obtain ⟨h1, h2, h3⟩ := ha l hl
    simp only [LinkB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
    omega
  have hE : (optionBitEncoding VB).size e ≤ S + 1 := by
    cases e with
    | none => rw [optionBitEncoding_size_none]; omega
    | some w => have := he w rfl; rw [optionBitEncoding_size_some]; omega
  have e1 : chainSB.size ((u,x),acc,e,done) = 2 * (2 * VB.size u + 1 + Nat.size x) + 1 +
      (2 * linksB.size acc + 1 + (2 * (optionBitEncoding VB).size e + 1 + 1)) := by
    simp only [chainSB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
  dsimp only at hu hx ⊢
  rw [e1]
  have : acc.length * (6 * S + 5 + 1) = acc.length * (6 * S + 6) := by ring
  omega

/-- The constant of the cap of the chain fold. -/
def chainCapC : ℕ := 128

/-- **The walk along a chain of strips** from a node and a ribbon, as a bounded fold with one step per node. -/
def followChainProgram (C : CoreLabels) : Program (List MacroVertex × (MacroVertex × ℕ)) ChainState
    (prodBitEncoding VsB (prodBitEncoding VB NB)) chainSB :=
  let I := prodBitEncoding VsB (prodBitEncoding VB NB)
  let vsP : Program (List MacroVertex × (MacroVertex × ℕ)) (List MacroVertex) I VsB := projectFirst VsB _
  let init : Program (List MacroVertex × (MacroVertex × ℕ)) (List MacroVertex × ChainState) I CIB :=
    vsP.fanout (mkCP ((projectFirst VB NB).comp (projectSecond VsB _)) ((projectSecond VB NB).comp
      (projectSecond VsB _)) (constant _ linksB []) (constant _ (optionBitEncoding VB) none) (constant _ BB false))
  (projectSecond VsB chainSB).comp
    ((boundedFold CIB VB (chainClientProgram C) ([], (((.inl 0,[]),0),([],(none,true)))) chainCapC 2).comp
      (init.fanout vsP))

/-- Running the program `followChainProgram (ofTable T)` on `(V,(u,x))` returns `V.foldl (fun st _ =>
T.chainStep V st) ((u,x),([],(none,false)))`. -/
theorem followChainProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (V : List MacroVertex)
    (u : MacroVertex) (x : ℕ) :
    (followChainProgram (ofTable T)).run (V,(u,x)) = V.foldl (fun st _ => T.chainStep V st) ((u,x),([],(none,false))) := by
  simp only [followChainProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mkCP_run,
    constant_run]
  rw [boundedFold_run]
  · rw [chainClient_foldl]
  intro consumed remaining hsplit
  set n := (prodBitEncoding CIB (listBitEncoding VB)).size ((V, ((u,x),([],(none,false)))), V) with hn
  have e1 : n = 2 * CIB.size (V, ((u,x),([],(none,false)))) + 1 + VsB.size V := prodBitEncoding_size _ _ _
  have e2 : CIB.size (V, ((u,x),([],(none,false)))) = 2 * VsB.size V + 1 + chainSB.size ((u,x),([],(none,false))) :=
    prodBitEncoding_size _ _ _
  have e3 : chainSB.size ((u,x),([],(none,false))) = 2 * (2 * VB.size u + 1 + Nat.size x) + 1 +
      (2 * linksB.size [] + 1 + (2 * (optionBitEncoding VB).size none + 1 + 1)) := by
    simp only [chainSB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
  have hV : VsB.size V ≤ n := by omega
  have h0 : ChainSmall n ((u,x),([],(none,false))) :=
    ⟨by dsimp only; omega, by dsimp only; omega, by simp, fun w h => by simp at h⟩
  have hst : stateAfter (chainClientProgram (ofTable T)).run (V, ((u,x),([],(none,false)))) consumed =
      (V, consumed.foldl (fun st _ => T.chainStep V st) ((u,x),([],(none,false)))) :=
    chainClient_foldl T V consumed _
  rw [hst]
  obtain ⟨hsm, hlen⟩ := chain_small T hV consumed _ h0
  have hcons : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 : V.length ≤ VsB.size V := length_le_listBitEncodingSize VB V
    omega
  have hws := chainState_size_le hsm
  set st := consumed.foldl (fun st _ => T.chainStep V st) ((u,x),([],(none,false))) with hstd
  have e4 : CIB.size (V, st) = 2 * VsB.size V + 1 + chainSB.size st := prodBitEncoding_size _ _ _
  set L := st.2.1.length
  have hL : L ≤ n := by simp only [List.length_nil] at hlen; omega
  have hm : L * (6 * n + 6) ≤ n * (6 * n + 6) := Nat.mul_le_mul_right _ hL
  have e5 : chainCapC * (n + 1) ^ 2 = 128 * (n * n) + 256 * n + 128 := by unfold chainCapC; ring
  have e6 : n * (6 * n + 6) = 6 * (n * n) + 6 * n := by ring
  show CIB.size (V, st) ≤ chainCapC * (n + 1) ^ 2
  rw [e4, e5]
  omega

/-- **The chain read at a leg, as a program.** -/
theorem followChainProgram_followChain {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (V : List MacroVertex)
    (u : MacroVertex) (x : ℕ) :
    (((followChainProgram (ofTable T)).run (V,(u,x))).2.1, ((followChainProgram (ofTable T)).run (V,(u,x))).2.2.1) =
      T.followChain V V.length u x := by
  rw [followChainProgram_run, T.followChain_eq_foldl]

/-! ## The graft at a leg -/

/-- The label of a coupon node, none for an owner. -/
def labelOptProgram : Program MacroVertex (Option ℕ) VB (optionBitEncoding NB) :=
  (twoWaySumProgram (optionSome NB) (constant exprBits (optionBitEncoding NB) none)).comp
    (projectFirst (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB))

/-- Running the program `labelOptProgram` on `w` returns `match w.1 with | .inl l => some l | .inr _ =>
none`. -/
@[simp] theorem labelOptProgram_run (w : MacroVertex) :
    labelOptProgram.run w = match w.1 with | .inl l => some l | .inr _ => none := by
  rcases w with ⟨a | e, ps⟩ <;> simp [labelOptProgram]

/-- The ports of a node. -/
abbrev portsOfProgram : Program MacroVertex (List (ℕ × Bool)) VB (listBitEncoding PortB) :=
  projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)

/-- **The decoder at the end of a chain**, with its input. -/
def decoderOfProgram (R : ReadTabs) : Program MacroVertex (Option (ℕ × ℕ)) VB (optionBitEncoding (prodBitEncoding NB NB)) :=
  let J := prodBitEncoding NB VB
  let dec : Program (ℕ × MacroVertex) ℕ J NB := projectFirst NB VB
  let w : Program (ℕ × MacroVertex) MacroVertex J VB := projectSecond NB VB
  let input : Program (ℕ × MacroVertex) ℕ J NB :=
    (projectFirst NB BB).comp (getDP (constant J NB 0) (portsOfProgram.comp w) (0,false))
  let go : Program (ℕ × MacroVertex) (Option (ℕ × ℕ)) J (optionBitEncoding (prodBitEncoding NB NB)) :=
    ifProgram (bandProgram (isNatProgram ((lengthFramedList PortB).comp (portsOfProgram.comp w)) 2)
        (borProgram (memP dec (constant J (listBitEncoding NB) R.decF)) (memP dec (constant J (listBitEncoding NB) R.decT))))
      ((optionSome (prodBitEncoding NB NB)).comp (dec.fanout input))
      (constant J (optionBitEncoding (prodBitEncoding NB NB)) none)
  optCaseE labelOptProgram go (constant VB (optionBitEncoding (prodBitEncoding NB NB)) none)

/-- Running the program `decoderOfProgram (readTabsOf T)` on `w` returns `T.decoderOf w`. -/
theorem decoderOfProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (w : MacroVertex) :
    (decoderOfProgram (readTabsOf T)).run w = T.decoderOf w := by
  rcases w with ⟨a | e, ps⟩
  · rcases ps with _ | ⟨⟨i,fi⟩, _ | ⟨⟨j,fj⟩, _ | ⟨q, rest⟩⟩⟩
    all_goals simp [decoderOfProgram, ReplayTable.decoderOf, readTabsOf, getDP_run, isNatProgram_run, constant_run, optCaseE_run]
    all_goals (by_cases h1 : a ∈ T.decoders false <;> by_cases h2 : a ∈ T.decoders true <;> simp [h1, h2])
  · simp [decoderOfProgram, ReplayTable.decoderOf, optCaseE_run]

/-- The graft read off the state of a finished walk from a leg. -/
def graftOfStateProgram (R : ReadTabs) : Program (ChainState × ℕ) (Option GraftedDecoder) (prodBitEncoding chainSB NB)
    (optionBitEncoding graftBits) :=
  let J := prodBitEncoding chainSB NB
  let st : Program (ChainState × ℕ) ChainState J chainSB := projectFirst chainSB NB
  let e : Program (ChainState × ℕ) ℕ J NB := projectSecond chainSB NB
  let endP : Program (ChainState × ℕ) (Option MacroVertex) J (optionBitEncoding VB) :=
    (projectFirst (optionBitEncoding VB) BB).comp ((projectSecond linksB _).comp ((projectSecond _ _).comp st))
  let links : Program (ChainState × ℕ) (List StripLink) J linksB :=
    (projectFirst linksB _).comp ((projectSecond _ _).comp st)
  let decP : Program (ChainState × ℕ) (Option (ℕ × ℕ)) J (optionBitEncoding (prodBitEncoding NB NB)) :=
    optCaseE endP ((decoderOfProgram R).comp (projectFirst VB J)) (constant J _ none)
  let mk : Program ((ℕ × ℕ) × (ChainState × ℕ)) (Option GraftedDecoder) (prodBitEncoding (prodBitEncoding NB NB) J)
      (optionBitEncoding graftBits) :=
    let d : Program ((ℕ × ℕ) × (ChainState × ℕ)) (ℕ × ℕ) _ (prodBitEncoding NB NB) := projectFirst _ J
    let rest : Program ((ℕ × ℕ) × (ChainState × ℕ)) (ChainState × ℕ) _ J := projectSecond (prodBitEncoding NB NB) J
    let dl := (projectFirst NB NB).comp d
    let di := (projectSecond NB NB).comp d
    (optionSome graftBits).comp (graftOfProgram.comp
      ((memP dl (constant _ (listBitEncoding NB) R.decT)).fanout ((e.comp rest).fanout ((links.comp rest).fanout
        (dl.fanout di)))))
  optCaseE decP mk (constant J (optionBitEncoding graftBits) none)

/-- **The graft read at a leg** of a node of the drawing. -/
def readGraftProgram (C : CoreLabels) (R : ReadTabs) : Program (List MacroVertex × (MacroVertex × ℕ))
    (Option GraftedDecoder) (prodBitEncoding VsB (prodBitEncoding VB NB)) (optionBitEncoding graftBits) :=
  (graftOfStateProgram R).comp ((followChainProgram C).fanout ((projectSecond VB NB).comp (projectSecond VsB _)))

/-- Running the program `readGraftProgram (ofTable T) (readTabsOf T)` on `(V,(u,e))` returns `T.readGraft
V u e`. -/
theorem readGraftProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (V : List MacroVertex) (u : MacroVertex)
    (e : ℕ) : (readGraftProgram (ofTable T) (readTabsOf T)).run (V,(u,e)) = T.readGraft V u e := by
  have hfc := followChainProgram_followChain T V u e
  set st := (followChainProgram (ofTable T)).run (V,(u,e)) with hst
  unfold ReplayTable.readGraft
  rw [← hfc]
  simp only [readGraftProgram, graftOfStateProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ← hst, optCaseE_run]
  cases hE : st.2.2.1 with
  | none => simp
  | some w =>
      simp only [Option.bind_some, decoderOfProgram_run]
      cases hd : T.decoderOf w with
      | none => simp
      | some d =>
          simp only [readTabsOf, memP_run, Option.map_some]
          rfl

/-! ## The detached COPY nodes and the tree read at one -/

/-- The grafts read at the legs of a node, with the drawing retained. -/
def legGraftsProgram (C : CoreLabels) (R : ReadTabs) : Program (MacroVertex × List MacroVertex) (List (Option GraftedDecoder))
    (prodBitEncoding VB VsB) (listBitEncoding (optionBitEncoding graftBits)) :=
  let J := prodBitEncoding VB VsB
  let legs : Program (MacroVertex × List MacroVertex) (List ℕ) J (listBitEncoding NB) :=
    portNamesProgram.comp (projectFirst VB VsB)
  let one : Program (ℕ × (MacroVertex × List MacroVertex)) (Option GraftedDecoder) (prodBitEncoding NB J)
      (optionBitEncoding graftBits) :=
    (readGraftProgram C R).comp (((projectSecond VB VsB).comp (projectSecond NB J)).fanout
      (((projectFirst VB VsB).comp (projectSecond NB J)).fanout (projectFirst NB J)))
  (mapFramedList one).comp ((attachRetainedToFramedList NB J).comp (legs.fanout (Program.identity J)))

/-- Running the program `legGraftsProgram (ofTable T) (readTabsOf T)` on `(u,V)` returns `(u.2.map
Prod.fst).map (T.readGraft V u)`. -/
theorem legGraftsProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (u : MacroVertex) (V : List MacroVertex) :
    (legGraftsProgram (ofTable T) (readTabsOf T)).run (u,V) = (u.2.map Prod.fst).map (T.readGraft V u) := by
  simp [legGraftsProgram, readGraftProgram_run, Function.comp_def]

/-- A filter map keeps the length exactly when every value is defined. -/
theorem length_filterMap_eq_iff {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length = l.length ↔ l.all fun a => (f a).isSome
  | [] => by simp
  | a :: l => by
      have ih := length_filterMap_eq_iff f l
      have hle := List.length_filterMap_le f l
      cases h : f a with
      | none => simp [h]; omega
      | some b => simp [h, ih]

/-- **The test of a detached COPY node** (Lemma 14.22): a COPY node whose every leg leads through
strips to a decoder. -/
def isDetachedCopyP (C : CoreLabels) (R : ReadTabs) : Program (MacroVertex × List MacroVertex) Bool
    (prodBitEncoding VB VsB) BB :=
  let gs := legGraftsProgram C R
  bandProgram ((labelP C.copy).comp (projectFirst VB VsB))
    (eqP ((lengthFramedList graftBits).comp ((compactOptionFramedList graftBits ⟨false,0,[],0,0⟩).comp gs))
      ((lengthFramedList (optionBitEncoding graftBits)).comp gs))

/-- Running the program `isDetachedCopyP (ofTable T) (readTabsOf T)` on `(u,V)` returns
`T.isDetachedCopy V u`. -/
theorem isDetachedCopyProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (u : MacroVertex)
    (V : List MacroVertex) : (isDetachedCopyP (ofTable T) (readTabsOf T)).run (u,V) = T.isDetachedCopy V u := by
  simp only [isDetachedCopyP, bandProgram_run, Program.comp_run, labelP_run, projectFirst_run, eqP_run,
    lengthFramedList_run, compactOptionFramedList_run, legGraftsProgram_run, List.length_map]
  unfold ReplayTable.isDetachedCopy
  simp only [ofTable, hasLabel, List.filterMap_map, Function.comp_def, List.all_map]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact length_filterMap_eq_iff (fun x : ℕ × Bool => T.readGraft V u x.1) u.2

/-- **The first detached COPY node of the drawing.** -/
def findDetachedProgram (C : CoreLabels) (R : ReadTabs) : Program (List MacroVertex) (Option MacroVertex) VsB
    (optionBitEncoding VB) :=
  let test : Program ((ℕ × MacroVertex) × List MacroVertex) Bool (prodBitEncoding iVB VsB) BB :=
    (isDetachedCopyP C R).comp (((projectSecond NB VB).comp (projectFirst iVB VsB)).fanout (projectSecond iVB VsB))
  (mapOptionProgram (projectSecond NB VB) (0,(.inl 0,[]))).comp
    ((firstWithProgram test).comp ((Program.identity VsB).fanout (Program.identity VsB)))

/-- Running the program `findDetachedProgram (ofTable T) (readTabsOf T)` on `V` returns `V.find?
(T.isDetachedCopy V)`. -/
theorem findDetachedProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (V : List MacroVertex) :
    (findDetachedProgram (ofTable T) (readTabsOf T)).run V = V.find? (T.isDetachedCopy V) := by
  simp only [findDetachedProgram, Program.comp_run, Program.fanout_run, Program.identity_run, firstWithProgram_run,
    projectFirst_run, projectSecond_run, isDetachedCopyProgram_run, mapOptionProgram_run]
  exact indexed_filter_head_map V (T.isDetachedCopy V)

/-- **The tree read at a detached COPY node** (Lemma 14.22). -/
def readTreeP (C : CoreLabels) (R : ReadTabs) : Program (MacroVertex × List MacroVertex) RootTree
    (prodBitEncoding VB VsB) rootTreeBits :=
  let J := prodBitEncoding VB VsB
  let legs : Program (MacroVertex × List MacroVertex) (List ℕ) J (listBitEncoding NB) :=
    portNamesProgram.comp (projectFirst VB VsB)
  let gs : Program (MacroVertex × List MacroVertex) (List GraftedDecoder) J (listBitEncoding graftBits) :=
    (compactOptionFramedList graftBits ⟨false,0,[],0,0⟩).comp (legGraftsProgram C R)
  let first : Program (MacroVertex × List MacroVertex) (Option GraftedDecoder) J (optionBitEncoding graftBits) :=
    (selectOptionalFramedList graftBits).comp ((constant J NB 0).fanout gs)
  let shore : Program (MacroVertex × List MacroVertex) Bool J BB :=
    (optionGetD BB false).comp ((mapOptionProgram ((projectFirst BB _).comp graftTupleProgram) ⟨false,0,[],0,0⟩).comp first)
  treeOfProgram.comp (shore.fanout (legs.fanout gs))

/-- Running the program `readTreeP (ofTable T) (readTabsOf T)` on `(u,V)` returns `T.readTree V u`. -/
theorem readTreeProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (u : MacroVertex) (V : List MacroVertex) :
    (readTreeP (ofTable T) (readTabsOf T)).run (u,V) = T.readTree V u := by
  have hsh : ((projectFirst BB (prodBitEncoding NB (prodBitEncoding (listBitEncoding LinkB)
      (prodBitEncoding NB NB)))).comp graftTupleProgram).run = GraftedDecoder.shore :=
    funext fun g => by simp [graftTupleProgram_run, graftTuple]
  simp only [readTreeP, Program.comp_run, Program.fanout_run, treeOfProgram_run, portNamesProgram_run, projectFirst_run,
    compactOptionFramedList_run, legGraftsProgram_run, selectOptionalFramedList_run, constant_run, mapOptionProgram_run,
    optionGetD_run, List.filterMap_map]
  unfold ReplayTable.readTree treeOf
  simp [List.head?_eq_getElem?, hsh]

end CoreProg

end SymPlGH.Record.Direct

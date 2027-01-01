module

public import SymPlGH.Even.Direct.Core.CoreTag3Read
public import SymPlGH.Even.Direct.Core.CoreVertex
public import SymPlGH.Even.Direct.Core.CoreFuseStartProg
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWalkProgram

/-!
# The move of tag 3 at a state and a row, as a program

Theorem 14.10 and Lemmas 14.23 and 14.34: the move of tag 3 at a state and a
row of the schedule (`tag3Core`) is computed by one program (`tag3CP`, `tag3CP_run`). Its parts:

* the walk along a host path is a bounded fold with one step per node, whose state holds a port name, a position and
  the positions passed, so it is quadratic in the input (`leafStepProgram`, `leafWalkProgram`, `leafWalkProgram_run`); each position
  passed is read as a fringe leaf, by the walk of the stems and the node on the ribbon where that walk stops
  (`readLeafProgram`, `readFringeProgram`);
* the data at a dart are read with the original name of the dart at the row (`dRecProgram`), and the table maps them over
  the darts of the row (`readDataTabProgram`);
* the darts of the move: the face successor, the rotation and the pairing are lookups in the tables of the row; the
  dart before a dart in the rotation is its position in the rotation table (`rotBefore_readMap`); the vertex is the
  least dart of the orbit of the rotation (`orbitMinP`); the black darts at a vertex after a dart are the iterates of
  two rotations, as many as the black darts at the vertex less one (`vertexAfter_readMap`); the run of a face up to a
  dart is the prefix of the iterates of the face successor before that dart (`LiveMap.faceRun_eq_take`); together they
  are the darts of the move (`t3CtxProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

/-- **The run of a face up to a dart is the prefix of the iterates of the face successor before that dart.** -/
theorem LiveMap.faceRun_eq_take (M : LiveMap) (stop : ℕ) : ∀ (k start : ℕ),
    M.faceRun start stop k = ((List.range k).map fun j => M.face^[j] start).take
      (((List.range k).map fun j => M.face^[j] start).idxOf stop)
  | 0, _ => rfl
  | k + 1, start => by
      have e : ((List.range (k + 1)).map fun j => M.face^[j] start) =
          start :: (List.range k).map fun j => M.face^[j] (M.face start) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
      rw [e, LiveMap.faceRun]
      by_cases h : start = stop
      · subst h
        simp
      · simp only [h, ↓reduceIte]
        rw [List.idxOf_cons_ne _ h, List.take_succ_cons, LiveMap.faceRun_eq_take M stop k (M.face start)]

namespace CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run consP consP_run appP appP_run singleProgram
  singleProgram_run optCaseE optCaseE_run boundedFold boundedFold_run)
open SymPlGH.Evaluation.Odd.Overlap (iterListProgram iterListProgram_run iterPos stepPos length_range_filter_lt)
open SymPlGH.Complexity.TM2ThreadedListFold

/-! ## The live map read at a row -/

/-- The first position of a list of numbers holding a number, found among the positions of the list. -/
theorem find?_range_getD (i : ℕ) : ∀ l : List ℕ,
    ((List.range l.length).find? fun p => decide (l.getD p 0 = i)) = if i ∈ l then some (l.idxOf i) else none
  | [] => by simp
  | a :: l => by
      rw [List.length_cons, List.range_succ_eq_map, List.find?_cons]
      by_cases h : a = i
      · subst h
        simp
      · have ih := find?_range_getD i l
        have hne : decide ((a :: l).getD 0 0 = i) = false := by simp [h]
        rw [hne, List.find?_map]
        have e : ((fun p => decide ((a :: l).getD p 0 = i)) ∘ Nat.succ) = fun p => decide (l.getD p 0 = i) := by
          funext p
          simp
        simp only [e, ih]
        by_cases hi : i ∈ l
        · have hi' : i ∈ a :: l := List.mem_cons_of_mem _ hi
          simp only [hi, hi', ↓reduceIte, Option.map_some, List.idxOf_cons_ne _ h]
        · have hi' : i ∉ a :: l := by simp [Ne.symm h, hi]
          simp only [hi, hi', ↓reduceIte, Option.map_none]

/-- **The dart before a dart in the rotation, at a row**: its position in the rotation table. -/
theorem rotBefore_readMap (C : CoreLabels) (vs : List MacroVertex) (step : FieldedCheckerboardStep) (i : ℕ) :
    (readMap C vs step).rotBefore i = if i ∈ stepRot step then (stepRot step).idxOf i else 0 := by
  show ((List.range (stepRot step).length).find? fun p => decide ((stepRot step).getD p 0 = i)).getD 0 = _
  rw [find?_range_getD]
  split_ifs <;> rfl

/-- **The black darts at a vertex after a dart, at a row**: the iterates of two rotations, as many as the black darts
at the vertex less one. -/
theorem vertexAfter_readMap (C : CoreLabels) (vs : List MacroVertex) (step : FieldedCheckerboardStep) (x : ℕ) :
    (readMap C vs step).vertexAfter x = (List.range ((((List.range (stepRot step).length).filter fun k =>
      decide (orbitMinP.run (stepRot step, k) = orbitMinP.run (stepRot step, x)) &&
        readBlack C vs ((stepName step).getD k 0)).drop 1).length)).map
          fun j => iterPos (stepRot step) (stepRot step) x (j + 1) := by
  unfold LiveMap.vertexAfter
  have hv : ∀ k, (readMap C vs step).vertex k = orbitMinP.run (stepRot step, k) := fun k =>
    (orbitMin_eq_vertex C vs step k).symm
  have hf : ((readMap C vs step).blackDarts.filter fun k => (readMap C vs step).vertex k =
      (readMap C vs step).vertex x) = (List.range (stepRot step).length).filter fun k =>
        decide (orbitMinP.run (stepRot step, k) = orbitMinP.run (stepRot step, x)) &&
          readBlack C vs ((stepName step).getD k 0) := by
    simp only [LiveMap.blackDarts, LiveMap.darts, hv, List.filter_filter]
    rfl
  rw [hf, List.length_drop]
  apply List.map_congr_left
  intro j _
  unfold iterPos
  congr 1

/-! ## The walk along a host path -/

section LeafWalk

/-- The encoding of the state of the walk along a host path. -/
abbrev lWB : BitEncoding LeafWalk := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding nsB BB))

/-- The input of a step of the walk: the nodes, the ribbon where it stops and its state. -/
abbrev LeafIn := (List MacroVertex × ℕ) × LeafWalk

/-- The encoding of the input of a step of the walk. -/
abbrev leafInB : BitEncoding LeafIn := prodBitEncoding (prodBitEncoding VsB NB) lWB

/-- The nodes. -/
def lwVs : Program LeafIn (List MacroVertex) leafInB VsB := (projectFirst VsB NB).comp (projectFirst _ lWB)

/-- The ribbon where the walk stops. -/
def lwStop : Program LeafIn ℕ leafInB NB := (projectSecond VsB NB).comp (projectFirst _ lWB)

/-- The current ribbon. -/
def lwR : Program LeafIn ℕ leafInB NB := (projectFirst NB _).comp (projectSecond _ lWB)

/-- The position of the last node. -/
def lwCur : Program LeafIn ℕ leafInB NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ lWB))

/-- The positions passed. -/
def lwAcc : Program LeafIn (List ℕ) leafInB nsB :=
  (projectFirst nsB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ lWB)))

/-- Whether the walk has stopped. -/
def lwDone : Program LeafIn Bool leafInB BB :=
  (projectSecond nsB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ lWB)))

/-- A state of the walk from its fields. -/
def mkLWP {I : Type} {eI : BitEncoding I} (r cur : Program I ℕ eI NB) (acc : Program I (List ℕ) eI nsB)
    (done : Program I Bool eI BB) : Program I LeafWalk eI lWB :=
  r.fanout (cur.fanout (acc.fanout done))

/-- Running the program `mkLWP r cur acc done` on `i` returns `(r.run i, cur.run i, acc.run i,
done.run i)`. -/
@[simp] theorem mkLWP_run {I : Type} {eI : BitEncoding I} (r cur : Program I ℕ eI NB)
    (acc : Program I (List ℕ) eI nsB) (done : Program I Bool eI BB) (i : I) :
    (mkLWP r cur acc done).run i = (r.run i, cur.run i, acc.run i, done.run i) := rfl

/-- The stopped state. -/
def lwStopProgram : Program LeafIn LeafWalk leafInB lWB := mkLWP lwR lwCur lwAcc (constant _ BB true)

/-- The step at the node found on the current ribbon: the walk goes on from its third port and keeps its position. -/
def lwFoundProgram : Program ((ℕ × MacroVertex) × LeafIn) LeafWalk (prodBitEncoding iVB leafInB) lWB :=
  let k : Program ((ℕ × MacroVertex) × LeafIn) ℕ (prodBitEncoding iVB leafInB) NB :=
    (projectFirst NB VB).comp (projectFirst iVB leafInB)
  mkLWP ((portAtP 2).comp (foundNode leafInB)) k (appP (lwAcc.comp (projectSecond iVB leafInB)) (singleProgram k))
    (constant _ BB false)

/-- **One step of the walk along a host path**, as a program. -/
def leafStepProgram : Program LeafIn LeafWalk leafInB lWB :=
  ifProgram lwDone (projectSecond _ lWB) (ifProgram (eqP lwR lwStop) lwStopProgram
    (optCaseE (portNodeProgram.comp (lwVs.fanout (lwR.fanout lwCur))) lwFoundProgram lwStopProgram))

/-- Running the program `leafStepProgram` on `((vs, stop), w)` returns `leafStep vs stop w`. -/
theorem leafStepProgram_run (vs : List MacroVertex) (stop : ℕ) (w : LeafWalk) :
    leafStepProgram.run ((vs, stop), w) = leafStep vs stop w := by
  obtain ⟨r, cur, acc, done⟩ := w
  cases done
  · by_cases h : r = stop
    · subst h
      simp [leafStepProgram, leafStep, lwDone, lwR, lwStop, lwStopProgram, lwCur, lwAcc, ifProgram_run, eqP_run, mkLWP_run,
        Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
    · cases hp : portNode? vs r cur with
      | none =>
          simp [leafStepProgram, leafStep, lwDone, lwR, lwStop, lwStopProgram, lwCur, lwAcc, lwVs, h, hp, ifProgram_run, eqP_run,
            mkLWP_run, optCaseE_run, portNodeProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
            projectSecond_run, constant_run]
      | some kv =>
          obtain ⟨k, v⟩ := kv
          simp [leafStepProgram, leafStep, lwDone, lwR, lwStop, lwFoundProgram, lwCur, lwAcc, lwVs, h, hp, ifProgram_run, eqP_run,
            mkLWP_run, optCaseE_run, portNodeProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
            projectSecond_run, constant_run, appP_run, singleProgram_run, portAtP_run, foundNode]
  · simp [leafStepProgram, leafStep, lwDone, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run]

/-- The client of the walk fold: the nodes and the ribbon where it stops are kept, the state takes one step. -/
def leafClientProgram : Program (LeafIn × MacroVertex) LeafIn (prodBitEncoding leafInB VB) leafInB :=
  ((projectFirst _ lWB).comp (projectFirst leafInB VB)).fanout (leafStepProgram.comp (projectFirst leafInB VB))

/-- Folding the leaf client is folding the leaf step. -/
theorem leafClient_foldl (vs : List MacroVertex) (stop : ℕ) :
    ∀ (es : List MacroVertex) (w : LeafWalk),
      es.foldl (fun s x => leafClientProgram.run (s, x)) ((vs, stop), w) =
        ((vs, stop), es.foldl (fun w _ => leafStep vs stop w) w)
  | [], _ => rfl
  | e :: es, w => by
      rw [List.foldl_cons, List.foldl_cons]
      simp only [leafClientProgram, Program.fanout_run, Program.comp_run, projectFirst_run, leafStepProgram_run]
      exact leafClient_foldl vs stop es _

/-- The numbers of a state of the walk along a host path have at most `S` bits. -/
def LeafSmall (S : ℕ) (w : LeafWalk) : Prop :=
  Nat.size w.1 ≤ S ∧ Nat.size w.2.1 ≤ S ∧ ∀ k ∈ w.2.2.1, Nat.size k ≤ S

/-- A leaf step either stops or moves through the node found at the current port. -/
theorem leafStep_cases (vs : List MacroVertex) (stop r cur : ℕ) (acc : List ℕ) :
    leafStep vs stop (r, cur, acc, false) = (r, cur, acc, true) ∨
      ∃ k v, portNode? vs r cur = some (k, v) ∧
        leafStep vs stop (r, cur, acc, false) = (portAt v 2, k, acc ++ [k], false) := by
  simp only [leafStep]
  split_ifs
  · exact Or.inl rfl
  · cases hp : portNode? vs r cur with
    | none => exact Or.inl rfl
    | some kv =>
        obtain ⟨k, v⟩ := kv
        exact Or.inr ⟨k, v, rfl, rfl⟩

/-- A leaf step keeps the walk small and adds at most one entry. -/
theorem leafStep_small {vs : List MacroVertex} {stop S : ℕ} (hS : VsB.size vs ≤ S) {w : LeafWalk}
    (hw : LeafSmall S w) : LeafSmall S (leafStep vs stop w) ∧
      (leafStep vs stop w).2.2.1.length ≤ w.2.2.1.length + 1 := by
  obtain ⟨r, cur, acc, done⟩ := w
  obtain ⟨hr, hc, ha⟩ := hw
  cases done
  · rcases leafStep_cases vs stop r cur acc with h | ⟨k, v, hp, h⟩
    · rw [h]
      exact ⟨⟨hr, hc, ha⟩, by simp⟩
    · rw [h]
      obtain ⟨hk, hv⟩ := portNode?_mem hp
      have hkS : Nat.size k ≤ S := by
        have : vs.length ≤ VsB.size vs := length_le_listBitEncodingSize VB vs
        exact (natSize_le_self k).trans (by omega)
      have hp2 := natSize_portAt_le hv 2
      refine ⟨⟨by simp only; omega, hkS, fun x hx => ?_⟩, by simp⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact ha x hx
      · rw [List.mem_singleton.mp hx]
        exact hkS
  · exact ⟨⟨hr, hc, ha⟩, by simp [leafStep]⟩

/-- Folding the leaf step keeps the walk small. -/
theorem leaf_small {vs : List MacroVertex} {stop S : ℕ} (hS : VsB.size vs ≤ S) :
    ∀ (es : List MacroVertex) (w : LeafWalk), LeafSmall S w →
      LeafSmall S (es.foldl (fun w _ => leafStep vs stop w) w) ∧
        (es.foldl (fun w _ => leafStep vs stop w) w).2.2.1.length ≤ w.2.2.1.length + es.length
  | [], _, hw => ⟨hw, by simp⟩
  | e :: es, w, hw => by
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := leafStep_small (stop := stop) hS hw
      obtain ⟨h3, h4⟩ := leaf_small hS es _ h1
      exact ⟨h3, by simp only [List.length_cons]; omega⟩

/-- The bit size of a small leaf walk is linear in its length and in `S`. -/
theorem leafState_size_le {S : ℕ} {w : LeafWalk} (hw : LeafSmall S w) :
    lWB.size w ≤ 2 * S + 1 + (2 * S + 1 + (2 * (2 * (w.2.2.1.length * (S + 1) + 1)) + 1 + 1)) := by
  obtain ⟨r, cur, acc, done⟩ := w
  obtain ⟨hr, hc, ha⟩ := hw
  have hacc : nsB.size acc ≤ 2 * (acc.length * (S + 1) + 1) := by
    refine listBitEncoding_size_le NB acc S fun x hx => ?_
    rw [natBitEncoding_size_eq_natSize]
    exact ha x hx
  simp only [lWB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
  dsimp only at hr hc ⊢
  omega

/-- The constant of the cap of the walk fold. -/
def leafCapC : ℕ := 64

/-- **The walk along a host path** from the nodes, the ribbon where it stops, the first ribbon and the position of the
node it leaves, as a bounded fold with one step per node. -/
def leafWalkProgram : Program (List MacroVertex × (ℕ × (ℕ × ℕ))) LeafWalk
    (prodBitEncoding VsB (prodBitEncoding NB (prodBitEncoding NB NB))) lWB :=
  let eJ := prodBitEncoding VsB (prodBitEncoding NB (prodBitEncoding NB NB))
  let vsP : Program (List MacroVertex × (ℕ × (ℕ × ℕ))) (List MacroVertex) eJ VsB := projectFirst _ _
  let stopProgram : Program (List MacroVertex × (ℕ × (ℕ × ℕ))) ℕ eJ NB := (projectFirst NB _).comp (projectSecond VsB _)
  let r₀P : Program (List MacroVertex × (ℕ × (ℕ × ℕ))) ℕ eJ NB :=
    (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond VsB _))
  let c₀P : Program (List MacroVertex × (ℕ × (ℕ × ℕ))) ℕ eJ NB :=
    (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond VsB _))
  let init : Program (List MacroVertex × (ℕ × (ℕ × ℕ))) LeafIn eJ leafInB :=
    (vsP.fanout stopProgram).fanout (mkLWP r₀P c₀P (constant _ nsB []) (constant _ BB false))
  (projectSecond (prodBitEncoding VsB NB) lWB).comp
    ((boundedFold leafInB VB leafClientProgram (([], 0), (0, 0, [], true)) leafCapC 2).comp (init.fanout vsP))

/-- Running the program `leafWalkProgram` on `(vs, (stop, (r₀, c₀)))` returns `leafWalkFrom vs stop r₀
c₀`. -/
theorem leafWalkProgram_run (vs : List MacroVertex) (stop r₀ c₀ : ℕ) :
    leafWalkProgram.run (vs, (stop, (r₀, c₀))) = leafWalkFrom vs stop r₀ c₀ := by
  simp only [leafWalkProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mkLWP_run,
    constant_run]
  rw [boundedFold_run]
  · rw [leafClient_foldl]
    rfl
  intro consumed remaining hsplit
  set n := (prodBitEncoding leafInB (listBitEncoding VB)).size (((vs, stop), (r₀, c₀, [], false)), vs) with hn
  have e1 : n = 2 * leafInB.size ((vs, stop), (r₀, c₀, [], false)) + 1 + VsB.size vs := prodBitEncoding_size _ _ _
  have e2 : leafInB.size ((vs, stop), (r₀, c₀, [], false)) =
      2 * (prodBitEncoding VsB NB).size (vs, stop) + 1 + lWB.size (r₀, c₀, [], false) :=
    prodBitEncoding_size _ _ _
  have e2' : (prodBitEncoding VsB NB).size (vs, stop) = 2 * VsB.size vs + 1 + Nat.size stop := by
    simp only [prodBitEncoding_size, natBitEncoding_size_eq_natSize]
  have e3 : lWB.size (r₀, c₀, [], false) = 2 * Nat.size r₀ + 1 + (2 * Nat.size c₀ + 1 +
      (2 * nsB.size [] + 1 + 1)) := by
    simp only [lWB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
  have hvs : VsB.size vs ≤ n := by omega
  have h0 : LeafSmall n (r₀, c₀, [], false) := ⟨by dsimp only; omega, by dsimp only; omega, by simp⟩
  have hst : stateAfter leafClientProgram.run ((vs, stop), (r₀, c₀, [], false)) consumed =
      ((vs, stop), consumed.foldl (fun w _ => leafStep vs stop w) (r₀, c₀, [], false)) :=
    leafClient_foldl vs stop consumed _
  rw [hst]
  obtain ⟨hsm, hlen⟩ := leaf_small (stop := stop) hvs consumed _ h0
  have hcons : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 : vs.length ≤ VsB.size vs := length_le_listBitEncodingSize VB vs
    omega
  have hws := leafState_size_le hsm
  set wk := consumed.foldl (fun w _ => leafStep vs stop w) (r₀, c₀, [], false) with hwk
  have e4 : leafInB.size ((vs, stop), wk) = 2 * (prodBitEncoding VsB NB).size (vs, stop) + 1 + lWB.size wk :=
    prodBitEncoding_size _ _ _
  set L := wk.2.2.1.length
  have hL : L ≤ n := by simp only [List.length_nil] at hlen; omega
  have hm : L * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hL
  have e5 : leafCapC * (n + 1) ^ 2 = 64 * (n * n) + 128 * n + 64 := by unfold leafCapC; ring
  have e6 : n * (n + 1) = n * n + n := by ring
  have hstop : Nat.size stop ≤ n := by omega
  show leafInB.size ((vs, stop), wk) ≤ leafCapC * (n + 1) ^ 2
  rw [e4, e2', e5]
  omega

end LeafWalk

/-! ## The fringe leaves -/

section Fringe

variable {J : Type} {eJ : BitEncoding J}

/-- **The fringe leaf whose corner is at a position**, as a program: the node at the position, the walk from its leg
through the strips of the shore of its label, and the decoder on the ribbon where the walk stops. -/
def readLeafProgram (C : CoreLabels) (vsP : Program J (List MacroVertex) eJ VsB) (kP : Program J ℕ eJ NB) :
    Program J FringeLeaf eJ fLB :=
  let v := getDP kP vsP ((.inl 0, []) : MacroVertex)
  let sh := (labelP C.cornerQ).comp v
  let wIn := vsP.fanout (((portAtP 0).comp v).fanout kP)
  let w := ifProgram sh ((walkFromProgram C.stripT).comp wIn) ((walkFromProgram C.stripF).comp wIn)
  let wr : Program J ℕ eJ NB := (projectFirst NB _).comp w
  let wc : Program J ℕ eJ NB := (projectFirst NB _).comp ((projectSecond NB _).comp w)
  let wl : Program J (List StripLink) eJ linksB :=
    (projectFirst linksB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp w))
  let dec : Program J MacroVertex eJ VB :=
    optCaseE (portNodeProgram.comp (vsP.fanout (wr.fanout wc))) (foundNode eJ) (constant _ VB (.inl 0, []))
  let lab : Program J ℕ eJ NB := optCaseE (vLabelProgram dec) (entProgram NB) (natProgram 0)
  fringeOfTupleProgram.comp (sh.fanout (lab.fanout (((portAtP 0).comp dec).fanout (wr.fanout (wl.fanout
    (((portAtP 1).comp v).fanout ((portAtP 2).comp v)))))))

/-- Running the program `readLeafProgram C vsP kP` on `j` returns `readLeaf C (vsP.run j) (kP.run j)
(nodeAt (vsP.run j) (kP.run j))`. -/
@[simp] theorem readLeafProgram_run (C : CoreLabels) (vsP : Program J (List MacroVertex) eJ VsB) (kP : Program J ℕ eJ NB)
    (j : J) : (readLeafProgram C vsP kP).run j = readLeaf C (vsP.run j) (kP.run j) (nodeAt (vsP.run j) (kP.run j)) := by
  simp only [readLeafProgram, readLeaf, nodeAt, Program.comp_run, Program.fanout_run, fringeOfTupleProgram_run, getDP_run,
    labelP_run, portAtP_run, ifProgram_run, optCaseE_run, portNodeProgram_run, projectFirst_run, projectSecond_run,
    constant_run, vLabelProgram_run, entProgram_run, natProgram_run]
  generalize (vsP.run j).getD (kP.run j) ((.inl 0, []) : MacroVertex) = v
  have hw : (if hasLabel C.cornerQ v = true then (walkFromProgram C.stripT).run (vsP.run j, portAt v 0, kP.run j)
      else (walkFromProgram C.stripF).run (vsP.run j, portAt v 0, kP.run j)) =
      walkFrom (C.strip (hasLabel C.cornerQ v)) (vsP.run j) (portAt v 0) (kP.run j) := by
    cases hasLabel C.cornerQ v <;> simp [walkFromProgram_run, CoreLabels.strip]
  rw [hw]
  generalize walkFrom (C.strip (hasLabel C.cornerQ v)) (vsP.run j) (portAt v 0) (kP.run j) = w
  cases hp : portNode? (vsP.run j) w.1 w.2.1 with
  | none => simp [fringeOfTuple, couponLabel, portAt]
  | some p =>
      obtain ⟨i, d⟩ := p
      cases hd : d.1 <;> simp [fringeOfTuple, couponLabel, hd]

/-- **The fringe leaves of an original dart**, as a program on the nodes, the name and the ribbon where the walk
stops. -/
def readFringeProgram (C : CoreLabels) : Program (List MacroVertex × (ℕ × ℕ)) (List FringeLeaf)
    (prodBitEncoding VsB (prodBitEncoding NB NB)) fLsB :=
  let eI := prodBitEncoding VsB (prodBitEncoding NB NB)
  let vsP : Program (List MacroVertex × (ℕ × ℕ)) (List MacroVertex) eI VsB := projectFirst _ _
  let oP : Program (List MacroVertex × (ℕ × ℕ)) ℕ eI NB := (projectFirst NB NB).comp (projectSecond VsB _)
  let stopProgram : Program (List MacroVertex × (ℕ × ℕ)) ℕ eI NB := (projectSecond NB NB).comp (projectSecond VsB _)
  let walk := leafWalkProgram.comp (vsP.fanout (stopProgram.fanout ((hostNameProgram oP).fanout ((cornerIdxProgram C).comp (vsP.fanout oP)))))
  let ks : Program (List MacroVertex × (ℕ × ℕ)) (List ℕ) eI nsB :=
    (projectFirst nsB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp walk))
  mapWithProgram ks (readLeafProgram C (inProgram vsP) (entProgram NB))

/-- Running the program `readFringeProgram C` on `(vs, (o, stop))` returns `readFringe C vs o stop`. -/
@[simp] theorem readFringeProgram_run (C : CoreLabels) (vs : List MacroVertex) (o stop : ℕ) :
    (readFringeProgram C).run (vs, (o, stop)) = readFringe C vs o stop := by
  simp [readFringeProgram, readFringe, leafWalkProgram_run, cornerIdxProgram_run]

end Fringe

/-! ## The data at a dart -/

section Darts

variable {I : Type} {eI : BitEncoding I} (C : CoreLabels) (vsP : Program I (List MacroVertex) eI VsB)
  (namesP rotP pairP : Program I (List ℕ) eI nsB)

/-- The original name of a dart at the row. -/
def dNameProgram (x : Program I ℕ eI NB) : Program I ℕ eI NB := getDP x namesP 0

/-- The face successor of a dart at the row. -/
def dFaceProgram (x : Program I ℕ eI NB) : Program I ℕ eI NB := getDP (getDP x pairP 0) rotP 0

/-- A reader of the drawing at the original name of a dart. -/
def dReadProgram {X : Type} {eX : BitEncoding X} (rd : Program (List MacroVertex × ℕ) X (prodBitEncoding VsB NB) eX)
    (x : Program I ℕ eI NB) : Program I X eI eX :=
  rd.comp (vsP.fanout (dNameProgram namesP x))

/-- The COPY legs read at a dart (`legsAt`). -/
def dLegsProgram (x : Program I ℕ eI NB) : Program I (List ℕ) eI nsB :=
  (readLegsProgram C).comp (vsP.fanout (dNameProgram namesP (ifProgram (dReadProgram vsP namesP (readBlackProgram C) x) x (getDP x rotP 0))))

/-- The fringe leaves read at a dart (`fringeOf`). -/
def dFringeProgram (x : Program I ℕ eI NB) : Program I (List FringeLeaf) eI fLsB :=
  (readFringeProgram C).comp (vsP.fanout ((dNameProgram namesP x).fanout
    (dReadProgram vsP namesP (readHostInProgram C) (dFaceProgram rotP pairP x))))

/-- **The drawing data read at a dart** (`readRec`). -/
def dRecProgram (x : Program I ℕ eI NB) : Program I DartData eI dDB :=
  (dReadProgram vsP namesP (readHostInProgram C) x).fanout ((dLegsProgram C vsP namesP rotP x).fanout
    ((dReadProgram vsP namesP (readRootProgram C) x).fanout ((dReadProgram vsP namesP (readStemProgram C) x).fanout
      (dFringeProgram C vsP namesP rotP pairP x))))

/-- Under `hv` and `hn` and `hr` and `hp`, running the program `dRecProgram C vsP namesP rotP pairP x` on
`i` returns `readRec C vs step (x.run i)`. -/
theorem dRecProgram_run (x : Program I ℕ eI NB) (i : I) (vs : List MacroVertex) (step : FieldedCheckerboardStep)
    (hv : vsP.run i = vs) (hn : namesP.run i = stepName step) (hr : rotP.run i = stepRot step)
    (hp : pairP.run i = stepPair step) :
    (dRecProgram C vsP namesP rotP pairP x).run i = readRec C vs step (x.run i) := by
  simp only [dRecProgram, dReadProgram, dLegsProgram, dFringeProgram, dFaceProgram, dNameProgram, Program.fanout_run, Program.comp_run, getDP_run,
    ifProgram_run, readHostInProgram_run, readRootProgram_run, readStemProgram_run, readLegsProgram_run, readBlackProgram_run, readFringeProgram_run, hv, hn,
    hr, hp]
  simp only [readRec, hostInOf, rootOf, stemOf, legsAt, fringeOf, readMap, LiveMap.face]
  congr 2

end Darts

/-! ## The table and the darts at a state and a row -/

section Core

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The table of drawing data read off the state and the row** (`readDataTab`). -/
def readDataTabProgram (C : CoreLabels) : Program (CoreI G k) DataTab (coreIB G k) dTB :=
  (mapWithProgram ((idxsProgram NB).comp cRot) ((entProgram NB).fanout (dRecProgram C (inProgram cNodes) (inProgram cNames) (inProgram cRot) (inProgram cPair)
    (entProgram NB)))).fanout (dRecProgram C cNodes cNames cRot cPair (natProgram 0))

/-- Running the program `readDataTabProgram C` on `(s, step)` returns `readDataTab C s.1.1.2.2 step`. -/
theorem readDataTabProgram_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (readDataTabProgram C).run (s, step) = readDataTab C s.1.1.2.2 step := by
  simp only [readDataTabProgram, readDataTab, Program.fanout_run, mapWithProgram_run, Program.comp_run, idxsProgram_run, cRot_run,
    entProgram_run]
  congr 1
  · apply List.map_congr_left
    intro i _
    rw [dRecProgram_run C (inProgram cNodes) (inProgram cNames) (inProgram cRot) (inProgram cPair) (entProgram NB) (i, (s, step)) s.1.1.2.2 step rfl rfl
      rfl rfl]
    rfl
  · rw [dRecProgram_run C cNodes cNames cRot cPair (natProgram 0) (s, step) s.1.1.2.2 step rfl rfl rfl rfl]
    rfl

/-- The shore read at a dart. -/
def cShoreProgram (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) : Program (CoreI G k) Bool (coreIB G k) BB :=
  dReadProgram cNodes cNames (readShoreProgram C) x

/-- The dart before a dart in the rotation. -/
def cRotBeforeProgram (x : Program (CoreI G k) ℕ (coreIB G k) NB) : Program (CoreI G k) ℕ (coreIB G k) NB :=
  ifProgram (memP x cRot) (idxOfProgram x cRot) (natProgram 0)

/-- **The context of a dart read at the row** (`dartCtx`). -/
def cDartCtxProgram (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) :
    Program (CoreI G k) DartCtx (coreIB G k) dartCB :=
  x.fanout ((dFaceProgram cRot cPair x).fanout ((getDP (cRotBeforeProgram x) cPair 0).fanout ((cShoreProgram C x).fanout
    ((dNameProgram cNames x).fanout (cVertex x)))))

/-- Running the program `cDartCtxProgram C x` on `(s, step)` returns `dartCtx (readMap C s.1.1.2.2 step)
(x.run (s, step))`. -/
theorem cDartCtxProgram_run (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) :
    (cDartCtxProgram C x).run (s, step) = dartCtx (readMap C s.1.1.2.2 step) (x.run (s, step)) := by
  simp only [cDartCtxProgram, cRotBeforeProgram, cShoreProgram, dReadProgram, dFaceProgram, dNameProgram, Program.fanout_run, Program.comp_run,
    getDP_run, ifProgram_run, memP_run, idxOfProgram_run, natProgram_run, cRot_run, cPair_run, cNames_run, cNodes_run,
    readShoreProgram_run, cVertex_run C, dartCtx, rotBefore_readMap, LiveMap.face]
  by_cases hx : x.run (s, step) ∈ stepRot step <;> simp [hx, readMap]

/-- The black darts at the vertex of a dart after it (`LiveMap.vertexAfter`). -/
def cVertexAfterProgram (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) :
    Program (CoreI G k) (List ℕ) (coreIB G k) nsB :=
  let test : Program (ℕ × CoreI G k) Bool (prodBitEncoding NB (coreIB G k)) BB :=
    bandProgram (eqP (orbitMinP.comp ((inProgram cRot).fanout (entProgram NB))) (inProgram (cVertex x)))
      (dReadProgram (inProgram cNodes) (inProgram cNames) (readBlackProgram C) (entProgram NB))
  let atV := filterWithProgram ((idxsProgram NB).comp cRot) test
  (iterListProgram 1).comp (((cRot.fanout cRot).fanout ((idxsProgram NB).comp (dropP (natProgram 1) atV))).fanout x)

/-- Running the program `cVertexAfterProgram C x` on `(s, step)` returns `(readMap C s.1.1.2.2
step).vertexAfter (x.run (s, step))`. -/
theorem cVertexAfterProgram_run (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cVertexAfterProgram C x).run (s, step) = (readMap C s.1.1.2.2 step).vertexAfter (x.run (s, step)) := by
  rw [vertexAfter_readMap]
  simp only [cVertexAfterProgram, cVertex, Program.comp_run, Program.fanout_run, cRot_run, idxsProgram_run, dropP_run,
    natProgram_run, filterWithProgram_run, iterListProgram_run, bandProgram_run, eqP_run, dReadProgram, dNameProgram, getDP_run, inProgram_run,
    entProgram_run, cNodes_run, cNames_run, readBlackProgram_run]
  apply List.map_congr_left
  intro j hj
  rw [length_range_filter_lt (by have := List.mem_range.mp hj; omega)]

/-- The iterates of the face successor from a dart, one per dart of the row. -/
def cFaceItersProgram (x : Program (CoreI G k) ℕ (coreIB G k) NB) : Program (CoreI G k) (List ℕ) (coreIB G k) nsB :=
  (iterListProgram 0).comp (((cPair.fanout cRot).fanout ((idxsProgram NB).comp cRot)).fanout x)

/-- Running the face iteration program returns the face orbit of the start dart. -/
theorem cFaceItersProgram_run (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cFaceItersProgram x).run (s, step) = (List.range (stepRot step).length).map fun j =>
      (readMap C s.1.1.2.2 step).face^[j] (x.run (s, step)) := by
  have hf : stepPos (stepPair step) (stepRot step) = (readMap C s.1.1.2.2 step).face := by
    funext c
    simp [stepPos, readMap, LiveMap.face, List.getD_eq_getElem?_getD]
  simp only [cFaceItersProgram, Program.comp_run, Program.fanout_run, cRot_run, cPair_run, idxsProgram_run,
    iterListProgram_run]
  apply List.map_congr_left
  intro j hj
  rw [Nat.add_zero, length_range_filter_lt (by have := List.mem_range.mp hj; omega)]
  simp only [iterPos, hf]

/-- **The run of a face up to a dart, at the row** (`LiveMap.faceRun`, one step per dart): the iterates of the face
successor before the dart. -/
def cFaceRunProgram (start stop : Program (CoreI G k) ℕ (coreIB G k) NB) : Program (CoreI G k) (List ℕ) (coreIB G k) nsB :=
  takeP (idxOfProgram stop (cFaceItersProgram start)) (cFaceItersProgram start)

/-- Running the face run program returns the face run between the two darts. -/
theorem cFaceRunProgram_run (C : CoreLabels) (start stop : Program (CoreI G k) ℕ (coreIB G k) NB)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cFaceRunProgram start stop).run (s, step) = (readMap C s.1.1.2.2 step).faceRun (start.run (s, step))
      (stop.run (s, step)) (readMap C s.1.1.2.2 step).count := by
  rw [LiveMap.faceRun_eq_take]
  simp only [cFaceRunProgram, takeP_run, idxOfProgram_run, cFaceItersProgram_run C]
  rfl

/-- The deleted corner of the shore L of the white bigon at the dart of the row (`LiveMap.bigonP`). -/
def cBigonPP (C : CoreLabels) : Program (CoreI G k) ℕ (coreIB G k) NB :=
  ifProgram (cShoreProgram C (getDP cDart cPair 0)) (getDP (dFaceProgram cRot cPair cDart) cPair 0) (getDP cDart cPair 0)

/-- The deleted corner of the shore R of the white bigon at the dart of the row (`LiveMap.bigonQ`). -/
def cBigonQP (C : CoreLabels) : Program (CoreI G k) ℕ (coreIB G k) NB :=
  ifProgram (cShoreProgram C (getDP cDart cPair 0)) (getDP cDart cPair 0) (getDP (dFaceProgram cRot cPair cDart) cPair 0)

/-- Running the program `cBigonPP C` on `(s, step)` returns `(readMap C s.1.1.2.2 step).bigonP
(stepDart step)`. -/
theorem cBigonPP_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cBigonPP C).run (s, step) = (readMap C s.1.1.2.2 step).bigonP (stepDart step) := by
  simp only [cBigonPP, cShoreProgram, dReadProgram, dFaceProgram, dNameProgram, ifProgram_run, Program.comp_run, Program.fanout_run, getDP_run,
    cDart_run, cPair_run, cRot_run, cNames_run, cNodes_run, readShoreProgram_run, LiveMap.bigonP, LiveMap.face]
  rfl

/-- Running the program `cBigonQP C` on `(s, step)` returns `(readMap C s.1.1.2.2 step).bigonQ
(stepDart step)`. -/
theorem cBigonQP_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cBigonQP C).run (s, step) = (readMap C s.1.1.2.2 step).bigonQ (stepDart step) := by
  simp only [cBigonQP, cShoreProgram, dReadProgram, dFaceProgram, dNameProgram, ifProgram_run, Program.comp_run, Program.fanout_run, getDP_run,
    cDart_run, cPair_run, cRot_run, cNames_run, cNodes_run, readShoreProgram_run, LiveMap.bigonQ, LiveMap.face]
  rfl

/-- The darts of the segment of the merged face (`LiveMap.chordDarts`). -/
def cChordDartsProgram (C : CoreLabels) : Program (CoreI G k) (List ℕ) (coreIB G k) nsB :=
  consP (dFaceProgram cRot cPair (cBigonQP C))
    (cFaceRunProgram (dFaceProgram cRot cPair (dFaceProgram cRot cPair (cBigonQP C))) (cBigonQP C))

/-- Running the program `cChordDartsProgram C` on `(s, step)` returns `(readMap C s.1.1.2.2
step).chordDarts (stepDart step)`. -/
theorem cChordDartsProgram_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cChordDartsProgram C).run (s, step) = (readMap C s.1.1.2.2 step).chordDarts (stepDart step) := by
  simp only [cChordDartsProgram, consP_run, cFaceRunProgram_run C, LiveMap.chordDarts, LiveMap.chordRun]
  simp only [dFaceProgram, getDP_run, cRot_run, cPair_run, cBigonQP_run C, LiveMap.face]
  rfl

/-- The shore and the name of a dart of the segment. -/
def cChordEntProgram (C : CoreLabels) : Program (ℕ × CoreI G k) (ℕ × (Bool × ℕ)) (prodBitEncoding NB (coreIB G k))
    (prodBitEncoding NB (prodBitEncoding BB NB)) :=
  (entProgram NB).fanout ((dReadProgram (inProgram cNodes) (inProgram cNames) (readShoreProgram C) (entProgram NB)).fanout
    (dNameProgram (inProgram cNames) (entProgram NB)))

/-- **The context of the move on the chord, read at the row** (`chordCtx`). -/
def cChordCtxProgram (C : CoreLabels) : Program (CoreI G k) ChordCtx (coreIB G k) chCB :=
  ((cDartCtxProgram C (cBigonPP C)).fanout ((cDartCtxProgram C (cBigonQP C)).fanout
    ((cDartCtxProgram C (dFaceProgram cRot cPair (cBigonPP C))).fanout (cDartCtxProgram C (dFaceProgram cRot cPair (cBigonQP C)))))).fanout
    (mapWithProgram (cChordDartsProgram C) (cChordEntProgram C))

/-- Running the program `cChordCtxProgram C` on `(s, step)` returns `chordCtx (readMap C s.1.1.2.2 step)
(stepDart step)`. -/
theorem cChordCtxProgram_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cChordCtxProgram C).run (s, step) = chordCtx (readMap C s.1.1.2.2 step) (stepDart step) := by
  have hfP : (dFaceProgram cRot cPair (cBigonPP C)).run (s, step) =
      (readMap C s.1.1.2.2 step).face ((readMap C s.1.1.2.2 step).bigonP (stepDart step)) := by
    simp only [dFaceProgram, getDP_run, cRot_run, cPair_run, cBigonPP_run C, LiveMap.face]
    rfl
  have hfQ : (dFaceProgram cRot cPair (cBigonQP C)).run (s, step) =
      (readMap C s.1.1.2.2 step).face ((readMap C s.1.1.2.2 step).bigonQ (stepDart step)) := by
    simp only [dFaceProgram, getDP_run, cRot_run, cPair_run, cBigonQP_run C, LiveMap.face]
    rfl
  simp only [cChordCtxProgram, Program.fanout_run, cDartCtxProgram_run C, cBigonPP_run C, cBigonQP_run C, hfP, hfQ,
    mapWithProgram_run, cChordDartsProgram_run C, chordCtx]
  congr 1
  apply List.map_congr_left
  intro o _
  simp only [cChordEntProgram, Program.fanout_run, entProgram_run, dReadProgram, dNameProgram, Program.comp_run, getDP_run, inProgram_run,
    cNodes_run, cNames_run, readShoreProgram_run]
  rfl

/-- **The darts of the move of tag 3, read at the row** (`t3Ctx` of the live map read at the row). -/
def t3CtxProgram (C : CoreLabels) : Program (CoreI G k) T3Ctx (coreIB G k) t3CB :=
  ((cDartCtxProgram C (cBigonPP C)).fanout ((cDartCtxProgram C (cBigonQP C)).fanout
    ((cDartCtxProgram C (dFaceProgram cRot cPair (cBigonQP C))).fanout (cDartCtxProgram C (dFaceProgram cRot cPair (cBigonPP C)))))).fanout
    (((cVertexAfterProgram C (dFaceProgram cRot cPair (cBigonQP C))).fanout
      (cVertexAfterProgram C (dFaceProgram cRot cPair (cBigonPP C)))).fanout (cChordCtxProgram C))

/-- Running the program `t3CtxProgram C` on `(s, step)` returns `t3Ctx (readMap C s.1.1.2.2 step)
(stepDart step)`. -/
theorem t3CtxProgram_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (t3CtxProgram C).run (s, step) = t3Ctx (readMap C s.1.1.2.2 step) (stepDart step) := by
  have hfP : (dFaceProgram cRot cPair (cBigonPP C)).run (s, step) =
      (readMap C s.1.1.2.2 step).face ((readMap C s.1.1.2.2 step).bigonP (stepDart step)) := by
    simp only [dFaceProgram, getDP_run, cRot_run, cPair_run, cBigonPP_run C, LiveMap.face]
    rfl
  have hfQ : (dFaceProgram cRot cPair (cBigonQP C)).run (s, step) =
      (readMap C s.1.1.2.2 step).face ((readMap C s.1.1.2.2 step).bigonQ (stepDart step)) := by
    simp only [dFaceProgram, getDP_run, cRot_run, cPair_run, cBigonQP_run C, LiveMap.face]
    rfl
  simp only [t3CtxProgram, Program.fanout_run, cDartCtxProgram_run C, cBigonPP_run C, cBigonQP_run C, hfP, hfQ,
    cVertexAfterProgram_run C, cChordCtxProgram_run C, t3Ctx]

variable {K : Type} [Field K] [StarRing K] (tab : FuseTables) (lt : ScaleLedgers G k)

/-- **The move of tag 3 at a state and a row, as one program** (`tag3Core`): the program of the move on the state,
the table read off the drawing and the row, and the darts of the move read at the row. -/
def tag3CP (C : CoreLabels) (pl : List ℕ) :
    Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  (tag3Program tab lt C pl).comp (cState.fanout ((readDataTabProgram C).fanout (t3CtxProgram C)))

/-- Running the program `tag3CP tab lt (ofTable T) (CompileProg.physList T)` on `(s, step)` returns
`tag3Core T tab lt s step`. -/
theorem tag3CP_run (T : ReplayTable K) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (tag3CP tab lt (ofTable T) (CompileProg.physList T)).run (s, step) = tag3Core T tab lt s step := by
  simp only [tag3CP, Program.comp_run, Program.fanout_run, readDataTabProgram_run, t3CtxProgram_run, tag3Core, cState,
    projectFirst_run]

end Core

end CoreProg

end SymPlGH.Record.Direct

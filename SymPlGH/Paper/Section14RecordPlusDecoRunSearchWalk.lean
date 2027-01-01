module

public import SymPlGH.Paper.Section14RecordPlusDecoRunSearchNbrs

/-!
# The walk along a graph of degree two as a program (Section 14.10, Lemma 14.47; Lemma 14.23)

The walk `degWalk` on letters is one fold with fuel (`degWalkP`, `degWalkP_run`): its state is the current and the
previous letter, the steps so far and a status (running, stopped with a tail, or stuck). Every round adds at most one
neighbour and one tail, so every state of the fold is linear in the fuel (`dwStepP_size`, `degWalkP_size`), when the
listed neighbours and the tails of the stopping test have bits linear in the context, whatever the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run notP notP_run
  optCaseE optCaseE_run)

section Spec

variable {σ : Type} (N : ℕ × ℕ → List ((ℕ × ℕ) × σ)) (stop : ℕ × ℕ → Option (List σ))

/-- The state of the walk: the current and the previous letter, the steps so far, and the status: running (`none`),
stopped with a tail (`some (some t)`) or stuck (`some none`). -/
abbrev WS (σ : Type) := ((ℕ × ℕ) × (ℕ × ℕ)) × (List σ × Option (Option (List σ)))

/-- The first listed neighbour of `cur` other than `prev`. -/
def nextNbr (prev cur : ℕ × ℕ) : Option ((ℕ × ℕ) × σ) := (N cur).find? (fun e => decide (e.1 ≠ prev))

/-- **One round of the walk.** -/
def dwStep (s : WS σ) : WS σ :=
  match s.2.2 with
  | some _ => s
  | none =>
      match stop s.1.1 with
      | some t => (s.1, (s.2.1, some (some t)))
      | none =>
          match nextNbr N s.1.2 s.1.1 with
          | some e => ((e.1, s.1.1), (s.2.1 ++ [e.2], none))
          | none => (s.1, (s.2.1, some none))

/-- The answer of a state of the walk. -/
def dwResult (s : WS σ) : Option (List σ) :=
  match s.2.2 with
  | some (some t) => some (s.2.1 ++ t)
  | _ => none

theorem dwStep_done (s : WS σ) (h : s.2.2.isSome) : dwStep N stop s = s := by
  unfold dwStep; cases hs : s.2.2 with
  | none => rw [hs] at h; simp at h
  | some _ => rfl

theorem foldl_dwStep_done {β : Type} : ∀ (xs : List β) (s : WS σ), s.2.2.isSome →
    xs.foldl (fun s _ => dwStep N stop s) s = s
  | [], _, _ => rfl
  | _ :: xs, s, h => by rw [List.foldl_cons, dwStep_done N stop s h, foldl_dwStep_done xs s h]

/-- **The fold of the rounds is the walk**: from a running state, after `fuel` rounds, the answer is the walk with
`fuel` steps, after the steps so far. -/
theorem foldl_dwStep {β : Type} : ∀ (xs : List β) (cur prev : ℕ × ℕ) (acc : List σ),
    dwResult (xs.foldl (fun s _ => dwStep N stop s) ((cur, prev), (acc, none))) =
      (degWalk N stop xs.length prev cur).map (acc ++ ·)
  | [], cur, prev, acc => rfl
  | _ :: xs, cur, prev, acc => by
      rw [List.foldl_cons, List.length_cons, degWalk]
      cases hs : stop cur with
      | some t =>
          have : dwStep N stop ((cur, prev), (acc, none)) = ((cur, prev), (acc, some (some t))) := by
            simp [dwStep, hs]
          rw [this, foldl_dwStep_done N stop xs _ rfl]
          rfl
      | none =>
          cases hf : (N cur).find? (fun e => decide (e.1 ≠ prev)) with
          | some e =>
              have : dwStep N stop ((cur, prev), (acc, none)) = ((e.1, cur), (acc ++ [e.2], none)) := by
                simp only [dwStep, nextNbr, hs, hf]
              rw [this, foldl_dwStep xs e.1 cur (acc ++ [e.2])]
              simp only [Option.map_map]
              congr 1
              funext l
              simp
          | none =>
              have : dwStep N stop ((cur, prev), (acc, none)) = ((cur, prev), (acc, some none)) := by
                simp only [dwStep, nextNbr, hs, hf]
              rw [this, foldl_dwStep_done N stop xs _ rfl]
              rfl

end Spec

/-! ## The program -/

section Prog

variable {σ : Type} {eS : BitEncoding σ} {I : Type} {eI : BitEncoding I}
  (NP : Program ((ℕ × ℕ) × I) (List ((ℕ × ℕ) × σ)) (prodBitEncoding NNB eI) (listBitEncoding (prodBitEncoding NNB eS)))
  (SP : Program ((ℕ × ℕ) × I) (Option (List σ)) (prodBitEncoding NNB eI) (optionBitEncoding (listBitEncoding eS)))

/-- The encoding of the state of the walk. -/
abbrev wSB (eS : BitEncoding σ) : BitEncoding (WS σ) :=
  prodBitEncoding (prodBitEncoding NNB NNB)
    (prodBitEncoding (listBitEncoding eS) (optionBitEncoding (optionBitEncoding (listBitEncoding eS))))

/-- The listed neighbours at an input. -/
def nbrsAt (i : I) (x : ℕ × ℕ) : List ((ℕ × ℕ) × σ) := NP.run (x, i)

/-- The stopping test at an input. -/
def stopAtI (i : I) (x : ℕ × ℕ) : Option (List σ) := SP.run (x, i)

/-- Equality of two pairs of numbers, as a program. -/
def eqPairP {Y : Type} {eY : BitEncoding Y} (a b : Program Y (ℕ × ℕ) eY NNB) : Program Y Bool eY BB :=
  andP (eqNatP ((projectFirst NB NB).comp a) ((projectFirst NB NB).comp b))
    (eqNatP ((projectSecond NB NB).comp a) ((projectSecond NB NB).comp b))

@[simp] theorem eqPairP_run {Y : Type} {eY : BitEncoding Y} (a b : Program Y (ℕ × ℕ) eY NNB) (y : Y) :
    (eqPairP a b).run y = decide (a.run y = b.run y) := by
  simp only [eqPairP, andP_run, eqNatP_run, Program.comp_run, projectFirst_run, projectSecond_run]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, Prod.ext_iff]
  exact ⟨fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩, fun h => ⟨decide_eq_true h.1, decide_eq_true h.2⟩⟩

open Classical in
/-- The first entry of a list, if any, as a program (no default entry needed). -/
def headE {Y A : Type} {eY : BitEncoding Y} {eA : BitEncoding A} (l : Program Y (List A) eY (listBitEncoding eA)) :
    Program Y (Option A) eY (optionBitEncoding eA) :=
  if h : Nonempty A then headP l (Classical.choice h) else constant _ _ none

@[simp] theorem headE_run {Y A : Type} {eY : BitEncoding Y} {eA : BitEncoding A}
    (l : Program Y (List A) eY (listBitEncoding eA)) (y : Y) : (headE l).run y = (l.run y).head? := by
  unfold headE
  split_ifs with h
  · exact headP_run l _ y
  · cases hl : l.run y with
    | nil => simp [constant_run]
    | cons a _ => exact absurd ⟨a⟩ h

/-- **The first listed neighbour other than the previous letter, as a program.** -/
def nextP : Program (WS σ × I) (Option ((ℕ × ℕ) × σ)) (prodBitEncoding (wSB eS) eI)
    (optionBitEncoding (prodBitEncoding NNB eS)) :=
  let cp := (projectFirst (prodBitEncoding NNB NNB) _).comp (projectFirst (wSB eS) eI)
  headE (filterWithProgram (NP.comp (((projectFirst NNB NNB).comp cp).fanout (projectSecond _ eI)))
    (notP (eqPairP ((projectFirst NNB eS).comp (entProgram _)) (inProgram ((projectSecond NNB NNB).comp cp)))))

theorem nextP_run (s : WS σ) (i : I) : (nextP NP).run (s, i) = nextNbr (nbrsAt NP i) s.1.2 s.1.1 := by
  simp only [nextP, nextNbr, nbrsAt, headE_run, filterWithProgram_run, notP_run, eqPairP_run, Program.comp_run,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, Program.fanout_run]
  rw [← List.head?_filter]
  congr 1

/-- **One round of the walk, as a program.** -/
def dwStepP : Program (WS σ × I) (WS σ) (prodBitEncoding (wSB eS) eI) (wSB eS) :=
  let s : Program (WS σ × I) (WS σ) (prodBitEncoding (wSB eS) eI) (wSB eS) := projectFirst _ eI
  let i : Program (WS σ × I) I (prodBitEncoding (wSB eS) eI) eI := projectSecond _ eI
  let cp := (projectFirst (prodBitEncoding NNB NNB) _).comp s
  let cur := (projectFirst NNB NNB).comp cp
  let ac := (projectSecond (prodBitEncoding NNB NNB) _).comp s
  let acc := (projectFirst (listBitEncoding eS) _).comp ac
  let st := (projectSecond (listBitEncoding eS) _).comp ac
  ifProgram ((optionIsSome _).comp st) s
    (optCaseE (SP.comp (cur.fanout i))
      ((inProgram cp).fanout ((inProgram acc).fanout ((optionSome _).comp ((optionSome _).comp (entProgram _)))))
      (optCaseE (nextP NP)
        ((((projectFirst NNB eS).comp (entProgram _)).fanout (inProgram cur)).fanout
          ((appP (inProgram acc) (singleProgram ((projectSecond NNB eS).comp (entProgram _)))).fanout (constant _ _ none)))
        (cp.fanout (acc.fanout (constant _ _ (some none))))))

theorem dwStepP_run (s : WS σ) (i : I) : (dwStepP NP SP).run (s, i) = dwStep (nbrsAt NP i) (stopAtI SP i) s := by
  obtain ⟨⟨cur, prev⟩, acc, st⟩ := s
  cases st with
  | some v => simp [dwStepP, dwStep, ifProgram_run, optionIsSome_run]
  | none =>
      simp only [dwStepP, dwStep, ifProgram_run, Program.comp_run, optionIsSome_run, projectFirst_run, projectSecond_run,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, optCaseE_run, Program.fanout_run, stopAtI]
      cases hs : SP.run ((cur, prev).1, i) with
      | some t => simp [hs, optionSome_run]
      | none =>
          simp only [nextP_run]
          cases nextNbr (nbrsAt NP i) prev cur <;> simp [appP_run, singleProgram_run, constant_run]

variable (cN dN cS dS : ℕ)
  (hN : ∀ x i, ∀ e ∈ NP.run (x, i), (prodBitEncoding NNB eS).size e ≤ cN * eI.size i + dN)
  (hS : ∀ x i t, SP.run (x, i) = some t → (listBitEncoding eS).size t ≤ cS * eI.size i + dS)

include hN hS in
/-- **A round grows the state by at most the bits of one neighbour and one tail.** -/
theorem dwStepP_size (s : WS σ) (i : I) :
    (wSB eS).size ((dwStepP NP SP).run (s, i)) ≤ (wSB eS).size s + (4 * cN + cS) * eI.size i + (4 * dN + dS + 8) := by
  rw [dwStepP_run]
  obtain ⟨⟨cur, prev⟩, acc, st⟩ := s
  have hm : (4 * cN + cS) * eI.size i = 4 * (cN * eI.size i) + cS * eI.size i := by ring
  rw [hm]
  cases st with
  | some v => simp only [dwStep]; omega
  | none =>
      cases hs : stopAtI SP i cur with
      | some t =>
          have ht := hS cur i t hs
          simp only [dwStep, hs, wSB, prodBitEncoding_size, optionBitEncoding_size_some, optionBitEncoding_size_none]
          omega
      | none =>
          cases hn : nextNbr (nbrsAt NP i) prev cur with
          | some e =>
              have hmem : e ∈ NP.run (cur, i) := List.mem_of_find?_eq_some hn
              have he := hN cur i e hmem
              have hsn := lsize_snoc eS acc e.2
              simp only [dwStep, hs, hn, wSB, prodBitEncoding_size, optionBitEncoding_size_none] at he hsn ⊢
              omega
          | none =>
              simp only [dwStep, hs, hn, wSB, prodBitEncoding_size, optionBitEncoding_size_some,
                optionBitEncoding_size_none]
              omega

/-- The answer of a state of the walk, as a program. -/
def dwResultP : Program (WS σ) (Option (List σ)) (wSB eS) (optionBitEncoding (listBitEncoding eS)) :=
  let ac := (projectSecond (prodBitEncoding NNB NNB) _).comp (Program.identity (wSB eS))
  let acc := (projectFirst (listBitEncoding eS) _).comp ac
  let st := (projectSecond (listBitEncoding eS) _).comp ac
  optCaseE st (optCaseE (entProgram _) ((optionSome _).comp (appP (inProgram (inProgram acc)) (entProgram _))) (constant _ _ none))
    (constant _ _ none)

theorem dwResultP_run (s : WS σ) : (dwResultP (eS := eS)).run s = dwResult s := by
  obtain ⟨cp, acc, st⟩ := s
  rcases st with _ | _ | t <;> simp [dwResultP, dwResult, optCaseE_run, constant_run, optionSome_run, appP_run]

theorem dwResult_size (s : WS σ) :
    (optionBitEncoding (listBitEncoding eS)).size (dwResult s) ≤ (wSB eS).size s + 1 := by
  obtain ⟨cp, acc, st⟩ := s
  rcases st with _ | _ | t
  · simp [dwResult]
  · simp [dwResult]
  · have := lsize_append_le eS acc t
    simp only [dwResult, wSB, prodBitEncoding_size, optionBitEncoding_size_some]
    omega

variable {J β : Type} {eJ : BitEncoding J} {eB : BitEncoding β}
  (fuelL : Program J (List β) eJ (listBitEncoding eB)) (cur prev : Program J (ℕ × ℕ) eJ NNB)
  (acc : Program J (List σ) eJ (listBitEncoding eS)) (ctx : Program J I eJ eI)

/-- The state of the walk after its rounds, one round for each entry of the fuel list. -/
def dwFoldP : Program J (WS σ) eJ (wSB eS) :=
  (linFold (wSB eS) eI (dwStepP NP SP) (4 * cN + cS) (4 * dN + dS + 8) (dwStepP_size NP SP cN dN cS dS hN hS)).comp
    (((cur.fanout prev).fanout (acc.fanout (constant _ _ none))).fanout (mapWithProgram fuelL (inProgram ctx)))

/-- **The walk along a graph of degree two, as a program**: from `cur`, reached from `prev`, after the steps `acc`,
with one round for each entry of the fuel list. -/
def degWalkP : Program J (Option (List σ)) eJ (optionBitEncoding (listBitEncoding eS)) :=
  dwResultP.comp (dwFoldP NP SP cN dN cS dS hN hS fuelL cur prev acc ctx)

/-- **The program runs the walk** with fuel the length of the fuel list. -/
theorem degWalkP_run (j : J) : (degWalkP NP SP cN dN cS dS hN hS fuelL cur prev acc ctx).run j =
    (degWalk (nbrsAt NP (ctx.run j)) (stopAtI SP (ctx.run j)) (fuelL.run j).length (prev.run j) (cur.run j)).map
      (acc.run j ++ ·) := by
  simp only [degWalkP, dwFoldP, Program.comp_run, Program.fanout_run, linFold_run, mapWithProgram_run, inProgram_run,
    constant_run, dwResultP_run, List.foldl_map, dwStepP_run]
  exact foldl_dwStep _ _ _ _ _ _

theorem lsize_const (l : List β) (i : I) :
    (listBitEncoding eI).size (l.map fun _ => i) = 2 * (l.length * (eI.size i + 1) + 1) := by
  induction l with
  | nil => simp [listBitEncoding_size, listEncodingTokenCount]
  | cons a l ih =>
      rw [List.map_cons, listBitEncoding_size_cons', ih, List.length_cons]
      ring

/-- **The answer of the walk is linear in its fuel**: at most the bits of the start, and `a + b` bits of the
context for each round, `a, b` the growth of one round. -/
theorem degWalkP_size (j : J) :
    (optionBitEncoding (listBitEncoding eS)).size ((degWalkP NP SP cN dN cS dS hN hS fuelL cur prev acc ctx).run j) ≤
      (wSB eS).size ((cur.run j, prev.run j), (acc.run j, none)) +
        (4 * cN + cS + (4 * dN + dS + 8)) * (2 * ((fuelL.run j).length * (eI.size (ctx.run j) + 1) + 1)) + 1 := by
  have h := dwResult_size (eS := eS) ((dwFoldP NP SP cN dN cS dS hN hS fuelL cur prev acc ctx).run j)
  have hf := foldl_size_le (wSB eS) eI (fun s x => (dwStepP NP SP).run (s, x)) (4 * cN + cS) (4 * dN + dS + 8)
    (dwStepP_size NP SP cN dN cS dS hN hS) ((cur.run j, prev.run j), (acc.run j, none))
    ((fuelL.run j).map fun _ => ctx.run j)
  rw [lsize_const] at hf
  have e1 : (degWalkP NP SP cN dN cS dS hN hS fuelL cur prev acc ctx).run j =
      dwResult ((dwFoldP NP SP cN dN cS dS hN hS fuelL cur prev acc ctx).run j) := by
    simp only [degWalkP, Program.comp_run, dwResultP_run]
  have e2 : (dwFoldP NP SP cN dN cS dS hN hS fuelL cur prev acc ctx).run j =
      ((fuelL.run j).map fun _ => ctx.run j).foldl (fun s x => (dwStepP NP SP).run (s, x))
        ((cur.run j, prev.run j), (acc.run j, none)) := by
    simp only [dwFoldP, Program.comp_run, Program.fanout_run, linFold_run, mapWithProgram_run, inProgram_run, constant_run]
  rw [e1]
  rw [e2] at h ⊢
  omega

end Prog

end SymPlGH.Paper.Section14Record

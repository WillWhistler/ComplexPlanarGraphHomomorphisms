module

public import SymPlGH.Paper.Section14RecordPlusDecoRunChainRoots
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold

@[expose] public section

attribute [local simp] Function.swap

/-!
# Greedy splicing of the pieces of a ribbon as a program (Section 14.10, 'Runs and ribbons')

The pieces and the chains of a ribbon are written as tuples (`PieceSrc.code`, `Piece.code`, `Chain.code`; the two ends
of a chain as a list, so that the size of a splice is at most the sizes of its two chains). The splice of two chains
(`spliceTwoP`), the first splice of a chain with a later one (`spliceFirstP`) and greedy splicing with fuel the number
of chains (`spliceChainsP`) are programs; their runs are `spliceTwo`, `spliceFirst` and `spliceChains`
(`spliceTwoP_run`, `spliceFirstP_run`, `spliceChainsP_run`), for an adjacency test given by a program. Greedy
splicing is one fold whose state never grows (`loopStepP_size`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run revProgram revProgram_run idxOfProgram idxOfProgram_run idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run notP notP_run optCaseE optCaseE_run)

/-! ## Codes of pieces and chains -/

/-- The tuple of the source of a piece: `false` with the occurrence of a root, `true` with the slot. -/
abbrev PSC := Bool × OB × (ℕ × ℕ)
/-- The encoding of the tuple of the source of a piece. -/
abbrev PSCB : BitEncoding PSC := prodBitEncoding BB (prodBitEncoding OBB (prodBitEncoding NB NB))
/-- The tuple of a piece. -/
abbrev PC := PSC × Bool
/-- The encoding of the tuple of a piece. -/
abbrev PCB : BitEncoding PC := prodBitEncoding PSCB BB
/-- The tuple of a chain: its pieces and the list of its two ends. -/
abbrev CC := List PC × List OB
/-- The encoding of the tuple of a chain. -/
abbrev CCB : BitEncoding CC := prodBitEncoding (listBitEncoding PCB) (listBitEncoding OBB)
/-- The encoding of a list of chains. -/
abbrev CCsB : BitEncoding (List CC) := listBitEncoding CCB

/-- The tuple of the source of a piece. -/
def PieceSrc.code : PieceSrc → PSC
  | .root B => (false, B.code, (0, 0))
  | .slot i c => (true, (0, 0, 0, false), (i, c))

/-- The tuple of a piece. -/
def Piece.code (p : Piece) : PC := (p.src.code, p.flip)

/-- The tuple of a chain. -/
def Chain.code (C : Chain) : CC := (C.1.map Piece.code, [C.2.1.code, C.2.2.code])

/-- The default occurrence tuple. -/
abbrev ob0 : OB := (0, 0, 0, false)

/-- A piece tuple traversed the other way. -/
def flipC (x : PC) : PC := (x.1, !x.2)

/-- A chain tuple traversed the other way. -/
def revC (C : CC) : CC := ((C.1.map flipC).reverse, C.2.reverse)

/-- The first end of a chain tuple. -/
def endA (C : CC) : OB := C.2.getD 0 ob0
/-- The second end of a chain tuple. -/
def endB (C : CC) : OB := C.2.getD 1 ob0

/-- **The splice of two chain tuples** (as `spliceTwo`). -/
def spliceTwoC (adj : OB → OB → Bool) (C D : CC) : Option CC :=
  if adj (endB C) (endA D) then some (C.1 ++ D.1, [endA C, endB D])
  else if adj (endB C) (endB D) then some (C.1 ++ (revC D).1, [endA C, endA D])
  else if adj (endA C) (endA D) then some ((revC C).1 ++ D.1, [endB C, endB D])
  else if adj (endA C) (endB D) then some ((revC C).1 ++ (revC D).1, [endB C, endA D])
  else none

theorem code_rev (C : Chain) : (Chain.rev C).code = revC C.code := by
  obtain ⟨l, a, b⟩ := C
  simp [Chain.rev, Chain.code, revC, flipC, Piece.code, List.map_reverse]

theorem spliceTwoC_code (adj : OccBlock → OccBlock → Bool) (C D : Chain) :
    spliceTwoC (fun x y => adj (OccBlock.ofCode x) (OccBlock.ofCode y)) C.code D.code =
      (spliceTwo adj C D).map Chain.code := by
  obtain ⟨l, a, b⟩ := C
  obtain ⟨m, c, d⟩ := D
  unfold spliceTwoC spliceTwo
  simp only [Chain.code, endA, endB, List.getD_cons_zero, List.getD_cons_succ, OccBlock.ofCode_code]
  by_cases h1 : adj b c <;> simp only [h1, ite_true, ite_false, Option.map_some, Bool.false_eq_true]
  · simp [Chain.code]
  by_cases h2 : adj b d <;> simp only [h2, ite_true, ite_false, Option.map_some, Bool.false_eq_true]
  · simp [Chain.code, Chain.rev, revC, flipC, Piece.code, List.map_reverse, Function.comp_def]
  by_cases h3 : adj a c <;> simp only [h3, ite_true, ite_false, Option.map_some, Bool.false_eq_true]
  · simp [Chain.code, Chain.rev, revC, flipC, Piece.code, List.map_reverse, Function.comp_def]
  by_cases h4 : adj a d <;> simp only [h4, ite_true, ite_false, Option.map_some, Option.map_none,
    Bool.false_eq_true]
  simp [Chain.code, Chain.rev, revC, flipC, Piece.code, List.map_reverse, Function.comp_def]

/-! ## Greedy splicing on any type -/

section Generic

variable {β : Type} (st : β → β → Option β)

/-- The first splice of `C` with a later chain (as `spliceFirst`). -/
def spliceFirstG (C : β) : List β → Option (List β)
  | [] => none
  | D :: rest => match st C D with
    | some E => some (E :: rest)
    | none => (spliceFirstG C rest).map (D :: ·)

/-- Greedy splicing (as `spliceChains`). -/
def spliceChainsG : ℕ → List β → List β
  | 0, cs => cs
  | _ + 1, [] => []
  | fuel + 1, C :: rest => match spliceFirstG st C rest with
    | some cs => spliceChainsG fuel cs
    | none => C :: spliceChainsG fuel rest

theorem spliceFirst_eq (adj : OccBlock → OccBlock → Bool) (C : Chain) :
    ∀ l, spliceFirst adj C l = spliceFirstG (spliceTwo adj) C l
  | [] => rfl
  | D :: rest => by
      simp only [spliceFirst, spliceFirstG]
      cases spliceTwo adj C D <;> simp [spliceFirst_eq adj C rest]

theorem spliceChains_eq (adj : OccBlock → OccBlock → Bool) :
    ∀ fuel l, spliceChains adj fuel l = spliceChainsG (spliceTwo adj) fuel l
  | 0, l => rfl
  | _ + 1, [] => rfl
  | fuel + 1, C :: rest => by
      simp only [spliceChains, spliceChainsG, spliceFirst_eq]
      cases spliceFirstG (spliceTwo adj) C rest <;> simp [spliceChains_eq adj fuel]

variable {γ : Type} (st' : γ → γ → Option γ) (g : β → γ)

theorem spliceFirstG_map (h : ∀ C D, st' (g C) (g D) = (st C D).map g) (C : β) :
    ∀ l, spliceFirstG st' (g C) (l.map g) = (spliceFirstG st C l).map (List.map g)
  | [] => rfl
  | D :: rest => by
      simp only [List.map_cons, spliceFirstG, h]
      cases st C D <;> simp [spliceFirstG_map h C rest, Option.map_map, Function.comp_def]

theorem spliceChainsG_map (h : ∀ C D, st' (g C) (g D) = (st C D).map g) :
    ∀ fuel l, spliceChainsG st' fuel (l.map g) = (spliceChainsG st fuel l).map g
  | 0, l => rfl
  | _ + 1, [] => rfl
  | fuel + 1, C :: rest => by
      simp only [List.map_cons, spliceChainsG, spliceFirstG_map st st' g h]
      cases spliceFirstG st C rest <;> simp [spliceChainsG_map h fuel]

/-- The flag list of the splices of `C` with the later chains. -/
def flagsOf (C : β) (l : List β) : List ℕ := l.map fun D => if (st C D).isSome then 1 else 0

/-- **The first splice by its position**: the first later chain that splices, replaced by the splice. -/
theorem spliceFirstG_pos (C : β) (d : β) : ∀ l : List β,
    spliceFirstG st C l =
      if (flagsOf st C l).idxOf 1 < l.length then
        some (l.take ((flagsOf st C l).idxOf 1) ++ [((l.map (st C)).getD ((flagsOf st C l).idxOf 1) none).getD d] ++
          l.drop ((flagsOf st C l).idxOf 1 + 1))
      else none
  | [] => by simp [spliceFirstG, flagsOf]
  | D :: rest => by
      have ih := spliceFirstG_pos C d rest
      simp only [spliceFirstG, flagsOf, List.map_cons] at ih ⊢
      cases h : st C D with
      | some E => simp
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
          rw [List.idxOf_cons_ne _ (by decide), ih]
          split_ifs with hc <;> simp_all

/-- One step of greedy splicing on the pair of the chains still to read and the finished chains (reversed). -/
def loopStep (s : List β × List β) : List β × List β :=
  match s.1 with
  | [] => s
  | C :: rest => match spliceFirstG st C rest with
    | some cs => (cs, s.2)
    | none => (rest, C :: s.2)

theorem loopStep_iter {ι : Type} : ∀ (xs : List ι) (cs acc : List β),
    (fun s => s.2.reverse ++ s.1) (xs.foldl (fun s _ => loopStep st s) (cs, acc)) =
      acc.reverse ++ spliceChainsG st xs.length cs
  | [], cs, acc => rfl
  | x :: xs, [], acc => by
      have e := loopStep_iter xs [] acc
      simp only [List.foldl_cons, List.length_cons, spliceChainsG]
      rw [show loopStep st ([], acc) = ([], acc) from rfl]
      simp only at e ⊢
      rw [e]
      cases xs.length <;> rfl
  | x :: xs, C :: rest, acc => by
      have e := loopStep_iter xs
      simp only [List.foldl_cons, List.length_cons, spliceChainsG]
      cases h : spliceFirstG st C rest with
      | some cs =>
          rw [show loopStep st (C :: rest, acc) = (cs, acc) by simp [loopStep, h]]
          exact e cs acc
      | none =>
          rw [show loopStep st (C :: rest, acc) = (rest, C :: acc) by simp [loopStep, h]]
          have e' := e rest (C :: acc)
          simp only at e' ⊢
          rw [e']
          simp

end Generic

/-! ## Sizes -/

theorem lsize_eq_sum {α : Type} (e : BitEncoding α) :
    ∀ l : List α, (listBitEncoding e).size l = 2 + (l.map fun x => 2 * (e.size x + 1)).sum
  | [] => by simp [listBitEncoding_size, listEncodingTokenCount]
  | x :: l => by rw [listBitEncoding_size_cons', lsize_eq_sum e l]; simp; ring

theorem lsize_getD_le' {α : Type} (e : BitEncoding α) (l : List α) (i : ℕ) (d : α) :
    2 * (e.size (l.getD i d) + 1) + 2 ≤ (listBitEncoding e).size l + 2 * (e.size d + 1) := by
  rw [lsize_eq_sum]
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun x => 2 * (e.size x + 1)) (List.getElem_mem hi))
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem size_flipC (x : PC) : PCB.size (flipC x) = PCB.size x := by
  simp [flipC, prodBitEncoding_size, boolBitEncoding_size]

theorem size_revC_pieces (C : CC) : (listBitEncoding PCB).size (revC C).1 = (listBitEncoding PCB).size C.1 := by
  simp only [revC, lsize_eq_sum, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def, size_flipC]

/-- A bound on the size of the default end. -/
def ob0Size : ℕ := OBB.size ob0

theorem size_two_ends (C D : CC) (i j : ℕ) :
    (listBitEncoding OBB).size [C.2.getD i ob0, D.2.getD j ob0] ≤
      (listBitEncoding OBB).size C.2 + (listBitEncoding OBB).size D.2 + 4 * (ob0Size + 1) := by
  have h1 := lsize_getD_le' OBB C.2 i ob0
  have h2 := lsize_getD_le' OBB D.2 j ob0
  rw [lsize_eq_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold ob0Size
  omega

theorem size_spliceTwoC (adj : OB → OB → Bool) (C D E : CC) (h : spliceTwoC adj C D = some E) :
    CCB.size E ≤ CCB.size C + CCB.size D + 4 * (ob0Size + 1) := by
  have hp : ∀ l m : List PC, (listBitEncoding PCB).size (l ++ m) + 2 =
      (listBitEncoding PCB).size l + (listBitEncoding PCB).size m := fun l m => listBitEncoding_size_append _ l m
  have rC := size_revC_pieces C
  have rD := size_revC_pieces D
  unfold spliceTwoC at h
  simp only [CCB, prodBitEncoding_size]
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp only [endA, endB]
  · have := hp C.1 D.1; have := size_two_ends C D 0 1; omega
  · have := hp C.1 (revC D).1; have := size_two_ends C D 0 0; omega
  · have := hp (revC C).1 D.1; have := size_two_ends C D 1 1; omega
  · have := hp (revC C).1 (revC D).1; have := size_two_ends C D 1 0; omega

theorem size_spliceFirstG (adj : OB → OB → Bool) (C : CC) :
    ∀ (l cs : List CC), spliceFirstG (spliceTwoC adj) C l = some cs →
      CCsB.size cs + 2 * (CCB.size C + 1) ≤ CCsB.size l + 2 * (CCB.size C + 1) + 2 * CCB.size C + 8 * (ob0Size + 1)
  | [], cs, h => by simp [spliceFirstG] at h
  | D :: rest, cs, h => by
      simp only [spliceFirstG] at h
      cases hE : spliceTwoC adj C D with
      | some E =>
          rw [hE] at h
          simp only [Option.some.injEq] at h
          subst h
          have := size_spliceTwoC adj C D E hE
          simp only [CCsB, listBitEncoding_size_cons']
          omega
      | none =>
          rw [hE] at h
          obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp h
          have := size_spliceFirstG adj C rest cs' h'
          simp only [CCsB, listBitEncoding_size_cons'] at this ⊢
          omega

/-! ## The programs -/

section Prog

variable {I : Type} {eI : BitEncoding I}
  (adjP : Program ((OB × OB) × I) Bool (prodBitEncoding (prodBitEncoding OBB OBB) eI) BB)

/-- The adjacency of two occurrence tuples at an input. -/
def adjAt (i : I) (x y : OB) : Bool := adjP.run ((x, y), i)

section Two

variable {J : Type} {eJ : BitEncoding J} (i : Program J I eJ eI) (C D : Program J CC eJ CCB)

/-- The pieces of a chain tuple. -/
abbrev pcsP (C : Program J CC eJ CCB) : Program J (List PC) eJ (listBitEncoding PCB) := (projectFirst _ _).comp C
/-- The first end of a chain tuple. -/
abbrev endAP (C : Program J CC eJ CCB) : Program J OB eJ OBB :=
  getDP (natProgram 0) ((projectSecond (listBitEncoding PCB) _).comp C) ob0
/-- The second end of a chain tuple. -/
abbrev endBP (C : Program J CC eJ CCB) : Program J OB eJ OBB :=
  getDP (natProgram 1) ((projectSecond (listBitEncoding PCB) _).comp C) ob0

/-- A piece tuple traversed the other way, as a map body. -/
def flipBodyP {K : Type} {eK : BitEncoding K} : Program (PC × K) PC (prodBitEncoding PCB eK) PCB :=
  ((projectFirst PSCB BB).comp (entProgram PCB)).fanout (notP ((projectSecond PSCB BB).comp (entProgram PCB)))

/-- The pieces of a chain tuple traversed the other way. -/
abbrev revPcsP (C : Program J CC eJ CCB) : Program J (List PC) eJ (listBitEncoding PCB) :=
  revProgram (mapWithProgram (pcsP C) flipBodyP)

/-- The test of adjacency of two ends. -/
abbrev adjTestP (x y : Program J OB eJ OBB) : Program J Bool eJ BB := adjP.comp ((x.fanout y).fanout i)

/-- A chain tuple from its pieces and its two ends. -/
abbrev mkCP (l : Program J (List PC) eJ (listBitEncoding PCB)) (x y : Program J OB eJ OBB) :
    Program J (Option CC) eJ (optionBitEncoding CCB) :=
  (optionSome CCB).comp (l.fanout (EvenProg.consP x (singleProgram y)))

/-- **The splice of two chain tuples as a program.** -/
def spliceTwoP : Program J (Option CC) eJ (optionBitEncoding CCB) :=
  ifProgram (adjTestP adjP i (endBP C) (endAP D)) (mkCP (appP (pcsP C) (pcsP D)) (endAP C) (endBP D))
    (ifProgram (adjTestP adjP i (endBP C) (endBP D)) (mkCP (appP (pcsP C) (revPcsP D)) (endAP C) (endAP D))
      (ifProgram (adjTestP adjP i (endAP C) (endAP D)) (mkCP (appP (revPcsP C) (pcsP D)) (endBP C) (endBP D))
        (ifProgram (adjTestP adjP i (endAP C) (endBP D)) (mkCP (appP (revPcsP C) (revPcsP D)) (endBP C) (endAP D))
          (constant _ _ none))))

theorem spliceTwoP_run (j : J) : (spliceTwoP adjP i C D).run j = spliceTwoC (adjAt adjP (i.run j)) (C.run j) (D.run j) := by
  unfold spliceTwoP spliceTwoC
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, adjAt, getDP_run, natProgram_run, projectFirst_run,
    projectSecond_run, endA, endB, appP_run, revProgram_run, mapWithProgram_run, flipBodyP, entProgram_run, notP_run, optionSome_run,
    EvenProg.consP_run, singleProgram_run, constant_run, revC]
  have hf : ∀ l : List PC, (l.map fun a => (a.1, !a.2)) = l.map flipC := fun l => rfl
  simp only [hf]
  split_ifs <;> simp_all

end Two

/-- The input of the first splice: a chain, the later chains, and the input. -/
abbrev SFI := (CC × List CC) × I
/-- The encoding of the input of the first splice. -/
abbrev SFIB : BitEncoding (SFI (I := I)) := prodBitEncoding (prodBitEncoding CCB CCsB) eI

/-- The body of the splices of the chain with the later chains. -/
abbrev sfBodyP : Program (CC × SFI (I := I)) (Option CC) (prodBitEncoding CCB (SFIB (eI := eI))) (optionBitEncoding CCB) :=
  spliceTwoP adjP ((projectSecond _ eI).comp (projectSecond CCB _))
    ((projectFirst CCB CCsB).comp ((projectFirst _ eI).comp (projectSecond CCB _))) (entProgram CCB)

/-- **The first splice of a chain with a later chain as a program.** -/
def spliceFirstP : Program (SFI (I := I)) (Option (List CC)) (SFIB (eI := eI)) (optionBitEncoding CCsB) :=
  let l : Program (SFI (I := I)) (List CC) (SFIB (eI := eI)) CCsB :=
    (projectSecond CCB CCsB).comp (projectFirst _ eI)
  let opts := mapWithProgram l (sfBodyP adjP)
  let flags := mapWithProgram opts (ifProgram ((optionIsSome CCB).comp (entProgram _)) (natProgram 1) (natProgram 0))
  let j := idxOfProgram (natProgram 1) flags
  ifProgram (ltP j (lengthProgram l))
    ((optionSome CCsB).comp (appP (appP (takeP j l)
      (singleProgram (optCaseE (getDP j opts none) (entProgram CCB) (constant _ CCB ([], [])))))
      (dropP (EvenProg.addP j (natProgram 1)) l)))
    (constant _ _ none)

theorem spliceFirstP_run (C : CC) (l : List CC) (i : I) :
    (spliceFirstP adjP).run ((C, l), i) = spliceFirstG (spliceTwoC (adjAt adjP i)) C l := by
  rw [spliceFirstG_pos _ C ([], [])]
  unfold spliceFirstP flagsOf
  have hb : ∀ D : CC, (sfBodyP adjP).run (D, ((C, l), i)) = spliceTwoC (adjAt adjP i) C D := by
    intro D
    rw [sfBodyP, spliceTwoP_run]
    rfl
  simp only [ifProgram_run, ltP_run, idxOfProgram_run, mapWithProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    lengthProgram_run, entProgram_run, natProgram_run, hb, List.map_map, Function.comp_def, optionIsSome_run, optionSome_run,
    appP_run, takeP_run, singleProgram_run, dropP_run, EvenProg.addP_run, constant_run, getDP_run]
  split
  · simp only [optCaseE_run, getDP_run, mapWithProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, hb,
      idxOfProgram_run, natProgram_run, mapWithProgram_run, ifProgram_run, optionIsSome_run, entProgram_run, constant_run]
    simp only [List.map_map, Function.comp_def]
    split <;> simp_all
  · next h => simp only [decide_eq_true_eq] at h; simp [h]

/-- The state of greedy splicing: the chains still to read and the finished chains, reversed. -/
abbrev LSB : BitEncoding (List CC × List CC) := prodBitEncoding CCsB CCsB

/-- **One step of greedy splicing as a program.** -/
def loopStepP : Program ((List CC × List CC) × I) (List CC × List CC) (prodBitEncoding LSB eI) LSB :=
  let cs : Program ((List CC × List CC) × I) (List CC) (prodBitEncoding LSB eI) CCsB :=
    (projectFirst CCsB CCsB).comp (projectFirst LSB eI)
  let acc : Program ((List CC × List CC) × I) (List CC) (prodBitEncoding LSB eI) CCsB :=
    (projectSecond CCsB CCsB).comp (projectFirst LSB eI)
  let hd := getDP (natProgram 0) cs ([], [])
  let tl := dropP (natProgram 1) cs
  ifProgram (isNatProgram (lengthProgram cs) 0) (projectFirst LSB eI)
    (optCaseE ((spliceFirstP adjP).comp ((hd.fanout tl).fanout (projectSecond LSB eI)))
      ((entProgram CCsB).fanout (inProgram acc))
      (tl.fanout (EvenProg.consP hd acc)))

theorem loopStepP_run (s : List CC × List CC) (i : I) :
    (loopStepP adjP).run (s, i) = loopStep (spliceTwoC (adjAt adjP i)) s := by
  obtain ⟨cs, acc⟩ := s
  unfold loopStepP loopStep
  cases cs with
  | nil => simp
  | cons C rest =>
      simp only [ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run, projectFirst_run, List.length_cons,
        Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ite_false, optCaseE_run, Program.fanout_run,
        getDP_run, natProgram_run, dropP_run, projectSecond_run, spliceFirstP_run, List.getD_cons_zero, List.drop_succ_cons,
        List.drop_zero]
      cases spliceFirstG (spliceTwoC (adjAt adjP i)) C rest <;> simp

theorem loopStepP_size (s : List CC × List CC) (i : I) :
    LSB.size ((loopStepP adjP).run (s, i)) ≤ LSB.size s + 0 * eI.size i + 16 * (ob0Size + 1) := by
  rw [loopStepP_run]
  obtain ⟨cs, acc⟩ := s
  unfold loopStep
  cases cs with
  | nil => simp
  | cons C rest =>
      simp only
      cases h : spliceFirstG (spliceTwoC (adjAt adjP i)) C rest with
      | some cs' =>
          have := size_spliceFirstG (adjAt adjP i) C rest cs' h
          simp only [LSB, prodBitEncoding_size, CCsB, listBitEncoding_size_cons'] at this ⊢
          omega
      | none =>
          simp only [LSB, prodBitEncoding_size, CCsB, listBitEncoding_size_cons']
          omega

/-- **Greedy splicing as a program**, with fuel the number of chains. -/
def spliceChainsP : Program (List CC × I) (List CC) (prodBitEncoding CCsB eI) CCsB :=
  let cs : Program (List CC × I) (List CC) (prodBitEncoding CCsB eI) CCsB := projectFirst CCsB eI
  let fold := (linFold LSB eI (loopStepP adjP) 0 (16 * (ob0Size + 1)) (loopStepP_size adjP)).comp
    ((cs.fanout (constant _ CCsB [])).fanout (mapWithProgram ((idxsProgram CCB).comp cs) (inProgram (projectSecond CCsB eI))))
  appP (revProgram ((projectSecond CCsB CCsB).comp fold)) ((projectFirst CCsB CCsB).comp fold)

theorem spliceChainsP_run (l : List CC) (i : I) :
    (spliceChainsP adjP).run (l, i) = spliceChainsG (spliceTwoC (adjAt adjP i)) l.length l := by
  have key := loopStep_iter (spliceTwoC (adjAt adjP i)) ((List.range l.length).map fun _ => i) l []
  simp only [List.length_map, List.length_range, List.reverse_nil, List.nil_append, List.foldl_map] at key
  rw [← key]
  simp only [spliceChainsP, appP_run, revProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, linFold_run, mapWithProgram_run, idxsProgram_run, inProgram_run, loopStepP_run, List.foldl_map]

/-- **Greedy splicing of chains as a program**: when the program tests the adjacency of the occurrences, its run is
`spliceChains` with fuel the number of chains. -/
theorem spliceChainsP_spec (adj : OccBlock → OccBlock → Bool) (i : I)
    (hadj : ∀ a b : OccBlock, adjP.run ((a.code, b.code), i) = adj a b) (cs : List Chain) :
    (spliceChainsP adjP).run (cs.map Chain.code, i) = (spliceChains adj cs.length cs).map Chain.code := by
  rw [spliceChainsP_run, List.length_map, spliceChains_eq]
  have hst : ∀ C D : Chain, spliceTwoC (adjAt adjP i) C.code D.code = (spliceTwo adj C D).map Chain.code := by
    intro C D
    rw [← spliceTwoC_code]
    congr 1
    funext x y
    simp only [adjAt]
    rw [← hadj, OccBlock.code_ofCode, OccBlock.code_ofCode]
  exact spliceChainsG_map _ _ _ hst _ _

end Prog

end SymPlGH.Paper.Section14Record

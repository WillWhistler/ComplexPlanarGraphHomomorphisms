module

public import SymPlGH.Paper.Section14PlusDiscFamilyLamFlat
public import SymPlGH.Paper.Section14PlusDiscFamilyScansProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyLamIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyTakeTreeProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyOcc
public import SymPlGH.Paper.Section14RecordPlusDecoProgramValid
public import SymPlGH.Even.Direct.TD.TDOracleMixLeafP

/-!
# The written-out local tensor of a disc of the family, as a program (Lemma 14.36)

The tokens from the disc number `t` of the family on (`nds`) are one pass over the tokens (`ndsStep`); the tokens of
the local tensor in the port of that disc follow its first token as one complete composite (`takeDTrees`); the pass
in reverse order over them (`rpStepT`, every list cut after `H + 1` tokens) writes them out, and the expression of the
tokens is read back (`exprOfTokensProgram`). Where the written-out local tensor has at most `H` tokens, the program
prints it (`lamGP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (WInfo winfo WIB wIsB windowsOf windowsOf_getD windowsProgram windowsProgram_run
  PB TB ifProgram ifProgram_run optCase optCase_run matePort matePort_run tokOn)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  takeP takeP_run dropP dropP_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram
  singleProgram_run isNatProgram isNatProgram_run)

variable {P : PlusData}

/-! ## The tokens from the disc number `t` on -/

/-- One step of the pass for `nds`: the number of discs still to pass, whether the disc is reached, the tokens. -/
def ndsStep (s : ℕ × Bool × List (DTok P)) (x : DTok P) : ℕ × Bool × List (DTok P) :=
  if s.2.1 then (s.1, true, s.2.2 ++ [x])
  else if isDiscTok x then (if s.1 = 0 then (0, true, [x]) else (s.1 - 1, false, [])) else s

theorem ndsStep_done : ∀ (xs : List (DTok P)) (c : ℕ) (acc : List (DTok P)),
    xs.foldl ndsStep (c, true, acc) = (c, true, acc ++ xs)
  | [], c, acc => by simp
  | x :: xs, c, acc => by
      rw [List.foldl_cons]; simp only [ndsStep, ↓reduceIte]; rw [ndsStep_done xs]; simp

theorem ndsStep_fold : ∀ (xs : List (DTok P)) (t : ℕ), (xs.foldl ndsStep (t, false, [])).2.2 = nds xs t
  | [], t => rfl
  | x :: xs, t => by
      rw [List.foldl_cons]
      simp only [ndsStep, Bool.false_eq_true, ↓reduceIte, nds]
      by_cases hx : isDiscTok x = true
      · simp only [hx, ↓reduceIte]
        by_cases ht : t = 0
        · simp [ht, ndsStep_done]
        · simp only [ht, ↓reduceIte]; exact ndsStep_fold xs (t - 1)
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]; exact ndsStep_fold xs t

/-! ## The pass for `nds` as a program -/

/-- The encoding of the states of the pass for `nds`. -/
abbrev ndsStB (P : PlusData) : BitEncoding (ℕ × Bool × List (DTok P)) := prodBitEncoding NB (prodBitEncoding BB (dtoksBits P))

/-- One step of the pass for `nds`, as a program. -/
def ndsStepP : Program ((ℕ × Bool × List (DTok P)) × DTok P) (ℕ × Bool × List (DTok P))
    (prodBitEncoding (ndsStB P) (dtokBits P)) (ndsStB P) :=
  let s : Program _ (ℕ × Bool × List (DTok P)) _ (ndsStB P) := projectFirst _ _
  let x : Program _ (DTok P) _ (dtokBits P) := projectSecond _ _
  let c : Program _ ℕ _ NB := (projectFirst _ _).comp s
  let dn : Program _ Bool _ BB := (projectFirst _ _).comp ((projectSecond _ _).comp s)
  let acc : Program _ (List (DTok P)) _ (dtoksBits P) := (projectSecond _ _).comp ((projectSecond _ _).comp s)
  ifProgram dn (c.fanout ((constant _ BB true).fanout (appP acc (singleProgram x))))
    (ifProgram (SymPlGH.Record.Direct.CompileProg.notP (SymPlGH.Evaluation.Odd.Record.EvenProg.ltP
        (constant _ NB 5) ((projectFirst _ _).comp x)))
      (ifProgram (isNatProgram c 0) ((constant _ NB 0).fanout ((constant _ BB true).fanout (singleProgram x)))
        ((SymPlGH.Evaluation.Odd.Record.EvenProg.subP c (constant _ NB 1)).fanout
          ((constant _ BB false).fanout (constant _ (dtoksBits P) []))))
      s)

theorem ndsStepP_run (s : ℕ × Bool × List (DTok P)) (x : DTok P) : ndsStepP.run (s, x) = ndsStep s x := by
  obtain ⟨c, d, acc⟩ := s
  simp only [ndsStepP, ndsStep, isDiscTok, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    Program.fanout_run, constant_run, appP_run, singleProgram_run, isNatProgram_run,
    SymPlGH.Record.Direct.CompileProg.notP_run, SymPlGH.Evaluation.Odd.Record.EvenProg.ltP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.subP_run]
  cases d
  · by_cases h5 : x.1 ≤ 5
    · simp [h5, show ¬ (5 < x.1) by omega]
      by_cases hc : c = 0 <;> simp [hc]
    · simp [h5, show (5 < x.1) by omega]
  · simp

theorem ndsStep_size (s : ℕ × Bool × List (DTok P)) (x : DTok P) :
    (ndsStB P).size (ndsStep s x) ≤ (ndsStB P).size s + 4 * (dtokBits P).size x + 8 := by
  obtain ⟨c, d, acc⟩ := s
  have hb : ∀ b : Bool, BB.size b = 1 := fun b => by cases b <;> rfl
  have hS : ∀ (c' : ℕ) (d' : Bool) (a' : List (DTok P)), (ndsStB P).size (c', d', a') =
      2 * natBitEncoding.size c' + 1 + (2 * BB.size d' + 1 + (dtoksBits P).size a') := by
    intro c' d' a'; simp only [ndsStB, prodBitEncoding_size]
  have hnil := lsize_nil (dtokBits P)
  have hsnoc := lsize_snoc (dtokBits P) acc x
  have hsub : natBitEncoding.size (c - 1) ≤ natBitEncoding.size c := natBitEncoding_size_mono (Nat.sub_le c 1)
  have hsing := lsize_singleton (dtokBits P) x
  have hacc := lsize_ge_length (dtokBits P) acc
  have hz : natBitEncoding.size 0 = 0 := rfl
  simp only [ndsStep]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp only [hS, hb, dtoksBits] at * <;> omega
  · simp only [↓reduceIte, hS, hb, dtoksBits] at *; omega

/-- **The tokens from the disc number `t` on**, as a program. -/
def ndsP {I : Type} {eI : BitEncoding I} (ts : Program I (List (DTok P)) eI (dtoksBits P)) (t : Program I ℕ eI NB) :
    Program I (List (DTok P)) eI (dtoksBits P) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((linFold (ndsStB P) (dtokBits P) ndsStepP 4 8
    (fun s x => by rw [ndsStepP_run]; exact ndsStep_size s x)).comp
    ((t.fanout ((constant _ BB false).fanout (constant _ (dtoksBits P) []))).fanout ts)))

theorem ndsP_run {I : Type} {eI : BitEncoding I} (ts : Program I (List (DTok P)) eI (dtoksBits P))
    (t : Program I ℕ eI NB) (x : I) : (ndsP ts t).run x = nds (ts.run x) (t.run x) := by
  simp only [ndsP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, projectSecond_run]
  simp only [ndsStepP_run]
  exact ndsStep_fold _ _

/-! ## The pass in reverse order, every list cut after `H + 1` tokens -/

section RP

variable (H b : ℕ) (wins : List WInfo) (n0 : ℕ) (letters : List Letter)

/-- The leaf address of a letter, from the first leaf address. -/
def lamLfOf (l : Letter) : ℕ := n0 + 1 + letters.idxOf l

/-- **One step of the pass in reverse order, every list cut after `H + 1` tokens.** -/
def rpStepT (st : List (List CToken)) (t : DTok P) : List (List CToken) :=
  if t.1 = 11 then (st.getD 0 [] ++ st.getD 1 [] ++ [compTok]).take (H + 1) :: st.drop 2
  else if t.1 = 12 then (st.getD 0 [] ++ st.getD 1 [] ++ [tensTok]).take (H + 1) :: st.drop 2
  else if t.1 = 9 ∨ t.1 = 10 then (leafTokOf b wins n0 (lamLfOf n0 letters) t).take (H + 1) :: st
  else st

/-- **Where the written-out composite has at most `H` tokens, the cut pass writes it out.** -/
theorem rpFoldT : ∀ (l : STerm P) (st : List (List CToken)),
    (sFlatT b wins n0 (lamLfOf n0 letters) l).length ≤ H →
    (Term.stoks l).reverse.foldl (rpStepT H b wins n0 letters) st = sFlatT b wins n0 (lamLfOf n0 letters) l :: st
  | .atom a, st, h => by
      simp only [Term.stoks, List.reverse_singleton, List.foldl_cons, List.foldl_nil, rpStepT]
      simp only [sFlatT] at h
      simp [leafTokOf, sFlatT, List.take_of_length_le (show (pieceToks b wins n0 (lamLfOf n0 letters) a).length ≤ H + 1
        by omega)]
  | .ident w, st, h => by
      simp only [Term.stoks, List.reverse_singleton, List.foldl_cons, List.foldl_nil, rpStepT]
      simp only [sFlatT] at h
      simp [leafTokOf, sFlatT, List.take_of_length_le (show (identToks b wins n0 (lamLfOf n0 letters) w).length ≤ H + 1
        by omega)]
  | .comp f g, st, h => by
      simp only [sFlatT, List.length_append, List.length_singleton] at h
      simp only [Term.stoks, List.reverse_cons, List.reverse_append, List.foldl_append]
      rw [rpFoldT g st (by omega), rpFoldT f _ (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, rpStepT, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_succ_cons, List.drop_zero, sFlatT]
      rw [List.take_of_length_le (by simp; omega)]
  | .tensor f g, st, h => by
      simp only [sFlatT, List.length_append, List.length_singleton] at h
      simp only [Term.stoks, List.reverse_cons, List.reverse_append, List.foldl_append]
      rw [rpFoldT g st (by omega), rpFoldT f _ (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, rpStepT, show (12 : ℕ) ≠ 11 by omega, ↓reduceIte,
        List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, sFlatT]
      rw [List.take_of_length_le (by simp; omega)]

end RP

/-! ## The sizes of the tokens of a leaf -/

section Sizes

/-- A token of a port `m` with a small tag. -/
def PortTok (m0 : ℕ) (ps : List (ℕ × Bool)) (t : CToken) : Prop :=
  t.1 ≤ 9 ∧ t.2.1 = 0 ∧ t.2.2.2 = (0, false) ∧ (t.2.2.1.1 = 0 ∨ t.2.2.1.1 = m0 ∨ t.2.2.1.1 ∈ ps.map Prod.fst)

theorem idPortsT_tok (m0 : ℕ) (ps : List (ℕ × Bool)) : ∀ t ∈ idPortsT m0 ps, PortTok m0 ps t := by
  intro t ht
  unfold idPortsT at ht
  split_ifs at ht
  · simp at ht; subst ht; simp [PortTok, idTok]
  · simp only [List.mem_append, List.mem_map, List.mem_replicate] at ht
    rcases ht with ⟨p, hp, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨by simp [idTok], rfl, rfl, Or.inr (Or.inr (List.mem_map_of_mem hp))⟩
    · simp [PortTok, tensTok]

theorem nestLastT_tok (ps : List (ℕ × Bool)) (m0 : ℕ) : ∀ l : List (ℕ × Bool), (∀ p ∈ l, p ∈ ps) →
    ∀ t ∈ nestLastT cupPre cupPost (fun q => [cupTok q]) l, PortTok m0 ps t
  | [], _, t, ht => by simp [nestLastT] at ht
  | [x], hl, t, ht => by
      simp [nestLastT] at ht; subst ht
      exact ⟨by simp [cupTok], rfl, rfl, Or.inr (Or.inr (List.mem_map_of_mem (hl x (by simp))))⟩
  | x :: y :: l, hl, t, ht => by
      simp only [nestLastT, List.mem_append] at ht
      have hx := hl x (by simp)
      rcases ht with (ht | ht) | ht
      · simp only [cupPre, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨by simp [cupTok], rfl, rfl, Or.inr (Or.inr (List.mem_map_of_mem hx))⟩
        · exact ⟨by simp [idTok], rfl, rfl, Or.inr (Or.inr (List.mem_map_of_mem hx))⟩
      · exact nestLastT_tok ps m0 (y :: l) (fun p hp => hl p (List.mem_cons_of_mem _ hp)) t ht
      · simp only [cupPost, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨by simp [idTok], rfl, rfl, Or.inr (Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))⟩
        all_goals simp [PortTok, tensTok, compTok]

theorem cupPortsT_tok (m0 : ℕ) (ps : List (ℕ × Bool)) : ∀ t ∈ cupPortsT m0 ps, PortTok m0 ps t := by
  intro t ht
  unfold cupPortsT at ht
  split_ifs at ht
  · simp at ht; subst ht; simp [PortTok, idTok]
  · exact nestLastT_tok ps m0 ps (fun p hp => hp) t ht

theorem portTok_size {m0 : ℕ} {ps : List (ℕ × Bool)} {t : CToken} (h : PortTok m0 ps t) (B : ℕ)
    (hm0 : natBitEncoding.size m0 ≤ B) (hps : ∀ p ∈ ps, natBitEncoding.size p.1 ≤ B) :
    ctokenBits.size t ≤ 4 * B + 30 := by
  obtain ⟨k, a, ⟨m, β⟩, ⟨m', β'⟩⟩ := t
  obtain ⟨hk, ha, hw, hmm⟩ := h
  simp only at hk ha hw hmm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  subst ha
  have hk' : natBitEncoding.size k ≤ natBitEncoding.size 9 := natBitEncoding_size_mono hk
  have h9 : natBitEncoding.size 9 = 4 := by rw [natBitEncoding_size_eq_natSize]; decide
  have hb : ∀ b : Bool, boolBitEncoding.size b = 1 := fun b => by cases b <;> rfl
  have hmB : natBitEncoding.size m ≤ B := by
    rcases hmm with h0 | h0 | h0
    · subst h0; rw [natBitEncoding_size_eq_natSize]; simp
    · subst h0; exact hm0
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h0; exact hps p hp
  have hz : natBitEncoding.size 0 = 0 := rfl
  simp only [ctokenBits, SymPlGH.Record.Direct.cportBits, prodBitEncoding_size, hb, hz]
  omega

end Sizes

/-! ## Folds whose steps grow the state by at most a square of their entry -/

section Quad

variable {S E : Type} (SE : BitEncoding S) (EE : BitEncoding E)

theorem foldl_size_le_quad (f : S → E → S) (a b : ℕ)
    (h : ∀ s x, SE.size (f s x) ≤ SE.size s + a * (EE.size x + 1) ^ 2 + b) :
    ∀ (s : S) (xs : List E), SE.size (xs.foldl f s) ≤ SE.size s + (a + b) * ((listBitEncoding EE).size xs) ^ 2
  | s, [] => by simp
  | s, x :: xs => by
      rw [List.foldl_cons, listBitEncoding_size_cons']
      have h1 := foldl_size_le_quad f a b h (f s x) xs
      have h2 := h s x
      set L := (listBitEncoding EE).size xs
      set d := EE.size x + 1
      have h3 : (a + b) * (L + 2 * d) ^ 2 ≥ (a + b) * L ^ 2 + (a * d ^ 2 + b) := by
        have hd : d ≥ 1 := by simp [d]
        have hd2 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hd
        have e : (L + 2 * d) ^ 2 = L ^ 2 + (4 * L * d + 4 * d ^ 2) := by ring
        rw [e, Nat.mul_add, Nat.mul_add]
        have : a * d ^ 2 + b ≤ (a + b) * (4 * d ^ 2) := by
          rw [Nat.add_mul]
          have : b ≤ b * (4 * d ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
          have : a * d ^ 2 ≤ a * (4 * d ^ 2) := Nat.mul_le_mul_left _ (by omega)
          omega
        omega
      have : 2 * (EE.size x + 1) = 2 * d := rfl
      nlinarith

/-- **A fold whose steps grow the state by at most `a · (|x| + 1)² + b`**, as a program. -/
def quadFold (client : Program (S × E) S (prodBitEncoding SE EE) SE) (a b : ℕ)
    (h : ∀ s x, SE.size (client.run (s, x)) ≤ SE.size s + a * (EE.size x + 1) ^ 2 + b) :
    Program (S × List E) S (prodBitEncoding SE (listBitEncoding EE)) SE :=
  threadedListFold SE EE client (a + b + 1) 3 (by
    intro initial entries consumed remaining hsplit
    rw [monomialMajorant_eval]
    have hf := foldl_size_le_quad SE EE (fun s x => client.run (s, x)) a b h initial consumed
    have hc : (listBitEncoding EE).size consumed ≤ (listBitEncoding EE).size entries := by
      rw [hsplit]; exact listBitEncoding_size_append_le EE consumed remaining
    have hin : (inputEncoding SE EE).size (initial, entries) = 2 * SE.size initial + 1 +
        (listBitEncoding EE).size entries := prodBitEncoding_size _ _ _
    unfold stateAfter
    rw [hin]
    set L := (listBitEncoding EE).size entries
    set s0 := SE.size initial
    have h1 : (listBitEncoding EE).size consumed ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hc 2
    have h2 : L ^ 2 ≤ (2 * s0 + 1 + L + 1) ^ 3 := by
      have : L ≤ 2 * s0 + 1 + L + 1 := by omega
      calc L ^ 2 ≤ (2 * s0 + 1 + L + 1) ^ 2 := Nat.pow_le_pow_left this 2
        _ ≤ (2 * s0 + 1 + L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : s0 ≤ (2 * s0 + 1 + L + 1) ^ 3 := by
      have : s0 ≤ 2 * s0 + 1 + L + 1 := by omega
      exact le_trans this (Nat.le_self_pow (by omega) _)
    nlinarith)

@[simp] theorem quadFold_run (client : Program (S × E) S (prodBitEncoding SE EE) SE) (a b : ℕ)
    (h : ∀ s x, SE.size (client.run (s, x)) ≤ SE.size s + a * (EE.size x + 1) ^ 2 + b) (s : S) (xs : List E) :
    (quadFold SE EE client a b h).run (s, xs) = xs.foldl (fun s x => client.run (s, x)) s := rfl

end Quad

/-! ## The tokens of a leaf, as a program -/

section LeafProg

/-- The context of the pass: the windows of the program of the expansion and its first leaf address. -/
abbrev LamCtx : Type := List WInfo × ℕ

/-- The encoding of the context. -/
abbrev lamCtxBits : BitEncoding LamCtx := prodBitEncoding wIsB NB

variable (b : ℕ) (letters : List Letter)

variable {X : Type} {eX : BitEncoding X} (winsP : Program X (List WInfo) eX wIsB) (n0P : Program X ℕ eX NB)

/-- The string of a port cut after `b` letters, from the windows. -/
def capPortP' : Program (SItem × X) Word (prodBitEncoding sitemBits eX) WB :=
  let q : Program (SItem × X) SItem _ sitemBits := entProgram _
  let w : Program (SItem × X) WInfo _ WIB := getDP ((projectFirst NB BB).comp q) (inProgram winsP) (winfo b [])
  takeP (natProgram b) (ifProgram ((projectSecond NB BB).comp q)
    ((mapFramedList matePort).comp ((projectFirst _ BB).comp ((projectSecond _ _).comp w)))
    ((projectFirst _ _).comp w))

/-- A symbolic string spelled, each port cut after `b` letters. -/
def capWP (wd : Program X (List SItem) eX swBits) : Program X Word eX WB := flatMapWithProgram wd (capPortP' b winsP)

theorem capWP_run (wd : Program X (List SItem) eX swBits) (x : X) :
    (capWP b winsP wd).run x = sCapW b (winsP.run x) (wd.run x) := by
  simp only [capWP, flatMapWithProgram_run, sCapW]
  apply List.flatMap_congr
  intro q _
  obtain ⟨i, d⟩ := q
  have hm : matePort.run = mate := funext matePort_run
  cases d <;> simp [capPortP', ifProgram_run, getDP_run, hm]

/-- The leaf ports of the letters of a word, as a program. -/
def leafPortsP (wd : Program X Word eX WB) : Program X (List (ℕ × Bool)) eX SymPlGH.Record.Direct.CompileProg.RB :=
  mapWithProgram wd ((addP (addP (inProgram n0P) (natProgram 1))
    ((firstIndexFramedList PB).comp ((entProgram PB).fanout (constant _ WB letters)))).fanout (constant _ BB false))

theorem leafPortsP_run (wd : Program X Word eX WB) (x : X) :
    (leafPortsP letters n0P wd).run x = (wd.run x).map fun l => (lamLfOf (n0P.run x) letters l, false) := by
  simp [leafPortsP, lamLfOf, firstIndexFramedList_run]

variable (tP : Program X (DTok P) eX (dtokBits P))

/-- **The tokens of a leaf token**, as a program. -/
def leafTokP : Program X (List CToken) eX TB :=
  let words : Program X (List (List SItem)) eX (listBitEncoding swBits) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp tP)
  let pc : Program X (Option (SPiece P)) eX (optionBitEncoding (spieceBits P)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tP))
  let fields : Program (SPiece P × X) _ _ _ :=
    (injOutP _ SPiece.fields SPiece.fields_injective).comp (entProgram (spieceBits P))
  let tgt : Program (SPiece P × X) (List SItem) _ swBits :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fields))
  let ex : Program (SPiece P × X) (Option (CExpr P.R.signature)) _ _ :=
    (projectFirst _ _).comp ((projectSecond _ _).comp fields)
  let capT := capWP b (inProgram winsP) tgt
  let halfT : Program (SPiece P × X) Word _ WB := takeP (natDivProgram (lengthProgram capT) 2) capT
  ifProgram (isNatProgram ((projectFirst _ _).comp tP) 9)
    (optCase pc ⟨.local, none, [], []⟩
      (ifProgram (isNatProgram ((projectFirst _ _).comp fields) 0)
        (toTokensP ((optionGetD compressBits (CExpr.identity (0, false))).comp ex))
        (cupPortsTP (inProgram n0P) (leafPortsP letters (inProgram n0P) halfT)))
      (constant _ TB [idTok (0, false)]))
    (idPortsTP n0P (leafPortsP letters n0P (capWP b winsP (getDP (natProgram 0) words []))))

theorem leafTokP_run (x : X) :
    (leafTokP b letters winsP n0P tP).run x =
      leafTokOf b (winsP.run x) (n0P.run x) (lamLfOf (n0P.run x) letters) (tP.run x) := by
  simp only [leafTokP, leafTokOf, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run]
  by_cases h9 : (tP.run x).1 = 9
  · simp only [h9, decide_true, ↓reduceIte, optCase_run]
    rcases hp : (tP.run x).2.2.1 with _ | ⟨k, e, s, tg⟩
    · simp only [Program.comp_run, projectFirst_run, projectSecond_run, hp]
      simp [pieceToks, CExpr.tokens]
    · simp only [Program.comp_run, projectFirst_run, projectSecond_run, hp, Option.getD_some, pieceToks]
      cases k
      · cases e <;> rfl
      all_goals
        simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, injOutP_run,
          entProgram_run, SPiece.fields, pieceKindCode, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte,
          ne_eq, not_false_eq_true, cupPortsTP_run, inProgram_run, leafPortsP_run, takeP_run, natDivProgram_run,
          lengthProgram_run, capWP_run, projectSecond_run, halfL]
        rfl
  · simp only [h9, decide_false, Bool.false_eq_true, ↓reduceIte, idPortsTP_run, leafPortsP_run, capWP_run,
      getDP_run, natProgram_run, identToks, List.headD_eq_head?_getD]
    simp [List.getD_eq_getElem?_getD, List.head?_eq_getElem?]

end LeafProg

/-! ## The size of the tokens of a leaf -/

section LeafSize

variable (b : ℕ) (letters : List Letter)

theorem length_sCapW (wins : List WInfo) (w : List SItem) : (sCapW b wins w).length ≤ b * w.length := by
  induction w with
  | nil => simp [sCapW]
  | cons q w ih =>
      simp only [sCapW, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have : (List.take b (if q.2 = true then List.map mate (wins.getD q.1 (winfo b [])).2.1
          else (wins.getD q.1 (winfo b [])).1)).length ≤ b := by simp
      nlinarith

theorem length_idPortsT (m0 : ℕ) (ps : List (ℕ × Bool)) : (idPortsT m0 ps).length ≤ 2 * ps.length + 1 := by
  unfold idPortsT; split_ifs <;> simp; omega

theorem length_nestLastT : ∀ l : List (ℕ × Bool), (nestLastT cupPre cupPost (fun q => [cupTok q]) l).length ≤
    6 * l.length
  | [] => by simp [nestLastT]
  | [x] => by simp [nestLastT]
  | x :: y :: l => by
      have := length_nestLastT (y :: l)
      simp only [nestLastT, List.length_append, cupPre, cupPost, List.length_cons, List.length_nil] at this ⊢
      omega

theorem length_cupPortsT (m0 : ℕ) (ps : List (ℕ × Bool)) : (cupPortsT m0 ps).length ≤ 6 * ps.length + 1 := by
  unfold cupPortsT; split_ifs
  · simp
  · have := length_nestLastT ps; omega

theorem natSize_lamLfOf (n0 : ℕ) (l : Letter) :
    natBitEncoding.size (lamLfOf n0 letters l) ≤ natBitEncoding.size n0 + natBitEncoding.size (1 + letters.length) + 1 := by
  have h1 : lamLfOf n0 letters l ≤ n0 + (1 + letters.length) := by
    unfold lamLfOf; have := List.idxOf_le_length (a := l) (l := letters); omega
  have h2 := natBitEncoding_size_mono h1
  have h3 := natBitEncoding_size_add_le n0 (1 + letters.length)
  omega

theorem ports_tok_size (n0 : ℕ) (w : Word) (ps : List (ℕ × Bool)) (hps : ps = w.map fun l => (lamLfOf n0 letters l, false))
    (t : CToken) (ht : PortTok n0 ps t) :
    ctokenBits.size t ≤ 4 * (natBitEncoding.size n0 + natBitEncoding.size (1 + letters.length) + 1) + 30 := by
  refine portTok_size ht _ (by omega) ?_
  intro p hp
  rw [hps] at hp
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
  exact natSize_lamLfOf letters n0 l

theorem dtok_pc_le (t : DTok P) : (optionBitEncoding (spieceBits P)).size t.2.2.1 ≤ (dtokBits P).size t := by
  obtain ⟨tg, wsd, pc, lc, fl⟩ := t
  simp only [dtokBits]
  rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size]
  simp only
  omega

/-- The bound on the size of the tokens of a leaf. -/
def leafBound (X : ℕ) : ℕ := 2 * ((6 * b * X + 2) * (4 * (X + natBitEncoding.size (1 + letters.length) + 1) + 31) + 1) + X + 8

theorem leafBound_ge (X : ℕ) : 126 ≤ leafBound b letters X := by
  unfold leafBound
  have : 2 * 31 ≤ (6 * b * X + 2) * (4 * (X + natBitEncoding.size (1 + letters.length) + 1) + 31) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem leafTokOf_size (t : DTok P) (wins : List WInfo) (n0 : ℕ) :
    TB.size (leafTokOf b wins n0 (lamLfOf n0 letters) t) ≤
      leafBound b letters ((prodBitEncoding (dtokBits P) lamCtxBits).size (t, (wins, n0))) := by
  set Xs := (prodBitEncoding (dtokBits P) lamCtxBits).size (t, (wins, n0))
  have hX : (prodBitEncoding (dtokBits P) lamCtxBits).size (t, (wins, n0)) =
      2 * (dtokBits P).size t + 1 + (2 * wIsB.size wins + 1 + natBitEncoding.size n0) := by
    simp only [lamCtxBits, prodBitEncoding_size]
  obtain ⟨h1, h2, -, -⟩ := dtok_size_ge t
  have hN0 : natBitEncoding.size n0 ≤ Xs := by omega
  have hT : (dtokBits P).size t ≤ Xs := by omega
  have hM : ∀ (w : Word) (ps : List (ℕ × Bool)), ps = w.map (fun l => (lamLfOf n0 letters l, false)) →
      ∀ tok, PortTok n0 ps tok → ctokenBits.size tok ≤ 4 * (Xs + natBitEncoding.size (1 + letters.length) + 1) + 30 := by
    intro w ps hps tok htok
    have := ports_tok_size letters n0 w ps hps tok htok
    omega
  have hcount : ∀ (w : List SItem), swBits.size w ≤ Xs → (sCapW b wins w).length ≤ b * Xs := by
    intro w hw
    have := length_sCapW b wins w
    have := lsize_ge_length sitemBits w
    have : b * w.length ≤ b * Xs := Nat.mul_le_mul_left _ (by simp only [swBits] at hw; omega)
    omega
  unfold leafTokOf leafBound
  split_ifs with h9
  · rcases hpc : t.2.2.1 with _ | a
    · simp only [Option.getD_none, pieceToks, ↓reduceIte, Option.getD_none, CExpr.tokens]
      rw [lsize_singleton]
      have : ctokenBits.size (idTok (0, false)) ≤ 30 := by
        simp only [ctokenBits, SymPlGH.Record.Direct.cportBits, prodBitEncoding_size, idTok]
        decide
      have : 2 * 31 ≤ (6 * b * Xs + 2) * (4 * (Xs + natBitEncoding.size (1 + letters.length) + 1) + 31) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · simp only [Option.getD_some, pieceToks]
      have hps : (spieceBits P).size a ≤ Xs := by
        have := dtok_pc_le t
        rw [hpc, optionBitEncoding_size_some] at this; omega
      have hfa : (spieceBits P).size a = 2 * natBitEncoding.size (pieceKindCode a.kind) + 1 +
          (2 * (optionBitEncoding (compressBits (S := P.R.signature))).size a.expr + 1 +
            (2 * swBits.size a.src + 1 + swBits.size a.tgt)) := by
        simp only [spieceBits, injBits_size, SPiece.fields, prodBitEncoding_size]
      split_ifs with hk
      · have he : TB.size (a.expr.getD (CExpr.identity (0, false))).tokens ≤ Xs + 70 := by
          cases hae : a.expr with
          | none =>
            simp only [Option.getD_none, CExpr.tokens]; rw [lsize_singleton]
            have : ctokenBits.size (idTok (0, false)) ≤ 30 := by
              simp only [ctokenBits, SymPlGH.Record.Direct.cportBits, prodBitEncoding_size, idTok]; decide
            omega
          | some e =>
            simp only [Option.getD_some]
            have : compressBits.size e = TB.size e.tokens := rfl
            rw [hae, optionBitEncoding_size_some] at hfa
            omega
        have : 2 * 31 ≤ (6 * b * Xs + 2) * (4 * (Xs + natBitEncoding.size (1 + letters.length) + 1) + 31) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · have hlen := hcount a.tgt (by omega)
        have hh : (halfL (sCapW b wins a.tgt)).length ≤ b * Xs := by
          simp only [halfL, List.length_take]; omega
        have hb := lsize_le_of_forall ctokenBits (4 * (Xs + natBitEncoding.size (1 + letters.length) + 1) + 30)
          (cupPortsT n0 ((halfL (sCapW b wins a.tgt)).map fun l => (lamLfOf n0 letters l, false)))
          (fun tok htok => hM _ _ rfl tok (cupPortsT_tok _ _ tok htok))
        have hc := length_cupPortsT n0 ((halfL (sCapW b wins a.tgt)).map fun l => (lamLfOf n0 letters l, false))
        simp only [List.length_map] at hc
        simp only [TB]
        nlinarith
  · have hw : swBits.size (t.2.1.headD []) ≤ Xs := by omega
    have hlen := hcount _ hw
    have hb := lsize_le_of_forall ctokenBits (4 * (Xs + natBitEncoding.size (1 + letters.length) + 1) + 30)
      (idPortsT n0 ((sCapW b wins (t.2.1.headD [])).map fun l => (lamLfOf n0 letters l, false)))
      (fun tok htok => hM _ _ rfl tok (idPortsT_tok _ _ tok htok))
    have hc := length_idPortsT n0 ((sCapW b wins (t.2.1.headD [])).map fun l => (lamLfOf n0 letters l, false))
    simp only [List.length_map] at hc
    simp only [identToks, TB]
    nlinarith

end LeafSize

/-! ## The pass in reverse order as a program -/

section RPProg

variable (b : ℕ) (letters : List Letter)

/-- The input of a step of the pass: the stack, a token and the context. -/
abbrev RPIB (P : PlusData) : BitEncoding (List (List CToken) × (DTok P × LamCtx)) :=
  prodBitEncoding (listBitEncoding TB) (prodBitEncoding (dtokBits P) lamCtxBits)

/-- **One step of the pass in reverse order**, as a program. -/
def rpStepP : Program (List (List CToken) × (DTok P × LamCtx)) (List (List CToken)) (RPIB P) (listBitEncoding TB) :=
  let st : Program _ (List (List CToken)) (RPIB P) (listBitEncoding TB) := projectFirst _ _
  let t : Program _ (DTok P) (RPIB P) (dtokBits P) := (projectFirst _ _).comp (projectSecond _ _)
  let wins : Program _ (List WInfo) (RPIB P) wIsB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let n0 : Program _ ℕ (RPIB P) NB := (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let tag : Program _ ℕ (RPIB P) NB := (projectFirst _ _).comp t
  let join (op : CToken) : Program _ (List (List CToken)) (RPIB P) (listBitEncoding TB) :=
    Evaluation.Odd.Record.EvenProg.consP
      (appP (appP (getDP (natProgram 0) st []) (getDP (natProgram 1) st [])) (constant _ TB [op]))
      (dropP (natProgram 2) st)
  ifProgram (isNatProgram tag 11) (join compTok)
    (ifProgram (isNatProgram tag 12) (join tensTok)
      (ifProgram (isNatProgram tag 9) (Evaluation.Odd.Record.EvenProg.consP (leafTokP b letters wins n0 t) st)
        (ifProgram (isNatProgram tag 10) (Evaluation.Odd.Record.EvenProg.consP (leafTokP b letters wins n0 t) st) st)))

theorem rpStepP_run (st : List (List CToken)) (t : DTok P) (c : LamCtx) :
    (rpStepP b letters).run (st, (t, c)) = rpStep b c.1 c.2 (lamLfOf c.2 letters) st t := by
  obtain ⟨wins, n0⟩ := c
  simp only [rpStepP, rpStep, ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    Evaluation.Odd.Record.EvenProg.consP_run, appP_run, getDP_run, natProgram_run, constant_run, dropP_run,
    leafTokP_run]
  by_cases h11 : t.1 = 11
  · simp [h11]
  by_cases h12 : t.1 = 12
  · simp [h12]
  by_cases h9 : t.1 = 9
  · simp [h9]
  by_cases h10 : t.1 = 10
  · simp [h10]
  · simp [h11, h12, h9, h10]

theorem lsize_take_drop2 (st : List (List CToken)) :
    (listBitEncoding TB).size (st.drop 2) + 2 * (TB.size (st.getD 0 []) + 1) + 2 * (TB.size (st.getD 1 []) + 1) ≤
      (listBitEncoding TB).size st + 16 := by
  have h0 : TB.size ([] : List CToken) = 2 := lsize_nil ctokenBits
  rcases st with _ | ⟨a, _ | ⟨c, rest⟩⟩
  · simp only [List.drop_nil, List.getD_nil, h0, lsize_nil]; omega
  · simp only [List.drop_succ_cons, List.drop_nil, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, h0,
      listBitEncoding_size_cons', lsize_nil]
    omega
  · simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero, List.getD_cons_succ,
      listBitEncoding_size_cons']
    omega

theorem rpStep_size (st : List (List CToken)) (t : DTok P) (c : LamCtx) :
    (listBitEncoding TB).size (rpStep b c.1 c.2 (lamLfOf c.2 letters) st t) ≤
      (listBitEncoding TB).size st + 2 * (leafBound b letters ((prodBitEncoding (dtokBits P) lamCtxBits).size (t, c)) + 1)
        + 300 := by
  obtain ⟨wins, n0⟩ := c
  have hl := leafTokOf_size b letters t wins n0
  have hjoin : ∀ op : CToken, ctokenBits.size op ≤ 30 →
      (listBitEncoding TB).size ((st.getD 0 [] ++ st.getD 1 [] ++ [op]) :: st.drop 2) ≤ (listBitEncoding TB).size st + 200 := by
    intro op hop
    rw [listBitEncoding_size_cons']
    have h1 := lsize_append_le ctokenBits (st.getD 0 [] ++ st.getD 1 []) [op]
    have h2 := lsize_append_le ctokenBits (st.getD 0 []) (st.getD 1 [])
    have h3 := lsize_singleton ctokenBits op
    have h4 := lsize_take_drop2 st
    simp only [TB] at *
    omega
  have hc : ctokenBits.size compTok ≤ 30 := by
    simp only [ctokenBits, SymPlGH.Record.Direct.cportBits, prodBitEncoding_size, compTok]; decide
  have ht : ctokenBits.size tensTok ≤ 30 := by
    simp only [ctokenBits, SymPlGH.Record.Direct.cportBits, prodBitEncoding_size, tensTok]; decide
  unfold rpStep
  split_ifs
  · have := hjoin compTok hc; omega
  · have := hjoin tensTok ht; omega
  · rw [listBitEncoding_size_cons']; dsimp only at *; omega
  · omega

theorem leafBound_quad (X : ℕ) :
    2 * (leafBound b letters X + 1) + 300 ≤
      (4 * (6 * b + 2) * (4 * natBitEncoding.size (1 + letters.length) + 40) + 40) * (X + 1) ^ 2 + 300 := by
  unfold leafBound
  set c := natBitEncoding.size (1 + letters.length)
  have h1 : (6 * b * X + 2) * (4 * (X + c + 1) + 31) ≤ (6 * b + 2) * (4 * c + 40) * (X + 1) ^ 2 := by
    have e1 : 6 * b * X + 2 ≤ (6 * b + 2) * (X + 1) := by nlinarith
    have e2 : 4 * (X + c + 1) + 31 ≤ (4 * c + 40) * (X + 1) := by nlinarith
    calc (6 * b * X + 2) * (4 * (X + c + 1) + 31) ≤ ((6 * b + 2) * (X + 1)) * ((4 * c + 40) * (X + 1)) :=
          Nat.mul_le_mul e1 e2
      _ = (6 * b + 2) * (4 * c + 40) * (X + 1) ^ 2 := by ring
  have h2 : X + 1 ≤ (X + 1) ^ 2 := Nat.le_self_pow (by omega) _
  nlinarith

/-- **The written-out tokens of a composite from its tokens**, as a program: the pass in reverse order. -/
def flatFoldP {X : Type} {eX : BitEncoding X} (lt : Program X (List (DTok P)) eX (dtoksBits P))
    (ctx : Program X LamCtx eX lamCtxBits) : Program X (List (List CToken)) eX (listBitEncoding TB) :=
  (quadFold (listBitEncoding TB) (prodBitEncoding (dtokBits P) lamCtxBits) (rpStepP b letters)
    (4 * (6 * b + 2) * (4 * natBitEncoding.size (1 + letters.length) + 40) + 40) 300
    (fun st x => by
      obtain ⟨t, c⟩ := x
      rw [rpStepP_run]
      exact le_trans (rpStep_size b letters st t c) (by
        have := leafBound_quad b letters ((prodBitEncoding (dtokBits P) lamCtxBits).size (t, c))
        omega))).comp
    ((constant _ (listBitEncoding TB) []).fanout (mapWithProgram (revProgram lt) ((entProgram _).fanout (inProgram ctx))))

theorem flatFoldP_run {X : Type} {eX : BitEncoding X} (lt : Program X (List (DTok P)) eX (dtoksBits P))
    (ctx : Program X LamCtx eX lamCtxBits) (x : X) :
    (flatFoldP b letters lt ctx).run x =
      (lt.run x).reverse.foldl (rpStep b (ctx.run x).1 (ctx.run x).2 (lamLfOf (ctx.run x).2 letters)) [] := by
  simp only [flatFoldP, Program.comp_run, Program.fanout_run, constant_run, quadFold_run, mapWithProgram_run,
    revProgram_run, entProgram_run, inProgram_run, List.foldl_map]
  congr 1
  funext st t
  exact rpStepP_run b letters st t (ctx.run x)

end RPProg

end SymPlGH.Paper.Section14Record

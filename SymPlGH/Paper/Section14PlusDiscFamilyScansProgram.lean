module

public import SymPlGH.Paper.Section14PlusDiscFamilyScans
public import SymPlGH.Paper.Section14PlusDiscFamilyExtractProgram

/-!
# The passes for the source and for the length of a front, as programs (Lemma 14.36)

The two passes over tokens (`srcStep`, `blStep`) are folds whose state grows by at most a fixed multiple of their
element, so they are programs (`srcTermP`, `blenP`): the source of a composite from its tokens (`srcTermP_run`) and
the length of the front of a construction (C1) from its tokens and the lengths of the words of the program of the
expansion (`blenP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run addP
  addP_run)

variable {P : PlusData}

/-! ## The pass for the source -/

/-- The encoding of the states of the pass for the source. -/
abbrev srcStB : BitEncoding (List SItem × List Bool) := prodBitEncoding swBits (listBitEncoding BB)

/-- The source of a part, as a program on a token. -/
def tokSrcP {X : Type} {eX : BitEncoding X} (t : Program X (DTok P) eX (dtokBits P)) : Program X (List SItem) eX swBits :=
  optCase ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))) ⟨.local, none, [], []⟩
    ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((injOutP _ SPiece.fields SPiece.fields_injective).comp (entProgram (spieceBits P))))))
    (constant _ swBits [])

theorem tokSrcP_run {X : Type} {eX : BitEncoding X} (t : Program X (DTok P) eX (dtokBits P)) (x : X) :
    (tokSrcP t).run x = ((t.run x).2.2.1.map SPiece.src).getD [] := by
  simp only [tokSrcP, optCase_run, Program.comp_run, projectFirst_run, projectSecond_run]
  cases (t.run x).2.2.1 <;> simp <;> rfl

/-- **One step of the pass for the source**, as a program. -/
def srcStepP : Program ((List SItem × List Bool) × DTok P) (List SItem × List Bool) (prodBitEncoding srcStB (dtokBits P))
    srcStB :=
  let s : Program _ (List SItem × List Bool) _ srcStB := projectFirst _ _
  let t : Program _ (DTok P) _ (dtokBits P) := projectSecond _ _
  let out : Program _ (List SItem) _ swBits := (projectFirst _ _).comp s
  let stk : Program _ (List Bool) _ (listBitEncoding BB) := (projectSecond _ _).comp s
  let f : Program _ Bool _ BB := getDP (natProgram 0) stk false
  let st : Program _ (List Bool) _ (listBitEncoding BB) := dropP (natProgram 1) stk
  let tag : Program _ ℕ _ NB := (projectFirst _ _).comp t
  let words : Program _ (List (List SItem)) _ (listBitEncoding swBits) := (projectFirst _ _).comp ((projectSecond _ _).comp t)
  ifProgram (isNatProgram (lengthProgram stk) 0) s
    (ifProgram (isNatProgram tag 9) ((ifProgram f (appP out (tokSrcP t)) out).fanout st)
    (ifProgram (isNatProgram tag 10) ((ifProgram f (appP out (getDP (natProgram 0) words [])) out).fanout st)
    (ifProgram (isNatProgram tag 11)
      (out.fanout (Evaluation.Odd.Record.EvenProg.consP f (Evaluation.Odd.Record.EvenProg.consP
        (constant _ BB false) st)))
    (ifProgram (isNatProgram tag 12)
      (out.fanout (Evaluation.Odd.Record.EvenProg.consP f (Evaluation.Odd.Record.EvenProg.consP f st)))
      (out.fanout st)))))

theorem srcStepP_run (s : List SItem × List Bool) (t : DTok P) : srcStepP.run (s, t) = srcStep s t := by
  obtain ⟨o, st⟩ := s
  rcases st with _ | ⟨f, st⟩
  · simp [srcStepP, srcStep]
  simp only [srcStepP, srcStep, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true,
    ↓reduceIte, Program.fanout_run, getDP_run, natProgram_run, List.getD_cons_zero, dropP_run, List.drop_succ_cons,
    List.drop_zero, appP_run, tokSrcP_run, Evaluation.Odd.Record.EvenProg.consP_run, constant_run]
  by_cases h9 : t.1 = 9
  · simp [h9]
  by_cases h10 : t.1 = 10
  · simp [h10]; cases t.2.1 <;> rfl
  by_cases h11 : t.1 = 11
  · simp [h11]
  by_cases h12 : t.1 = 12
  · simp [h12]
  · simp [h9, h10, h11, h12]

theorem dtok_size_ge (t : DTok P) :
    swBits.size ((t.2.2.1.map SPiece.src).getD []) ≤ (dtokBits P).size t ∧
      swBits.size (t.2.1.headD []) ≤ (dtokBits P).size t ∧ natBitEncoding.size t.2.2.2.2 ≤ (dtokBits P).size t ∧
      (listBitEncoding swBits).size t.2.1 ≤ (dtokBits P).size t := by
  obtain ⟨tg, wsd, pc, lc, fl⟩ := t
  have hT : (dtokBits P).size (tg, wsd, pc, lc, fl) = 2 * natBitEncoding.size tg + 1 +
      (2 * (listBitEncoding swBits).size wsd + 1 + (2 * (optionBitEncoding (spieceBits P)).size pc + 1 +
        (2 * (listBitEncoding (compressBits (S := P.R.signature))).size lc + 1 + natBitEncoding.size fl))) := by
    simp only [dtokBits, prodBitEncoding_size]
  have hw2 := lsize_ge_length swBits wsd
  simp only
  rw [hT]
  refine ⟨?_, ?_, by omega, by omega⟩
  · cases pc with
    | none => simp only [Option.map_none, Option.getD_none]; rw [lsize_nil]; omega
    | some a =>
        simp only [Option.map_some, Option.getD_some, optionBitEncoding_size_some]
        have : (spieceBits P).size a = 2 * natBitEncoding.size (pieceKindCode a.kind) + 1 +
            (2 * (optionBitEncoding (compressBits (S := P.R.signature))).size a.expr + 1 +
              (2 * swBits.size a.src + 1 + swBits.size a.tgt)) := by
          simp only [spieceBits, injBits_size, SPiece.fields, prodBitEncoding_size]
        omega
  · cases wsd with
    | nil => simp only [List.headD_nil]; rw [lsize_nil]; omega
    | cons w rest =>
        have := size_le_lsize_of_mem swBits (w :: rest) w List.mem_cons_self
        simp only [List.headD_cons]; omega

theorem srcStep_size (s : List SItem × List Bool) (t : DTok P) :
    srcStB.size (srcStep s t) ≤ srcStB.size s + 4 * (dtokBits P).size t + 4 := by
  obtain ⟨o, st⟩ := s
  obtain ⟨h1, h2, -, -⟩ := dtok_size_ge t
  have hS : ∀ (o' : List SItem) (st' : List Bool), srcStB.size (o', st') =
      2 * swBits.size o' + 1 + (listBitEncoding BB).size st' := fun _ _ => by simp only [srcStB, prodBitEncoding_size]
  have hb : ∀ b : Bool, BB.size b = 1 := fun b => by cases b <;> rfl
  rcases st with _ | ⟨f, st⟩
  · simp only [srcStep]; omega
  have hc1 : (listBitEncoding BB).size (f :: st) = (listBitEncoding BB).size st + 4 := by
    simp only [listBitEncoding_size_cons', hb] <;> omega
  have ha1 := lsize_append_le sitemBits o ((t.2.2.1.map SPiece.src).getD [])
  have ha2 := lsize_append_le sitemBits o (t.2.1.headD [])
  simp only [srcStep]
  by_cases h9 : t.1 = 9
  · simp only [h9, ↓reduceIte, hS, hc1]; split_ifs <;> simp only [swBits] at * <;> omega
  by_cases h10 : t.1 = 10
  · simp only [h10, show (10 : ℕ) ≠ 9 by decide, ↓reduceIte, hS, hc1]; split_ifs <;> simp only [swBits] at * <;> omega
  by_cases h11 : t.1 = 11
  · simp only [h11, show (11 : ℕ) ≠ 9 by decide, show (11 : ℕ) ≠ 10 by decide, ↓reduceIte, hS, hc1]
    have : (listBitEncoding BB).size (f :: false :: st) = (listBitEncoding BB).size st + 8 := by
      simp only [listBitEncoding_size_cons', hb] <;> omega
    omega
  by_cases h12 : t.1 = 12
  · simp only [h12, show (12 : ℕ) ≠ 9 by decide, show (12 : ℕ) ≠ 10 by decide, show (12 : ℕ) ≠ 11 by decide,
      ↓reduceIte, hS, hc1]
    have : (listBitEncoding BB).size (f :: f :: st) = (listBitEncoding BB).size st + 8 := by
      simp only [listBitEncoding_size_cons', hb] <;> omega
    omega
  · simp only [h9, h10, h11, h12, ↓reduceIte, hS, hc1]; omega

/-- **The source of a composite from its tokens**, as a program. -/
def srcTermP {X : Type} {eX : BitEncoding X} (l : Program X (List (DTok P)) eX (dtoksBits P)) :
    Program X (List SItem) eX swBits :=
  (projectFirst _ _).comp ((linFold srcStB (dtokBits P) srcStepP 4 4
    (fun s t => by rw [srcStepP_run]; exact srcStep_size s t)).comp ((constant _ srcStB ([], [true])).fanout l))

theorem srcTermP_run {X : Type} {eX : BitEncoding X} (l : Program X (List (DTok P)) eX (dtoksBits P)) (x : X)
    (t : STerm P) (h : l.run x = Term.stoks t) : (srcTermP l).run x = t.src (sKinds (P := P)) := by
  simp only [srcTermP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, srcStepP_run, h,
    projectFirst_run]
  rw [srcFold t [] true []]
  simp

/-! ## The pass for the length of a front -/

/-- The encoding of the states of the pass for the length of a front. -/
abbrev blStB : BitEncoding (ℕ × List (ℕ × Bool)) := prodBitEncoding NB (listBitEncoding (prodBitEncoding NB BB))

/-- The encoding of the elements of the pass: a token and the lengths of the words. -/
abbrev blElB (P : PlusData) : BitEncoding (DTok P × List ℕ) := prodBitEncoding (dtokBits P) LNB

/-- The length of a symbolic string from the lengths of the words, as a program. -/
def wlenP {X : Type} {eX : BitEncoding X} (lensP : Program X (List ℕ) eX LNB) (wP : Program X (List SItem) eX swBits) :
    Program X ℕ eX NB :=
  naturalListSum.comp (mapWithProgram wP (getDP ((projectFirst NB BB).comp (entProgram sitemBits)) (inProgram lensP) 0))

theorem wlenP_run {X : Type} {eX : BitEncoding X} (lensP : Program X (List ℕ) eX LNB)
    (wP : Program X (List SItem) eX swBits) (x : X) : (wlenP lensP wP).run x = wlenL (lensP.run x) (wP.run x) := by
  simp [wlenP, wlenL, Function.comp_def]

/-- **One step of the pass for the length of a front**, as a program. -/
def blStepP : Program ((ℕ × List (ℕ × Bool)) × (DTok P × List ℕ)) (ℕ × List (ℕ × Bool))
    (prodBitEncoding blStB (blElB P)) blStB :=
  let s : Program _ (ℕ × List (ℕ × Bool)) _ blStB := projectFirst _ _
  let t : Program _ (DTok P) _ (dtokBits P) := (projectFirst _ _).comp (projectSecond _ _)
  let lens : Program _ (List ℕ) _ LNB := (projectSecond _ _).comp (projectSecond _ _)
  let acc : Program _ ℕ _ NB := (projectFirst _ _).comp s
  let stk : Program _ (List (ℕ × Bool)) _ (listBitEncoding (prodBitEncoding NB BB)) := (projectSecond _ _).comp s
  let fr : Program _ (ℕ × Bool) _ (prodBitEncoding NB BB) := getDP (natProgram 0) stk (0, false)
  let k : Program _ ℕ _ NB := (projectFirst _ _).comp fr
  let c : Program _ Bool _ BB := (projectSecond _ _).comp fr
  let st : Program _ (List (ℕ × Bool)) _ (listBitEncoding (prodBitEncoding NB BB)) := dropP (natProgram 1) stk
  let tag : Program _ ℕ _ NB := (projectFirst _ _).comp t
  let fl : Program _ ℕ _ NB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t)))
  let w0 : Program _ (List SItem) _ swBits :=
    getDP (natProgram 0) ((projectFirst _ _).comp ((projectSecond _ _).comp t)) []
  let fr' (kk : ℕ) (cc : Program _ Bool _ BB) : Program _ (ℕ × Bool) _ (prodBitEncoding NB BB) :=
    (natProgram kk).fanout cc
  let fF : Program _ Bool _ BB := constant _ BB false
  let pushes : Program _ (List (ℕ × Bool)) _ (listBitEncoding (prodBitEncoding NB BB)) :=
    ifProgram (isNatProgram tag 0) (Evaluation.Odd.Record.EvenProg.consP (fr' 1 fF) st)
    (ifProgram (isNatProgram tag 1) (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF) (Evaluation.Odd.Record.EvenProg.consP (fr' 1 fF) st))
    (ifProgram (isNatProgram tag 2) (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF) (Evaluation.Odd.Record.EvenProg.consP (fr' 0 fF) st))
    (ifProgram (isNatProgram tag 4) (Evaluation.Odd.Record.EvenProg.consP (fr' 0 fF) st)
    (ifProgram (isNatProgram tag 5) (Evaluation.Odd.Record.EvenProg.consP (fr' 0 fF) st) st))))
  ifProgram (isNatProgram (lengthProgram stk) 0) s
    (ifProgram (isNatProgram k 0) ((addP acc (ifProgram c fl (natProgram 0))).fanout pushes)
    (ifProgram (isNatProgram k 1)
      (ifProgram (isNatProgram tag 7) (acc.fanout (Evaluation.Odd.Record.EvenProg.consP (fr' 0 c) (Evaluation.Odd.Record.EvenProg.consP (fr' 1 c) st)))
      (ifProgram (isNatProgram tag 8) ((addP acc (ifProgram c (wlenP lens w0) (natProgram 0))).fanout
          (Evaluation.Odd.Record.EvenProg.consP (fr' 1 c) st))
        (acc.fanout st)))
    (ifProgram (isNatProgram tag 11) (acc.fanout (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF) (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF) st)))
    (ifProgram (isNatProgram tag 12) (acc.fanout (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF) (Evaluation.Odd.Record.EvenProg.consP (fr' 2 fF) st)))
      (acc.fanout st)))))

theorem blStepP_run (s : ℕ × List (ℕ × Bool)) (t : DTok P) (lens : List ℕ) :
    blStepP.run (s, t, lens) = blStep lens s t := by
  obtain ⟨n, st⟩ := s
  rcases st with _ | ⟨⟨k, c⟩, st⟩
  · simp [blStepP, blStep]
  simp only [blStepP, blStep, ifProgram_run, isNatProgram_run, lengthProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true,
    ↓reduceIte, Program.fanout_run, getDP_run, natProgram_run, List.getD_cons_zero, dropP_run, List.drop_succ_cons,
    List.drop_zero, addP_run, wlenP_run, Evaluation.Odd.Record.EvenProg.consP_run, constant_run]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [decide_true, ↓reduceIte, blPushes]
    refine Prod.ext (by cases c <;> rfl) ?_
    simp only
    by_cases h0 : t.1 = 0
    · simp [h0]
    by_cases h1 : t.1 = 1
    · simp [h1]
    by_cases h2 : t.1 = 2
    · simp [h2]
    by_cases h4 : t.1 = 4
    · simp [h4]
    by_cases h5 : t.1 = 5
    · simp [h5]
    · simp [h0, h1, h2, h4, h5]
  · by_cases hk1 : k = 1
    · subst hk1
      by_cases h7 : t.1 = 7
      · simp [h7]
      by_cases h8 : t.1 = 8
      · simp [h8]; cases c <;> simp [List.getD_eq_getElem?_getD, List.head?_eq_getElem?]
      · simp [h7, h8]
    · by_cases h11 : t.1 = 11
      · simp [hk0, hk1, h11]
      by_cases h12 : t.1 = 12
      · simp [hk0, hk1, h12]
      · simp [hk0, hk1, h11, h12]

theorem wlenL_natSize_sum_le (lens : List ℕ) : ∀ w : List SItem,
    natBitEncoding.size (wlenL lens w) ≤ w.length + LNB.size lens
  | [] => by simp [wlenL]
  | q :: w => by
      have ih := wlenL_natSize_sum_le lens w
      have hq : natBitEncoding.size (lens.getD q.1 0) ≤ LNB.size lens := lsize_getD_le lens q.1
      have h := natBitEncoding_size_add_le (lens.getD q.1 0) (wlenL lens w)
      simp only [wlenL, List.map_cons, List.sum_cons] at h ih ⊢
      -- a sum of two numbers of at most `S` and `|w| + S` bits has at most `|w| + S + 1` bits
      have hlt1 : lens.getD q.1 0 < 2 ^ LNB.size lens := by
        have := Nat.lt_size_self (lens.getD q.1 0)
        rw [← natBitEncoding_size_eq_natSize] at this
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hq)
      have hlt2 : (w.map fun q => lens.getD q.1 0).sum < 2 ^ (w.length + LNB.size lens) := by
        have := Nat.lt_size_self (w.map fun q => lens.getD q.1 0).sum
        rw [← natBitEncoding_size_eq_natSize] at this
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) ih)
      have hlt : lens.getD q.1 0 + (w.map fun q => lens.getD q.1 0).sum < 2 ^ ((w.length + 1) + LNB.size lens) := by
        have : 2 ^ LNB.size lens ≤ 2 ^ (w.length + LNB.size lens) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [show w.length + 1 + LNB.size lens = (w.length + LNB.size lens) + 1 by omega, pow_succ]
        omega
      rw [natBitEncoding_size_eq_natSize, List.length_cons]
      exact Nat.size_le.mpr hlt

theorem blStep_size (s : ℕ × List (ℕ × Bool)) (t : DTok P) (lens : List ℕ) :
    blStB.size (blStep lens s t) ≤ blStB.size s + 4 * (blElB P).size (t, lens) + 40 := by
  obtain ⟨n, st⟩ := s
  obtain ⟨-, h2, h3, h4⟩ := dtok_size_ge t
  have hX : (blElB P).size (t, lens) = 2 * (dtokBits P).size t + 1 + LNB.size lens := by
    simp only [blElB, prodBitEncoding_size]
  have hS : ∀ (m : ℕ) (st' : List (ℕ × Bool)), blStB.size (m, st') =
      2 * natBitEncoding.size m + 1 + (listBitEncoding (prodBitEncoding NB BB)).size st' :=
    fun _ _ => by simp only [blStB, prodBitEncoding_size]
  have hb : ∀ b : Bool, BB.size b = 1 := fun b => by cases b <;> rfl
  have hf : ∀ (k : ℕ) (b : Bool), k ≤ 2 → (prodBitEncoding NB BB).size (k, b) ≤ 6 := by
    intro k b hk
    have h1 : natBitEncoding.size k ≤ natBitEncoding.size 2 := natBitEncoding_size_mono hk
    have h2 : natBitEncoding.size 2 = 2 := by rw [natBitEncoding_size_eq_natSize]; decide
    simp only [prodBitEncoding_size, hb]; simp only [NB] at *; omega
  have hcons : ∀ (f : ℕ × Bool) (l : List (ℕ × Bool)), (listBitEncoding (prodBitEncoding NB BB)).size (f :: l) =
      (listBitEncoding (prodBitEncoding NB BB)).size l + 2 * ((prodBitEncoding NB BB).size f + 1) :=
    fun f l => listBitEncoding_size_cons' _ f l
  rcases st with _ | ⟨⟨k, c⟩, st⟩
  · simp only [blStep]; omega
  have hadd := fun v => natBitEncoding_size_add_le n v
  have hwl : natBitEncoding.size (wlenL lens (t.2.1.headD [])) ≤ (dtokBits P).size t + LNB.size lens := by
    have := wlenL_natSize_sum_le lens (t.2.1.headD [])
    have := lsize_ge_length sitemBits (t.2.1.headD [])
    simp only [swBits] at h2
    omega
  simp only [blStep]
  rw [hS, hS, hcons]
  have hf0 := hf 0 false (by omega)
  have hf1 := hf 1 false (by omega)
  have hf2 := hf 2 false (by omega)
  have hfc0 := hf 0 c (by omega)
  have hfc1 := hf 1 c (by omega)
  have hz : natBitEncoding.size 0 = 0 := rfl
  split_ifs <;> simp only [blPushes, List.cons_append, List.nil_append, hcons] <;>
    (try split_ifs) <;> simp only [hcons, List.cons_append, List.nil_append] at * <;>
    (try have := hadd (t.2.2.2.2)) <;> (try have := hadd 0) <;>
    (try have := hadd (wlenL lens (t.2.1.headD []))) <;> simp only [Nat.add_zero] at * <;> omega

/-- **The length of the front of a construction (C1) from its tokens**, as a program. -/
def blenP {X : Type} {eX : BitEncoding X} (lensP : Program X (List ℕ) eX LNB)
    (bP : Program X (List (DTok P)) eX (dtoksBits P)) : Program X ℕ eX NB :=
  (projectFirst _ _).comp ((linFold blStB (blElB P) blStepP 4 40
    (fun s x => by obtain ⟨t, lens⟩ := x; rw [blStepP_run]; exact blStep_size s t lens)).comp
    ((constant _ blStB (0, [(1, true)])).fanout (mapWithProgram bP ((entProgram _).fanout (inProgram lensP)))))

theorem blenP_run {X : Type} {eX : BitEncoding X} (lensP : Program X (List ℕ) eX LNB)
    (bP : Program X (List (DTok P)) eX (dtoksBits P)) (x : X) (Cat : PlusCatalogue P) (ws : WordProgram)
    (hl : lensP.run x = wordLens (Cat.plusProgram ws)) (b : SBody P) (hb : bP.run x = Body.stoks Cat ws b) :
    (blenP lensP bP).run x = sBodyFrontLen Cat ws b := by
  simp only [blenP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, mapWithProgram_run,
    entProgram_run, inProgram_run, projectFirst_run, hb, hl, List.foldl_map, blStepP_run]
  have hw : ∀ w, wlenL (wordLens (Cat.plusProgram ws)) w = sWLen Cat ws w := fun w => (sWLen_eq ws w).symm
  rw [blFold_body hw b 0 true []]
  simp

end SymPlGH.Paper.Section14Record

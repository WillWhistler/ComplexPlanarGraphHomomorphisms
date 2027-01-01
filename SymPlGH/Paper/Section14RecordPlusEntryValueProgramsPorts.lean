module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsPasses
public import SymPlGH.Even.Direct.Core.CoreWordLens
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords

/-!
# The permutations of the prefixes of the port words (Section 14.10, Lemma 14.47; Lemma 14.37)

The permutation of the first `j` letters of a port word (`ppre`) is read down the word program, node by node, without
expanding the word: at a concatenation the prefix lies in the first part or reaches into the second, at a dual the
other orientation of the child is read (`ppStep`, `ppIter_spec`). Each step moves to an earlier address, so one step per
node of the program and one more suffice, and the state never grows: the pass is a program (`ppreP`, `ppreP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner (WordNode)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run leP leP_run ltP ltP_run subP subP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run CodeB)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run wordLens word_length)

section Ports

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The permutation of the first `j` letters of the port word** `(i, b)`. -/
def ppre (i : ℕ) (b : Bool) (j : ℕ) : H := wordPerm T.σ (((portWordAt ws (i, b)).map X.letterOf).take j)

/-- The state of the pass: the address, the orientation, the length of the prefix, the product of the parts already
passed, and whether the pass is done. -/
abbrev PS (H : Type) := ℕ × Bool × ℕ × H × Bool

/-- **One step of the pass**, at the code `cd` of the node at the address of the state, from the lengths `lens` and
the table `tab` of the permutations of the words. -/
def ppStep (lens : List ℕ) (tab : List (H × H)) (cd : ℕ × ℕ × ℕ) (s : PS H) : PS H :=
  let i := s.1
  let b := s.2.1
  let j := s.2.2.1
  let acc := s.2.2.2.1
  if s.2.2.2.2 then s
  else if cd.1 = 1 ∨ cd.1 = 2 then
    (i, b, j, (if j = 0 then 1 else T.σ (X.letterOf (cd.2.1, xor (decide (cd.1 = 2)) b))) * acc, true)
  else if cd.1 = 3 then
    if !b then
      let lx := if cd.2.1 < i then lens.getD cd.2.1 0 else 0
      if j ≤ lx then (if cd.2.1 < i then (cd.2.1, false, j, acc, false) else (i, b, j, acc, true))
      else
        let m := (if cd.2.1 < i then (tab.getD cd.2.1 (1, 1)).1 else 1) * acc
        if cd.2.2 < i then (cd.2.2, false, j - lx, m, false) else (i, b, j, m, true)
    else
      let ly := if cd.2.2 < i then lens.getD cd.2.2 0 else 0
      if j ≤ ly then (if cd.2.2 < i then (cd.2.2, true, j, acc, false) else (i, b, j, acc, true))
      else
        let m := (if cd.2.2 < i then (tab.getD cd.2.2 (1, 1)).2 else 1) * acc
        if cd.2.1 < i then (cd.2.1, true, j - ly, m, false) else (i, b, j, m, true)
  else if cd.1 = 4 then (if cd.2.1 < i then (cd.2.1, !b, j, acc, false) else (i, b, j, acc, true))
  else (i, b, j, acc, true)

/-- The step at the node of the state. -/
def ppStepW (s : PS H) : PS H :=
  ppStep T X (wordLens ws) (wordPermTable T X ws) (wordNodeCode (ws.getD s.1 .empty)) s

theorem ppStepW_done (s : PS H) (h : s.2.2.2.2 = true) : ppStepW T X ws s = s := by
  unfold ppStepW ppStep; simp [h]

theorem ppIterate_done : ∀ (f : ℕ) (s : PS H), s.2.2.2.2 = true → (ppStepW T X ws)^[f] s = s
  | 0, _, _ => rfl
  | f + 1, s, h => by rw [Function.iterate_succ_apply, ppStepW_done T X ws s h, ppIterate_done f s h]

theorem take_append_perm (u v : List (Fin R₀.letters)) (j : ℕ) :
    wordPerm T.σ ((u ++ v).take j) =
      if j ≤ u.length then wordPerm T.σ (u.take j) else wordPerm T.σ (v.take (j - u.length)) * wordPerm T.σ u := by
  rw [List.take_append]
  split_ifs with h
  · rw [show j - u.length = 0 by omega, List.take_zero, List.append_nil]
  · rw [List.take_of_length_le (by omega), wordPerm_append]

theorem word_before (i x : ℕ) : (if x < i then ws.word x else []) = if x < i then ws.word x else [] := rfl

theorem tab_fst (x : ℕ) : (wordPermTable T X ws).getD x (1, 1) =
    (wordPerm T.σ ((ws.word x).map X.letterOf), wordPerm T.σ ((WordNode.dualWord (ws.word x)).map X.letterOf)) := by
  rw [wordPermTable_getD]; rfl

/-- **The pass computes the permutation of the prefix**, with one step for every address up to that of the state. -/
theorem ppIter_spec : ∀ (i : ℕ) (f : ℕ) (b : Bool) (j : ℕ) (acc : H), 0 < f → (i < f ∨ ws.length ≤ i) →
    ((ppStepW T X ws)^[f] (i, b, j, acc, false)).2.2.2 = (ppre T X ws i b j * acc, true) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro f b j acc hf hi
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hw := word_eq_readBefore ws i
  have hpw : ∀ b', portWordAt ws (i, b') = if b' then WordNode.dualWord (ws.word i) else ws.word i := fun _ => rfl
  rw [show ppStepW T X ws (i, b, j, acc, false) = ppStep T X (wordLens ws) (wordPermTable T X ws)
    (wordNodeCode (ws.getD i .empty)) (i, b, j, acc, false) from rfl]
  unfold ppre
  rw [hpw]
  generalize hn : ws.getD i .empty = nd at hw
  cases nd with
  | empty =>
      simp only [ppre, hw, WordNode.read]
      cases b <;> simp [ppre, ppStep, wordNodeCode, ppIterate_done, WordNode.dualWord]
  | letter a o =>
      simp only [ppre, hw, WordNode.read]
      cases o <;> cases b <;> cases j <;> simp [ppre, ppStep, wordNodeCode, ppIterate_done, WordNode.dualWord]
  | dual x =>
      have hil : i < ws.length := by
        by_contra hc
        rw [List.getD_eq_default _ _ (by omega)] at hn
        cases hn
      simp only [ppre, ppStep, wordNodeCode, show ¬ ((4 : ℕ) = 1 ∨ (4 : ℕ) = 2) by omega, show (4 : ℕ) ≠ 3 by omega, ite_true,
        ite_false, Bool.false_eq_true]
      by_cases hx : x < i
      · simp only [ppre, hx, ite_true]
        rw [ih x hx f (!b) j acc (by omega) (Or.inl (by omega))]
        simp only [ppre, hw, WordNode.read, hx, ite_true]
        cases b <;> simp [ppre, portWordAt, dualWord_dualWord]
      · simp only [ppre, hx, ite_false]
        rw [ppIterate_done T X ws f _ rfl]
        simp only [ppre, hw, WordNode.read, hx, ite_false]
        cases b <;> simp [ppre, WordNode.dualWord]
  | cat x y =>
      have hil : i < ws.length := by
        by_contra hc
        rw [List.getD_eq_default _ _ (by omega)] at hn
        cases hn
      simp only [ppre, ppStep, wordNodeCode, show ¬ ((3 : ℕ) = 1 ∨ (3 : ℕ) = 2) by omega, ite_true, ite_false, Bool.false_eq_true]
      simp only [ppre, hw, WordNode.read]
      cases b with
      | false =>
          simp only [ppre, Bool.not_false, ite_true]
          by_cases hx : x < i
          · by_cases hy : y < i
            · simp only [ppre, hx, hy, ite_true, ← word_length]
              by_cases hj : j ≤ (ws.word x).length
              · simp only [ppre, hj, ite_true]
                rw [ih x hx f false j acc (by omega) (Or.inl (by omega))]
                simp only [ppre, Bool.false_eq_true, ite_false, portWordAt, List.map_append, take_append_perm,
                  List.length_map, hj, ite_true]
              · simp only [ppre, hj, ite_false]
                rw [ih y hy f false _ _ (by omega) (Or.inl (by omega))]
                simp only [ppre, Bool.false_eq_true, ite_false, portWordAt, List.map_append, take_append_perm,
                  List.length_map, hj, tab_fst, mul_assoc]
            · simp only [ppre, hx, hy, ite_true, ite_false, ← word_length, List.append_nil]
              by_cases hj : j ≤ (ws.word x).length
              · simp only [ppre, hj, ite_true]
                rw [ih x hx f false j acc (by omega) (Or.inl (by omega))]
                simp [ppre, portWordAt]
              · simp only [ppre, hj, ite_false]
                rw [ppIterate_done T X ws f _ rfl]
                simp only [ppre, Prod.mk.injEq, and_true, tab_fst]
                rw [List.take_of_length_le (by simp; omega)]
                simp
          · simp only [ppre, hx, ite_false, List.nil_append]
            by_cases hy : y < i
            · simp only [ppre, hy, ite_true, Nat.zero_le, ite_true, Nat.sub_zero, one_mul]
              by_cases hj0 : j ≤ 0
              · simp only [ppre, hj0, ite_true]
                rw [ppIterate_done T X ws f _ rfl]
                simp [ppre, show j = 0 by omega]
              · simp only [ppre, hj0, ite_false]
                rw [ih y hy f false j acc (by omega) (Or.inl (by omega))]
                simp [ppre, portWordAt]
            · simp only [ppre, hy, ite_false]
              split_ifs <;> (rw [ppIterate_done T X ws f _ rfl]; simp [WordNode.dualWord])
      | true =>
          simp only [ppre, Bool.not_true, ite_false, Bool.false_eq_true, WordNode.dualWord_append]
          by_cases hy : y < i
          · by_cases hx : x < i
            · simp only [ppre, hx, hy, ite_true, ← word_length]
              by_cases hj : j ≤ (ws.word y).length
              · simp only [ppre, hj, ite_true]
                rw [ih y hy f true j acc (by omega) (Or.inl (by omega))]
                simp only [ppre, ite_true, portWordAt, List.map_append, take_append_perm, List.length_map,
                  length_dualWord, hj]
              · simp only [ppre, hj, ite_false]
                rw [ih x hx f true _ _ (by omega) (Or.inl (by omega))]
                simp only [ppre, ite_true, portWordAt, List.map_append, take_append_perm, List.length_map, length_dualWord,
                  hj, tab_fst, mul_assoc]
                simp [mul_assoc]
            · simp only [ppre, hx, hy, ite_true, ite_false, ← word_length]
              by_cases hj : j ≤ (ws.word y).length
              · simp only [ppre, hj, ite_true]
                rw [ih y hy f true j acc (by omega) (Or.inl (by omega))]
                simp [ppre, portWordAt, WordNode.dualWord]
              · simp only [ppre, hj, ite_false]
                rw [ppIterate_done T X ws f _ rfl]
                simp only [ppre, Prod.mk.injEq, and_true, tab_fst]
                rw [show WordNode.dualWord ([] : List (ℕ × Bool)) = [] from rfl, List.append_nil,
                  List.take_of_length_le (by simp [ppre, length_dualWord]; omega)]
          · simp only [ppre, hy, ite_false]
            by_cases hx : x < i
            · simp only [ppre, hx, ite_true, Nat.zero_le, Nat.sub_zero, one_mul]
              by_cases hj0 : j ≤ 0
              · simp only [ppre, hj0, ite_true]
                rw [ppIterate_done T X ws f _ rfl]
                simp [ppre, show j = 0 by omega]
              · simp only [ppre, hj0, ite_false]
                rw [ih x hx f true j acc (by omega) (Or.inl (by omega))]
                simp [ppre, portWordAt, WordNode.dualWord]
            · simp only [ppre, hx, ite_false]
              split_ifs <;> (rw [ppIterate_done T X ws f _ rfl]; simp [ppre, WordNode.dualWord])

/-! ## The pass as a program -/

variable (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)

/-- The context of the pass: the word program, the lengths of its words and the table of their permutations. -/
abbrev PCtxV (H : Type) := WordProgram × (List ℕ × List (H × H))

variable (H) in
/-- The encoding of the context of the pass. -/
abbrev ppCtxB : BitEncoding (PCtxV H) :=
  prodBitEncoding (listBitEncoding wordNodeBits) (prodBitEncoding (listBitEncoding NB) (liftTableBits H))

variable (H) in
/-- The encoding of the state of the pass. -/
abbrev ppStateB : BitEncoding (PS H) := prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding (liftBits H) BB)))

local notation "PIn" => PS H × (WordNode ℕ ℕ × PCtxV H)
local notation "PI" => prodBitEncoding (ppStateB H) (prodBitEncoding wordNodeBits (ppCtxB H))

/-- **One step of the pass**, as a program; the entry is fuel. -/
def ppStepP : Program PIn (PS H) PI (ppStateB H) :=
  let sP : Program PIn (PS H) PI (ppStateB H) := projectFirst _ _
  let i : Program PIn ℕ PI NB := (projectFirst _ _).comp sP
  let b : Program PIn Bool PI BB := (projectFirst _ _).comp ((projectSecond _ _).comp sP)
  let j : Program PIn ℕ PI NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp sP))
  let acc : Program PIn H PI (liftBits H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp sP)))
  let dn : Program PIn Bool PI BB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp sP)))
  let cx : Program PIn (PCtxV H) PI (ppCtxB H) := (projectSecond _ _).comp (projectSecond _ _)
  let wsP : Program PIn WordProgram PI (listBitEncoding wordNodeBits) := (projectFirst _ _).comp cx
  let lensP : Program PIn (List ℕ) PI (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp cx)
  let tabP : Program PIn (List (H × H)) PI (liftTableBits H) := (projectSecond _ _).comp ((projectSecond _ _).comp cx)
  let cd : Program PIn (ℕ × ℕ × ℕ) PI CodeB := wordNodeCodeProgram.comp (getDP i wsP .empty)
  let tag : Program PIn ℕ PI NB := (projectFirst _ _).comp cd
  let c1 : Program PIn ℕ PI NB := (projectFirst _ _).comp ((projectSecond _ _).comp cd)
  let c2 : Program PIn ℕ PI NB := (projectSecond _ _).comp ((projectSecond _ _).comp cd)
  let mul (x y : Program PIn H PI (liftBits H)) : Program PIn H PI (liftBits H) := mulHProgram.comp (x.fanout y)
  let mk (i' : Program PIn ℕ PI NB) (b' : Program PIn Bool PI BB) (j' : Program PIn ℕ PI NB)
      (a' : Program PIn H PI (liftBits H)) (d' : Bool) : Program PIn (PS H) PI (ppStateB H) :=
    i'.fanout (b'.fanout (j'.fanout (a'.fanout (constant _ _ d'))))
  let xorb : Program PIn Bool PI BB := (ofFiniteDomain (prodBitEncoding BB BB) BB fun z => xor z.1 z.2).comp
    ((isNatProgram tag 2).fanout b)
  let lp : Program PIn H PI (liftBits H) := (letterPermProgram T letterP).comp (c1.fanout xorb)
  let one : Program PIn H PI (liftBits H) := constant _ _ 1
  let lens (x : Program PIn ℕ PI NB) : Program PIn ℕ PI NB := ifProgram (ltP x i) (getDP x lensP 0) (natProgram 0)
  let pr (x : Program PIn ℕ PI NB) (sec : Bool) : Program PIn H PI (liftBits H) :=
    ifProgram (ltP x i) (if sec then (projectSecond _ _).comp (getDP x tabP (1, 1)) else (projectFirst _ _).comp
      (getDP x tabP (1, 1))) one
  let lettB : Program PIn (PS H) PI (ppStateB H) := mk i b j (mul (ifProgram (isNatProgram j 0) one lp) acc) true
  let catF : Program PIn (PS H) PI (ppStateB H) :=
    ifProgram (leP j (lens c1)) (ifProgram (ltP c1 i) (mk c1 (constant _ _ false) j acc false) (mk i b j acc true))
      (ifProgram (ltP c2 i) (mk c2 (constant _ _ false) (subP j (lens c1)) (mul (pr c1 false) acc) false)
        (mk i b j (mul (pr c1 false) acc) true))
  let catT : Program PIn (PS H) PI (ppStateB H) :=
    ifProgram (leP j (lens c2)) (ifProgram (ltP c2 i) (mk c2 (constant _ _ true) j acc false) (mk i b j acc true))
      (ifProgram (ltP c1 i) (mk c1 (constant _ _ true) (subP j (lens c2)) (mul (pr c2 true) acc) false)
        (mk i b j (mul (pr c2 true) acc) true))
  let dualB : Program PIn (PS H) PI (ppStateB H) :=
    ifProgram (ltP c1 i) (mk c1 ((ofFiniteDomain BB BB not).comp b) j acc false) (mk i b j acc true)
  ifProgram dn sP (ifProgram (isNatProgram tag 1) lettB (ifProgram (isNatProgram tag 2) lettB (ifProgram (isNatProgram tag 3) (ifProgram b catT catF)
    (ifProgram (isNatProgram tag 4) dualB (mk i b j acc true)))))

include letter_run in
theorem ppStepP_run (s : PS H) (nd : WordNode ℕ ℕ) (c : PCtxV H) :
    (ppStepP T letterP).run (s, (nd, c)) = ppStep T X c.2.1 c.2.2 (wordNodeCode (c.1.getD s.1 .empty)) s := by
  obtain ⟨i, b, j, acc, dn⟩ := s
  obtain ⟨w, lens, tab⟩ := c
  cases dn
  · rcases hn : w.getD i .empty with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;>
    have hn' := hn <;> rw [List.getD_eq_getElem?_getD] at hn' <;>
    simp only [ppStepP, ifProgram_run, isNatProgram_run, ltP_run, leP_run, subP_run, natProgram_run, Program.comp_run,
      Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run, constant_run, wordNodeCodeProgram_run,
      mulHProgram_run, letterPermProgram_run T X letterP letter_run, ppStep, hn, wordNodeCode] <;>
    cases b <;> by_cases hj : j = 0 <;> simp [hj, hn', wordNodeCode] <;> (split_ifs <;> simp_all)
  · simp [ppStepP, ppStep]

theorem ppStep_le (lens : List ℕ) (tab : List (H × H)) (cd : ℕ × ℕ × ℕ) (s : PS H) :
    (ppStep T X lens tab cd s).1 ≤ s.1 ∧ (ppStep T X lens tab cd s).2.2.1 ≤ s.2.2.1 := by
  obtain ⟨i, b, j, acc, dn⟩ := s
  unfold ppStep
  simp only []
  split_ifs <;> simp <;> omega

theorem ppStateB_size_le (s s' : PS H) (h1 : s'.1 ≤ s.1) (h2 : s'.2.2.1 ≤ s.2.2.1) :
    (ppStateB H).size s' ≤ (ppStateB H).size s + 2 * finBitEncodingUniformBound (Fintype.card H) + 4 := by
  obtain ⟨i, b, j, acc, dn⟩ := s
  obtain ⟨i', b', j', acc', dn'⟩ := s'
  have e1 : (liftBits H).size acc' ≤ finBitEncodingUniformBound (Fintype.card H) := finTypeBits_size_le H acc'
  have e2 : natBitEncoding.size i' ≤ natBitEncoding.size i := by
    rw [natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]; exact Nat.size_le_size h1
  have e3 : natBitEncoding.size j' ≤ natBitEncoding.size j := by
    rw [natBitEncoding_size_eq_natSize, natBitEncoding_size_eq_natSize]; exact Nat.size_le_size h2
  have hb : ∀ x : Bool, boolBitEncoding.size x = 1 := by intro x; cases x <;> rfl
  simp only at h1 h2
  simp only [ppStateB, prodBitEncoding_size, hb, NB_size_eq] at e2 e3 ⊢
  omega

include letter_run in
theorem ppStepP_size (s : PS H) (x : WordNode ℕ ℕ × PCtxV H) :
    (ppStateB H).size ((ppStepP T letterP).run (s, x)) ≤
      (ppStateB H).size s + 0 * (prodBitEncoding wordNodeBits (ppCtxB H)).size x +
        (2 * finBitEncodingUniformBound (Fintype.card H) + 4) := by
  rw [ppStepP_run T X letterP letter_run]
  have h := ppStep_le T X x.2.2.1 x.2.2.2 (wordNodeCode (x.2.1.getD s.1 .empty)) s
  have := ppStateB_size_le s _ h.1 h.2
  omega

/-- The steps of a fold that ignores its entries are an iteration. -/
theorem foldl_const_iterV {α β : Type} (g : α → α) : ∀ (l : List β) (a : α),
    l.foldl (fun s _ => g s) a = g^[l.length] a
  | [], _ => rfl
  | _ :: l, a => by rw [List.foldl_cons, foldl_const_iterV g l, List.length_cons, Function.iterate_succ_apply]

/-- **The permutation of a prefix of a port word**, as a program on the port, the length and the context. -/
def ppreP : Program (((ℕ × Bool) × ℕ) × PCtxV H) H (prodBitEncoding (prodBitEncoding PB NB) (ppCtxB H)) (liftBits H) :=
  let q : Program _ (ℕ × Bool) _ PB := (projectFirst _ _).comp (projectFirst _ _)
  let j : Program _ ℕ _ NB := (projectSecond _ _).comp (projectFirst _ _)
  let cx : Program _ (PCtxV H) _ (ppCtxB H) := projectSecond _ _
  let init : Program _ (PS H) _ (ppStateB H) :=
    ((projectFirst _ _).comp q).fanout (((projectSecond _ _).comp q).fanout (j.fanout
      ((constant _ (liftBits H) 1).fanout (constant _ BB false))))
  let fuel : Program _ (List (WordNode ℕ ℕ)) _ (listBitEncoding wordNodeBits) :=
    EvenProg.appP ((projectFirst _ _).comp cx) (EvenProg.singleProgram (constant _ wordNodeBits .empty))
  let fold := (linFold (ppStateB H) (prodBitEncoding wordNodeBits (ppCtxB H)) (ppStepP T letterP) 0
    (2 * finBitEncodingUniformBound (Fintype.card H) + 4) (ppStepP_size T X letterP letter_run)).comp
      (init.fanout (mapWithProgram fuel ((projectFirst _ _).fanout (inProgram cx))))
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fold)))

theorem ppreP_run (i : ℕ) (b : Bool) (j : ℕ) :
    (ppreP T X letterP letter_run).run (((i, b), j), (ws, (wordLens ws, wordPermTable T X ws))) = ppre T X ws i b j := by
  simp only [ppreP, Program.comp_run, Program.fanout_run, linFold_run, constant_run, mapWithProgram_run, inProgram_run,
    projectFirst_run, projectSecond_run, EvenProg.appP_run, EvenProg.singleProgram_run, List.foldl_map,
    ppStepP_run T X letterP letter_run]
  have h := foldl_const_iterV (ppStepW T X ws) (ws ++ [.empty]) (i, b, j, 1, false)
  have e : (fun s (_ : WordNode ℕ ℕ) => ppStep T X (wordLens ws) (wordPermTable T X ws)
      (wordNodeCode (ws.getD s.1 .empty)) s) = fun s _ => ppStepW T X ws s := rfl
  rw [e, h, ppIter_spec T X ws i _ b j 1 (by simp) (by simp; omega)]
  simp

end Ports

end SymPlGH.Paper.Section14Record

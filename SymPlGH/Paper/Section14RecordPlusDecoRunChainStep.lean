module

public import SymPlGH.Paper.Section14RecordPlusDecoRunChainPairs
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The steps of a chain between two occurrences, as a program (Section 14.10, 'Runs and ribbons')

The test of a step between two blocks of a node (`stepData`) reads a few letters of the two blocks at the crossing
of their common leaf and at the composites of the expression. Here it is a program over one context: the program of
the expansion, the lengths of its words, the leaf tokens of the expression and the flat list of the boundaries of its
composites (`flatPairsP`).

* `posIn_eq`: the places of a letter in a list of spans, by the offsets of the spans (`posInP`).
* `bandAtP`, `crossAtProgram`, `tableContP`, with their runs.
* `leafFind_eq`: the leaf with a number is the leaf token at that place.
* `stepDataP`, `stepDataP_run`: the witness of a step, as a tuple (`StepData.code`); `occAdjP` its existence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run wordNodeCodeProgram
  wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run idxsProgram idxsProgram_run memP memP_run flatMapWithProgram
  flatMapWithProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run leP leP_run notP notP_run addP addP_run subP subP_run optCaseE optCaseE_run)

/-! ## The places of a letter by the offsets of the spans -/

/-- The offset of the span `k` of a list of spans. -/
def spanOff (l : List Span) (k : ℕ) : ℕ := ((l.take k).map fun sp => sp.2.2.1).sum

/-- The place of the letter `x` in one span, if it is there. -/
def spanPos (sp : Span) (x : ℕ × ℕ) : List ℕ :=
  if sp.1 = x.1 ∧ sp.2.1 ≤ x.2 ∧ x.2 < sp.2.1 + sp.2.2.1 then
    [if sp.2.2.2 then sp.2.1 + sp.2.2.1 - 1 - x.2 else x.2 - sp.2.1] else []

theorem posIn_shift (x : ℕ × ℕ) : ∀ (l : List Span) (base : ℕ),
    (l.mapIdx fun k sp => (spanPos sp x).map (base + spanOff l k + ·)).flatten = (posIn l x).map (base + ·)
  | [], base => rfl
  | sp :: l, base => by
      rw [List.mapIdx_cons, List.flatten_cons]
      have ih := posIn_shift x l (base + sp.2.2.1)
      have e : (l.mapIdx fun i a => (spanPos a x).map (base + spanOff (sp :: l) (i + 1) + ·)) =
          l.mapIdx fun k a => (spanPos a x).map (base + sp.2.2.1 + spanOff l k + ·) := by
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_mapIdx, spanOff, List.take_succ_cons, List.map_cons, List.sum_cons]
        congr 1
        funext y
        omega
      rw [e, ih]
      simp only [posIn, spanPos, spanOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.map_append,
        List.map_map]
      congr 1
      apply List.map_congr_left; intro y _; simp only [Function.comp_apply]; omega

/-- **The places of a letter by the offsets of the spans.** -/
theorem posIn_eq (l : List Span) (x : ℕ × ℕ) :
    posIn l x = (l.mapIdx fun k sp => (spanPos sp x).map (spanOff l k + ·)).flatten := by
  have := posIn_shift x l 0
  simp only [Nat.zero_add, List.map_id'] at this
  rw [← this]

theorem foldl_and_eq_all (l : List Bool) : l.foldl (fun a v => a && v) true = l.all id := by
  suffices h : ∀ b, l.foldl (fun a v => a && v) b = (b && l.all id) by simpa using h true
  induction l with
  | nil => intro b; simp
  | cons x l ih => intro b; rw [List.foldl_cons, ih]; simp [Bool.and_assoc]

/-! ## Programs on spans and letters -/

section Spans

variable {Z : Type} {eZ : BitEncoding Z}

/-- The span fields as programs. -/
abbrev sp1 {Y : Type} {eY : BitEncoding Y} (s : Program Y Span eY OBB) : Program Y ℕ eY NB := (projectFirst NB _).comp s
abbrev sp2 {Y : Type} {eY : BitEncoding Y} (s : Program Y Span eY OBB) : Program Y ℕ eY NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp s)
abbrev sp3 {Y : Type} {eY : BitEncoding Y} (s : Program Y Span eY OBB) : Program Y ℕ eY NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp s))
abbrev sp4 {Y : Type} {eY : BitEncoding Y} (s : Program Y Span eY OBB) : Program Y Bool eY BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp s))

/-- Equality of two numbers. -/
abbrev eqP' {Y : Type} {eY : BitEncoding Y} (a b : Program Y ℕ eY NB) : Program Y Bool eY BB := eqNatP a b

/-- The place of a letter in one span as a program. -/
def spanPosP {Y : Type} {eY : BitEncoding Y} (s : Program Y Span eY OBB) (x : Program Y (ℕ × ℕ) eY (prodBitEncoding NB NB)) :
    Program Y (List ℕ) eY LNB :=
  let x1 := (projectFirst NB NB).comp x
  let x2 := (projectSecond NB NB).comp x
  ifProgram (andP (eqP' (sp1 s) x1) (andP (leP (sp2 s) x2) (ltP x2 (addP (sp2 s) (sp3 s)))))
    (singleProgram (ifProgram (sp4 s) (subP (subP (addP (sp2 s) (sp3 s)) (natProgram 1)) x2) (subP x2 (sp2 s))))
    (constant _ _ [])

theorem spanPosP_run {Y : Type} {eY : BitEncoding Y} (s : Program Y Span eY OBB)
    (x : Program Y (ℕ × ℕ) eY (prodBitEncoding NB NB)) (y : Y) :
    (spanPosP s x).run y = spanPos (s.run y) (x.run y) := by
  unfold spanPosP spanPos
  simp only [ifProgram_run, andP_run, eqNatP_run, leP_run, ltP_run, addP_run, subP_run, natProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, singleProgram_run, constant_run]
  by_cases h1 : (s.run y).1 = (x.run y).1 <;> by_cases h2 : (s.run y).2.1 ≤ (x.run y).2 <;>
    by_cases h3 : (x.run y).2 < (s.run y).2.1 + (s.run y).2.2.1 <;> simp [h1, h2, h3]

/-- **The places of a letter in a list of spans as a program.** -/
def posInP (l : Program Z (List Span) eZ LSpB) (x : Program Z (ℕ × ℕ) eZ (prodBitEncoding NB NB)) :
    Program Z (List ℕ) eZ LNB :=
  flatMapWithProgram (enumProgram l)
    (mapWithProgram (spanPosP ((projectSecond NB OBB).comp (entProgram _)) (inProgram x))
      (addP (inProgram (sumP (mapWithProgram (takeP ((projectFirst NB OBB).comp (entProgram _)) (inProgram l))
        (sp3 (entProgram OBB))))) (entProgram NB)))

theorem posInP_run (l : Program Z (List Span) eZ LSpB) (x : Program Z (ℕ × ℕ) eZ (prodBitEncoding NB NB)) (z : Z) :
    (posInP l x).run z = posIn (l.run z) (x.run z) := by
  rw [posIn_eq]
  simp only [posInP, flatMapWithProgram_run, enumProgram_run, mapWithProgram_run, spanPosP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, addP_run, sumP_run, takeP_run]
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [spanOff]

end Spans

/-! ## The step test on tuples -/

section Codes

/-- The tuple of the witness of a step. -/
abbrev SDC := Bool × ℕ × ℕ × Bool
/-- The encoding of the tuple of the witness of a step. -/
abbrev SDCB : BitEncoding SDC := prodBitEncoding BB (prodBitEncoding NB (prodBitEncoding NB BB))

/-- The tuple of the witness of a step: `false` for a band at a composite and a place, `true` for a crossing. -/
def StepData.code : StepData → SDC
  | .band i k fwd => (false, i, k, fwd)
  | .cross leaf fwd => (true, leaf, 0, fwd)

/-- The letter `p` of the occurrence tuple `B` of a node of `L` letters. -/
def letterC (L : ℕ) (B : OB) (p : ℕ) : ℕ × ℕ :=
  (B.1, B.2.1 + if B.2.2.2 then B.2.2.1 + L - 1 - p else B.2.2.1 + p)

theorem blockLetter_code (ws : WordProgram) (Q : ℕ) (B : OccBlock) :
    blockLetter ws Q B = letterC ((wordLens ws).getD Q 0) B.code := by
  funext p
  simp [blockLetter, letterC, OccBlock.code, word_length]

/-- The continuation of a crossing, from the lengths of the words. -/
def tableContC (ws : WordProgram) (lens : List ℕ) (s : ℕ × Bool) (m j : ℕ) : ℕ :=
  if s.2 then j else
    match ws.getD s.1 .empty with
    | .cat _ y => if lens.getD y 0 = 1 then (j + m - 1) % m else (j + 1) % m
    | _ => j

theorem tableCont_eq (ws : WordProgram) (s : ℕ × Bool) (m j : ℕ) :
    tableCont ws s m j = tableContC ws (wordLens ws) s m j := by
  unfold tableCont tableContC
  split
  · rfl
  · cases ws.getD s.1 .empty <;> simp [word_length]

/-- The continuation test of a crossing, from the lengths of the words. -/
def crossAtC (ws : WordProgram) (lens : List ℕ) (o : ℕ) (s t : ℕ × Bool) (L : ℕ) (x y : ℕ → ℕ × ℕ) : Bool :=
  (List.range (min 2 L)).all fun p =>
    decide ((x p).1 = o ∧ lens.getD s.1 0 ≤ (x p).2 ∧ (x p).2 - lens.getD s.1 0 < lens.getD t.1 0 ∧
      y p = (o, tableContC ws lens s (lens.getD s.1 0) ((x p).2 - lens.getD s.1 0)))

theorem crossAt_eq (ws : WordProgram) (o : ℕ) (s t : ℕ × Bool) (L : ℕ) (x y : ℕ → ℕ × ℕ) :
    crossAt ws o s t L x y = crossAtC ws (wordLens ws) o s t L x y := by
  simp only [crossAt, crossAtC, length_portWordAt_lens, tableCont_eq]

/-- The crossing part of the step test on tuples. -/
def crossC (ws : WordProgram) (lens : List ℕ) (ltoks : List CToken) (Q : ℕ) (B B' : OB) : Option SDC :=
  let L := lens.getD Q 0
  if B.1 = B'.1 then
    match ltoks[B.1]? with
    | some tk =>
        if tk.1 = 2 then
          if B.2.1 = 0 ∧ B'.2.1 = lens.getD tk.2.2.1.1 0 ∧
              crossAtC ws lens B.1 tk.2.2.1 tk.2.2.2 L (letterC L B') (letterC L B) then some (true, B.1, 0, true)
          else if B'.2.1 = 0 ∧ B.2.1 = lens.getD tk.2.2.1.1 0 ∧
              crossAtC ws lens B.1 tk.2.2.1 tk.2.2.2 L (letterC L B) (letterC L B') then some (true, B.1, 0, false)
          else none
        else none
    | none => none
  else none

/-- The band part of the step test on tuples. -/
def bandsC (lens : List ℕ) (F : List (List Span)) (Q : ℕ) (B B' : OB) : List SDC :=
  let L := lens.getD Q 0
  (List.range (F.length / 2)).filterMap fun i =>
    match bandAt (F.getD (2 * i) []) (F.getD (2 * i + 1) []) L (letterC L B) (letterC L B') with
    | some k => some (false, i, k, true)
    | none => (bandAt (F.getD (2 * i) []) (F.getD (2 * i + 1) []) L (letterC L B') (letterC L B)).map
        fun k => (false, i, k, false)

/-- **The step test on tuples**: the crossing at the common leaf (from the leaf tokens), then the bands at the
composites (from their flat list). -/
def stepDataC (ws : WordProgram) (lens : List ℕ) (ltoks : List CToken) (F : List (List Span)) (Q : ℕ) (B B' : OB) :
    Option SDC :=
  match crossC ws lens ltoks Q B B' with
  | some d => some d
  | none => (bandsC lens F Q B B').head?

variable {n : ℕ} {S : CouponSignature n}

theorem find_fst_range' {α : Type} : ∀ (l : List (ℕ × α)) (b o : ℕ), l.map Prod.fst = List.range' b l.length →
    l.find? (fun e => e.1 == o) = if b ≤ o then l[o - b]? else none
  | [], b, o, _ => by simp
  | e :: l, b, o, h => by
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
      rw [List.find?_cons]
      by_cases ho : e.1 = o
      · simp [ho, ← h.1]
      · have hb : e.1 = b := h.1
        have hf : (e.1 == o) = false := by simp [ho]
        simp only [hf]
        rw [find_fst_range' l (b + 1) o h.2]
        by_cases h1 : b + 1 ≤ o
        · simp only [h1, show b ≤ o by omega, ↓reduceIte]
          rw [show o - b = (o - (b + 1)) + 1 by omega, List.getElem?_cons_succ]
        · simp only [h1, ↓reduceIte]
          split_ifs with h2
          · exfalso; omega
          · rfl

theorem leaves_fst (c : CExpr S) : (leavesFrom c 0).map Prod.fst = List.range' 0 (leavesFrom c 0).length := by
  have h := congrArg (List.map Prod.fst) (leavesFrom_tokens c 0)
  simp only [List.map_map] at h
  have hl := congrArg List.length (leavesFrom_tokens c 0)
  simp only [List.length_map, List.length_mapIdx] at hl
  rw [show (Prod.fst ∘ fun e : ℕ × CExpr S => (e.1, nodeTok e.2)) = Prod.fst from rfl] at h
  rw [h, hl]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem leafFind_eq (c : CExpr S) (o : ℕ) :
    ((leavesFrom c 0).find? fun e => e.1 == o) = (leavesFrom c 0)[o]? := by
  rw [find_fst_range' _ 0 o (leaves_fst c)]
  simp

theorem leafTok_getElem (c : CExpr S) (o : ℕ) :
    ((leavesFrom c 0)[o]?).map (fun e => nodeTok e.2) = (c.tokens.filter isLeafTok)[o]? := by
  have h := congrArg (fun l => l[o]?) (leavesFrom_tokens c 0)
  simp only [List.getElem?_map, List.getElem?_mapIdx, Nat.zero_add] at h
  rw [show ((leavesFrom c 0)[o]?).map (fun e => nodeTok e.2) =
    (((leavesFrom c 0)[o]?).map fun e => (e.1, nodeTok e.2)).map Prod.snd by simp [Option.map_map, Function.comp_def], h]
  simp [Option.map_map, Function.comp_def]

theorem leaf_cases : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ leavesFrom c o,
    (∃ l s t, e.2 = .table l s t ∧ nodeTok e.2 = (2, l, s, t)) ∨ ((nodeTok e.2).1 ≠ 2 ∧ ∀ l s t, e.2 ≠ .table l s t)
  | .comp f g, o, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact leaf_cases f o e h
      · exact leaf_cases g _ e h
  | .tensor f g, o, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact leaf_cases f o e h
      · exact leaf_cases g _ e h
  | .table l s t, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h
      left; exact ⟨l, s, t, rfl, rfl⟩
  | .select _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; right; simp [nodeTok, CExpr.tokens]
  | .occ _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; right; simp [nodeTok, CExpr.tokens]
  | .read _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; right; simp [nodeTok, CExpr.tokens]
  | .identity _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; right; simp [nodeTok, CExpr.tokens]
  | .cup _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; right; simp [nodeTok, CExpr.tokens]
  | .cap _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; right; simp [nodeTok, CExpr.tokens]

theorem zipIdx_map_range {α : Type} (g : ℕ → α) (m : ℕ) :
    ((List.range m).map g).zipIdx = (List.range m).map fun i => (g i, i) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem bands_code (ps : List (List Span × List Span)) (L : ℕ) (x y : ℕ → ℕ × ℕ) :
    (ps.zipIdx.filterMap fun pr =>
      match bandAt pr.1.1 pr.1.2 L x y with
      | some k => some (StepData.band pr.2 k true)
      | none => (bandAt pr.1.1 pr.1.2 L y x).map fun k => StepData.band pr.2 k false).map StepData.code =
    (List.range ((flatPairs ps).length / 2)).filterMap fun i =>
      match bandAt ((flatPairs ps).getD (2 * i) []) ((flatPairs ps).getD (2 * i + 1) []) L x y with
      | some k => some (false, i, k, true)
      | none => (bandAt ((flatPairs ps).getD (2 * i) []) ((flatPairs ps).getD (2 * i + 1) []) L y x).map
          fun k => (false, i, k, false) := by
  conv_lhs => rw [← unflat_flatPairs ps]
  unfold unflatPairs
  rw [zipIdx_map_range, List.filterMap_map, List.map_filterMap]
  congr 1
  funext i
  simp only [Function.comp_apply]
  cases bandAt ((flatPairs ps).getD (2 * i) []) ((flatPairs ps).getD (2 * i + 1) []) L x y <;>
    cases bandAt ((flatPairs ps).getD (2 * i) []) ((flatPairs ps).getD (2 * i + 1) []) L y x <;>
    simp [StepData.code]

@[simp] theorem OccBlock.code_1 (B : OccBlock) : B.code.1 = B.leaf := rfl
@[simp] theorem OccBlock.code_2 (B : OccBlock) : B.code.2.1 = B.port := rfl

theorem final_shape {cr : Option StepData} {cr' : Option SDC} {bs : List StepData}
    (h : cr' = cr.map StepData.code) :
    (match cr' with | some d => some d | none => (bs.map StepData.code).head?) =
      (match cr with | some d => some d | none => bs.head?).map StepData.code := by
  subst h; cases cr <;> simp [List.head?_map]

/-- **The step test on tuples is the step test.** -/
theorem stepDataC_eq (ws : WordProgram) (c : CExpr S) (Q : ℕ) (B B' : OccBlock) :
    stepDataC ws (wordLens ws) (c.tokens.filter isLeafTok) (flatPairs (compPairsS ws c 0)) Q B.code B'.code =
      (stepData ws c Q B B').map StepData.code := by
  have hb := bands_code (compPairsS ws c 0) ((wordLens ws).getD Q 0) (letterC ((wordLens ws).getD Q 0) B.code)
    (letterC ((wordLens ws).getD Q 0) B'.code)
  have ht := leafTok_getElem c B.leaf
  dsimp only [stepDataC, crossC, bandsC]
  rw [← hb]
  dsimp only [stepData]
  rw [word_length, blockLetter_code, blockLetter_code, leafFind_eq]
  refine final_shape ?_
  simp only [crossAt_eq, length_portWordAt_lens, OccBlock.code_1, OccBlock.code_2]
  by_cases hlf : B.leaf = B'.leaf
  · simp only [hlf, ite_true]
    rw [hlf] at ht
    cases he : (leavesFrom c 0)[B'.leaf]? with
    | none =>
        rw [he] at ht
        simp only [Option.map_none] at ht
        rw [← ht]
        rfl
    | some e =>
        rw [he] at ht
        simp only [Option.map_some] at ht
        rw [← ht]
        rcases leaf_cases c 0 e (List.mem_of_getElem? he) with ⟨l, s, t, h1, h2⟩ | ⟨h1, h2⟩
        · simp only [Option.map_some, h1, nodeTok, CExpr.tokens, List.headD_cons, ite_true]
          split_ifs <;> rfl
        · simp only [Option.map_some]
          simp only [h1, ↓reduceIte]
          rcases e with ⟨o, ex⟩
          cases ex <;> simp_all
  · simp [hlf]

end Codes

/-! ## The step test as a program -/

section Prog

theorem range_min5 (L : ℕ) : List.range (min 5 L) = [0, 1, 2, 3, 4].filter fun p => decide (p < L) := by
  rcases Nat.lt_or_ge L 5 with h | h
  · interval_cases L <;> rfl
  · rw [Nat.min_eq_left h]
    simp [List.range_succ, List.filter_cons, show 0 < L by omega, show 1 < L by omega, show 2 < L by omega,
      show 3 < L by omega, show 4 < L by omega]

theorem range_min2 (L : ℕ) : List.range (min 2 L) = [0, 1].filter fun p => decide (p < L) := by
  rcases Nat.lt_or_ge L 2 with h | h
  · interval_cases L <;> rfl
  · rw [Nat.min_eq_left h]
    simp [List.range_succ, List.filter_cons, show 0 < L by omega, show 1 < L by omega]

variable {Y : Type} {eY : BitEncoding Y}

/-- The letter `p` of an occurrence tuple as a program. -/
def occLetterP {Z : Type} {eZ : BitEncoding Z} (L : Program Z ℕ eZ NB) (B : Program Z OB eZ OBB) (p : Program Z ℕ eZ NB) :
    Program Z (ℕ × ℕ) eZ (prodBitEncoding NB NB) :=
  (sp1 B).fanout (addP (sp2 B) (ifProgram (sp4 B) (subP (subP (addP (sp3 B) L) (natProgram 1)) p) (addP (sp3 B) p)))

theorem occLetterP_run {Z : Type} {eZ : BitEncoding Z} (L : Program Z ℕ eZ NB) (B : Program Z OB eZ OBB)
    (p : Program Z ℕ eZ NB) (z : Z) : (occLetterP L B p).run z = letterC (L.run z) (B.run z) (p.run z) := by
  unfold occLetterP letterC
  simp only [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, addP_run, ifProgram_run, subP_run,
    natProgram_run]

/-- The first entry of a list of numbers, if any. -/
def firstP {Z : Type} {eZ : BitEncoding Z} (l : Program Z (List ℕ) eZ LNB) : Program Z (Option ℕ) eZ (optionBitEncoding NB) :=
  ifProgram (isNatProgram (lengthProgram l) 0) (constant _ _ none) ((optionSome NB).comp (getDP (natProgram 0) l 0))

theorem firstP_run {Z : Type} {eZ : BitEncoding Z} (l : Program Z (List ℕ) eZ LNB) (z : Z) :
    (firstP l).run z = (l.run z).head? := by
  unfold firstP
  cases h : l.run z <;> simp [h]

/-- **A band at one composite as a program.** -/
def bandAtP (Ts Ss : Program Y (List Span) eY LSpB) (L : Program Y ℕ eY NB) (Bx By : Program Y OB eY OBB) :
    Program Y (Option ℕ) eY (optionBitEncoding NB) :=
  let p2 : Program (ℕ × (ℕ × Y)) ℕ (prodBitEncoding NB (prodBitEncoding NB eY)) NB :=
    (projectFirst NB eY).comp (projectSecond NB _)
  let test : Program (ℕ × Y) Bool (prodBitEncoding NB eY) BB :=
    anyBoolFramedListProgram.comp (mapWithProgram (posInP (inProgram Ts) (occLetterP (inProgram L) (inProgram Bx) (entProgram NB)))
      (memP (entProgram NB) (posInP (inProgram (inProgram Ss)) (occLetterP (inProgram (inProgram L)) (inProgram (inProgram By)) p2))))
  ifProgram (allBoolFramedListProgram.comp (mapWithProgram (filterWithProgram (constant _ LNB [0, 1, 2, 3, 4])
      (ltP (entProgram NB) (inProgram L))) test))
    (firstP (filterWithProgram (posInP Ts (occLetterP L Bx (natProgram 0)))
      (memP (entProgram NB) (posInP (inProgram Ss) (occLetterP (inProgram L) (inProgram By) (natProgram 0))))))
    (constant _ _ none)

theorem bandAtP_run (Ts Ss : Program Y (List Span) eY LSpB) (L : Program Y ℕ eY NB) (Bx By : Program Y OB eY OBB)
    (y : Y) : (bandAtP Ts Ss L Bx By).run y =
      bandAt (Ts.run y) (Ss.run y) (L.run y) (letterC (L.run y) (Bx.run y)) (letterC (L.run y) (By.run y)) := by
  unfold bandAtP bandAt
  simp only [ifProgram_run, Program.comp_run, allBoolFramedListProgram_run, anyBoolFramedListProgram_run, mapWithProgram_run,
    filterWithProgram_run, constant_run, ltP_run, entProgram_run, inProgram_run, memP_run, posInP_run, occLetterP_run, natProgram_run,
    projectFirst_run, projectSecond_run, firstP_run, foldl_and_eq_all, foldl_or_eq_any, range_min5, List.head?_filter]
  simp only [List.all_map, List.any_map, Function.comp_def, id]
  rfl

/-- **The continuation of a crossing as a program.** -/
def tableContCP (ws : Program Y WordProgram eY programBits) (lens : Program Y (List ℕ) eY LNB)
    (s : Program Y (ℕ × Bool) eY PB) (m j : Program Y ℕ eY NB) : Program Y ℕ eY NB :=
  let code := wordNodeCodeProgram.comp (getDP ((projectFirst NB BB).comp s) ws .empty)
  let t := (projectFirst NB _).comp code
  let b := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let modN (a d : Program Y ℕ eY NB) : Program Y ℕ eY NB := (projectSecond NB NB).comp (naturalDivMod.comp (a.fanout d))
  ifProgram ((projectSecond NB BB).comp s) j
    (ifProgram (isNatProgram t 3) (ifProgram (isNatProgram (getDP b lens 0) 1) (modN (subP (addP j m) (natProgram 1)) m) (modN (addP j (natProgram 1)) m)) j)

theorem tableContCP_run (ws : Program Y WordProgram eY programBits) (lens : Program Y (List ℕ) eY LNB)
    (s : Program Y (ℕ × Bool) eY PB) (m j : Program Y ℕ eY NB) (y : Y) :
    (tableContCP ws lens s m j).run y = tableContC (ws.run y) (lens.run y) (s.run y) (m.run y) (j.run y) := by
  unfold tableContCP tableContC
  simp only [ifProgram_run, Program.comp_run, projectSecond_run, projectFirst_run, getDP_run, wordNodeCodeProgram_run,
    isNatProgram_run, naturalDivMod_run, Program.fanout_run, subP_run, addP_run, natProgram_run]
  split
  · rfl
  · have hg : ∀ nd : WordNode ℕ ℕ, (ws.run y).getD (s.run y).1 .empty = nd →
        (ws.run y)[(s.run y).1]?.getD .empty = nd := fun nd h => by rw [← List.getD_eq_getElem?_getD]; exact h
    cases h : (ws.run y).getD (s.run y).1 .empty with
    | cat a b' => simp [hg _ h, Direct.wordNodeCode]
    | dual a => simp [hg _ h, Direct.wordNodeCode]
    | empty => simp [hg _ h, Direct.wordNodeCode]
    | letter x o => cases o <;> simp [hg _ h, Direct.wordNodeCode]

/-- **The continuation test of a crossing as a program.** -/
def crossAtCP (ws : Program Y WordProgram eY programBits) (lens : Program Y (List ℕ) eY LNB) (o : Program Y ℕ eY NB)
    (s t : Program Y (ℕ × Bool) eY PB) (L : Program Y ℕ eY NB) (Bx By : Program Y OB eY OBB) : Program Y Bool eY BB :=
  let x := occLetterP (inProgram L) (inProgram Bx) (entProgram NB)
  let yy := occLetterP (inProgram L) (inProgram By) (entProgram NB)
  let x1 := (projectFirst NB NB).comp x
  let x2 := (projectSecond NB NB).comp x
  let ls := getDP ((projectFirst NB BB).comp (inProgram s)) (inProgram lens) 0
  let lt := getDP ((projectFirst NB BB).comp (inProgram t)) (inProgram lens) 0
  allBoolFramedListProgram.comp (mapWithProgram (filterWithProgram (constant _ LNB [0, 1]) (ltP (entProgram NB) (inProgram L)))
    (andP (eqNatP x1 (inProgram o)) (andP (leP ls x2) (andP (ltP (subP x2 ls) lt)
      (andP (eqNatP ((projectFirst NB NB).comp yy) (inProgram o))
        (eqNatP ((projectSecond NB NB).comp yy) (tableContCP (inProgram ws) (inProgram lens) (inProgram s) ls (subP x2 ls))))))))

theorem crossAtCP_run (ws : Program Y WordProgram eY programBits) (lens : Program Y (List ℕ) eY LNB)
    (o : Program Y ℕ eY NB) (s t : Program Y (ℕ × Bool) eY PB) (L : Program Y ℕ eY NB) (Bx By : Program Y OB eY OBB)
    (y : Y) : (crossAtCP ws lens o s t L Bx By).run y = crossAtC (ws.run y) (lens.run y) (o.run y) (s.run y) (t.run y)
      (L.run y) (letterC (L.run y) (Bx.run y)) (letterC (L.run y) (By.run y)) := by
  unfold crossAtCP crossAtC
  simp only [Program.comp_run, allBoolFramedListProgram_run, mapWithProgram_run, filterWithProgram_run, constant_run, ltP_run,
    entProgram_run, inProgram_run, foldl_and_eq_all, range_min2, List.all_map, Function.comp_def, id]
  congr 1
  funext p
  simp only [andP_run, eqNatP_run, leP_run, ltP_run, subP_run, getDP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, inProgram_run, entProgram_run, occLetterP_run, tableContCP_run, Prod.ext_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.decide_and]

end Prog

/-! ## The witness of a step as a program -/

section StepProg

/-- **The context of the step test**: the program, the lengths of its words, the leaf tokens of the expression and
the flat list of the boundaries of its composites. -/
abbrev SCtx := WordProgram × (List ℕ × (List CToken × List (List Span)))
/-- The encoding of the context of the step test. -/
abbrev sCtxB : BitEncoding SCtx := prodBitEncoding programBits (prodBitEncoding LNB (prodBitEncoding TB EntB))
/-- A query of the step test: the node and the two occurrence tuples, with the context. -/
abbrev SQ := (ℕ × (OB × OB)) × SCtx
/-- The encoding of a query of the step test. -/
abbrev SQB : BitEncoding SQ := prodBitEncoding (prodBitEncoding NB (prodBitEncoding OBB OBB)) sCtxB

variable {Z : Type} {eZ : BitEncoding Z} (q : Program Z SQ eZ SQB)

abbrev qQ : Program Z ℕ eZ NB := (projectFirst NB _).comp ((projectFirst _ sCtxB).comp q)
abbrev qB : Program Z OB eZ OBB := (projectFirst OBB OBB).comp ((projectSecond NB _).comp ((projectFirst _ sCtxB).comp q))
abbrev qB' : Program Z OB eZ OBB :=
  (projectSecond OBB OBB).comp ((projectSecond NB _).comp ((projectFirst _ sCtxB).comp q))
abbrev qWs : Program Z WordProgram eZ programBits := (projectFirst programBits _).comp ((projectSecond _ sCtxB).comp q)
abbrev qLens : Program Z (List ℕ) eZ LNB :=
  (projectFirst LNB _).comp ((projectSecond programBits _).comp ((projectSecond _ sCtxB).comp q))
abbrev qLt : Program Z (List CToken) eZ TB :=
  (projectFirst TB EntB).comp ((projectSecond LNB _).comp ((projectSecond programBits _).comp ((projectSecond _ sCtxB).comp q)))
abbrev qF : Program Z (List (List Span)) eZ EntB :=
  (projectSecond TB EntB).comp ((projectSecond LNB _).comp ((projectSecond programBits _).comp ((projectSecond _ sCtxB).comp q)))
abbrev qL : Program Z ℕ eZ NB := getDP (qQ q) (qLens q) 0

/-- A step witness tuple as a program. -/
abbrev sdP {W : Type} {eW : BitEncoding W} (b : Bool) (x y : Program W ℕ eW NB) (f : Bool) :
    Program W (Option SDC) eW (optionBitEncoding SDCB) :=
  (optionSome SDCB).comp ((constant _ BB b).fanout (x.fanout (y.fanout (constant _ BB f))))

/-- The crossing part of the step test as a program. -/
def crossPartP : Program Z (Option SDC) eZ (optionBitEncoding SDCB) :=
  let tk := getDP (sp1 (qB q)) (qLt q) (0, 0, (0, false), (0, false))
  let s := (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tk))
  let t := (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tk))
  let ls := getDP ((projectFirst NB BB).comp s) (qLens q) 0
  let c1 := andP (isNatProgram (sp2 (qB q)) 0) (andP (eqNatP (sp2 (qB' q)) ls)
    (crossAtCP (qWs q) (qLens q) (sp1 (qB q)) s t (qL q) (qB' q) (qB q)))
  let c2 := andP (isNatProgram (sp2 (qB' q)) 0) (andP (eqNatP (sp2 (qB q)) ls)
    (crossAtCP (qWs q) (qLens q) (sp1 (qB q)) s t (qL q) (qB q) (qB' q)))
  ifProgram (andP (eqNatP (sp1 (qB q)) (sp1 (qB' q))) (andP (ltP (sp1 (qB q)) (lengthProgram (qLt q))) (isNatProgram (tagP tk) 2)))
    (ifProgram c1 (sdP true (sp1 (qB q)) (natProgram 0) true) (ifProgram c2 (sdP true (sp1 (qB q)) (natProgram 0) false) (constant _ _ none)))
    (constant _ _ none)

/-- The band part at one composite, as a map body. -/
def bandBodyP : Program (ℕ × Z) (Option SDC) (prodBitEncoding NB eZ) (optionBitEncoding SDCB) :=
  let q' : Program (ℕ × Z) SQ (prodBitEncoding NB eZ) SQB := inProgram q
  let i : Program (ℕ × Z) ℕ (prodBitEncoding NB eZ) NB := entProgram NB
  let Ti := getDP (addP i i) (qF q') []
  let Si := getDP (addP (addP i i) (natProgram 1)) (qF q') []
  optCaseE (bandAtP Ti Si (qL q') (qB q') (qB' q')) (sdP false (inProgram i) (entProgram NB) true)
    (optCaseE (bandAtP Ti Si (qL q') (qB' q') (qB q')) (sdP false (inProgram i) (entProgram NB) false) (constant _ _ none))

/-- The first present value of a list of options, as a program. -/
def firstSomeP {W : Type} {eW : BitEncoding W} (l : Program W (List (Option SDC)) eW (listBitEncoding (optionBitEncoding SDCB))) :
    Program W (Option SDC) eW (optionBitEncoding SDCB) :=
  let fl := filterWithProgram l ((optionIsSome SDCB).comp (entProgram _))
  ifProgram (isNatProgram (lengthProgram fl) 0) (constant _ _ none) (getDP (natProgram 0) fl none)

theorem firstSome_eq {α : Type} : ∀ l : List (Option α),
    (if (l.filter fun o => o.isSome).length = 0 then none else (l.filter fun o => o.isSome).getD 0 none) =
      (l.filterMap id).head?
  | [] => rfl
  | none :: l => by simpa using firstSome_eq l
  | some a :: l => by simp

theorem firstSomeP_run {W : Type} {eW : BitEncoding W}
    (l : Program W (List (Option SDC)) eW (listBitEncoding (optionBitEncoding SDCB))) (w : W) :
    (firstSomeP l).run w = ((l.run w).filterMap id).head? := by
  rw [← firstSome_eq]
  simp [firstSomeP]

/-- The band part of the step test as a program: the first composite with a band. -/
def bandsPartP : Program Z (Option SDC) eZ (optionBitEncoding SDCB) :=
  let npairs := (projectFirst NB NB).comp (naturalDivMod.comp ((lengthProgram (qF q)).fanout (natProgram 2)))
  firstSomeP (mapWithProgram ((idxsProgram LSpB).comp (takeP npairs (qF q))) (bandBodyP q))

/-- **The witness of a step as a program.** -/
def stepDataP : Program Z (Option SDC) eZ (optionBitEncoding SDCB) :=
  optCaseE (crossPartP q) ((optionSome SDCB).comp (entProgram SDCB)) (bandsPartP q)

theorem bandsPartP_run (z : Z) : (bandsPartP q).run z =
    (bandsC (q.run z).2.2.1 (q.run z).2.2.2.2 (q.run z).1.1 (q.run z).1.2.1 (q.run z).1.2.2).head? := by
  unfold bandsPartP bandsC
  rw [firstSomeP_run]
  simp only [mapWithProgram_run, Program.comp_run, idxsProgram_run, takeP_run, Program.fanout_run, lengthProgram_run, natProgram_run,
    naturalDivMod_run, projectFirst_run, List.length_take, Nat.min_eq_left (Nat.div_le_self _ 2),
    List.filterMap_map]
  congr 2
  funext i
  simp only [Function.comp_apply, id, bandBodyP, optCaseE_run, bandAtP_run, getDP_run, addP_run, natProgram_run,
    inProgram_run, entProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, show i + i = 2 * i by ring]
  cases bandAt _ _ _ _ _ <;> cases bandAt _ _ _ _ _ <;> simp [optionSome_run, constant_run]

theorem crossPartP_run (z : Z) : (crossPartP q).run z =
    crossC (q.run z).2.1 (q.run z).2.2.1 (q.run z).2.2.2.1 (q.run z).1.1 (q.run z).1.2.1 (q.run z).1.2.2 := by
  unfold crossPartP crossC
  simp only [ifProgram_run, andP_run, eqNatP_run, ltP_run, lengthProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, getDP_run, tagP, crossAtCP_run, optionSome_run, Program.fanout_run, constant_run, natProgram_run]
  by_cases h1 : (q.run z).1.2.1.1 = (q.run z).1.2.2.1
  · simp only [h1, decide_true, Bool.true_and, ite_true]
    by_cases h2 : (q.run z).1.2.2.1 < (q.run z).2.2.2.1.length
    · rw [List.getElem?_eq_getElem h2, List.getD_eq_getElem _ _ h2]
      simp only [h2, decide_true, Bool.true_and, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_iff]
      by_cases hb : (q.run z).1.2.1.2.1 = 0 <;> by_cases hb' : (q.run z).1.2.2.2.1 = 0 <;>
        simp only [hb, hb', decide_true, decide_false, true_and, false_and, Bool.false_eq_true, ite_false]
    · rw [List.getElem?_eq_none (by omega)]
      simp [h2]
  · simp [h1]

theorem stepDataP_run (z : Z) : (stepDataP q).run z =
    stepDataC (q.run z).2.1 (q.run z).2.2.1 (q.run z).2.2.2.1 (q.run z).2.2.2.2 (q.run z).1.1 (q.run z).1.2.1
      (q.run z).1.2.2 := by
  unfold stepDataP stepDataC
  rw [optCaseE_run, crossPartP_run, bandsPartP_run]
  simp only [Program.comp_run, optionSome_run, entProgram_run]
  cases crossC (q.run z).2.1 (q.run z).2.2.1 (q.run z).2.2.2.1 (q.run z).1.1 (q.run z).1.2.1 (q.run z).1.2.2 <;> rfl

end StepProg

/-! ## The step test of a record -/

/-- The context of the step test of an expression over a program. -/
def sctxOf {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (c : CExpr S) : SCtx :=
  (ws, (wordLens ws, (c.tokens.filter isLeafTok, flatPairs (compPairsS ws c 0))))

/-- **The witness of a step as a program**, on occurrences. -/
theorem stepDataP_spec {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (c : CExpr S) (Q : ℕ) (B B' : OccBlock) :
    (stepDataP (Program.identity SQB)).run ((Q, (B.code, B'.code)), sctxOf ws c) =
      (stepData ws c Q B B').map StepData.code := by
  rw [stepDataP_run, ← stepDataC_eq]
  rfl

/-- An adjacency query: two occurrence tuples, with the node and the context. -/
abbrev AQ := (OB × OB) × (ℕ × SCtx)
/-- The encoding of an adjacency query. -/
abbrev AQB : BitEncoding AQ := prodBitEncoding (prodBitEncoding OBB OBB) (prodBitEncoding NB sCtxB)

/-- **The adjacency of two occurrences as a program.** -/
def occAdjP : Program AQ Bool AQB BB :=
  (optionIsSome SDCB).comp (stepDataP
    ((((projectFirst NB sCtxB).comp (projectSecond _ _)).fanout (projectFirst _ _)).fanout
      ((projectSecond NB sCtxB).comp (projectSecond _ _))))

theorem occAdjP_record {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (X : ℕ) (a b : OccBlock) :
    occAdjP.run ((a.code, b.code), (X, sctxOf (Record.tws Cat K r) (Record.plusTagged Cat K r).2)) =
      Record.occAdj Cat K r X a b := by
  have h := stepDataP_spec (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X a b
  rw [stepDataP_run] at h
  simp only [occAdjP, Program.comp_run, optionIsSome_run, stepDataP_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, Program.identity_run] at h ⊢
  rw [h, Record.occAdj, Record.occStepData]
  cases stepData (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X a b <;> rfl

end SymPlGH.Paper.Section14Record

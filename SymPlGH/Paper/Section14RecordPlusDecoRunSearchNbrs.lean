module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSearch
public import SymPlGH.Paper.Section14RecordPlusDecoRunChainTableProg
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# The listed neighbours of a letter of `D⁺` as a program (Section 14.10, Lemma 14.47; Lemma 14.23)

The steps of a chain from the start of a run are written as tuples (`StartStep.code`). The listed neighbours of a
letter (`spanNbrs`, `walkNbrs`) are computed from the context of the step test (`SCtx`: the program, the lengths of
its words, the leaf tokens and the flat list of the boundaries of the composites), without listing the letters of the
expression: the band neighbours at every composite from the places of the letter in the spans of its two sides
(`bandNbrsC`, `bandNbrsC_spec`), and the neighbours inside its leaf from its token (`leafWalkT`). The program
`walkNbrsP` computes them (`walkNbrsP_run`, `walkNbrsC_spec`); every listed neighbour has at most `10 s + 20` bits,
`s` the bits of one number bounded by the context (`walkNbrsC_size`, `nbrMass_size`), whatever the letter.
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
  lengthProgram_run takeP takeP_run enumProgram enumProgram_run idxsProgram idxsProgram_run flatMapWithProgram flatMapWithProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run leP leP_run notP notP_run addP addP_run subP subP_run optCaseE optCaseE_run optMapProgram optMapProgram_run)

/-! ## Codes of the steps -/

/-- The tuple of a step of a chain from the start of a run: a tag, two numbers and a direction. -/
abbrev SSC := ℕ × ℕ × ℕ × Bool

/-- The encoding of the tuple of a step. -/
abbrev SSCB : BitEncoding SSC := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB BB))

/-- **The tuple of a step**: `0` a band, `1` a crossing, `2` the passage of a reader as a step of a chain, `3` the
traversal of a ribbon, `4` the passage of a reader or a free selection. -/
def StartStep.code : StartStep → SSC
  | .step (.band i k) d => (0, i, k, d)
  | .step (.cross o j) d => (1, o, j, d)
  | .step (.read o) d => (2, o, 0, d)
  | .ribbon X p d => (3, X, p, d)
  | .read o => (4, o, 0, false)

theorem StartStep.code_injective : Function.Injective StartStep.code := by
  intro a b h
  rcases a with ⟨⟨i, k⟩ | ⟨i, k⟩ | i, d⟩ | ⟨i, k, d⟩ | i <;>
    rcases b with ⟨⟨i', k'⟩ | ⟨i', k'⟩ | i', d'⟩ | ⟨i', k', d'⟩ | i' <;>
    simp_all [StartStep.code]

/-- The tuple of a neighbour: the letter and the tuple of the step to it. -/
abbrev NbC := (ℕ × ℕ) × SSC

/-- The encoding of the tuple of a neighbour. -/
abbrev NbCB : BitEncoding NbC := prodBitEncoding (prodBitEncoding NB NB) SSCB

/-! ## The letter at a place of a list of spans -/

/-- The letter at the place `k` of a list of spans whose first letter is at the place `β`. -/
def letterAtB (l : List Span) (β k : ℕ) : Option (ℕ × ℕ) :=
  ((spanBases l β).find? fun q => decide (q.1 ≤ k ∧ k < q.1 + q.2.2.2.1)).map fun q =>
    (q.2.1, if q.2.2.2.2 then q.2.2.1 + q.2.2.2.1 - 1 - (k - q.1) else q.2.2.1 + (k - q.1))

theorem letterAtB_eq : ∀ (l : List Span) (β k : ℕ), letterAtB l β (β + k) = (spansLetters l)[k]?
  | [], β, k => by simp [letterAtB, spanBases, spansLetters]
  | (v, a, m, rv) :: l, β, k => by
      have hs : spansLetters ((v, a, m, rv) :: l) = Span.letters (v, a, m, rv) ++ spansLetters l := by
        simp [spansLetters]
      rw [hs, List.getElem?_append, length_span_letters]
      by_cases hk : k < m
      · simp only [letterAtB, spanBases, List.find?_cons, hk, ↓reduceIte]
        have : decide (β ≤ β + k ∧ β + k < β + m) = true := by simp; omega
        rw [this]
        simp only [Option.map_some, Span.letters, List.getElem?_map, List.getElem?_range hk, Option.map_some,
          Option.some.injEq, Prod.mk.injEq, true_and, Nat.add_sub_cancel_left]
      · have ih := letterAtB_eq l (β + m) (k - m)
        rw [show β + m + (k - m) = β + k by omega] at ih
        simp only [hk, ↓reduceIte]
        rw [← ih]
        simp only [letterAtB, spanBases, List.find?_cons]
        have : decide (β ≤ β + k ∧ β + k < β + m) = false := by simp; omega
        rw [this]

theorem spanBases_eq : ∀ (l : List Span) (β : ℕ), spanBases l β = l.mapIdx fun j sp => (β + spanOff l j, sp)
  | [], _ => rfl
  | sp :: l, β => by
      rw [spanBases, spanBases_eq l, List.mapIdx_cons]
      simp only [spanOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.cons.injEq, true_and]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_mapIdx, List.take_succ_cons, List.map_cons, List.sum_cons, Prod.mk.injEq, and_true]
      omega

/-- The letters of a span, with their positions, satisfy a bound by its first letter and its length. -/
theorem letterAtB_some {l : List Span} {β k : ℕ} {y : ℕ × ℕ} (h : letterAtB l β k = some y) :
    ∃ sp ∈ l, y.1 = sp.1 ∧ y.2 ≤ sp.2.1 + sp.2.2.1 := by
  unfold letterAtB at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hq
  have hc := List.find?_some hq
  obtain ⟨b, v, a, m, rv⟩ := q
  simp only [decide_eq_true_eq] at hc
  refine ⟨(v, a, m, rv), mem_spanBases hm, rfl, ?_⟩
  have h1 : k - b ≤ m := by omega
  simp only
  split_ifs
  · exact le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  · exact Nat.add_le_add_left h1 a

/-! ## The places of a letter in a list of spans -/

theorem posIn_append (l m : List Span) (x : ℕ × ℕ) :
    posIn (l ++ m) x = posIn l x ++ (posIn m x).map (· + (l.map fun sp => sp.2.2.1).sum) := by
  induction l with
  | nil => simp [posIn]
  | cons sp l ih =>
      simp only [List.cons_append, posIn, ih, List.map_append, List.map_map, List.append_assoc, List.map_cons,
        List.sum_cons]
      congr 2
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      omega

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem sum_spanTgt : ∀ (c : CExpr S) (o : ℕ), ((spanTgt ws c o).map fun sp => sp.2.2.1).sum = spanTgtLen ws c
  | .comp _ g, _ => sum_spanTgt g _
  | .tensor f g, o => by simp [spanTgt, spanTgtLen, sum_spanTgt f, sum_spanTgt g]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [spanTgt, spanTgtLen]

theorem sum_spanSrc : ∀ (c : CExpr S) (o : ℕ), ((spanSrc ws c o).map fun sp => sp.2.2.1).sum = spanSrcLen ws c
  | .comp f _, o => sum_spanSrc f o
  | .tensor f g, o => by simp [spanSrc, spanSrcLen, sum_spanSrc f, sum_spanSrc g]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [spanSrc, spanSrcLen]

theorem posIn_one (o a m : ℕ) (b : Bool) (x : ℕ × ℕ) :
    posIn [(o, a, m, b)] x = if x.1 = o ∧ a ≤ x.2 ∧ x.2 < a + m then [if b then a + m - 1 - x.2 else x.2 - a]
      else [] := by
  simp only [posIn, List.map_nil, List.append_nil, @eq_comm ℕ o x.1]

theorem spanIdxOff_fst (o a m : ℕ) (x : ℕ × ℕ) : (spanIdxOff o a m x).map Prod.fst = posIn [(o, a, m, false)] x := by
  rw [posIn_one]; unfold spanIdxOff; split_ifs <;> simp_all <;> omega

theorem spanIdx_fst (o m : ℕ) (b : Bool) (x : ℕ × ℕ) : (spanIdx o m b x).map Prod.fst = posIn [(o, 0, m, false)] x := by
  rw [posIn_one]; unfold spanIdx; split_ifs <;> simp_all <;> omega

theorem spanIdxRev_fst (o m : ℕ) (b : Bool) (x : ℕ × ℕ) :
    (spanIdxRev o m b x).map Prod.fst = posIn [(o, 0, m, true)] x := by
  rw [posIn_one]; unfold spanIdxRev; split_ifs <;> simp_all <;> omega

theorem posIn_two (s t : Span) (x : ℕ × ℕ) : posIn [s, t] x = posIn [s] x ++ (posIn [t] x).map (· + s.2.2.1) := by
  rw [show [s, t] = [s] ++ [t] from rfl, posIn_append]; simp

/-- **The places of a letter in the target are its places in the spans of the target.** -/
theorem spanTgtIdx_fst : ∀ (c : CExpr S) (o : ℕ) (x : ℕ × ℕ),
    (spanTgtIdx ws c o x).map Prod.fst = posIn (spanTgt ws c o) x
  | .comp f g, o, x => spanTgtIdx_fst g _ x
  | .tensor f g, o, x => by
      simp only [spanTgtIdx, spanTgt, List.map_append, List.map_map, posIn_append, spanTgtIdx_fst f,
        sum_spanTgt]
      rw [← spanTgtIdx_fst g]
      simp [Function.comp_def]
  | .occ _, o, x | .read _, o, x | .select _, o, x | .table _ _ _, o, x => by
      simp only [spanTgtIdx, spanTgt, spanIdxOff_fst]
  | .identity _, o, x => by simp only [spanTgtIdx, spanTgt, spanIdx_fst]
  | .cup w, o, x => by
      simp only [spanTgtIdx, spanTgt, List.map_append, List.map_map, posIn_two, spanIdx_fst]
      rw [← spanIdxRev_fst o _ true x]
      simp [Function.comp_def]
  | .cap _, o, x => by simp [spanTgtIdx, spanTgt, posIn]

/-- **The places of a letter in the source are its places in the spans of the source.** -/
theorem spanSrcIdx_fst : ∀ (c : CExpr S) (o : ℕ) (x : ℕ × ℕ),
    (spanSrcIdx ws c o x).map Prod.fst = posIn (spanSrc ws c o) x
  | .comp f _, o, x => spanSrcIdx_fst f o x
  | .tensor f g, o, x => by
      simp only [spanSrcIdx, spanSrc, List.map_append, List.map_map, posIn_append, spanSrcIdx_fst f,
        sum_spanSrc]
      rw [← spanSrcIdx_fst g]
      simp [Function.comp_def]
  | .occ _, o, x | .read _, o, x | .select _, o, x | .table _ _ _, o, x | .identity _, o, x => by
      simp only [spanSrcIdx, spanSrc, spanIdx_fst]
  | .cup _, o, x => by simp [spanSrcIdx, spanSrc, posIn]
  | .cap w, o, x => by
      simp only [spanSrcIdx, spanSrc, List.map_append, List.map_map, posIn_two, spanIdxRev_fst]
      rw [← spanIdx_fst o _ false x]
      simp [Function.comp_def]

theorem spanSrcAt_fst (c : CExpr S) (o k : ℕ) : (spanSrcAt ws c o k).map Prod.fst = letterAtB (spanSrc ws c o) 0 k := by
  have h := letterAtB_eq (spanSrc ws c o) 0 k
  rw [Nat.zero_add] at h
  rw [spanSrcAt_eq, h, ← runSrc_fst, List.getElem?_map]

theorem spanTgtAt_fst (c : CExpr S) (o k : ℕ) : (spanTgtAt ws c o k).map Prod.fst = letterAtB (spanTgt ws c o) 0 k := by
  have h := letterAtB_eq (spanTgt ws c o) 0 k
  rw [Nat.zero_add] at h
  rw [spanTgtAt_eq, h, ← runTgt_fst, List.getElem?_map]

/-! ## The band neighbours at the composites -/

/-- **The band neighbours of `x` at one composite** whose two sides are the spans `Ts` and `Ss`. -/
def pairNbrs (Ts Ss : List Span) (i : ℕ) (x : ℕ × ℕ) : List ((ℕ × ℕ) × ℕ × ℕ × Bool) :=
  ((posIn Ts x).filterMap fun k => (letterAtB Ss 0 k).map fun y => (y, i, k, true)) ++
    ((posIn Ss x).filterMap fun k => (letterAtB Ts 0 k).map fun y => (y, i, k, false))

theorem length_compPairsS (c : CExpr S) (o : ℕ) : (compPairsS ws c o).length = nComp c := by
  rw [← length_compPairs ws c o, compPairs_eq, List.length_map]

/-- **The band neighbours are the neighbours at the composites**, in their order. -/
theorem bandNbrs_pairs : ∀ (c : CExpr S) (o base : ℕ) (x : ℕ × ℕ),
    bandNbrs ws c o base x = ((compPairsS ws c o).mapIdx fun i pr => pairNbrs pr.1 pr.2 (base + i) x).flatten
  | .comp f g, o, base, x => by
      rw [bandNbrs, compPairsS, List.mapIdx_cons, List.flatten_cons, List.mapIdx_append, List.flatten_append,
        bandNbrs_pairs f, bandNbrs_pairs g, length_compPairsS]
      have h1 : ((spanTgtIdx ws f o x).filterMap fun kb =>
          (spanSrcAt ws g (o + leafCount f) kb.1).map fun y => (y.1, base, kb.1, true)) =
          (posIn (spanTgt ws f o) x).filterMap fun k =>
            (letterAtB (spanSrc ws g (o + leafCount f)) 0 k).map fun y => (y, base + 0, k, true) := by
        rw [← spanTgtIdx_fst, List.filterMap_map]
        congr 1
        funext kb
        simp only [Function.comp_apply, ← spanSrcAt_fst, Option.map_map, Function.comp_def, Nat.add_zero]
      have h2 : ((spanSrcIdx ws g (o + leafCount f) x).filterMap fun kb =>
          (spanTgtAt ws f o kb.1).map fun y => (y.1, base, kb.1, false)) =
          (posIn (spanSrc ws g (o + leafCount f)) x).filterMap fun k =>
            (letterAtB (spanTgt ws f o) 0 k).map fun y => (y, base + 0, k, false) := by
        rw [← spanSrcIdx_fst, List.filterMap_map]
        congr 1
        funext kb
        simp only [Function.comp_apply, ← spanTgtAt_fst, Option.map_map, Function.comp_def, Nat.add_zero]
      rw [h1, h2]
      simp only [pairNbrs, List.append_assoc]
      congr 3
      · simp only [show ∀ i, base + 1 + i = base + (i + 1) from fun i => by omega]
      · simp only [show ∀ i, base + 1 + nComp f + i = base + (i + nComp f + 1) from fun i => by omega]
  | .tensor f g, o, base, x => by
      rw [bandNbrs, compPairsS, List.mapIdx_append, List.flatten_append, bandNbrs_pairs f, bandNbrs_pairs g,
        length_compPairsS]
      simp only [show ∀ i, base + nComp f + i = base + (i + nComp f) from fun i => by omega]
  | .occ _, _, _, _ | .read _, _, _, _ | .select _, _, _, _ | .table _ _ _, _, _, _ | .identity _, _, _, _
  | .cup _, _, _, _ | .cap _, _, _, _ => by simp [bandNbrs, compPairsS]

/-- **The band neighbours from the flat list of the boundaries of the composites.** -/
def bandNbrsC (F : List (List Span)) (x : ℕ × ℕ) : List ((ℕ × ℕ) × ℕ × ℕ × Bool) :=
  (List.range (F.length / 2)).flatMap fun i => pairNbrs (F.getD (2 * i) []) (F.getD (2 * i + 1) []) i x

theorem bandNbrsC_flat (ps : List (List Span × List Span)) (x : ℕ × ℕ) :
    bandNbrsC (flatPairs ps) x = (ps.mapIdx fun i pr => pairNbrs pr.1 pr.2 i x).flatten := by
  conv_rhs => rw [← unflat_flatPairs ps]
  unfold unflatPairs bandNbrsC
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem bandNbrsC_spec (c : CExpr S) (x : ℕ × ℕ) :
    bandNbrsC (flatPairs (compPairsS ws c 0)) x = bandNbrs ws c 0 0 x := by
  rw [bandNbrsC_flat, bandNbrs_pairs]
  simp

/-! ## The neighbours inside a leaf -/

/-- The number of letters of the source port of a leaf token. -/
abbrev tokMs (lens : List ℕ) (t : CToken) : ℕ := lens.getD t.2.2.1.1 0

/-- The number of letters of the target port of a leaf token. -/
abbrev tokMt (lens : List ℕ) (t : CToken) : ℕ := lens.getD t.2.2.2.1 0

/-- **The neighbours of a letter inside its leaf, from the token of the leaf**, with the tuples of the steps: the
continuations of a crossing where it passes, and the passage of a reader from its target to its source. -/
def leafWalkT (ws : WordProgram) (lens : List ℕ) (x : ℕ × ℕ) (t : CToken) : List NbC :=
  if t.1 = 2 then
    (if tokMs lens t ≤ x.2 ∧ x.2 < tokMs lens t + tokMt lens t ∧ 0 < x.2 - tokMs lens t ∧
        tableContC ws lens t.2.2.1 (tokMs lens t) (x.2 - tokMs lens t) = x.2 - tokMs lens t - 1 then
      [((x.1, tableContC ws lens t.2.2.1 (tokMs lens t) (x.2 - tokMs lens t)), (1, x.1, x.2 - tokMs lens t, false))]
      else []) ++
    (if x.2 + 1 < tokMt lens t ∧ 0 < x.2 + 1 ∧ tableContC ws lens t.2.2.1 (tokMs lens t) (x.2 + 1) = x.2 + 1 - 1 then
      [((x.1, tokMs lens t + (x.2 + 1)), (1, x.1, x.2 + 1, true))] else [])
  else if t.1 = 1 then (if x.2 = 1 then [((x.1, 0), (4, x.1, 0, false))] else []) else []

/-- The tuple of a listed neighbour of `x`. -/
def nbrCode (x : ℕ × ℕ) (e : (ℕ × ℕ) × Option (FlowStep × Bool)) : NbC :=
  (e.1, (match e.2 with
    | some p => StartStep.step p.1 p.2
    | none => StartStep.read x.1).code)

section Leaf

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

theorem leafWalkT_tok (x : ℕ × ℕ) (d : CExpr R₀.signature) (h1 : ∀ f g, d ≠ .comp f g)
    (h2 : ∀ f g, d ≠ .tensor f g) :
    (leafNbrs ws x d).map (nbrCode x) = leafWalkT ws (wordLens ws) x (nodeTok d) := by
  cases d with
  | comp f g => exact absurd rfl (h1 f g)
  | tensor f g => exact absurd rfl (h2 f g)
  | table l s t =>
      simp only [leafNbrs, plusPasses, tableCont_eq, length_portWordAt_lens, leafWalkT, nodeTok, CExpr.tokens,
        List.headD_cons, tokMs, tokMt, ↓reduceIte, List.map_append]
      split_ifs <;> simp_all [nbrCode, StartStep.code]
  | read a =>
      simp only [leafNbrs, leafWalkT, nodeTok, CExpr.tokens, List.headD_cons]
      split_ifs <;> simp_all [nbrCode, StartStep.code]
  | _ => simp [leafNbrs, leafWalkT, nodeTok, CExpr.tokens]

end Leaf

/-! ## The listed neighbours -/

/-- **The listed neighbours of a letter, from the context of the step test**, with the tuples of their steps. -/
def walkNbrsC (ws : WordProgram) (lens : List ℕ) (lt : List CToken) (F : List (List Span)) (x : ℕ × ℕ) : List NbC :=
  ((bandNbrsC F x).map fun e => (e.1, (0, e.2.1, e.2.2.1, e.2.2.2))) ++ ((lt[x.1]?).map (leafWalkT ws lens x)).getD []

section Walk

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The listed neighbours from the context of the step test are the listed neighbours of `walkNbrs`.** -/
theorem walkNbrsC_spec (c : CExpr R₀.signature) (x : ℕ × ℕ) :
    walkNbrsC ws (wordLens ws) (c.tokens.filter isLeafTok) (flatPairs (compPairsS ws c 0)) x =
      (walkNbrs ws c x).map fun e => (e.1, e.2.code) := by
  have hw : (walkNbrs ws c x).map (fun e => (e.1, e.2.code)) = (spanNbrs ws c x).map (nbrCode x) := by
    unfold walkNbrs; rw [List.map_map]; rfl
  rw [hw]
  unfold walkNbrsC spanNbrs
  rw [List.map_append, bandNbrsC_spec, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · apply List.map_congr_left; intro e _; simp [nbrCode, StartStep.code]
  · rw [leafFind_eq, ← leafTok_getElem]
    cases he : (leavesFrom c 0)[x.1]? with
    | none => rfl
    | some e =>
        simp only [Option.map_some, Option.getD_some]
        have hm := List.mem_of_getElem? he
        obtain ⟨n1, n2⟩ := leaf_not_comp c 0 e hm
        exact (leafWalkT_tok ws x e.2 n1 n2).symm

end Walk

/-! ## The programs -/

section Prog

variable {Z : Type} {eZ : BitEncoding Z}

/-- The encoding of a pair of numbers. -/
abbrev NNB : BitEncoding (ℕ × ℕ) := prodBitEncoding NB NB

/-- The encoding of a band neighbour. -/
abbrev BNB : BitEncoding ((ℕ × ℕ) × ℕ × ℕ × Bool) := prodBitEncoding NNB (prodBitEncoding NB (prodBitEncoding NB BB))

/-- The spans of a list with the places of their first letters, as a program. -/
def spanBasesP (l : Program Z (List Span) eZ LSpB) : Program Z (List (ℕ × Span)) eZ (listBitEncoding (prodBitEncoding NB OBB)) :=
  mapWithProgram (enumProgram l) ((sumP (mapWithProgram (takeP ((projectFirst NB OBB).comp (entProgram _)) (inProgram l)) (sp3 (entProgram OBB)))).fanout
    ((projectSecond NB OBB).comp (entProgram _)))

theorem spanBasesP_run (l : Program Z (List Span) eZ LSpB) (z : Z) : (spanBasesP l).run z = spanBases (l.run z) 0 := by
  rw [spanBases_eq]
  simp only [spanBasesP, mapWithProgram_run, enumProgram_run, Program.fanout_run, Program.comp_run, sumP_run, takeP_run,
    projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, Nat.zero_add]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [spanOff]

/-- The first entry of a list, if any, as a program. -/
def headP {A : Type} {eA : BitEncoding A} (l : Program Z (List A) eZ (listBitEncoding eA)) (d : A) :
    Program Z (Option A) eZ (optionBitEncoding eA) :=
  ifProgram (isNatProgram (lengthProgram l) 0) (constant _ _ none) ((optionSome eA).comp (getDP (natProgram 0) l d))

@[simp] theorem headP_run {A : Type} {eA : BitEncoding A} (l : Program Z (List A) eZ (listBitEncoding eA)) (d : A)
    (z : Z) : (headP l d).run z = (l.run z).head? := by
  unfold headP
  cases h : l.run z <;> simp [h, constant_run]

/-- The letter at the place `k` of the span `q` whose first letter is at the place `q.1`, as a program. -/
def spanLetterP : Program ((ℕ × Span) × ℕ) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB OBB) NB) NNB :=
  let k : Program ((ℕ × Span) × ℕ) ℕ (prodBitEncoding (prodBitEncoding NB OBB) NB) NB := projectSecond _ NB
  let q1 := (projectFirst NB OBB).comp (projectFirst _ NB)
  let qs := (projectSecond NB OBB).comp (projectFirst _ NB)
  (sp1 qs).fanout (ifProgram (sp4 qs) (subP (subP (addP (sp2 qs) (sp3 qs)) (natProgram 1)) (subP k q1)) (addP (sp2 qs) (subP k q1)))

/-- **The letter at a place of a list of spans, as a program.** -/
def letterAtBP (l : Program Z (List Span) eZ LSpB) (k : Program Z ℕ eZ NB) :
    Program Z (Option (ℕ × ℕ)) eZ (optionBitEncoding NNB) :=
  let q1 : Program ((ℕ × Span) × Z) ℕ (prodBitEncoding (prodBitEncoding NB OBB) eZ) NB :=
    (projectFirst NB OBB).comp (entProgram _)
  let qs : Program ((ℕ × Span) × Z) Span (prodBitEncoding (prodBitEncoding NB OBB) eZ) OBB :=
    (projectSecond NB OBB).comp (entProgram _)
  optMapProgram (headP (filterWithProgram (spanBasesP l) (andP (leP q1 (inProgram k)) (ltP (inProgram k) (addP q1 (sp3 qs))))) (0, sp0)) k
    spanLetterP (0, sp0) (0, 0)

theorem letterAtBP_run (l : Program Z (List Span) eZ LSpB) (k : Program Z ℕ eZ NB) (z : Z) :
    (letterAtBP l k).run z = letterAtB (l.run z) 0 (k.run z) := by
  simp only [letterAtBP, letterAtB, optMapProgram_run, headP_run, filterWithProgram_run, spanBasesP_run, andP_run,
    leP_run, ltP_run, addP_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run]
  rw [← List.head?_filter]
  simp only [Bool.decide_and]
  rfl

/-- **The band neighbours at one composite, as a program.** -/
def pairNbrsP (Ts Ss : Program Z (List Span) eZ LSpB) (i : Program Z ℕ eZ NB) (x : Program Z (ℕ × ℕ) eZ NNB) :
    Program Z (List ((ℕ × ℕ) × ℕ × ℕ × Bool)) eZ (listBitEncoding BNB) :=
  let part (A B : Program Z (List Span) eZ LSpB) (d : Bool) : Program Z (List ((ℕ × ℕ) × ℕ × ℕ × Bool)) eZ
      (listBitEncoding BNB) :=
    flatMapWithProgram (posInP A x) (optCaseE (letterAtBP (inProgram B) (entProgram NB))
      (singleProgram ((entProgram NNB).fanout ((inProgram (inProgram i)).fanout (((projectFirst NB eZ).comp (projectSecond NNB _)).fanout
        (constant _ BB d)))))
      (constant _ _ []))
  appP (part Ts Ss true) (part Ss Ts false)

theorem pairNbrsP_run (Ts Ss : Program Z (List Span) eZ LSpB) (i : Program Z ℕ eZ NB) (x : Program Z (ℕ × ℕ) eZ NNB)
    (z : Z) : (pairNbrsP Ts Ss i x).run z = pairNbrs (Ts.run z) (Ss.run z) (i.run z) (x.run z) := by
  unfold pairNbrsP pairNbrs
  simp only [appP_run, flatMapWithProgram_run, posInP_run, filterMap_eq_flatMap_toList]
  congr 1 <;> (congr 1; funext k; rw [optCaseE_run, letterAtBP_run]; split <;> simp_all [constant_run])

/-- The context of the step test with a letter. -/
abbrev XQ := (ℕ × ℕ) × SCtx

/-- The encoding of the context of the step test with a letter. -/
abbrev XQB : BitEncoding XQ := prodBitEncoding NNB sCtxB

variable (q : Program Z XQ eZ XQB)

/-- The letter of a query. -/
abbrev xX : Program Z (ℕ × ℕ) eZ NNB := (projectFirst NNB sCtxB).comp q
/-- The context of a query. -/
abbrev xC : Program Z SCtx eZ sCtxB := (projectSecond NNB sCtxB).comp q
abbrev nbrWsP : Program Z WordProgram eZ programBits := (projectFirst programBits _).comp (xC q)
abbrev nbrLensP : Program Z (List ℕ) eZ LNB := (projectFirst LNB _).comp ((projectSecond programBits _).comp (xC q))
abbrev xLt : Program Z (List CToken) eZ TB :=
  (projectFirst TB EntB).comp ((projectSecond LNB _).comp ((projectSecond programBits _).comp (xC q)))
abbrev xF : Program Z (List (List Span)) eZ EntB :=
  (projectSecond TB EntB).comp ((projectSecond LNB _).comp ((projectSecond programBits _).comp (xC q)))

/-- **The band neighbours from the flat list of the boundaries of the composites, as a program.** -/
def bandNbrsCP : Program Z (List ((ℕ × ℕ) × ℕ × ℕ × Bool)) eZ (listBitEncoding BNB) :=
  let npairs := (projectFirst NB NB).comp (naturalDivMod.comp ((lengthProgram (xF q)).fanout (natProgram 2)))
  let i : Program (ℕ × Z) ℕ (prodBitEncoding NB eZ) NB := entProgram NB
  flatMapWithProgram ((idxsProgram LSpB).comp (takeP npairs (xF q)))
    (pairNbrsP (getDP (addP i i) (inProgram (xF q)) []) (getDP (addP (addP i i) (natProgram 1)) (inProgram (xF q)) []) i (inProgram (xX q)))

theorem bandNbrsCP_run (z : Z) : (bandNbrsCP q).run z = bandNbrsC (q.run z).2.2.2.2 (q.run z).1 := by
  unfold bandNbrsCP bandNbrsC
  simp only [flatMapWithProgram_run, Program.comp_run, idxsProgram_run, takeP_run, Program.fanout_run, lengthProgram_run, natProgram_run,
    naturalDivMod_run, projectFirst_run, projectSecond_run, List.length_take, Nat.min_eq_left (Nat.div_le_self _ 2)]
  congr 1
  funext i
  rw [pairNbrsP_run]
  simp only [getDP_run, addP_run, natProgram_run, inProgram_run, entProgram_run, Program.comp_run, projectFirst_run,
    projectSecond_run, show i + i = 2 * i by ring]

variable {W : Type} {eW : BitEncoding W}

/-- **The neighbours inside a leaf, from its token, as a program.** -/
def leafWalkTP (ws : Program W WordProgram eW programBits) (lens : Program W (List ℕ) eW LNB)
    (x : Program W (ℕ × ℕ) eW NNB) (t : Program W CToken eW ctokenBits) : Program W (List NbC) eW (listBitEncoding NbCB) :=
  let s := (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let u := (projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let ms := getDP ((projectFirst NB BB).comp s) lens 0
  let mt := getDP ((projectFirst NB BB).comp u) lens 0
  let x1 := (projectFirst NB NB).comp x
  let x2 := (projectSecond NB NB).comp x
  let j := subP x2 ms
  let x2s := addP x2 (natProgram 1)
  let nb (y1 y2 tg a b : Program W ℕ eW NB) (d : Bool) : Program W (List NbC) eW (listBitEncoding NbCB) :=
    singleProgram ((y1.fanout y2).fanout (tg.fanout (a.fanout (b.fanout (constant _ BB d)))))
  ifProgram (isNatProgram (tagP t) 2)
    (appP
      (ifProgram (andP (leP ms x2) (andP (ltP x2 (addP ms mt)) (andP (ltP (natProgram 0) j)
          (eqNatP (tableContCP ws lens s ms j) (subP j (natProgram 1))))))
        (nb x1 (tableContCP ws lens s ms j) (natProgram 1) x1 j false) (constant _ _ []))
      (ifProgram (andP (ltP x2s mt) (andP (ltP (natProgram 0) x2s) (eqNatP (tableContCP ws lens s ms x2s) (subP x2s (natProgram 1)))))
        (nb x1 (addP ms x2s) (natProgram 1) x1 x2s true) (constant _ _ [])))
    (ifProgram (isNatProgram (tagP t) 1) (ifProgram (isNatProgram x2 1) (nb x1 (natProgram 0) (natProgram 4) x1 (natProgram 0) false) (constant _ _ []))
      (constant _ _ []))

theorem leafWalkTP_run (ws : Program W WordProgram eW programBits) (lens : Program W (List ℕ) eW LNB)
    (x : Program W (ℕ × ℕ) eW NNB) (t : Program W CToken eW ctokenBits) (w : W) :
    (leafWalkTP ws lens x t).run w = leafWalkT (ws.run w) (lens.run w) (x.run w) (t.run w) := by
  unfold leafWalkTP leafWalkT
  simp only [ifProgram_run, isNatProgram_run, tagP, Program.comp_run, projectFirst_run, projectSecond_run, appP_run, andP_run,
    leP_run, ltP_run, addP_run, subP_run, natProgram_run, eqNatP_run, getDP_run, tableContCP_run, singleProgram_run,
    Program.fanout_run, constant_run, tokMs, tokMt]
  by_cases h2 : (t.run w).1 = 2 <;> by_cases h1 : (t.run w).1 = 1 <;> simp only [h2, h1, decide_true,
    decide_false, ↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> simp_all

/-- **The listed neighbours of a letter, as a program**, on the letter and the context of the step test. -/
def walkNbrsP : Program Z (List NbC) eZ (listBitEncoding NbCB) :=
  let x1 := (projectFirst NB NB).comp (xX q)
  appP (mapWithProgram (bandNbrsCP q) (((projectFirst NNB _).comp (entProgram BNB)).fanout ((natProgram 0).fanout
      ((projectSecond NNB _).comp (entProgram BNB)))))
    (ifProgram (ltP x1 (lengthProgram (xLt q)))
      (leafWalkTP (nbrWsP q) (nbrLensP q) (xX q) (getDP x1 (xLt q) (0, 0, (0, false), (0, false))))
      (constant _ _ []))

theorem walkNbrsP_run (z : Z) : (walkNbrsP q).run z =
    walkNbrsC (q.run z).2.1 (q.run z).2.2.1 (q.run z).2.2.2.1 (q.run z).2.2.2.2 (q.run z).1 := by
  unfold walkNbrsP walkNbrsC
  simp only [appP_run, mapWithProgram_run, bandNbrsCP_run, ifProgram_run, ltP_run, lengthProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, Program.fanout_run, entProgram_run, natProgram_run]
  congr 1
  by_cases h : (q.run z).1.1 < (q.run z).2.2.2.1.length
  · rw [List.getElem?_eq_getElem h]
    simp [h, leafWalkTP_run, List.getD_eq_getElem _ _ h]
  · rw [List.getElem?_eq_none (by omega)]
    simp [h, constant_run]

end Prog

/-- **The listed neighbours of a letter of an expression, as a program**: at the context of the step test of the
expression, the program lists the tuples of `walkNbrs`. -/
theorem walkNbrsP_spec {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}
    (c : CExpr R₀.signature) (x : ℕ × ℕ) :
    (walkNbrsP (Program.identity XQB)).run (x, sctxOf ws c) = (walkNbrs ws c x).map fun e => (e.1, e.2.code) := by
  rw [walkNbrsP_run, ← walkNbrsC_spec]
  rfl

/-! ## The size of a listed neighbour -/

/-- The sum of the fields of a span. -/
def spanMass (sp : Span) : ℕ := sp.1 + sp.2.1 + sp.2.2.1

/-- **A bound on the numbers of the listed neighbours**: the fields of the spans, twice the lengths of the words, the
number of leaves and the number of boundaries. -/
def nbrMass (lens : List ℕ) (lt : List CToken) (F : List (List Span)) : ℕ :=
  (F.map fun Ts => (Ts.map spanMass).sum).sum + 2 * lens.sum + lt.length + F.length

theorem le_sum_of_mem_nat {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have := ih h; simp; omega

theorem mass_getD {F : List (List Span)} {j : ℕ} {sp : Span} (h : sp ∈ F.getD j []) :
    spanMass sp ≤ (F.map fun Ts => (Ts.map spanMass).sum).sum := by
  by_cases hj : j < F.length
  · rw [List.getD_eq_getElem _ _ hj] at h
    exact (le_sum_of_mem_nat (List.mem_map_of_mem h)).trans
      (le_sum_of_mem_nat (List.mem_map_of_mem (f := fun Ts => (Ts.map spanMass).sum) (List.getElem_mem hj)))
  · rw [List.getD_eq_default _ _ (by omega)] at h; simp at h

theorem lens_getD (F : List (List Span)) (j : ℕ) :
    ((F.getD j []).map fun sp => sp.2.2.1).sum ≤ (F.map fun Ts => (Ts.map spanMass).sum).sum := by
  have h1 : ((F.getD j []).map fun sp => sp.2.2.1).sum ≤ ((F.getD j []).map spanMass).sum := by
    apply List.sum_le_sum; intro sp _; unfold spanMass; omega
  refine h1.trans ?_
  by_cases hj : j < F.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact le_sum_of_mem_nat (List.mem_map_of_mem (f := fun Ts => (Ts.map spanMass).sum) (List.getElem_mem hj))
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem spanBases_bound : ∀ (l : List Span) (β : ℕ) (q : ℕ × Span), q ∈ spanBases l β →
    q.1 + q.2.2.2.1 ≤ β + (l.map fun sp => sp.2.2.1).sum
  | [], _, _, h => by simp [spanBases] at h
  | sp :: l, β, q, h => by
      simp only [spanBases, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have := spanBases_bound l _ q h; simp only [List.map_cons, List.sum_cons]; omega

theorem letterAtB_lt {l : List Span} {β k : ℕ} {y : ℕ × ℕ} (h : letterAtB l β k = some y) :
    k < β + (l.map fun sp => sp.2.2.1).sum := by
  unfold letterAtB at h
  obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp h
  have hb := spanBases_bound l β q (List.mem_of_find?_eq_some hq)
  have hc := List.find?_some hq
  simp only [decide_eq_true_eq] at hc
  omega

theorem pairNbrs_bound (lens : List ℕ) (lt : List CToken) (F : List (List Span)) (i : ℕ) (hi : i < F.length / 2) (x : ℕ × ℕ)
    (e : (ℕ × ℕ) × ℕ × ℕ × Bool) (he : e ∈ pairNbrs (F.getD (2 * i) []) (F.getD (2 * i + 1) []) i x) :
    e.1.1 ≤ nbrMass lens lt F ∧ e.1.2 ≤ nbrMass lens lt F ∧ e.2.1 ≤ nbrMass lens lt F ∧
      e.2.2.1 ≤ nbrMass lens lt F := by
  have hiF : i ≤ F.length := by omega
  have key : ∀ (A B : List Span) (k : ℕ) (y : ℕ × ℕ), (∀ sp ∈ B, spanMass sp ≤ (F.map fun Ts => (Ts.map spanMass).sum).sum) →
      ((B.map fun sp => sp.2.2.1).sum ≤ (F.map fun Ts => (Ts.map spanMass).sum).sum) →
      letterAtB B 0 k = some y → y.1 ≤ nbrMass lens lt F ∧ y.2 ≤ nbrMass lens lt F ∧ k ≤ nbrMass lens lt F := by
    intro A B k y hB hL hy
    obtain ⟨sp, hsp, h1, h2⟩ := letterAtB_some hy
    have h3 := letterAtB_lt hy
    have hm : sp.1 + sp.2.1 + sp.2.2.1 ≤ (F.map fun Ts => (Ts.map spanMass).sum).sum := hB sp hsp
    unfold nbrMass
    refine ⟨?_, ?_, ?_⟩ <;> omega
  simp only [pairNbrs, List.mem_append, List.mem_filterMap, Option.map_eq_some_iff] at he
  rcases he with ⟨k, -, y, hy, rfl⟩ | ⟨k, -, y, hy, rfl⟩
  · obtain ⟨a, b, c⟩ := key [] _ k y (fun sp h => mass_getD h) (lens_getD F _) hy
    exact ⟨a, b, by show i ≤ _; unfold nbrMass; omega, c⟩
  · obtain ⟨a, b, c⟩ := key [] _ k y (fun sp h => mass_getD h) (lens_getD F _) hy
    exact ⟨a, b, by show i ≤ _; unfold nbrMass; omega, c⟩

theorem leafWalkT_bound (ws : WordProgram) (lens : List ℕ) (lt : List CToken) (F : List (List Span)) (x : ℕ × ℕ)
    (t : CToken) (hx : x.1 < lt.length) (e : NbC) (he : e ∈ leafWalkT ws lens x t) :
    e.1.1 ≤ nbrMass lens lt F ∧ e.1.2 ≤ nbrMass lens lt F ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ nbrMass lens lt F ∧
      e.2.2.2.1 ≤ nbrMass lens lt F := by
  obtain ⟨tg, l, ⟨s1, s2⟩, ⟨t1, t2⟩⟩ := t
  obtain ⟨x1, x2⟩ := x
  have hs := getD_le_sum lens s1
  have ht := getD_le_sum lens t1
  simp only at hx
  have hM : x1 + 2 * lens.sum ≤ nbrMass lens lt F := by unfold nbrMass; omega
  generalize nbrMass lens lt F = M at hM ⊢
  simp only [leafWalkT, tokMs, tokMt] at he
  split_ifs at he
  all_goals simp_all only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or]
  all_goals (try rcases he with rfl | rfl) <;> (try subst he) <;> (try simp only) <;> omega

/-- **Every listed neighbour has its numbers bounded by `nbrMass`.** -/
theorem walkNbrsC_bound (ws : WordProgram) (lens : List ℕ) (lt : List CToken) (F : List (List Span)) (x : ℕ × ℕ)
    (e : NbC) (he : e ∈ walkNbrsC ws lens lt F x) :
    e.1.1 ≤ nbrMass lens lt F ∧ e.1.2 ≤ nbrMass lens lt F ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ nbrMass lens lt F ∧
      e.2.2.2.1 ≤ nbrMass lens lt F := by
  unfold walkNbrsC at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    unfold bandNbrsC at he'
    obtain ⟨i, hi, he'⟩ := List.mem_flatMap.mp he'
    obtain ⟨a, b, c, d⟩ := pairNbrs_bound lens lt F i (List.mem_range.mp hi) x e' he'
    exact ⟨a, b, by norm_num, c, d⟩
  · cases ht : lt[x.1]? with
    | none => rw [ht] at he; simp at he
    | some t =>
        rw [ht] at he
        have hx : x.1 < lt.length := (List.getElem?_eq_some_iff.mp ht).1
        exact leafWalkT_bound ws lens lt F x t hx e (by simpa using he)

theorem natSize_four : NB.size 4 ≤ 3 := by
  rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le.mpr (by norm_num)

/-- A neighbour tuple whose numbers are at most `M` has at most `10 s + 20` bits, `s` the bits of `M`. -/
theorem nbC_size_le (e : NbC) (M : ℕ) (h1 : e.1.1 ≤ M) (h2 : e.1.2 ≤ M) (h3 : e.2.1 ≤ 4) (h4 : e.2.2.1 ≤ M)
    (h5 : e.2.2.2.1 ≤ M) : NbCB.size e ≤ 10 * NB.size M + 20 := by
  have s1 := natBitEncoding_size_mono h1
  have s2 := natBitEncoding_size_mono h2
  have s3 := (natBitEncoding_size_mono h3).trans natSize_four
  have s4 := natBitEncoding_size_mono h4
  have s5 := natBitEncoding_size_mono h5
  simp only [NbCB, NNB, SSCB, prodBitEncoding_size, boolBitEncoding_size]
  try simp only [NB] at *
  omega

theorem natSize_sum_le {α : Type} (e : BitEncoding α) (f : α → ℕ) (h : ∀ a, NB.size (f a) ≤ e.size a) :
    ∀ l : List α, NB.size (l.map f).sum ≤ listEncodingTokenCount e l
  | [] => by simp [listEncodingTokenCount]
  | a :: l => by
      have h1 := natBitEncoding_size_add_le (f a) (l.map f).sum
      have h2 := natSize_sum_le e f h l
      have h3 := h a
      simp only [List.map_cons, List.sum_cons, listEncodingTokenCount]
      try simp only [NB] at *
      omega

theorem length_le_tokenCount {α : Type} (e : BitEncoding α) : ∀ l : List α, l.length ≤ listEncodingTokenCount e l
  | [] => by simp [listEncodingTokenCount]
  | a :: l => by have := length_le_tokenCount e l; simp [listEncodingTokenCount]; omega

theorem natSize_le_self' (n : ℕ) : NB.size n ≤ n := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self)

/-- **The bits of `nbrMass` are linear in the bits of the context.** -/
theorem nbrMass_size (ctx : SCtx) :
    NB.size (nbrMass ctx.2.1 ctx.2.2.1 ctx.2.2.2) ≤ 3 * sCtxB.size ctx + 4 := by
  obtain ⟨ws, lens, lt, F⟩ := ctx
  have hsp : ∀ sp : Span, NB.size (spanMass sp) ≤ OBB.size sp := by
    intro sp
    have a1 := natBitEncoding_size_add_le (sp.1 + sp.2.1) sp.2.2.1
    have a2 := natBitEncoding_size_add_le sp.1 sp.2.1
    simp only [OBB, prodBitEncoding_size, boolBitEncoding_size, spanMass]
    try simp only [NB] at *
    omega
  have hTs : ∀ Ts : List Span, NB.size (Ts.map spanMass).sum ≤ LSpB.size Ts := by
    intro Ts
    have := natSize_sum_le OBB spanMass hsp Ts
    rw [listBitEncoding_size]; omega
  have hA := natSize_sum_le LSpB (fun Ts => (Ts.map spanMass).sum) hTs F
  have hB := natSize_sum_le NB id (fun a => le_rfl) lens
  have hB2 := natBitEncoding_size_add_le lens.sum lens.sum
  have hC := (natSize_le_self' lt.length).trans (length_le_tokenCount ctokenBits lt)
  have hD := (natSize_le_self' F.length).trans (length_le_tokenCount LSpB F)
  have m1 := natBitEncoding_size_add_le ((F.map fun Ts => (Ts.map spanMass).sum).sum + 2 * lens.sum + lt.length)
    F.length
  have m2 := natBitEncoding_size_add_le ((F.map fun Ts => (Ts.map spanMass).sum).sum + 2 * lens.sum) lt.length
  have m3 := natBitEncoding_size_add_le (F.map fun Ts => (Ts.map spanMass).sum).sum (2 * lens.sum)
  rw [List.map_id] at hB
  simp only [nbrMass, sCtxB, prodBitEncoding_size, listBitEncoding_size, two_mul] at *
  try simp only [NB] at *
  omega

/-- **Every listed neighbour has at most `30 n + 60` bits**, `n` the bits of the context, whatever the letter. -/
theorem walkNbrsC_size (ctx : SCtx) (x : ℕ × ℕ) (e : NbC)
    (he : e ∈ walkNbrsC ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2 x) : NbCB.size e ≤ 30 * sCtxB.size ctx + 60 := by
  obtain ⟨a, b, c, d, f⟩ := walkNbrsC_bound _ _ _ _ x e he
  have := nbC_size_le e _ a b c d f
  have := nbrMass_size ctx
  try simp only [NB] at *
  omega

end SymPlGH.Paper.Section14Record

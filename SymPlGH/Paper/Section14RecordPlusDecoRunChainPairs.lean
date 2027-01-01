module

public import SymPlGH.Paper.Section14RecordPlusDecoRunChainSplice
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpans

/-!
# The composites of an expression as spans, by one pass over its tokens (Section 14.10, 'Runs and ribbons')

The boundaries of the composites of an expression (`compPairsS`) are computed by one pass over its tokens with a
stack. Each entry of the stack is one list of span lists: the source and the target of a subexpression, then the two
boundaries of each of its composites (`spanEntry`, `flatPairs`). A composite moves the target of its first arm and
the source of its second into a new composite and keeps the other two (`compTop`); a tensor product concatenates
(`tensTop`); a letter of a selection lengthens its leaf (`bumpTop`). No span is ever copied, so the encoded stack
grows by at most a multiple of the token read (`pairsStep_size`), and the pass is a program (`pairsFoldP`,
`pairsFoldP_run`): its top entry gives `compPairsS` (`compPairsS_of_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run getDP getDP_run isNatProgram isNatProgram_run
  ltP ltP_run notP notP_run addP addP_run)

/-! ## The entries of the stack -/

/-- The flat list of the boundaries of the composites. -/
def flatPairs (ps : List (List Span × List Span)) : List (List Span) := ps.flatMap fun p => [p.1, p.2]

/-- The composites from their flat list. -/
def unflatPairs (F : List (List Span)) : List (List Span × List Span) :=
  (List.range (F.length / 2)).map fun i => (F.getD (2 * i) [], F.getD (2 * i + 1) [])

theorem unflat_flatPairs : ∀ ps : List (List Span × List Span), unflatPairs (flatPairs ps) = ps
  | [] => rfl
  | p :: ps => by
      have ih := unflat_flatPairs ps
      unfold unflatPairs flatPairs at *
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
      rw [show (ps.flatMap fun p => [p.1, p.2]).length + 1 + 1 = (ps.flatMap fun p => [p.1, p.2]).length + 2 * 1 by
        omega, Nat.add_mul_div_left _ _ (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.mul_zero, List.getD_cons_zero, Nat.zero_add, List.getD_cons_succ]
      conv_rhs => rw [← ih]
      congr 1

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The entry of a subexpression on the stack**: its source, its target, then its composites. -/
def spanEntry (c : CExpr S) (o : ℕ) : List (List Span) :=
  [spanSrc ws c o, spanTgt ws c o] ++ flatPairs (compPairsS ws c o)

theorem compPairsS_of_entry (c : CExpr S) (o : ℕ) : compPairsS ws c o = unflatPairs ((spanEntry ws c o).drop 2) := by
  simp [spanEntry, unflat_flatPairs]

/-! ## One step of the pass -/

/-- The default span. -/
abbrev sp0 : Span := (0, 0, 0, false)

/-- A letter of a selection lengthens the leaf on top of the stack. -/
def bumpTop (st : List (List (List Span))) : List (List (List Span)) :=
  let E := st.headD []
  let a := (E.getD 0 []).headD sp0
  let b := (E.getD 1 []).headD sp0
  ([[(a.1, a.2.1, a.2.2.1 + 1, a.2.2.2)], [(b.1, b.2.1 + 1, b.2.2.1 + 1, b.2.2.2)]] ++ E.drop 2) :: st.tail

/-- A composite of the two entries on top of the stack. -/
def compTop (st : List (List (List Span))) : List (List (List Span)) :=
  let g := st.getD 0 []
  let f := st.getD 1 []
  ([f.getD 0 [], g.getD 1 [], f.getD 1 [], g.getD 0 []] ++ f.drop 2 ++ g.drop 2) :: st.drop 2

/-- A tensor product of the two entries on top of the stack. -/
def tensTop (st : List (List (List Span))) : List (List (List Span)) :=
  let g := st.getD 0 []
  let f := st.getD 1 []
  ([f.getD 0 [] ++ g.getD 0 [], f.getD 1 [] ++ g.getD 1 []] ++ f.drop 2 ++ g.drop 2) :: st.drop 2

/-- The entry of a leaf token at the leaf `o`, from the lengths of the words and of the coupons. -/
def leafEntry (lens ins outs : List ℕ) (o : ℕ) (t : CToken) : List (List Span) :=
  let lw := lens.getD t.2.2.1.1 0
  let lu := lens.getD t.2.2.2.1 0
  if t.1 = 0 then [[(o, 0, ins.getD t.2.1 0, false)], [(o, ins.getD t.2.1 0, outs.getD t.2.1 0, false)]]
  else if t.1 = 1 then [[(o, 0, 1, false)], [(o, 1, 1, false)]]
  else if t.1 = 2 then [[(o, 0, lw, false)], [(o, lw, lu, false)]]
  else if t.1 = 3 then [[(o, 0, lw, false)], [(o, 0, lw, false)]]
  else if t.1 = 4 then [[], [(o, 0, lw, false), (o, 0, lw, true)]]
  else if t.1 = 5 then [[(o, 0, lw, true), (o, 0, lw, false)], []]
  else [[(o, 0, 0, false)], [(o, 0, 0, false)]]

/-- **One step of the pass** at a token with the number of its leaf. -/
def pairsStep (lens ins outs : List ℕ) (st : List (List (List Span))) (x : ℕ × CToken) : List (List (List Span)) :=
  if x.2.1 ≤ 6 then leafEntry lens ins outs x.1 x.2 :: st
  else if x.2.1 = 7 then bumpTop st
  else if x.2.1 = 8 then compTop st
  else if x.2.1 = 9 then tensTop st
  else st

/-- The tokens with the numbers of their leaves, from the leaf `o`. -/
def withLeafIdx : ℕ → List CToken → List (ℕ × CToken)
  | _, [] => []
  | o, t :: ts => (o, t) :: withLeafIdx (o + if isLeafTok t then 1 else 0) ts

theorem withLeafIdx_append : ∀ (o : ℕ) (a b : List CToken),
    withLeafIdx o (a ++ b) = withLeafIdx o a ++ withLeafIdx (o + a.countP isLeafTok) b
  | o, [], b => by simp [withLeafIdx]
  | o, t :: a, b => by
      simp only [List.cons_append, withLeafIdx, withLeafIdx_append _ a b, List.countP_cons]
      congr 3
      split <;> omega

theorem withLeafIdx_eq : ∀ (o : ℕ) (ts : List CToken),
    withLeafIdx o ts = ts.mapIdx fun k t => (o + ((ts.take k).map fun t => if isLeafTok t then 1 else 0).sum, t)
  | o, [] => rfl
  | o, t :: ts => by
      rw [withLeafIdx, withLeafIdx_eq _ ts, List.mapIdx_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
        List.sum_cons]
      congr 1
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp only [List.getElem_mapIdx, Prod.mk.injEq, and_true]
      omega

/-- The lengths of the sources of the coupons. -/
def insOf (S : CouponSignature n) : List ℕ := (List.finRange S.coupons).map fun k => (S.input k).length
/-- The lengths of the targets of the coupons. -/
def outsOf (S : CouponSignature n) : List ℕ := (List.finRange S.coupons).map fun k => (S.output k).length

theorem insOf_getD (k : Fin S.coupons) : (insOf S).getD k.val 0 = (S.input k).length := by
  simp [insOf, List.getD_eq_getElem?_getD, k.isLt]

@[simp] theorem insOf_getElem (k : Fin S.coupons) : (insOf S)[k.val]?.getD 0 = (S.input k).length := by
  simp [insOf, k.isLt]

@[simp] theorem outsOf_getElem (k : Fin S.coupons) : (outsOf S)[k.val]?.getD 0 = (S.output k).length := by
  simp [outsOf, k.isLt]

theorem outsOf_getD (k : Fin S.coupons) : (outsOf S).getD k.val 0 = (S.output k).length := by
  simp [outsOf, List.getD_eq_getElem?_getD, k.isLt]

theorem letters_fold (o : ℕ) (st : List (List (List Span))) : ∀ (ls : List (Fin n)) (m : ℕ),
    (withLeafIdx (o + 1) (ls.map CExpr.letterTok)).foldl (pairsStep (wordLens ws) (insOf S) (outsOf S))
      ([[(o, 0, m, false)], [(o, m, m, false)]] :: st) =
      [[(o, 0, m + ls.length, false)], [(o, m + ls.length, m + ls.length, false)]] :: st
  | [], m => by simp [withLeafIdx]
  | a :: ls, m => by
      simp only [List.map_cons, withLeafIdx, List.foldl_cons]
      have h7 : pairsStep (wordLens ws) (insOf S) (outsOf S) ([[(o, 0, m, false)], [(o, m, m, false)]] :: st)
          (o + 1, CExpr.letterTok a) = [[(o, 0, m + 1, false)], [(o, m + 1, m + 1, false)]] :: st := by
        simp [pairsStep, CExpr.letterTok, bumpTop]
      rw [h7, show (o + 1 + if isLeafTok (CExpr.letterTok a) then 1 else 0) = o + 1 by simp [isLeafTok, CExpr.letterTok],
        letters_fold o st ls (m + 1)]
      simp only [List.length_cons]
      rw [show m + 1 + ls.length = m + (ls.length + 1) by omega]

/-- **The pass pushes the entry of an expression.** -/
theorem pairs_fold : ∀ (c : CExpr S) (o : ℕ) (st : List (List (List Span))),
    (withLeafIdx o c.tokens).foldl (pairsStep (wordLens ws) (insOf S) (outsOf S)) st = spanEntry ws c o :: st
  | .comp f g, o, st => by
      simp only [CExpr.tokens, withLeafIdx_append, List.foldl_append, pairs_fold f, countP_leaf_tokens,
        pairs_fold g, withLeafIdx, List.foldl_cons, List.foldl_nil]
      simp [pairsStep, compTop, spanEntry, spanSrc, spanTgt, compPairsS, flatPairs, compTok]
  | .tensor f g, o, st => by
      simp only [CExpr.tokens, withLeafIdx_append, List.foldl_append, pairs_fold f, countP_leaf_tokens,
        pairs_fold g, withLeafIdx, List.foldl_cons, List.foldl_nil]
      simp [pairsStep, tensTop, spanEntry, spanSrc, spanTgt, compPairsS, flatPairs, tensTok]
  | .select ls, o, st => by
      simp only [CExpr.tokens, withLeafIdx, List.foldl_cons]
      have h6 : pairsStep (wordLens ws) (insOf S) (outsOf S) st (o, (6, 0, (0, false), (0, false))) =
          [[(o, 0, 0, false)], [(o, 0, 0, false)]] :: st := by
        simp [pairsStep, leafEntry]
      rw [h6, show (o + if isLeafTok (6, 0, (0, false), (0, false)) then 1 else 0) = o + 1 by
        simp [isLeafTok], letters_fold ws o st ls 0]
      simp [spanEntry, spanSrc, spanTgt, compPairsS, flatPairs]
  | .occ k, o, st => by
      simp [CExpr.tokens, withLeafIdx, pairsStep, leafEntry, spanEntry, spanSrc, spanTgt, compPairsS, flatPairs,
        insOf_getD, outsOf_getD]
  | .read _, o, st => by
      simp [CExpr.tokens, withLeafIdx, pairsStep, leafEntry, spanEntry, spanSrc, spanTgt, compPairsS, flatPairs]
  | .table _ s t, o, st => by
      simp [CExpr.tokens, withLeafIdx, pairsStep, leafEntry, spanEntry, spanSrc, spanTgt, compPairsS, flatPairs,
        length_portWordAt_lens]
  | .identity w, o, st => by
      simp [CExpr.tokens, withLeafIdx, pairsStep, leafEntry, spanEntry, spanSrc, spanTgt, compPairsS, flatPairs,
        length_portWordAt_lens]
  | .cup w, o, st => by
      simp [CExpr.tokens, withLeafIdx, pairsStep, leafEntry, spanEntry, spanSrc, spanTgt, compPairsS, flatPairs,
        length_portWordAt_lens]
  | .cap w, o, st => by
      simp [CExpr.tokens, withLeafIdx, pairsStep, leafEntry, spanEntry, spanSrc, spanTgt, compPairsS, flatPairs,
        length_portWordAt_lens]

/-- **The composites of an expression from the pass.** -/
theorem compPairsS_pass (c : CExpr S) :
    compPairsS ws c 0 = unflatPairs ((((withLeafIdx 0 c.tokens).foldl
      (pairsStep (wordLens ws) (insOf S) (outsOf S)) []).headD []).drop 2) := by
  rw [pairs_fold, compPairsS_of_entry]
  rfl

/-! ## Sizes -/

/-- The encoding of a list of spans. -/
abbrev LSpB : BitEncoding (List Span) := listBitEncoding OBB
/-- The encoding of an entry of the stack. -/
abbrev EntB : BitEncoding (List (List Span)) := listBitEncoding LSpB
/-- The encoding of the stack. -/
abbrev PStkB : BitEncoding (List (List (List Span))) := listBitEncoding EntB

/-- The weight of the entries of a list in its encoding. -/
def wsum {α : Type} (e : BitEncoding α) (l : List α) : ℕ := (l.map fun x => 2 * (e.size x + 1)).sum

theorem lsize_wsum {α : Type} (e : BitEncoding α) (l : List α) : (listBitEncoding e).size l = 2 + wsum e l :=
  lsize_eq_sum e l

theorem wsum_append {α : Type} (e : BitEncoding α) (l m : List α) : wsum e (l ++ m) = wsum e l + wsum e m := by
  simp [wsum]

theorem wsum_cons {α : Type} (e : BitEncoding α) (x : α) (l : List α) :
    wsum e (x :: l) = 2 * (e.size x + 1) + wsum e l := by
  simp [wsum]

theorem wsum_nil {α : Type} (e : BitEncoding α) : wsum e [] = 0 := rfl

/-- The first two entries of a list and the rest weigh at most the list and two defaults. -/
theorem two_heads {α : Type} (e : BitEncoding α) (l : List α) (d : α) :
    2 * (e.size (l.getD 0 d) + 1) + 2 * (e.size (l.getD 1 d) + 1) + wsum e (l.drop 2) ≤
      wsum e l + 4 * (e.size d + 1) := by
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [wsum] <;> omega

theorem size_headD_le (l : List Span) :
    2 * (OBB.size (l.headD sp0) + 1) + 2 ≤ LSpB.size l + 2 * (OBB.size sp0 + 1) := by
  rcases l with _ | ⟨a, r⟩
  · simp only [List.headD_nil, LSpB, lsize_nil]; omega
  · simp only [List.headD_cons, LSpB, lsize_wsum, wsum_cons]; omega

theorem size_span_succ1 (a : Span) : OBB.size (a.1, a.2.1, a.2.2.1 + 1, a.2.2.2) ≤ OBB.size a + 2 := by
  obtain ⟨x, y, z, b⟩ := a
  have : NB.size (z + 1) ≤ NB.size z + 1 := natBitEncoding_size_succ_le z
  simp only [OBB, prodBitEncoding_size]; omega

theorem size_span_succ2 (a : Span) : OBB.size (a.1, a.2.1 + 1, a.2.2.1 + 1, a.2.2.2) ≤ OBB.size a + 6 := by
  obtain ⟨x, y, z, b⟩ := a
  have : NB.size (z + 1) ≤ NB.size z + 1 := natBitEncoding_size_succ_le z
  have : NB.size (y + 1) ≤ NB.size y + 1 := natBitEncoding_size_succ_le y
  simp only [OBB, prodBitEncoding_size]; omega

/-- The constant of the steps on the stack. -/
def stkC : ℕ := 40 * (OBB.size sp0 + 10)

theorem bumpTop_size (st : List (List (List Span))) : PStkB.size (bumpTop st) ≤ PStkB.size st + stkC := by
  unfold bumpTop stkC
  have hA := size_headD_le ((st.headD []).getD 0 [])
  have hB := size_headD_le ((st.headD []).getD 1 [])
  have h1 := size_span_succ1 (((st.headD []).getD 0 []).headD sp0)
  have h2 := size_span_succ2 (((st.headD []).getD 1 []).headD sp0)
  have ht := two_heads LSpB (st.headD []) []
  have hn : LSpB.size [] = 2 := lsize_nil _
  rcases st with _ | ⟨E, rest⟩
  · simp only [List.headD_nil, List.getD_nil, List.drop_nil, List.tail_nil] at *
    simp only [PStkB, EntB, lsize_wsum, wsum_cons, wsum_append, wsum_nil, List.append_nil, LSpB] at *
    omega
  · simp only [List.headD_cons, List.tail_cons] at *
    simp only [PStkB, EntB, lsize_wsum, wsum_cons, wsum_append, wsum_nil, LSpB] at *
    omega

theorem compTop_size (st : List (List (List Span))) : PStkB.size (compTop st) ≤ PStkB.size st + stkC := by
  unfold compTop stkC
  have hs := two_heads EntB st []
  have hf := two_heads LSpB (st.getD 1 []) []
  have hg := two_heads LSpB (st.getD 0 []) []
  have hn : LSpB.size [] = 2 := lsize_nil _
  have hn' : EntB.size [] = 2 := lsize_nil _
  simp only [PStkB, EntB, lsize_wsum, wsum_cons, wsum_append, wsum_nil, List.cons_append, List.nil_append,
    LSpB] at *
  omega

theorem tensTop_size (st : List (List (List Span))) : PStkB.size (tensTop st) ≤ PStkB.size st + stkC := by
  unfold tensTop stkC
  have hs := two_heads EntB st []
  have hf := two_heads LSpB (st.getD 1 []) []
  have hg := two_heads LSpB (st.getD 0 []) []
  have ha0 := lsize_append_le OBB ((st.getD 1 []).getD 0 []) ((st.getD 0 []).getD 0 [])
  have ha1 := lsize_append_le OBB ((st.getD 1 []).getD 1 []) ((st.getD 0 []).getD 1 [])
  have hn : LSpB.size [] = 2 := lsize_nil _
  have hn' : EntB.size [] = 2 := lsize_nil _
  simp only [PStkB, EntB, lsize_wsum, wsum_cons, wsum_append, wsum_nil, List.cons_append, List.nil_append,
    LSpB] at *
  omega

/-- The context of the steps: the lengths of the words and of the coupons. -/
abbrev PCtx := List ℕ × (List ℕ × List ℕ)
/-- The encoding of the context of the steps. -/
abbrev pCtxB : BitEncoding PCtx := prodBitEncoding LNB (prodBitEncoding LNB LNB)
/-- An entry of the pass: a token with the number of its leaf, and the context. -/
abbrev PEnt := (ℕ × CToken) × PCtx
/-- The encoding of an entry of the pass. -/
abbrev PEntB : BitEncoding PEnt := prodBitEncoding (prodBitEncoding NB ctokenBits) pCtxB

theorem size_span_le (o a b : ℕ) (f : Bool) (M : ℕ) (ho : NB.size o ≤ M) (ha : NB.size a ≤ M) (hb : NB.size b ≤ M) :
    OBB.size (o, a, b, f) ≤ 6 * M + 4 := by
  simp only [OBB, prodBitEncoding_size, boolBitEncoding_size]; omega

theorem leafEntry_size (x : PEnt) :
    EntB.size (leafEntry x.2.1 x.2.2.1 x.2.2.2 x.1.1 x.1.2) ≤ 200 * PEntB.size x + 200 := by
  obtain ⟨⟨o, t⟩, lens, ins, outs⟩ := x
  have hx : PEntB.size ((o, t), lens, ins, outs) = 2 * (2 * NB.size o + 1 + ctokenBits.size t) + 1 +
      (2 * LNB.size lens + 1 + (2 * LNB.size ins + 1 + LNB.size outs)) := by
    simp [PEntB, pCtxB, prodBitEncoding_size]
  have h0 : NB.size 0 = 0 := by simp [natBitEncoding_size_eq_natSize]
  have h1 : NB.size 1 = 1 := by simp [natBitEncoding_size_eq_natSize]
  set M := PEntB.size ((o, t), lens, ins, outs)
  have hlw : NB.size (lens.getD t.2.2.1.1 0) ≤ LNB.size lens := lsize_getD_le lens t.2.2.1.1
  have hlu : NB.size (lens.getD t.2.2.2.1 0) ≤ LNB.size lens := lsize_getD_le lens t.2.2.2.1
  have hi : NB.size (ins.getD t.2.1 0) ≤ LNB.size ins := lsize_getD_le ins t.2.1
  have hu : NB.size (outs.getD t.2.1 0) ≤ LNB.size outs := lsize_getD_le outs t.2.1
  have ho : NB.size o ≤ M := by omega
  have b0 : NB.size 0 ≤ M := by omega
  have b1 : NB.size 1 ≤ M := by omega
  have bw : NB.size (lens.getD t.2.2.1.1 0) ≤ M := by omega
  have bu : NB.size (lens.getD t.2.2.2.1 0) ≤ M := by omega
  have bi : NB.size (ins.getD t.2.1 0) ≤ M := by omega
  have bo : NB.size (outs.getD t.2.1 0) ≤ M := by omega
  unfold leafEntry
  simp only
  split_ifs <;>
    simp only [EntB, LSpB, lsize_wsum, wsum_cons, wsum_nil] <;>
    first
    | (have := size_span_le o 0 (ins.getD t.2.1 0) false M ho b0 bi
       have := size_span_le o (ins.getD t.2.1 0) (outs.getD t.2.1 0) false M ho bi bo; omega)
    | (have := size_span_le o 0 1 false M ho b0 b1; have := size_span_le o 1 1 false M ho b1 b1; omega)
    | (have := size_span_le o 0 (lens.getD t.2.2.1.1 0) false M ho b0 bw
       have := size_span_le o (lens.getD t.2.2.1.1 0) (lens.getD t.2.2.2.1 0) false M ho bw bu; omega)
    | (have := size_span_le o 0 (lens.getD t.2.2.1.1 0) false M ho b0 bw; omega)
    | (have := size_span_le o 0 (lens.getD t.2.2.1.1 0) false M ho b0 bw
       have := size_span_le o 0 (lens.getD t.2.2.1.1 0) true M ho b0 bw; omega)
    | (have := size_span_le o 0 0 false M ho b0 b0; omega)

/-- The step of the pass on an entry with its context. -/
def pairsStepE (st : List (List (List Span))) (x : PEnt) : List (List (List Span)) :=
  pairsStep x.2.1 x.2.2.1 x.2.2.2 st x.1

theorem pairsStep_size (st : List (List (List Span))) (x : PEnt) :
    PStkB.size (pairsStepE st x) ≤ PStkB.size st + 400 * PEntB.size x + (410 + stkC) := by
  unfold pairsStepE pairsStep
  have hb := bumpTop_size st
  have hc := compTop_size st
  have ht := tensTop_size st
  have hl := leafEntry_size x
  split_ifs
  · simp only [PStkB, lsize_wsum, wsum_cons] at *; omega
  all_goals omega

/-! ## The pass as a program -/

section Prog

/-- The input of a step: the stack and an entry. -/
abbrev PZ := List (List (List Span)) × PEnt
/-- The encoding of the input of a step. -/
abbrev PZB : BitEncoding PZ := prodBitEncoding PStkB PEntB

/-- The stack of the input of a step. -/
abbrev zSt : Program PZ (List (List (List Span))) PZB PStkB := projectFirst PStkB PEntB
/-- The token of the input of a step. -/
abbrev zTok : Program PZ CToken PZB ctokenBits :=
  (projectSecond NB ctokenBits).comp ((projectFirst _ pCtxB).comp (projectSecond PStkB PEntB))
/-- The leaf of the input of a step. -/
abbrev zO : Program PZ ℕ PZB NB := (projectFirst NB ctokenBits).comp ((projectFirst _ pCtxB).comp (projectSecond PStkB PEntB))
/-- The lengths of the words. -/
abbrev zLens : Program PZ (List ℕ) PZB LNB := (projectFirst LNB _).comp ((projectSecond _ pCtxB).comp (projectSecond PStkB PEntB))
/-- The lengths of the sources of the coupons. -/
abbrev zIns : Program PZ (List ℕ) PZB LNB :=
  (projectFirst LNB LNB).comp ((projectSecond LNB _).comp ((projectSecond _ pCtxB).comp (projectSecond PStkB PEntB)))
/-- The lengths of the targets of the coupons. -/
abbrev zOuts : Program PZ (List ℕ) PZB LNB :=
  (projectSecond LNB LNB).comp ((projectSecond LNB _).comp ((projectSecond _ pCtxB).comp (projectSecond PStkB PEntB)))

/-- A span as a program. -/
abbrev spP {Z : Type} {eZ : BitEncoding Z} (a b c : Program Z ℕ eZ NB) (f : Bool) : Program Z Span eZ OBB :=
  a.fanout (b.fanout (c.fanout (constant _ BB f)))

/-- A list of two span lists as a program. -/
abbrev twoSpP {Z : Type} {eZ : BitEncoding Z} (a b : Program Z (List Span) eZ LSpB) : Program Z (List (List Span)) eZ EntB :=
  EvenProg.consP a (singleProgram b)

/-- The entry of a leaf token as a program. -/
def leafEntryP : Program PZ (List (List Span)) PZB EntB :=
  let t := tagP zTok
  let k := (projectFirst NB _).comp ((projectSecond NB _).comp zTok)
  let w := (projectFirst NB BB).comp ((projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp zTok)))
  let u := (projectFirst NB BB).comp ((projectSecond PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp zTok)))
  let lw := getDP w zLens 0
  let lu := getDP u zLens 0
  let ik := getDP k zIns 0
  let ok := getDP k zOuts 0
  let nil : Program PZ (List Span) PZB LSpB := constant _ _ []
  ifProgram (isNatProgram t 0) (twoSpP (singleProgram (spP zO (natProgram 0) ik false)) (singleProgram (spP zO ik ok false)))
    (ifProgram (isNatProgram t 1) (twoSpP (singleProgram (spP zO (natProgram 0) (natProgram 1) false)) (singleProgram (spP zO (natProgram 1) (natProgram 1) false)))
      (ifProgram (isNatProgram t 2) (twoSpP (singleProgram (spP zO (natProgram 0) lw false)) (singleProgram (spP zO lw lu false)))
        (ifProgram (isNatProgram t 3) (twoSpP (singleProgram (spP zO (natProgram 0) lw false)) (singleProgram (spP zO (natProgram 0) lw false)))
          (ifProgram (isNatProgram t 4) (twoSpP nil (EvenProg.consP (spP zO (natProgram 0) lw false) (singleProgram (spP zO (natProgram 0) lw true))))
            (ifProgram (isNatProgram t 5) (twoSpP (EvenProg.consP (spP zO (natProgram 0) lw true) (singleProgram (spP zO (natProgram 0) lw false))) nil)
              (twoSpP (singleProgram (spP zO (natProgram 0) (natProgram 0) false)) (singleProgram (spP zO (natProgram 0) (natProgram 0) false))))))))

theorem leafEntryP_run (z : PZ) : leafEntryP.run z = leafEntry z.2.2.1 z.2.2.2.1 z.2.2.2.2 z.2.1.1 z.2.1.2 := by
  unfold leafEntryP leafEntry
  by_cases h0 : z.2.1.2.1 = 0 <;> by_cases h1 : z.2.1.2.1 = 1 <;> by_cases h2 : z.2.1.2.1 = 2 <;>
    by_cases h3 : z.2.1.2.1 = 3 <;> by_cases h4 : z.2.1.2.1 = 4 <;> by_cases h5 : z.2.1.2.1 = 5 <;>
    simp [h0, h1, h2, h3, h4, h5, constant_run, tagP]

/-- The lengthening of the top entry as a program. -/
def bumpTopP : Program PZ (List (List (List Span))) PZB PStkB :=
  let E := getDP (natProgram 0) zSt []
  let a := getDP (natProgram 0) (getDP (natProgram 0) E []) sp0
  let b := getDP (natProgram 0) (getDP (natProgram 1) E []) sp0
  let a1 := (projectFirst NB _).comp a
  let a2 := (projectFirst NB _).comp ((projectSecond NB _).comp a)
  let a3 := (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp a))
  let a4 := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp a))
  let b1 := (projectFirst NB _).comp b
  let b2 := (projectFirst NB _).comp ((projectSecond NB _).comp b)
  let b3 := (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp b))
  let b4 := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp b))
  EvenProg.consP (appP (twoSpP (singleProgram (a1.fanout (a2.fanout ((addP a3 (natProgram 1)).fanout a4))))
      (singleProgram (b1.fanout ((addP b2 (natProgram 1)).fanout ((addP b3 (natProgram 1)).fanout b4)))))
    (dropP (natProgram 2) E)) (dropP (natProgram 1) zSt)

theorem bumpTopP_run (z : PZ) : bumpTopP.run z = bumpTop z.1 := by
  simp [bumpTopP, bumpTop, List.drop_one, List.head?_eq_getElem?]

/-- The composite of the two top entries as a program. -/
def compTopP : Program PZ (List (List (List Span))) PZB PStkB :=
  let g := getDP (natProgram 0) zSt []
  let f := getDP (natProgram 1) zSt []
  let e (x : Program PZ (List (List Span)) PZB EntB) (i : ℕ) := getDP (natProgram i) x []
  EvenProg.consP (appP (appP (EvenProg.consP (e f 0) (EvenProg.consP (e g 1) (EvenProg.consP (e f 1) (singleProgram (e g 0)))))
    (dropP (natProgram 2) f)) (dropP (natProgram 2) g)) (dropP (natProgram 2) zSt)

theorem compTopP_run (z : PZ) : compTopP.run z = compTop z.1 := by
  simp [compTopP, compTop]

/-- The tensor product of the two top entries as a program. -/
def tensTopP : Program PZ (List (List (List Span))) PZB PStkB :=
  let g := getDP (natProgram 0) zSt []
  let f := getDP (natProgram 1) zSt []
  let e (x : Program PZ (List (List Span)) PZB EntB) (i : ℕ) := getDP (natProgram i) x []
  EvenProg.consP (appP (appP (twoSpP (appP (e f 0) (e g 0)) (appP (e f 1) (e g 1)))
    (dropP (natProgram 2) f)) (dropP (natProgram 2) g)) (dropP (natProgram 2) zSt)

theorem tensTopP_run (z : PZ) : tensTopP.run z = tensTop z.1 := by
  simp [tensTopP, tensTop]

/-- **One step of the pass as a program.** -/
def pairsStepP : Program PZ (List (List (List Span))) PZB PStkB :=
  ifProgram (EvenProg.leP (tagP zTok) (natProgram 6)) (EvenProg.consP leafEntryP zSt)
    (ifProgram (isNatProgram (tagP zTok) 7) bumpTopP
      (ifProgram (isNatProgram (tagP zTok) 8) compTopP
        (ifProgram (isNatProgram (tagP zTok) 9) tensTopP zSt)))

theorem pairsStepP_run (st : List (List (List Span))) (x : PEnt) : pairsStepP.run (st, x) = pairsStepE st x := by
  simp only [pairsStepP, pairsStepE, pairsStep, ifProgram_run, EvenProg.leP_run, isNatProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, natProgram_run, tagP, EvenProg.consP_run, leafEntryP_run, bumpTopP_run,
    compTopP_run, tensTopP_run]
  split_ifs <;> simp_all

variable {J : Type} {eJ : BitEncoding J} (toks : Program J (List CToken) eJ TB) (lens : Program J (List ℕ) eJ LNB)
  {n : ℕ} (S : CouponSignature n)

/-- The entries of the pass as a program: the tokens with the numbers of their leaves, and the context. -/
def pairsEntriesP : Program J (List PEnt) eJ (listBitEncoding PEntB) :=
  mapWithProgram (enumProgram toks)
    (((sumP (mapWithProgram (takeP ((projectFirst NB ctokenBits).comp (entProgram _)) (inProgram toks))
        (ifProgram (isLeafTokP (entProgram ctokenBits)) (natProgram 1) (natProgram 0)))).fanout
      ((projectSecond NB ctokenBits).comp (entProgram _))).fanout
      ((inProgram lens).fanout (constant _ (prodBitEncoding LNB LNB) (insOf S, outsOf S))))

theorem pairsEntriesP_run (j : J) : (pairsEntriesP toks lens S).run j =
    (withLeafIdx 0 (toks.run j)).map fun x => (x, (lens.run j, (insOf S, outsOf S))) := by
  rw [withLeafIdx_eq]
  simp only [pairsEntriesP, mapWithProgram_run, enumProgram_run, sumP_run, takeP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, Program.fanout_run, constant_run, ifProgram_run, isLeafTokP_run, natProgram_run,
    Nat.zero_add]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx]

/-- **The pass as a program.** -/
def pairsFoldP : Program J (List (List (List Span))) eJ PStkB :=
  (linFold PStkB PEntB pairsStepP 400 (410 + stkC) (fun st x => by rw [pairsStepP_run]; exact pairsStep_size st x)).comp
    ((constant _ PStkB []).fanout (pairsEntriesP toks lens S))

theorem pairsFoldP_run (j : J) : (pairsFoldP toks lens S).run j =
    (withLeafIdx 0 (toks.run j)).foldl (pairsStep (lens.run j) (insOf S) (outsOf S)) [] := by
  simp only [pairsFoldP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, pairsEntriesP_run,
    List.foldl_map, pairsStepP_run, pairsStepE]

/-- **The flat list of the composites as a program.** -/
def flatPairsP : Program J (List (List Span)) eJ EntB :=
  dropP (natProgram 2) (getDP (natProgram 0) (pairsFoldP toks lens S) [])

theorem flatPairsP_run (ws : WordProgram) (c : CExpr S) (j : J) (ht : toks.run j = c.tokens)
    (hl : lens.run j = wordLens ws) : (flatPairsP toks lens S).run j = flatPairs (compPairsS ws c 0) := by
  simp only [flatPairsP, dropP_run, getDP_run, natProgram_run, pairsFoldP_run, ht, hl, pairs_fold, List.getD_cons_zero,
    spanEntry]
  simp

end Prog

end SymPlGH.Paper.Section14Record

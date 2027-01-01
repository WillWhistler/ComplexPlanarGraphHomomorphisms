module

public import SymPlGH.Even.Direct.Cut.CutBuildTrans
public import SymPlGH.Core.ListSumAffine

/-!
# The members read at coordinates as programs

See Lemmas 14.34 and 14.37. Reading a single position descends the decorated word program and
multiplies its decorations from the outside in; the member of a position is a product of group words written once.

* `descNode`, `descStep`, `decosAtL`, `decosAtProgram`: the decorations at a position (`decosAt`) by a descent of at
  most as many steps as the program has nodes, the lengths of the nodes read off the table of lengths
  (`decosAtL_lensOf`); every prefix state is quadratic in the input (`descStep_prefixBound`).
* `prodWordProgram`: the product of the group words at a list of addresses (`prodWord`) by one threaded fold.
* `memStep`, `memberWordsProgram`: the group words of the members read at coordinates (`memberWords`) by one threaded
  fold over their postfix tokens with a stack of addresses (`foldl_memStep_flatMap`); a token writes at most the
  nodes of its term, one product per decoration and one more node, or the three nodes of a ratio, so every prefix
  state is polynomial in the input (`memStep_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.DecoProgram (DepthLE depthLE_length)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run LNB pNB CodeB dCB FOK fOK_mono fOK_of_size
  decoLength_le_size decoProgram_size_le decoCodeProgram decoCodeProgram_run lt_two_pow_of_size
  size_le_of_lt_two_pow listBitEncoding_size_eq_sum nsz_le_self lensOf lensOf_getD lensProgram lensProgram_run)
open SymPlGH.Record.Direct.AccProg (fstP sndP fstP_run sndP_run two_mul_le_two_pow gWB gWCB gSB gwNodeProgram
  gwNodeProgram_run GwLT gwBits_size_le gwLT_of_size getD_lt_of_forall compileAcc_lt)
open SymPlGH.Evaluation.Odd.Record.EvenProg (gwBits gwCode getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram
  singleProgram_run consP consP_run addP addP_run subP subP_run ltP ltP_run notP notP_run)

/-! ## The decorations at a position -/

/-- The state of the descent to a position: the node, the position in its word, the decorations met, and whether the
descent goes on. -/
abbrev DescState := ℕ × ℕ × List ℕ × Bool

/-- **One step of the descent to a position, at a node**: into the child holding the position (the lengths of the
children read off a table), reflected under a dual, a decoration collected; it stops at a letter, at the empty word
or at a reference to a later node. -/
def descNode (lens : List ℕ) (s : DescState) : DecoNode → DescState
  | .cat l r =>
      if s.2.1 < (if l < s.1 then lens.getD l 0 else 0) then (l, s.2.1, s.2.2.1, true)
      else if r < s.1 then (r, s.2.1 - (if l < s.1 then lens.getD l 0 else 0), s.2.2.1, true)
      else (s.1, s.2.1, s.2.2.1, false)
  | .dual j => if j < s.1 then (j, lens.getD j 0 - 1 - s.2.1, s.2.2.1, true) else (s.1, s.2.1, s.2.2.1, false)
  | .deco h j => if j < s.1 then (j, s.2.1, s.2.2.1 ++ [h], true) else (s.1, s.2.1, s.2.2.1, false)
  | _ => (s.1, s.2.1, s.2.2.1, false)

/-- **One step of the descent**: the node at the current address read off the program (the empty node off it); a
stopped descent stays. -/
def descStep (ext : DecoProgram) (lens : List ℕ) (s : DescState) : DescState :=
  if s.2.2.2 then descNode lens s (ext.getD s.1 .empty) else s

/-- Folding the descent step on a stopped state leaves it unchanged. -/
theorem foldl_descStep_stopped (ext : DecoProgram) (lens : List ℕ) : ∀ (l : List DecoNode) (s : DescState),
    s.2.2.2 = false → l.foldl (fun s _ => descStep ext lens s) s = s
  | [], _, _ => rfl
  | _ :: l, s, h => by
      rw [List.foldl_cons, show descStep ext lens s = s by simp [descStep, h]]
      exact foldl_descStep_stopped ext lens l s h

/-- A successful index gives the entry with default. -/
theorem getD_of_getElem? {ext : DecoProgram} {i : ℕ} {nd : DecoNode} (h : ext[i]? = some nd) :
    ext.getD i .empty = nd := by
  rw [List.getD_eq_getElem?_getD, h]
  rfl

/-- **The descent collects the decorations at the position**, given at least as many steps as the address of the
node. -/
theorem foldl_descStep (ext : DecoProgram) : ∀ (i : ℕ) (l : List DecoNode) (x : ℕ) (acc : List ℕ), i < l.length →
    (l.foldl (fun s _ => descStep ext (lensOf ext) s) (i, x, acc, true)).2.2.1 = acc ++ decosAt ext i x := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro l x acc hl
  obtain ⟨d, l, rfl⟩ : ∃ d l', l = d :: l' := by
    cases l with
    | nil => simp at hl
    | cons d l' => exact ⟨d, l', rfl⟩
  simp only [List.length_cons] at hl
  have stop : ∀ (s : DescState), s.2.2.2 = false →
      (l.foldl (fun s _ => descStep ext (lensOf ext) s) s) = s := foldl_descStep_stopped ext _ l
  rw [decosAt]
  split
  · rename_i lft rgt heq
    have hg := getD_of_getElem? heq
    by_cases hlt : lft < i
    · have hll : (lensOf ext).getD lft 0 = (ext.word lft).length := by rw [lensOf_getD]; rfl
      by_cases h1 : x < (ext.word lft).length
      · have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (lft, x, acc, true) := by
          simp only [descStep, hg, descNode, hll, hlt, h1, ↓reduceIte]
        simp only [List.foldl_cons, hstep, hlt, h1, ↓reduceIte]
        exact ih lft hlt l x acc (by omega)
      · by_cases h2 : rgt < i
        · have hstep : descStep ext (lensOf ext) (i, x, acc, true) =
              (rgt, x - (ext.word lft).length, acc, true) := by
            simp only [descStep, hg, descNode, hll, hlt, h1, h2, ↓reduceIte]
          simp only [List.foldl_cons, hstep, hlt, h1, h2, ↓reduceIte]
          exact ih rgt h2 l _ acc (by omega)
        · have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (i, x, acc, false) := by
            simp only [descStep, hg, descNode, hll, hlt, h1, h2, ↓reduceIte]
          simp only [List.foldl_cons, hstep, hlt, h1, h2, ↓reduceIte, List.append_nil]
          rw [stop _ rfl]
    · by_cases h2 : rgt < i
      · have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (rgt, x, acc, true) := by
          simp only [descStep, hg, descNode, hlt, h2, ↓reduceIte, Nat.not_lt_zero, Nat.sub_zero]
        simp only [List.foldl_cons, hstep, hlt, h2, ↓reduceIte, Nat.not_lt_zero, Nat.sub_zero]
        exact ih rgt h2 l _ acc (by omega)
      · have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (i, x, acc, false) := by
          simp only [descStep, hg, descNode, hlt, h2, ↓reduceIte, Nat.not_lt_zero]
        simp only [List.foldl_cons, hstep, hlt, h2, ↓reduceIte, Nat.not_lt_zero, List.append_nil]
        rw [stop _ rfl]
  · rename_i j heq
    have hg := getD_of_getElem? heq
    by_cases h1 : j < i
    · have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (j, (ext.word j).length - 1 - x, acc, true) := by
        simp only [descStep, hg, descNode, h1, ↓reduceIte, lensOf_getD, DecoProgram.len]
      simp only [List.foldl_cons, hstep, h1, ↓reduceIte]
      exact ih j h1 l _ acc (by omega)
    · have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (i, x, acc, false) := by
        simp only [descStep, hg, descNode, h1, ↓reduceIte]
      simp only [List.foldl_cons, hstep, h1, ↓reduceIte, List.append_nil]
      rw [stop _ rfl]
  · rename_i h j heq
    have hg := getD_of_getElem? heq
    by_cases h1 : j < i
    · have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (j, x, acc ++ [h], true) := by
        simp only [descStep, hg, descNode, h1, ↓reduceIte]
      simp only [List.foldl_cons, hstep, h1, ↓reduceIte]
      rw [ih j h1 l x (acc ++ [h]) (by omega)]
      simp
    · have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (i, x, acc, false) := by
        simp only [descStep, hg, descNode, h1, ↓reduceIte]
      simp only [List.foldl_cons, hstep, h1, ↓reduceIte, List.append_nil]
      rw [stop _ rfl]
  · rename_i hc1 hc2 hc3
    have hnd : descNode (lensOf ext) (i, x, acc, true) (ext.getD i .empty) = (i, x, acc, false) := by
      rw [List.getD_eq_getElem?_getD]
      cases hi : ext[i]? with
      | none => rfl
      | some nd =>
          cases nd with
          | cat a b => exact absurd hi (hc1 a b)
          | dual j => exact absurd hi (hc2 j)
          | deco h j => exact absurd hi (hc3 h j)
          | empty => rfl
          | letter p => rfl
    have hstep : descStep ext (lensOf ext) (i, x, acc, true) = (i, x, acc, false) := by
      simp only [descStep, ↓reduceIte, hnd]
    simp only [List.foldl_cons, hstep, List.append_nil]
    rw [stop _ rfl]

/-- **The decorations at a position, by the descent** with a table of lengths, over as many steps as the program has
nodes. -/
def decosAtL (ext : DecoProgram) (lens : List ℕ) (i x : ℕ) : List ℕ :=
  (ext.foldl (fun s _ => descStep ext lens s) (i, x, [], true)).2.2.1

/-- **With the lengths of the nodes, the descent gives the decorations at the position** (`decosAt`). -/
theorem decosAtL_lensOf (ext : DecoProgram) (i x : ℕ) : decosAtL ext (lensOf ext) i x = decosAt ext i x := by
  by_cases hi : i < ext.length
  · have h := foldl_descStep ext i ext x [] hi
    rw [List.nil_append] at h
    exact h
  · have hn : ext[i]? = none := List.getElem?_eq_none (by omega)
    have hd : decosAt ext i x = [] := by
      rw [decosAt]
      simp only [hn]
    have hg : ext.getD i .empty = .empty := by
      rw [List.getD_eq_getElem?_getD, hn]
      rfl
    have hs : descStep ext (lensOf ext) (i, x, [], true) = (i, x, [], false) := by
      rw [descStep, hg]
      rfl
    rw [hd]
    unfold decosAtL
    generalize hl : ext = l
    have hs' : descStep ext (lensOf ext) (i, x, [], true) = (i, x, [], false) := hs
    rw [← hl]
    cases ext with
    | nil => rfl
    | cons d l' =>
        rw [List.foldl_cons, hs', foldl_descStep_stopped _ _ l' _ rfl]

/-! ### The descent as a program -/

/-- The encoding of the state of the descent. -/
abbrev DSB : BitEncoding DescState := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding LNB BB))
/-- The encoding of the context of the descent: the decorated program and the table of lengths. -/
abbrev dCtxB : BitEncoding (DecoProgram × List ℕ) := prodBitEncoding decoProgramBits LNB
/-- The encoding of the context with the state of the descent. -/
abbrev dFB : BitEncoding ((DecoProgram × List ℕ) × DescState) := prodBitEncoding dCtxB DSB

/-- **One step of the descent at a node** (`descNode`), as a program, input `((lens, s), nd)`. -/
def descNodeProgram : Program ((List ℕ × DescState) × DecoNode) DescState
    (prodBitEncoding (prodBitEncoding LNB DSB) decoNodeBits) DSB :=
  let I := prodBitEncoding (prodBitEncoding LNB DSB) decoNodeBits
  let lens : Program _ (List ℕ) I LNB := fstP (projectFirst _ _)
  let st : Program _ DescState I DSB := sndP (projectFirst _ _)
  let i : Program _ ℕ I NB := fstP st
  let x : Program _ ℕ I NB := fstP (sndP st)
  let acc : Program _ (List ℕ) I LNB := fstP (sndP (sndP st))
  let c : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram.comp (projectSecond _ _)
  let tag : Program _ ℕ I NB := fstP c
  let a : Program _ ℕ I NB := fstP (sndP c)
  let b : Program _ ℕ I NB := fstP (sndP (sndP c))
  let on : Program _ Bool I BB := constant I BB true
  let stopProgram : Program _ DescState I DSB := i.fanout (x.fanout (acc.fanout (constant I BB false)))
  let la : Program _ ℕ I NB := ifProgram (ltP a i) (getDP a lens 0) (constant I NB 0)
  let catP : Program _ DescState I DSB := ifProgram (ltP x la) (a.fanout (x.fanout (acc.fanout on)))
    (ifProgram (ltP b i) (b.fanout ((subP x la).fanout (acc.fanout on))) stopProgram)
  let dualP : Program _ DescState I DSB :=
    ifProgram (ltP a i) (a.fanout ((subP (subP (getDP a lens 0) (constant I NB 1)) x).fanout (acc.fanout on))) stopProgram
  let decoP : Program _ DescState I DSB := ifProgram (ltP b i) (b.fanout (x.fanout ((appP acc (singleProgram a)).fanout on))) stopProgram
  ifProgram (isNatProgram tag 2) catP (ifProgram (isNatProgram tag 3) dualP (ifProgram (isNatProgram tag 4) decoP stopProgram))

/-- Running the program `descNodeProgram` on `((lens, s), nd)` returns `descNode lens s nd`. -/
theorem descNodeProgram_run (lens : List ℕ) (s : DescState) (nd : DecoNode) :
    descNodeProgram.run ((lens, s), nd) = descNode lens s nd := by
  obtain ⟨i, x, acc, b⟩ := s
  rcases nd with _ | p | ⟨l, r⟩ | j | ⟨h, j⟩
  · simp [descNodeProgram, descNode, decoNodeCode]
  · simp [descNodeProgram, descNode, decoNodeCode]
  · by_cases h1 : l < i <;> by_cases h2 : r < i <;> simp [descNodeProgram, descNode, decoNodeCode, h1, h2]
  · by_cases h1 : j < i <;> simp [descNodeProgram, descNode, decoNodeCode, h1]
  · by_cases h1 : j < i <;> simp [descNodeProgram, descNode, decoNodeCode, h1]

/-- **One step of the descent**, as a program on the context and the state; the entry is not read. -/
def descStepProgram0 : Program (((DecoProgram × List ℕ) × DescState) × DecoNode) ((DecoProgram × List ℕ) × DescState)
    (prodBitEncoding dFB decoNodeBits) dFB :=
  let I := prodBitEncoding dFB decoNodeBits
  let ctx : Program _ (DecoProgram × List ℕ) I dCtxB := fstP (projectFirst _ _)
  let st : Program _ DescState I DSB := sndP (projectFirst _ _)
  let nd : Program _ DecoNode I decoNodeBits := getDP (fstP st) (fstP ctx) .empty
  ctx.fanout (ifProgram (sndP (sndP (sndP st))) (descNodeProgram.comp (((sndP ctx).fanout st).fanout nd)) st)

/-- Running the program `descStepProgram0` on `x` returns `(x.1.1, descStep x.1.1.1 x.1.1.2 x.1.2)`. -/
theorem descStepProgram0_run (x : ((DecoProgram × List ℕ) × DescState) × DecoNode) :
    descStepProgram0.run x = (x.1.1, descStep x.1.1.1 x.1.1.2 x.1.2) := by
  obtain ⟨⟨⟨ext, lens⟩, i, y, acc, b⟩, d⟩ := x
  cases b <;> simp [descStepProgram0, descStep, descNodeProgram_run]

/-- **One step of the descent**, its run the step. -/
def descStepProgram : Program (((DecoProgram × List ℕ) × DescState) × DecoNode) ((DecoProgram × List ℕ) × DescState)
    (prodBitEncoding dFB decoNodeBits) dFB :=
  descStepProgram0.transport (fun x => (x.1.1, descStep x.1.1.1 x.1.1.2 x.1.2)) descStepProgram0_run

/-- Folding the descent with its context is folding the descent step. -/
theorem foldl_descCtx (ctx : DecoProgram × List ℕ) : ∀ (l : List DecoNode) (s : DescState),
    l.foldl (fun st _ => (st.1, descStep st.1.1 st.1.2 st.2)) (ctx, s) =
      (ctx, l.foldl (fun s _ => descStep ctx.1 ctx.2 s) s)
  | [], _ => rfl
  | _ :: l, s => by
      simp only [List.foldl_cons]
      exact foldl_descCtx ctx l _

/-- The numbers of a state of the descent have at most `n` bits. -/
def DescOK (n : ℕ) (s : DescState) : Prop :=
  natBitEncoding.size s.1 ≤ n ∧ natBitEncoding.size s.2.1 ≤ n ∧ ∀ h ∈ s.2.2.1, natBitEncoding.size h ≤ n

/-- An entry with default zero of a bounded list is bounded. -/
theorem getD_size_le {l : List ℕ} {n : ℕ} (h : ∀ v ∈ l, natBitEncoding.size v ≤ n) (j : ℕ) :
    natBitEncoding.size (l.getD j 0) ≤ n := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact nsz_zero n
  | some v => exact h v (List.mem_of_getElem? hj)

/-- One descent node with bounded inputs gives a bounded state. -/
theorem descNode_ok {n : ℕ} {lens : List ℕ} (hl : ∀ v ∈ lens, natBitEncoding.size v ≤ n) {s : DescState}
    (hs : DescOK n s) {nd : DecoNode} (hnd : NodeBitsOK n nd) :
    DescOK n (descNode lens s nd) ∧ (descNode lens s nd).2.2.1.length ≤ s.2.2.1.length + 1 := by
  obtain ⟨i, x, acc, b⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨k1, k2, -⟩ := hnd
  simp only at h1 h2 h3
  rcases nd with _ | p | ⟨l, r⟩ | j | ⟨g, j⟩
  · exact ⟨⟨h1, h2, h3⟩, by simp [descNode]⟩
  · exact ⟨⟨h1, h2, h3⟩, by simp [descNode]⟩
  · simp only [decoNodeCode] at k1 k2
    simp only [descNode]
    split_ifs <;> refine ⟨⟨?_, ?_, h3⟩, by simp⟩ <;>
      first | exact k1 | exact k2 | exact h1 | exact h2 | exact (natBitEncoding_size_mono (Nat.sub_le _ _)).trans h2
  · simp only [decoNodeCode] at k1
    simp only [descNode]
    split_ifs
    · refine ⟨⟨k1, ?_, h3⟩, by simp⟩
      exact (natBitEncoding_size_mono (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))).trans (getD_size_le hl j)
    · exact ⟨⟨h1, h2, h3⟩, by simp⟩
  · simp only [decoNodeCode] at k1 k2
    simp only [descNode]
    split_ifs
    · refine ⟨⟨k2, h2, fun v hv => ?_⟩, by simp⟩
      rcases List.mem_append.mp hv with hv | hv
      · exact h3 v hv
      · rw [List.mem_singleton.mp hv]; exact k1
    · exact ⟨⟨h1, h2, h3⟩, by simp⟩

/-- Every node of a bounded program, read with default, is bounded. -/
theorem nodeBitsOK_getD {n : ℕ} {ext : DecoProgram} (hF : FOK n ext) (i : ℕ) :
    NodeBitsOK n (ext.getD i .empty) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : ext[i]? with
  | none => exact nodeOK_empty n
  | some nd => exact hF nd (List.mem_of_getElem? hi)

/-- Folding the descent step keeps the state bounded. -/
theorem foldl_descStep_ok {n : ℕ} {ext : DecoProgram} {lens : List ℕ} (hF : FOK n ext)
    (hl : ∀ v ∈ lens, natBitEncoding.size v ≤ n) : ∀ (es : List DecoNode) (s : DescState), DescOK n s →
      DescOK n (es.foldl (fun s _ => descStep ext lens s) s) ∧
        (es.foldl (fun s _ => descStep ext lens s) s).2.2.1.length ≤ s.2.2.1.length + es.length
  | [], s, hs => ⟨hs, by simp⟩
  | _ :: es, s, hs => by
      have hstep : DescOK n (descStep ext lens s) ∧ (descStep ext lens s).2.2.1.length ≤ s.2.2.1.length + 1 := by
        unfold descStep
        split_ifs
        · exact descNode_ok hl hs (nodeBitsOK_getD hF s.1)
        · exact ⟨hs, by omega⟩
      obtain ⟨b1, b2⟩ := foldl_descStep_ok hF hl es (descStep ext lens s) hstep.1
      refine ⟨by simpa only [List.foldl_cons] using b1, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      have := hstep.2
      omega

/-- **Every prefix state of the descent is quadratic in the input**: the numbers stay among those of the input and
one decoration is collected per step. -/
theorem descStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound dFB decoNodeBits (fun x => (x.1.1, descStep x.1.1.1 x.1.1.2 x.1.2))
      (monomialMajorant 20 2) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding dFB decoNodeBits).size (st, entries) =
      2 * dFB.size st + 1 + (listBitEncoding decoNodeBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding dFB decoNodeBits).size (st, entries) = n at hin ⊢
  obtain ⟨⟨ext, lens⟩, i, x, acc, b⟩ := st
  have run : TM2ThreadedListFold.stateAfter (fun x => (x.1.1, descStep x.1.1.1 x.1.1.2 x.1.2))
      ((ext, lens), (i, x, acc, b)) consumed =
        ((ext, lens), consumed.foldl (fun s _ => descStep ext lens s) (i, x, acc, b)) :=
    foldl_descCtx (ext, lens) consumed (i, x, acc, b)
  rw [run]
  have hs : dFB.size ((ext, lens), (i, x, acc, b)) = 2 * (2 * decoProgramBits.size ext + 1 + LNB.size lens) + 1 +
      (2 * natBitEncoding.size i + 1 + (2 * natBitEncoding.size x + 1 + (2 * LNB.size acc + 1 + 1))) := by
    simp only [dFB, dCtxB, DSB, prodBitEncoding_size, boolBitEncoding_size, NB]
  have hF : FOK n ext := fOK_mono (fOK_of_size ext) (by omega)
  have hl : ∀ v ∈ lens, natBitEncoding.size v ≤ n := fun v hv => by
    have : natBitEncoding.size v ≤ LNB.size lens := elementSize_le_listBitEncodingSize NB hv
    omega
  have hok : DescOK n (i, x, acc, b) := ⟨by simp only; omega, by simp only; omega, fun h hh => by
    have : natBitEncoding.size h ≤ LNB.size acc := elementSize_le_listBitEncodingSize NB hh
    omega⟩
  have hlA : acc.length ≤ LNB.size acc := length_le_listBitEncodingSize NB acc
  have hlE := length_le_listBitEncodingSize decoNodeBits entries
  have hc : consumed.length ≤ entries.length := by rw [hsplit]; simp
  obtain ⟨⟨o1, o2, o3⟩, o4⟩ := foldl_descStep_ok hF hl consumed (i, x, acc, b) hok
  generalize consumed.foldl (fun s _ => descStep ext lens s) (i, x, acc, b) = fin at o1 o2 o3 o4 ⊢
  obtain ⟨i', x', acc', b'⟩ := fin
  simp only at o1 o2 o3 o4
  have e1 : LNB.size acc' ≤ 2 * (acc'.length * (n + 1) + 1) := listBitEncoding_size_le _ _ _ o3
  have e2 : dFB.size ((ext, lens), (i', x', acc', b')) = 2 * (2 * decoProgramBits.size ext + 1 + LNB.size lens) + 1 +
      (2 * natBitEncoding.size i' + 1 + (2 * natBitEncoding.size x' + 1 + (2 * LNB.size acc' + 1 + 1))) := by
    simp only [dFB, dCtxB, DSB, prodBitEncoding_size, boolBitEncoding_size, NB]
  have k1 : acc'.length * (n + 1) ≤ (2 * n) * (n + 1) := Nat.mul_le_mul (by omega) le_rfl
  rw [monomialMajorant_eval]
  nlinarith

/-- **The decorations at a position, by the descent** (`decosAtL`), input `((ext, lens), (i, x))`. -/
def decosAtProgram : Program ((DecoProgram × List ℕ) × (ℕ × ℕ)) (List ℕ) (prodBitEncoding dCtxB (prodBitEncoding NB NB))
    LNB :=
  let I := prodBitEncoding dCtxB (prodBitEncoding NB NB)
  let ctx : Program _ (DecoProgram × List ℕ) I dCtxB := projectFirst _ _
  let ix : Program _ (ℕ × ℕ) I (prodBitEncoding NB NB) := projectSecond _ _
  let init : Program _ ((DecoProgram × List ℕ) × DescState) I dFB :=
    ctx.fanout ((fstP ix).fanout ((sndP ix).fanout ((constant I LNB []).fanout (constant I BB true))))
  let fin : Program _ ((DecoProgram × List ℕ) × DescState) I dFB :=
    (threadedListFold dFB decoNodeBits descStepProgram 20 2 descStep_prefixBound).comp (init.fanout (fstP ctx))
  fstP (sndP (sndP (sndP fin)))

/-- Running the program `decosAtProgram` on `((ext, lens), (i, x))` returns `decosAtL ext lens i x`. -/
theorem decosAtProgram_run (ext : DecoProgram) (lens : List ℕ) (i x : ℕ) :
    decosAtProgram.run ((ext, lens), (i, x)) = decosAtL ext lens i x := by
  have h := foldl_descCtx (ext, lens) ext (i, x, [], true)
  simp only [decosAtProgram, fstP_run, sndP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run]
  show (List.foldl (fun st _ => (st.1, descStep st.1.1 st.1.2 st.2)) ((ext, lens), (i, x, [], true)) ext).2.2.2.1 = _
  rw [h]
  rfl

/-- The decorations read at a coordinate are bounded. -/
theorem decosAtL_props {n : ℕ} {ext : DecoProgram} {lens : List ℕ} (hF : FOK n ext)
    (hl : ∀ v ∈ lens, natBitEncoding.size v ≤ n) {i x : ℕ} (hi : natBitEncoding.size i ≤ n)
    (hx : natBitEncoding.size x ≤ n) :
    (∀ h ∈ decosAtL ext lens i x, natBitEncoding.size h ≤ n) ∧ (decosAtL ext lens i x).length ≤ ext.length := by
  obtain ⟨⟨-, -, h3⟩, h4⟩ := foldl_descStep_ok hF hl ext (i, x, [], true) ⟨hi, hx, by simp⟩
  simp only [List.length_nil, Nat.zero_add] at h4
  exact ⟨h3, h4⟩

/-! ## Products of group words -/

/-- **One factor of a product of group words**: the product of the word so far with the word at an address. -/
def pwStep (s : List GroupWordNode × ℕ) (h : ℕ) : List GroupWordNode × ℕ := (s.1 ++ [.mul s.2 h], s.1.length)

/-- The encoding of a program of group words with an address. -/
abbrev pWB : BitEncoding (List GroupWordNode × ℕ) := prodBitEncoding gWB NB

section GwNodes

variable {I : Type} {eI : BitEncoding I}

/-- The product node of two addresses. -/
def mulNodeProgram (a b : Program I ℕ eI NB) : Program I GroupWordNode eI gwBits :=
  gwNodeProgram ((constant eI NB 2).fanout (a.fanout b)) (fun i => .mul (a.run i) (b.run i)) fun _ => rfl

/-- The inverse node of an address. -/
def invNodeProgram (a : Program I ℕ eI NB) : Program I GroupWordNode eI gwBits :=
  gwNodeProgram ((constant eI NB 3).fanout (a.fanout (constant eI NB 0))) (fun i => .inv (a.run i)) fun _ => rfl

/-- Running the program `mulNodeProgram a b` on `i` returns `.mul (a.run i) (b.run i)`. -/
@[simp] theorem mulNodeProgram_run (a b : Program I ℕ eI NB) (i : I) : (mulNodeProgram a b).run i = .mul (a.run i) (b.run i) :=
  rfl
/-- Running the program `invNodeProgram a` on `i` returns `.inv (a.run i)`. -/
@[simp] theorem invNodeProgram_run (a : Program I ℕ eI NB) (i : I) : (invNodeProgram a).run i = .inv (a.run i) := rfl

end GwNodes

/-- One factor of a product, as a program. -/
def pwStepProgram0 : Program ((List GroupWordNode × ℕ) × ℕ) (List GroupWordNode × ℕ) (prodBitEncoding pWB NB) pWB :=
  let P : Program _ (List GroupWordNode) (prodBitEncoding pWB NB) gWB := fstP (projectFirst pWB NB)
  (appP P (singleProgram (mulNodeProgram (sndP (projectFirst pWB NB)) (projectSecond pWB NB)))).fanout
    ((lengthFramedList gwBits).comp P)

/-- Running the program `pwStepProgram0` on `x` returns `pwStep x.1 x.2`. -/
theorem pwStepProgram0_run (x : (List GroupWordNode × ℕ) × ℕ) : pwStepProgram0.run x = pwStep x.1 x.2 := by
  obtain ⟨⟨P, a⟩, h⟩ := x
  simp [pwStepProgram0, pwStep]

/-- **One factor of a product**, its run the step. -/
def pwStepProgram : Program ((List GroupWordNode × ℕ) × ℕ) (List GroupWordNode × ℕ) (prodBitEncoding pWB NB) pWB :=
  pwStepProgram0.transport (fun x => pwStep x.1 x.2) pwStepProgram0_run

/-- Folding the product step keeps the nodes and values below `B`. -/
theorem foldl_pwStep_inv {B : ℕ} : ∀ (hs : List ℕ) (s : List GroupWordNode × ℕ), (∀ g ∈ s.1, GwLT B g) → s.2 < B →
    (∀ h ∈ hs, h < B) → s.1.length + hs.length ≤ B →
    (∀ g ∈ (hs.foldl pwStep s).1, GwLT B g) ∧ (hs.foldl pwStep s).2 < B ∧
      (hs.foldl pwStep s).1.length = s.1.length + hs.length
  | [], s, hP, ha, _, _ => ⟨hP, ha, by simp⟩
  | h :: hs, s, hP, ha, hh, hl => by
      simp only [List.length_cons] at hl
      have hP' : ∀ g ∈ (pwStep s h).1, GwLT B g := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hP g hg
        · rw [List.mem_singleton.mp hg]
          exact ⟨ha, hh h List.mem_cons_self⟩
      have hlen : (pwStep s h).1.length = s.1.length + 1 := by simp [pwStep]
      have hlt : (pwStep s h).2 < B := by simp only [pwStep]; omega
      obtain ⟨b1, b2, b3⟩ := foldl_pwStep_inv hs (pwStep s h) hP' hlt
        (fun h' hh' => hh h' (List.mem_cons_of_mem _ hh')) (by omega)
      refine ⟨by simpa only [List.foldl_cons] using b1, by simpa only [List.foldl_cons] using b2, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      omega

/-- **A product keeps the bound of the numbers**: one node per factor. -/
theorem prodWord_lt {B : ℕ} {P : List GroupWordNode} {hs : List ℕ} (hP : ∀ g ∈ P, GwLT B g) (hh : ∀ h ∈ hs, h < B)
    (hl : P.length + hs.length + 1 ≤ B) :
    (∀ g ∈ (prodWord P hs).1, GwLT B g) ∧ (prodWord P hs).2 < B ∧ (prodWord P hs).1.length = P.length + hs.length :=
  foldl_pwStep_inv hs (P, 0) hP (by simp only; omega) hh (by simp only; omega)

/-- **Every prefix state of a product is quadratic in the input.** -/
theorem pwStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound pWB NB (fun x => pwStep x.1 x.2) (monomialMajorant 100 2) := by
  intro s entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding pWB NB).size (s, entries) =
      2 * pWB.size s + 1 + (listBitEncoding NB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding pWB NB).size (s, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => pwStep x.1 x.2) s consumed = consumed.foldl pwStep s := rfl
  rw [run]
  obtain ⟨P, a⟩ := s
  have hs : pWB.size (P, a) = 2 * gWB.size P + 1 + natBitEncoding.size a := prodBitEncoding_size _ _ _
  have hP : ∀ g ∈ P, GwLT (2 ^ (n + 1)) g := fun g hg => gwLT_of_size (by
    have : gwBits.size g ≤ gWB.size P := elementSize_le_listBitEncodingSize gwBits hg
    omega)
  have ha : a < 2 ^ (n + 1) := lt_two_pow_of_size (by omega)
  have hH : ∀ h ∈ consumed, h < 2 ^ (n + 1) := fun h hh => by
    have hmem : h ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hh
    have : natBitEncoding.size h ≤ (listBitEncoding NB).size entries := elementSize_le_listBitEncodingSize NB hmem
    exact lt_two_pow_of_size (by omega)
  have hlP : P.length ≤ gWB.size P := length_le_listBitEncodingSize gwBits P
  have hlE := length_le_listBitEncodingSize NB entries
  have hc : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hpow := two_mul_le_two_pow n
  obtain ⟨b1, b2, b3⟩ := foldl_pwStep_inv consumed (P, a) hP ha hH (by simp only; omega)
  generalize consumed.foldl pwStep (P, a) = fin at b1 b2 b3 ⊢
  obtain ⟨P', a'⟩ := fin
  simp only at b1 b2 b3
  have e1 : gWB.size P' ≤ 2 * (P'.length * (3 * (n + 1) + 6 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun g hg => gwBits_size_le (b1 g hg)
  have e2 : pWB.size (P', a') = 2 * gWB.size P' + 1 + natBitEncoding.size a' := prodBitEncoding_size _ _ _
  have e3 := size_le_of_lt_two_pow b2
  have k1 : P'.length * (3 * (n + 1) + 6 + 1) ≤ (2 * n) * (3 * n + 10) := Nat.mul_le_mul (by omega) (by omega)
  rw [monomialMajorant_eval]
  nlinarith

/-- **The product of the group words at a list of addresses after a program** (`prodWord`), input `(P, hs)`. -/
def prodWordProgram : Program (List GroupWordNode × List ℕ) (List GroupWordNode × ℕ) (prodBitEncoding gWB LNB) pWB :=
  (threadedListFold pWB NB pwStepProgram 100 2 pwStep_prefixBound).comp
    (((projectFirst gWB LNB).fanout (constant _ NB 0)).fanout (projectSecond gWB LNB))

/-- Under `hs`, running the program `prodWordProgram` on `(P, hs)` returns `prodWord P hs`. -/
theorem prodWordProgram_run (P : List GroupWordNode) (hs : List ℕ) : prodWordProgram.run (P, hs) = prodWord P hs :=
  rfl

/-! ## The group words of the members read at coordinates -/

/-- The context of the members: the decorated program with a table of lengths, and the node of the values. -/
abbrev MCtx := (DecoProgram × List ℕ) × ℕ

/-- **The group words of a coordinate**: its term compiled, the decorations at its position multiplied, and the product
of the two. -/
def memCoord (ctx : MCtx) (P : List GroupWordNode) (x : ℕ) (g : AccTerm) : List GroupWordNode × ℕ :=
  ((prodWord (compileTerm P g).1 (decosAtL ctx.1.1 ctx.1.2 ctx.2 x)).1 ++
      [.mul (compileTerm P g).2 (prodWord (compileTerm P g).1 (decosAtL ctx.1.1 ctx.1.2 ctx.2 x)).2],
    (prodWord (compileTerm P g).1 (decosAtL ctx.1.1 ctx.1.2 ctx.2 x)).1.length)

/-- **One token of the group words of the members**: a coordinate, its address pushed; or the ratio `t a⁻¹ b` of the
three addresses on top of the stack, its address replacing them. -/
def memStep (ctx : MCtx) (s : List GroupWordNode × List ℕ) (tok : ℕ × ℕ × AccTerm) : List GroupWordNode × List ℕ :=
  if tok.1 = 0 then ((memCoord ctx s.1 tok.2.1 tok.2.2).1, (memCoord ctx s.1 tok.2.1 tok.2.2).2 :: s.2)
  else ((ratioWord s.1 (s.2.getD 2 0) (s.2.getD 1 0) (s.2.getD 0 0)).1,
    (ratioWord s.1 (s.2.getD 2 0) (s.2.getD 1 0) (s.2.getD 0 0)).2 :: s.2.drop 3)

/-- The coordinate member with its lengths is the member word at the coordinate. -/
theorem memCoord_lensOf (ext : DecoProgram) (i : ℕ) (P : List GroupWordNode) (x : ℕ) (g : AccTerm) :
    memCoord ((ext, lensOf ext), i) P x g = memberWord ext i P (.coord x g) := by
  simp only [memCoord, decosAtL_lensOf, memberWord]

/-- **The fold over the tokens of a member writes its group words**, its address pushed. -/
theorem foldl_memStep_tokens (ext : DecoProgram) (i : ℕ) (m : MemberAt) :
    ∀ (rest : List (ℕ × ℕ × AccTerm)) (P : List GroupWordNode) (stack : List ℕ),
      (m.tokens ++ rest).foldl (memStep ((ext, lensOf ext), i)) (P, stack) =
        rest.foldl (memStep ((ext, lensOf ext), i)) ((memberWord ext i P m).1, (memberWord ext i P m).2 :: stack) := by
  induction m with
  | coord x g =>
      intro rest P stack
      simp only [MemberAt.tokens, List.singleton_append, List.foldl_cons]
      congr 1
      simp [memStep, memCoord_lensOf]
  | ratio t a b iht iha ihb =>
      intro rest P stack
      rw [MemberAt.tokens, List.append_assoc, List.append_assoc, List.append_assoc, iht, iha, ihb]
      simp only [List.singleton_append, List.foldl_cons]
      congr 1

/-- **The fold over the tokens of a list of members writes their group words** (`memberWords`), their addresses on the
stack in reverse order. -/
theorem foldl_memStep_flatMap (ext : DecoProgram) (i : ℕ) : ∀ (ms : List MemberAt) (P : List GroupWordNode)
    (stack : List ℕ), (ms.flatMap MemberAt.tokens).foldl (memStep ((ext, lensOf ext), i)) (P, stack) =
      ((memberWords ext i P ms).1, (memberWords ext i P ms).2.reverse ++ stack)
  | [], P, stack => by simp [memberWords]
  | m :: ms, P, stack => by
      rw [List.flatMap_cons, foldl_memStep_tokens, foldl_memStep_flatMap ext i ms]
      simp [memberWords]

/-- The encoding of the context of the members. -/
abbrev mCtxB : BitEncoding MCtx := prodBitEncoding dCtxB NB
/-- The encoding of the state of the members: the context, the group words and the stack of addresses. -/
abbrev MSB : BitEncoding (MCtx × (List GroupWordNode × List ℕ)) := prodBitEncoding mCtxB gSB
/-- The input of one token of the members. -/
abbrev MIn := (MCtx × (List GroupWordNode × List ℕ)) × (ℕ × ℕ × AccTerm)
/-- The encoding of the input of one token of the members. -/
abbrev mIB : BitEncoding MIn := prodBitEncoding MSB memTokBits

/-- **One token of the group words of the members**, as a program. -/
def memStepProgram0 : Program MIn (MCtx × (List GroupWordNode × List ℕ)) mIB MSB :=
  let I := mIB
  let ctx : Program _ MCtx I mCtxB := fstP (projectFirst MSB memTokBits)
  let P : Program _ (List GroupWordNode) I gWB := fstP (sndP (projectFirst MSB memTokBits))
  let st : Program _ (List ℕ) I LNB := sndP (sndP (projectFirst MSB memTokBits))
  let tok : Program _ (ℕ × ℕ × AccTerm) I memTokBits := projectSecond MSB memTokBits
  let x : Program _ ℕ I NB := fstP (sndP tok)
  let g : Program _ AccTerm I accTermBits := sndP (sndP tok)
  let r : Program _ (List GroupWordNode × ℕ) I pWB := compileTermProgram.comp (P.fanout g)
  let ds : Program _ (List ℕ) I LNB := decosAtProgram.comp ((fstP ctx).fanout ((sndP ctx).fanout x))
  let q : Program _ (List GroupWordNode × ℕ) I pWB := prodWordProgram.comp ((fstP r).fanout ds)
  let coord : Program _ (List GroupWordNode × List ℕ) I gSB :=
    (appP (fstP q) (singleProgram (mulNodeProgram (sndP r) (sndP q)))).fanout
      (consP ((lengthFramedList gwBits).comp (fstP q)) st)
  let len : Program _ ℕ I NB := (lengthFramedList gwBits).comp P
  let at_ (k : ℕ) : Program _ ℕ I NB := getDP (constant I NB k) st 0
  let ratio : Program _ (List GroupWordNode × List ℕ) I gSB :=
    (appP P (consP (invNodeProgram (at_ 1)) (consP (mulNodeProgram (at_ 2) len)
      (singleProgram (mulNodeProgram (addP len (constant I NB 1)) (at_ 0)))))).fanout
      (consP (addP len (constant I NB 2)) ((dropVariableFramedList NB).comp ((constant I NB 3).fanout st)))
  ctx.fanout (ifProgram (isNatProgram (fstP tok) 0) coord ratio)

/-- Running the program `memStepProgram0` on `y` returns `(y.1.1, memStep y.1.1 y.1.2 y.2)`. -/
theorem memStepProgram0_run (y : MIn) : memStepProgram0.run y = (y.1.1, memStep y.1.1 y.1.2 y.2) := by
  obtain ⟨⟨⟨⟨ext, lens⟩, i⟩, P, st⟩, tag, x, g⟩ := y
  by_cases h : tag = 0
  · subst h
    simp [memStepProgram0, memStep, memCoord, compileTermProgram_run, decosAtProgram_run, prodWordProgram_run]
  · simp [memStepProgram0, memStep, h, ratioWord]

/-- **One token of the group words of the members**, its run the step. -/
def memStepProgram : Program MIn (MCtx × (List GroupWordNode × List ℕ)) mIB MSB :=
  memStepProgram0.transport (fun y => (y.1.1, memStep y.1.1 y.1.2 y.2)) memStepProgram0_run

/-- Folding the member step with its context is folding the member step. -/
theorem foldl_memCtx (ctx : MCtx) : ∀ (l : List (ℕ × ℕ × AccTerm)) (s : List GroupWordNode × List ℕ),
    l.foldl (fun st tok => (st.1, memStep st.1 st.2 tok)) (ctx, s) = (ctx, l.foldl (memStep ctx) s)
  | [], _ => rfl
  | _ :: l, s => by
      simp only [List.foldl_cons]
      exact foldl_memCtx ctx l _

/-! ### The states of the members -/

/-- Compiling a term keeps the nodes below `B`. -/
theorem compileTerm_lt {B : ℕ} {P : List GroupWordNode} {g : AccTerm} (hP : ∀ x ∈ P, GwLT B x)
    (hg : ∀ tok ∈ g.tokens, tok.2 < B) (hl : P.length + g.tokens.length + 1 ≤ B) :
    (∀ x ∈ (compileTerm P g).1, GwLT B x) ∧ (compileTerm P g).2 < B ∧
      (compileTerm P g).1.length ≤ P.length + g.tokens.length := by
  rw [compileTerm_eq]
  split_ifs
  · exact ⟨hP, by omega, by simp⟩
  · obtain ⟨c1, c2, c3⟩ := compileAcc_lt hP hg (by omega)
    exact ⟨c1, c2, by omega⟩

/-- **A coordinate keeps the bound of the numbers**: the nodes of its term, one product per decoration and one more
node are written. -/
theorem memCoord_inv {n B : ℕ} {ctx : MCtx} (hF : FOK n ctx.1.1) (hl : ∀ v ∈ ctx.1.2, natBitEncoding.size v ≤ n)
    (hi : natBitEncoding.size ctx.2 ≤ n) (hB : 2 ^ n ≤ B) {P : List GroupWordNode} (hP : ∀ y ∈ P, GwLT B y)
    {x : ℕ} (hx : natBitEncoding.size x ≤ n) {g : AccTerm} (hg : ∀ tok ∈ g.tokens, tok.2 < B)
    (hlen : P.length + g.tokens.length + ctx.1.1.length + 2 ≤ B) :
    (∀ y ∈ (memCoord ctx P x g).1, GwLT B y) ∧ (memCoord ctx P x g).2 < B ∧
      (memCoord ctx P x g).1.length ≤ P.length + g.tokens.length + ctx.1.1.length + 1 := by
  obtain ⟨c1, c2, c3⟩ := compileTerm_lt hP hg (by omega)
  obtain ⟨d1, d2⟩ := decosAtL_props hF hl hi hx
  have d1' : ∀ h ∈ decosAtL ctx.1.1 ctx.1.2 ctx.2 x, h < B := fun h hh =>
    lt_of_lt_of_le (lt_two_pow_of_size (d1 h hh)) hB
  obtain ⟨q1, q2, q3⟩ := prodWord_lt c1 d1' (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [memCoord] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact q1 y hy
    · rw [List.mem_singleton.mp hy]; exact ⟨c2, q2⟩
  · simp only [memCoord]; omega
  · simp only [memCoord, List.length_append, List.length_singleton]; omega

/-- The bit size of a member token is the sum of the sizes of its fields with framing bits. -/
theorem memTok_size (tok : ℕ × ℕ × AccTerm) : memTokBits.size tok =
    2 * natBitEncoding.size tok.1 + 1 + (2 * natBitEncoding.size tok.2.1 + 1 + accTermBits.size tok.2.2) := by
  simp only [memTokBits, prodBitEncoding_size, NB]

/-- **One token keeps the bound of the numbers.** -/
theorem memStep_inv {n B : ℕ} {ctx : MCtx} (hF : FOK n ctx.1.1) (hl : ∀ v ∈ ctx.1.2, natBitEncoding.size v ≤ n)
    (hi : natBitEncoding.size ctx.2 ≤ n) (hext : ctx.1.1.length ≤ n) (hB : 2 ^ n ≤ B)
    {s : List GroupWordNode × List ℕ} (hP : ∀ y ∈ s.1, GwLT B y) (hS : ∀ v ∈ s.2, v < B)
    {tok : ℕ × ℕ × AccTerm} (htok : memTokBits.size tok ≤ n) (hlen : s.1.length + memTokBits.size tok + n + 3 ≤ B) :
    (∀ y ∈ (memStep ctx s tok).1, GwLT B y) ∧ (∀ v ∈ (memStep ctx s tok).2, v < B) ∧
      (memStep ctx s tok).1.length ≤ s.1.length + memTokBits.size tok + n + 3 ∧
      (memStep ctx s tok).2.length ≤ s.2.length + 1 := by
  obtain ⟨tag, x, g⟩ := tok
  have e := memTok_size (tag, x, g)
  simp only at e
  have ht := accTerm_tokens_le g
  have hB0 : 0 < B := by omega
  unfold memStep
  split_ifs with h
  · have hg : ∀ t ∈ g.tokens, t.2 < B := fun t htt =>
      lt_of_lt_of_le (lt_two_pow_of_size (by have := ht.2 t htt; omega)) hB
    obtain ⟨c1, c2, c3⟩ := memCoord_inv hF hl hi hB hP (x := x) (by omega) hg (by omega)
    refine ⟨c1, fun v hv => ?_, show (memCoord ctx s.1 x g).1.length ≤ _ by omega, by simp⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact c2
    · exact hS v hv
  · have g0 := getD_lt_of_forall hS hB0 0
    have g1 := getD_lt_of_forall hS hB0 1
    have g2 := getD_lt_of_forall hS hB0 2
    refine ⟨fun y hy => ?_, fun v hv => ?_, ?_, ?_⟩
    · simp only [ratioWord] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hP y hy
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨g1, hB0⟩
        · exact ⟨g2, show s.1.length < B by omega⟩
        · exact ⟨show s.1.length + 1 < B by omega, g0⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · show s.1.length + 2 < B
        omega
      · exact hS v (List.mem_of_mem_drop hv)
    · show (s.1 ++ [GroupWordNode.inv (s.2.getD 1 0), .mul (s.2.getD 2 0) s.1.length,
        .mul (s.1.length + 1) (s.2.getD 0 0)]).length ≤ _
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [List.length_cons, List.length_drop]; omega

/-- Folding the member step keeps the state bounded. -/
theorem foldl_memStep_inv {n B : ℕ} {ctx : MCtx} (hF : FOK n ctx.1.1)
    (hl : ∀ v ∈ ctx.1.2, natBitEncoding.size v ≤ n) (hi : natBitEncoding.size ctx.2 ≤ n)
    (hext : ctx.1.1.length ≤ n) (hB : 2 ^ n ≤ B) :
    ∀ (cs : List (ℕ × ℕ × AccTerm)) (s : List GroupWordNode × List ℕ), (∀ y ∈ s.1, GwLT B y) →
      (∀ v ∈ s.2, v < B) → (∀ tok ∈ cs, memTokBits.size tok ≤ n) →
      s.1.length + (cs.map fun tok => memTokBits.size tok + n + 3).sum ≤ B →
      (∀ y ∈ (cs.foldl (memStep ctx) s).1, GwLT B y) ∧ (∀ v ∈ (cs.foldl (memStep ctx) s).2, v < B) ∧
        (cs.foldl (memStep ctx) s).1.length ≤ s.1.length + (cs.map fun tok => memTokBits.size tok + n + 3).sum ∧
        (cs.foldl (memStep ctx) s).2.length ≤ s.2.length + cs.length
  | [], s, hP, hS, _, _ => ⟨hP, hS, by simp, by simp⟩
  | tok :: cs, s, hP, hS, ht, hlen => by
      simp only [List.map_cons, List.sum_cons] at hlen
      obtain ⟨a1, a2, a3, a4⟩ := memStep_inv hF hl hi hext hB hP hS (ht tok List.mem_cons_self) (by omega)
      obtain ⟨b1, b2, b3, b4⟩ := foldl_memStep_inv hF hl hi hext hB cs (memStep ctx s tok) a1 a2
        (fun t h => ht t (List.mem_cons_of_mem _ h)) (by omega)
      refine ⟨b1, b2, ?_, ?_⟩ <;> simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons] <;>
        omega

/-- Adding a constant to every entry adds the length times the constant to the sum. -/
theorem sum_map_add_const_len {α : Type} (f : α → ℕ) (c : ℕ) : ∀ l : List α,
    (l.map fun x => f x + c).sum = (l.map f).sum + l.length * c := fun l => by
  rw [SymPlGH.Core.sum_map_add_const, Nat.mul_comm]

/-- `(n + 1) ^ 2` is at most `2 ^ (2 n)`. -/
theorem sq_le_four_pow (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (2 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  calc (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]

/-- The constant of the prefix bound of the members. -/
def memConstant : ℕ := 1000

/-- A quadratic bound used for the member sizes. -/
theorem mem_poly1 (n : ℕ) : n + n * (n + 2) + n ≤ 16 * (n + 1) ^ 2 := by nlinarith

/-- A cubic bound used for the member sizes. -/
theorem mem_poly2 (n : ℕ) : n + 1 + 2 * (2 * ((n * n + 4 * n) * (6 * n + 19)) + 2) + 1 +
    2 * (2 * n * (2 * n + 5) + 1) ≤ memConstant * (n + 1) ^ 3 := by
  rw [memConstant]
  nlinarith

/-- **Every prefix state of the members is polynomial in the input**: with `n` the input size, a token writes at most
`n + n + 3` nodes, the program stays below `n ^ 2 + 4 n` nodes, every number below `2 ^ (2 n + 4)`. -/
theorem memStep_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound MSB memTokBits (fun y => (y.1.1, memStep y.1.1 y.1.2 y.2))
      (monomialMajorant memConstant 3) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding MSB memTokBits).size (st, entries) =
      2 * MSB.size st + 1 + (listBitEncoding memTokBits).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding MSB memTokBits).size (st, entries) = n at hin ⊢
  obtain ⟨⟨⟨ext, lens⟩, i⟩, P, stk⟩ := st
  have run : TM2ThreadedListFold.stateAfter (fun y => (y.1.1, memStep y.1.1 y.1.2 y.2)) (((ext, lens), i), (P, stk))
      consumed = (((ext, lens), i), consumed.foldl (memStep ((ext, lens), i)) (P, stk)) :=
    foldl_memCtx ((ext, lens), i) consumed (P, stk)
  rw [run]
  have hs : MSB.size (((ext, lens), i), (P, stk)) = 2 * (2 * (2 * decoProgramBits.size ext + 1 + LNB.size lens) + 1 +
      natBitEncoding.size i) + 1 + (2 * gWB.size P + 1 + LNB.size stk) := by
    simp only [MSB, mCtxB, dCtxB, gSB, prodBitEncoding_size, NB]
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * n + 4 := ⟨_, rfl⟩
  have hB : 2 ^ n ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq := sq_le_four_pow n
  have hBig : 16 * (n + 1) ^ 2 ≤ 2 ^ M := by
    rw [hM, show 2 * n + 4 = 2 * n + 4 from rfl, pow_add]
    norm_num
    omega
  have hF : FOK n ext := fOK_mono (fOK_of_size ext) (by omega)
  have hext : ext.length ≤ n := by have := decoLength_le_size ext; omega
  have hl : ∀ v ∈ lens, natBitEncoding.size v ≤ n := fun v hv => by
    have : natBitEncoding.size v ≤ LNB.size lens := elementSize_le_listBitEncodingSize NB hv
    omega
  have hi : natBitEncoding.size i ≤ n := by omega
  have hP : ∀ g ∈ P, GwLT (2 ^ M) g := fun g hg => by
    have h1 : gwBits.size g ≤ gWB.size P := elementSize_le_listBitEncodingSize gwBits hg
    obtain ⟨k1, k2⟩ := gwLT_of_size (g := g) (n := n) (by omega)
    exact ⟨lt_of_lt_of_le k1 hB, lt_of_lt_of_le k2 hB⟩
  have hS : ∀ v ∈ stk, v < 2 ^ M := fun v hv => by
    have : natBitEncoding.size v ≤ LNB.size stk := elementSize_le_listBitEncodingSize NB hv
    exact lt_of_lt_of_le (lt_two_pow_of_size (v := v) (m := n) (by omega)) hB
  have hT : ∀ tok ∈ consumed, memTokBits.size tok ≤ n := fun tok ht => by
    have hmem : tok ∈ entries := by rw [hsplit]; exact List.mem_append_left _ ht
    have := elementSize_le_listBitEncodingSize memTokBits hmem
    omega
  have hlP : P.length ≤ gWB.size P := length_le_listBitEncodingSize gwBits P
  have hlS : stk.length ≤ LNB.size stk := length_le_listBitEncodingSize NB stk
  have hsum : (consumed.map fun tok => memTokBits.size tok + 1).sum ≤
      (entries.map fun tok => memTokBits.size tok + 1).sum := sum_map_le_of_append _ hsplit
  have hsumE := listBitEncoding_size_eq_sum memTokBits entries
  have hlE := length_le_listBitEncodingSize memTokBits entries
  have hc : consumed.length ≤ entries.length := by rw [hsplit]; simp
  have hcn : consumed.length ≤ n := by omega
  have hsplitSum := sum_map_add_const_len (fun tok => memTokBits.size tok + 1) (n + 2) consumed
  have hfun : (fun tok : ℕ × ℕ × AccTerm => memTokBits.size tok + n + 3) =
      (fun tok => memTokBits.size tok + 1 + (n + 2)) := funext fun tok => by omega
  have hshape : (consumed.map fun tok => memTokBits.size tok + n + 3).sum =
      (consumed.map fun tok => memTokBits.size tok + 1 + (n + 2)).sum := by
    rw [hfun]
  have hprod : consumed.length * (n + 2) ≤ n * (n + 2) := Nat.mul_le_mul hcn le_rfl
  have hsumC : (consumed.map fun tok => memTokBits.size tok + n + 3).sum ≤ n + n * (n + 2) := by
    rw [hshape, hsplitSum]
    omega
  have p1 := mem_poly1 n
  obtain ⟨b1, b2, b3, b4⟩ := foldl_memStep_inv (ctx := ((ext, lens), i)) hF hl hi hext hB consumed (P, stk) hP hS hT
    (by simp only; omega)
  generalize consumed.foldl (memStep ((ext, lens), i)) (P, stk) = fin at b1 b2 b3 b4 ⊢
  obtain ⟨P', stk'⟩ := fin
  simp only at b1 b2 b3 b4
  have e1 : gWB.size P' ≤ 2 * (P'.length * (3 * M + 6 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun g hg => gwBits_size_le (b1 g hg)
  have e2 : LNB.size stk' ≤ 2 * (stk'.length * (M + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun v hv => size_le_of_lt_two_pow (b2 v hv)
  have e3 : MSB.size (((ext, lens), i), (P', stk')) = 2 * (2 * (2 * decoProgramBits.size ext + 1 + LNB.size lens) + 1 +
      natBitEncoding.size i) + 1 + (2 * gWB.size P' + 1 + LNB.size stk') := by
    simp only [MSB, mCtxB, dCtxB, gSB, prodBitEncoding_size, NB]
  have hnn : n * (n + 2) = n * n + 2 * n := by ring
  have hP' : P'.length ≤ n * n + 4 * n := by omega
  have hS' : stk'.length ≤ 2 * n := by omega
  have k1 : P'.length * (3 * M + 6 + 1) ≤ (n * n + 4 * n) * (6 * n + 19) := Nat.mul_le_mul hP' (by omega)
  have k2 : stk'.length * (M + 1) ≤ 2 * n * (2 * n + 5) := Nat.mul_le_mul hS' (by omega)
  have p2 := mem_poly2 n
  rw [monomialMajorant_eval]
  omega

/-- **The group words of a list of tokens of members after a state**, by one threaded fold. -/
def memFoldProgram : Program ((MCtx × (List GroupWordNode × List ℕ)) × List (ℕ × ℕ × AccTerm))
    (MCtx × (List GroupWordNode × List ℕ)) (prodBitEncoding MSB (listBitEncoding memTokBits)) MSB :=
  threadedListFold MSB memTokBits memStepProgram memConstant 3 memStep_prefixBound

/-- The tokens of a member (the same bits). -/
def memTokensProgram : Program MemberAt (List (ℕ × ℕ × AccTerm)) memberAtBits (listBitEncoding memTokBits) :=
  Structured.Program.ofEncodedWord (listBitEncoding memTokBits) (encodeAsBits memberAtBits) MemberAt.tokens fun _ => rfl

/-- Running the program `memTokensProgram` on `m` returns `m.tokens`. -/
@[simp] theorem memTokensProgram_run (m : MemberAt) : memTokensProgram.run m = m.tokens := rfl

/-- **The group words of the members read at coordinates** (`memberWords`), input `((ctx, P), ms)`: the decorated
program with its lengths and the node of the values, the group words so far, the members. -/
def memberWordsProgram : Program ((MCtx × List GroupWordNode) × List MemberAt) (List GroupWordNode × List ℕ)
    (prodBitEncoding (prodBitEncoding mCtxB gWB) (listBitEncoding memberAtBits)) gSB :=
  let I := prodBitEncoding (prodBitEncoding mCtxB gWB) (listBitEncoding memberAtBits)
  let init : Program _ (MCtx × (List GroupWordNode × List ℕ)) I MSB :=
    (fstP (projectFirst _ _)).fanout ((sndP (projectFirst _ _)).fanout (constant I LNB []))
  let toks : Program _ (List (ℕ × ℕ × AccTerm)) I (listBitEncoding memTokBits) :=
    (flattenFramedList memTokBits).comp ((mapFramedList memTokensProgram).comp (projectSecond _ _))
  let fin : Program _ (MCtx × (List GroupWordNode × List ℕ)) I MSB := memFoldProgram.comp (init.fanout toks)
  (fstP (sndP fin)).fanout ((reverseFramedList NB).comp (sndP (sndP fin)))

/-- Running the program `memberWordsProgram` on `((((ext, lensOf ext), i), P), ms)` returns
`memberWords ext i P ms`. -/
theorem memberWordsProgram_run (ext : DecoProgram) (i : ℕ) (P : List GroupWordNode) (ms : List MemberAt) :
    memberWordsProgram.run ((((ext, lensOf ext), i), P), ms) = memberWords ext i P ms := by
  have h1 := foldl_memCtx ((ext, lensOf ext), i) (ms.flatMap MemberAt.tokens) (P, [])
  have h2 := foldl_memStep_flatMap ext i ms P []
  simp only [memberWordsProgram, Program.fanout_run, Program.comp_run, fstP_run, sndP_run, projectFirst_run,
    projectSecond_run, constant_run, mapFramedList_run, flattenFramedList_run, reverseFramedList_run,
    memTokensProgram_run]
  have e : (List.map MemberAt.tokens ms).flatten = ms.flatMap MemberAt.tokens := by
    rw [List.flatMap_def]
  show ((List.foldl (fun st tok => (st.1, memStep st.1 st.2 tok)) (((ext, lensOf ext), i), (P, []))
    (List.map MemberAt.tokens ms).flatten).2.1, (List.foldl (fun st tok => (st.1, memStep st.1 st.2 tok))
      (((ext, lensOf ext), i), (P, [])) (List.map MemberAt.tokens ms).flatten).2.2.reverse) = _
  rw [e, h1, h2]
  simp

end SymPlGH.Record.Direct.CutGraph

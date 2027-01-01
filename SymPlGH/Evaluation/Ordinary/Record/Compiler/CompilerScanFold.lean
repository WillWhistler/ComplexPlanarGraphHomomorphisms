module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScanPrograms
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# The scan of the walk as a capped fold

Theorem 17.23: the scan of `compiledGroups` (`scanStep` over the positions of the walk,
from the lines in reversed consumption order) as a capped threaded fold. Its cap is a cubic budget in
the input; the states of the scan fit it by the bounds of `CompilerScanBounds`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Geometry Strand

variable {N : ℕ} {W : Type} (hN : 0 < N) {M : ℕ} (roleCode : CompiledRole N W ≃ Fin M)

/-! ## Sizes -/

/-- The size of a prefix is at most the size of the list. -/
theorem listSize_prefix {α : Type} (enc : BitEncoding α) {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    (listBitEncoding enc).size l₁ ≤ (listBitEncoding enc).size l₂ := by
  obtain ⟨r, rfl⟩ := h
  have := listBitEncoding_size_append enc l₁ r
  have : 2 ≤ (listBitEncoding enc).size r := by rw [listBitEncoding_size, tokenCount_eq]; omega
  omega

/-- The size of a member of a list is at most the size of the list. -/
theorem size_le_listSize_of_mem {α : Type} (enc : BitEncoding α) {x : α} {l : List α} (h : x ∈ l) :
    enc.size x ≤ (listBitEncoding enc).size l :=
  SymPlGH.elementSize_le_listBitEncodingSize enc h

/-- The size of the encoding of `n` is at most `n`. -/
alias natSize_le_self := SymPlGH.Evaluation.Ordinary.TypedRecord.Strand.natSize_le_self

/-- The constant of the scan budget. -/
def scanConst (M : ℕ) : ℕ :=
  1024 * (Finset.univ.sup boolBitEncoding.size + Finset.univ.sup (finBitEncoding M).size + 8)

/-- A polynomial bound used for the scan state size. -/
theorem scan_poly (X Q : ℕ) (hX : 1 ≤ X) (hQ : 1 ≤ Q) :
    2 * X + 1 + (2 * X + 1 + (2 * (2 * (X * (2 * X + Q) + 1)) + 1 + (2 * (2 * ((1 + 3 * X) * (2 * X + Q) + 1)) + 1 +
      2 * (X * (3 * X + 8) * (4 * X + 2 * Q) + 1)))) ≤ 1024 * Q * X ^ 3 := by
  have h1 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
  have h2 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hX (by norm_num)
  have h3 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  have h4 : X ^ 3 ≤ Q * X ^ 3 := Nat.le_mul_of_pos_left _ hQ
  have h5 : Q * X ≤ Q * X ^ 3 := Nat.mul_le_mul_left Q h1
  have h6 : Q * X ^ 2 ≤ Q * X ^ 3 := Nat.mul_le_mul_left Q h2
  have h7 : Q ≤ Q * X ^ 3 := Nat.le_mul_of_pos_right _ h3
  nlinarith

/-- An arithmetic bound used for the scan state size. -/
theorem scanSize_arith (sw stg sl sd si sg m T Kb K : ℕ) (hm : m ≤ sw) (hT : T ≤ stg) (hl : sl ≤ stg)
    (hd : sd ≤ 2 * (m * (2 * sw + 1 + Kb + 1) + 1))
    (hi : si ≤ 2 * ((1 + 3 * m) * (2 * (m + 1) + 1 + Kb + 1) + 1))
    (hg : sg ≤ 2 * (m * (3 * m + 8) * (2 * Kb + 1 + (2 * (T + m) + 1 + K) + 1) + 1)) :
    2 * sw + 1 + (2 * sl + 1 + (2 * sd + 1 + (2 * si + 1 + sg))) ≤
      1024 * (Kb + K + 8) * (2 * sw + 1 + stg + 1) ^ 3 := by
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * sw + 1 + stg + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Kb + K + 8 := ⟨_, rfl⟩
  rw [← hX, ← hQ]
  have hmX : m ≤ X := by omega
  have hd' : sd ≤ 2 * (X * (2 * X + Q) + 1) := by
    refine hd.trans ?_
    have : m * (2 * sw + 1 + Kb + 1) ≤ X * (2 * X + Q) := Nat.mul_le_mul hmX (by omega)
    omega
  have hi' : si ≤ 2 * ((1 + 3 * X) * (2 * X + Q) + 1) := by
    refine hi.trans ?_
    have : (1 + 3 * m) * (2 * (m + 1) + 1 + Kb + 1) ≤ (1 + 3 * X) * (2 * X + Q) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hg' : sg ≤ 2 * (X * (3 * X + 8) * (4 * X + 2 * Q) + 1) := by
    refine hg.trans ?_
    have h1 : m * (3 * m + 8) ≤ X * (3 * X + 8) := Nat.mul_le_mul hmX (by omega)
    have : m * (3 * m + 8) * (2 * Kb + 1 + (2 * (T + m) + 1 + K) + 1) ≤ X * (3 * X + 8) * (4 * X + 2 * Q) :=
      Nat.mul_le_mul h1 (by omega)
    omega
  have := scan_poly X Q (by omega) (by omega)
  omega

/-! ## The size of the states of the scan -/

/-- The first component of the code of an item is its rank. -/
theorem itemCode_fst (it : Item) : (itemCode it).1 = it.rank := by cases it <;> rfl

/-- The position of an encoded group is the position of the group. -/
theorem encodeGroup_pos (g : Group N W) : (encodeGroup roleCode g).2.1 = g.pos := by cases g <;> rfl

/-- The size of a scan state is polynomially bounded. -/
theorem scanStateSize_le (steps : List WalkStep) (target : List (LineLetter N)) (st : ScanState N W) (j : ℕ)
    (h : ScanBnd steps target j st) (hj : j ≤ steps.length) :
    (sstBits N M).size (wctxOf steps, encS roleCode st) ≤
      scanConst M * ((prodBitEncoding wctxBits (wordBits N)).size (wctxOf steps, target) + 1) ^ 3 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h
  set Kb := Finset.univ.sup boolBitEncoding.size
  set K := Finset.univ.sup (finBitEncoding M).size
  set sw := wctxBits.size (wctxOf steps)
  set stg := (wordBits N).size target
  have hsw : steps.length ≤ sw := by
    have := length_le_listSize stepCodeBits steps
    have e : sw = 2 * (listBitEncoding stepCodeBits).size steps + 1 + natsBits.size (walkVertices steps) := by
      simp only [sw, wctxOf, prodBitEncoding_size]
    omega
  have hstep : ∀ k < steps.length, natBitEncoding.size (edgeAt steps k) ≤ sw := by
    intro k hk
    have hm : steps[k] ∈ steps := List.getElem_mem hk
    have h1 := size_le_listSize_of_mem stepCodeBits hm
    have e1 : edgeAt steps k = steps[k].2 := by
      simp [edgeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have e2 : stepCodeBits.size steps[k] = 2 * natBitEncoding.size steps[k].1 + 1 + natBitEncoding.size steps[k].2 :=
      prodBitEncoding_size _ _ _
    have e : sw = 2 * (listBitEncoding stepCodeBits).size steps + 1 + natsBits.size (walkVertices steps) := by
      simp only [sw, wctxOf, prodBitEncoding_size]
    rw [e1]; omega
  have hd : pairsBits.size st.done ≤ 2 * (steps.length * (2 * sw + 1 + Kb + 1) + 1) := by
    have := listSize_le_const (prodBitEncoding natBitEncoding boolBitEncoding) st.done (2 * sw + 1 + Kb) (by
      intro x hx
      obtain ⟨k, hk, hx1⟩ := b3 x hx
      have := hstep k hk
      have := finiteSize_le boolBitEncoding x.2
      rw [prodBitEncoding_size, hx1]
      omega)
    have : st.done.length * (2 * sw + 1 + Kb + 1) ≤ steps.length * (2 * sw + 1 + Kb + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    change pairsBits.size st.done ≤ _ at *
    omega
  have hi : pairsBits.size (st.items.map itemCode) ≤
      2 * ((1 + 3 * steps.length) * (2 * (steps.length + 1) + 1 + Kb + 1) + 1) := by
    have := listSize_le_const (prodBitEncoding natBitEncoding boolBitEncoding) (st.items.map itemCode)
      (2 * (steps.length + 1) + 1 + Kb) (by
        intro x hx
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
        have := b5 it hit
        have := natSize_le_self (itemCode it).1
        have := finiteSize_le boolBitEncoding (itemCode it).2
        rw [prodBitEncoding_size, itemCode_fst]
        rw [itemCode_fst] at *
        omega)
    have : (st.items.map itemCode).length * (2 * (steps.length + 1) + 1 + Kb + 1) ≤
        (1 + 3 * steps.length) * (2 * (steps.length + 1) + 1 + Kb + 1) :=
      Nat.mul_le_mul_right _ (by simp; omega)
    change pairsBits.size _ ≤ _ at *
    omega
  have hg : (codesBits M).size (st.groups.map (encodeGroup roleCode)) ≤
      2 * (steps.length * (3 * steps.length + 8) *
        (2 * Kb + 1 + (2 * (target.length + steps.length) + 1 + K) + 1) + 1) := by
    have := listSize_le_const (groupCodeBits M) (st.groups.map (encodeGroup roleCode))
      (2 * Kb + 1 + (2 * (target.length + steps.length) + 1 + K)) (by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        have := b7 g hg
        have := natSize_le_self (encodeGroup roleCode g).2.1
        have := finiteSize_le boolBitEncoding (encodeGroup roleCode g).1
        have := finiteSize_le (finBitEncoding M) (encodeGroup roleCode g).2.2
        rw [encodeGroup_pos] at *
        simp only [groupCodeBits, prodBitEncoding_size]
        rw [encodeGroup_pos]
        omega)
    have h1 : st.groups.length ≤ steps.length * (3 * steps.length + 8) :=
      b6.trans (Nat.mul_le_mul_right _ hj)
    have : (st.groups.map (encodeGroup roleCode)).length *
        (2 * Kb + 1 + (2 * (target.length + steps.length) + 1 + K) + 1) ≤
        steps.length * (3 * steps.length + 8) * (2 * Kb + 1 + (2 * (target.length + steps.length) + 1 + K) + 1) :=
      Nat.mul_le_mul_right _ (by simpa using h1)
    change (codesBits M).size _ ≤ _ at *
    omega
  have hl : (wordBits N).size st.lines ≤ stg := listSize_prefix (lineBits N) b1
  have hT : target.length ≤ stg := length_le_listSize (lineBits N) target
  have e1 : (sstBits N M).size (wctxOf steps, encS roleCode st) = 2 * sw + 1 + (2 * (wordBits N).size st.lines + 1 +
      (2 * pairsBits.size st.done + 1 + (2 * pairsBits.size (st.items.map itemCode) + 1 +
        (codesBits M).size (st.groups.map (encodeGroup roleCode))))) := by
    simp only [sstBits, scodeBits, encS, prodBitEncoding_size, sw]
  have e2 : (prodBitEncoding wctxBits (wordBits N)).size (wctxOf steps, target) = 2 * sw + 1 + stg :=
    prodBitEncoding_size _ _ _
  rw [e1, e2, scanConst]
  exact scanSize_arith sw stg _ _ _ _ steps.length target.length Kb K hsw hT hl hd hi hg

/-! ## The fold -/

/-- The client of the scan fold. -/
def scanClient : Program ((WCtx × SCode N M) × ℕ) (WCtx × SCode N M)
    (prodBitEncoding (sstBits N M) natBitEncoding) (sstBits N M) :=
  ((projectFirst wctxBits (scodeBits N M)).comp (projectFirst _ _)).fanout (scanStepProgram hN roleCode)

/-- The initial scan state from the lines `target`. -/
def scanInit (target : List (LineLetter N)) : ScanState N W :=
  { lines := target, done := [], items := [Item.centre 0], groups := [] }

/-- Iterating the scan client folds the scan step. -/
theorem scanClient_iterate (steps : List WalkStep) :
    ∀ (consumed : List ℕ) (st : ScanState N W), (∀ k ∈ consumed, k ≤ steps.length) →
      stateAfter (scanClient hN roleCode).run (wctxOf steps, encS roleCode st) consumed =
        (wctxOf steps, encS roleCode (consumed.foldl (scanStep hN steps) st))
  | [], _, _ => rfl
  | k :: ks, st, hk => by
    have h1 : (scanClient hN roleCode).run ((wctxOf steps, encS roleCode st), k) =
        (wctxOf steps, encS roleCode (scanStep hN steps st k)) := by
      simp only [scanClient, Program.fanout_run, Program.comp_run, projectFirst_run]
      rw [scanStepProgram_run hN roleCode steps st k (hk k List.mem_cons_self)]
    simp only [stateAfter, List.foldl_cons] at h1 ⊢
    rw [h1]
    exact scanClient_iterate steps ks _ (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))

/-- **The scan** of the walk from the lines `target`, as a capped fold. -/
def scanFoldProgram : Program (WCtx × List (LineLetter N)) (SCode N M)
    (prodBitEncoding wctxBits (wordBits N)) (scodeBits N M) := by
  let I := prodBitEncoding wctxBits (wordBits N)
  let cap := physicalMonomialBudget I (scanConst M) 3
  let ctx := projectFirst wctxBits (wordBits N)
  let target := projectSecond wctxBits (wordBits N)
  let sc0 : Program _ (SCode N M) I (scodeBits N M) := scMake target (constant I pairsBits [])
    (constant I pairsBits [(1, false)]) (constant I (codesBits M) [])
  let entries := (indicesProgram stepCodeBits).comp
    ((projectFirst (listBitEncoding stepCodeBits) natsBits).comp ctx)
  let folded := (cappedThreadFold (sstBits N M) natBitEncoding (scanClient hN roleCode)
    (([], []), ([], [], [], []))).comp ((cap.fanout (ctx.fanout sc0)).fanout entries)
  exact (projectSecond wctxBits (scodeBits N M)).comp ((projectSecond unaryNatBitEncoding (sstBits N M)).comp folded)

set_option backward.isDefEq.respectTransparency false in
/-- The scan fold program computes the encoded final state of the scan. -/
theorem scanFoldProgram_run (steps : List WalkStep) (target : List (LineLetter N)) :
    (scanFoldProgram hN roleCode).run (wctxOf steps, target) =
      encS roleCode ((List.range steps.length).foldl (scanStep hN steps) (scanInit target)) := by
  have h0 : (target, ([] : List (ℕ × Bool)), [(1, false)], ([] : List (GroupCode M))) =
      encS roleCode (scanInit (W := W) target) := by simp [encS, scanInit, itemCode]
  have fit (consumed remaining : List ℕ) (hs : List.range steps.length = consumed ++ remaining) :
      (sstBits N M).size (stateAfter (scanClient hN roleCode).run (wctxOf steps, encS roleCode (scanInit target))
        consumed) ≤ scanConst M * ((prodBitEncoding wctxBits (wordBits N)).size (wctxOf steps, target) + 1) ^ 3 := by
    have hmem : ∀ k ∈ consumed, k < steps.length := by
      intro k hk
      have : k ∈ List.range steps.length := by rw [hs]; exact List.mem_append_left _ hk
      exact List.mem_range.mp this
    have hlen : consumed.length ≤ steps.length := by
      have := congrArg List.length hs; simp at this; omega
    rw [scanClient_iterate hN roleCode steps consumed _ (fun k hk => (hmem k hk).le)]
    have hb := scan_bnd hN steps consumed (scanInit (W := W) target) 0 (scanBnd_init steps target) (by omega) hmem
    rw [zero_add] at hb
    exact scanStateSize_le roleCode steps target _ _ hb hlen
  simp only [scanFoldProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    physicalMonomialBudget_run, constant_run, scMake_run, indicesProgram_run]
  rw [h0]
  refine (congrArg (fun p => p.2.2)
    (cappedThreadFold_run_of_prefixBound (sstBits N M) natBitEncoding (scanClient hN roleCode) _ _ _ _
      fit)).trans ?_
  change (foldWords (scanClient hN roleCode).run ((wctxOf steps, encS roleCode (scanInit target)),
    List.range steps.length)).2 = _
  rw [foldWords_eq_stateAfter, scanClient_iterate hN roleCode steps _ _ (fun k hk => (List.mem_range.mp hk).le)]

end SymPlGH.Evaluation.Ordinary.TypedRecord

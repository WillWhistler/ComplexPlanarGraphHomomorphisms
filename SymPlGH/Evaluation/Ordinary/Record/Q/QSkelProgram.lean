module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSkelScan
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# The program printing the bit data from a list of layers

Lemma 17.27, Clifford summands (the cost of a complete entry is polynomial). The pass over coded
layers (`scanStep`) is one costed step (`scanStepProgram`). Folded with a source-paid cap (`cappedThreadFold`), it
prints
the bit data `skelOfLayers` (`skelProgram_run`) when the tables of the codes are bounded by a constant `K`: every state
of the pass then has polynomial size (`scanState_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_qSkelProgram := natBitEncoding
abbrev U_qSkelProgram := unaryNatBitEncoding
abbrev NL_qSkelProgram := listBitEncoding natBitEncoding
abbrev QSkelProgram.NLL := listBitEncoding (listBitEncoding natBitEncoding)
open QSkelProgram

/-- Bits of a state of the pass. -/
abbrev scanStateBits : BitEncoding ((ℕ × List (List ℕ)) × List (List ℕ)) := prodBitEncoding (prodBitEncoding N_qSkelProgram NLL) NLL

variable {Oc : Type} (ob : BitEncoding Oc) (inWP : Program Oc ℕ ob N_qSkelProgram) (offsProgram : Program Oc (List (List ℕ)) ob NLL)
  (bitsP : Program Oc ℕ ob N_qSkelProgram)

/-- **One step of the pass, costed.** -/
def scanStepProgram : Program (((ℕ × List (List ℕ)) × List (List ℕ)) × (ℕ × Oc)) ((ℕ × List (List ℕ)) × List (List ℕ))
    (prodBitEncoding scanStateBits (prodBitEncoding N_qSkelProgram ob)) scanStateBits := by
  let E := prodBitEncoding N_qSkelProgram ob
  let x := projectFirst scanStateBits E
  let l := projectSecond scanStateBits E
  let c := (projectFirst N_qSkelProgram NLL).comp ((projectFirst (prodBitEncoding N_qSkelProgram NLL) NLL).comp x)
  let st := (projectSecond N_qSkelProgram NLL).comp ((projectFirst (prodBitEncoding N_qSkelProgram NLL) NLL).comp x)
  let acc := (projectSecond (prodBitEncoding N_qSkelProgram NLL) NLL).comp x
  let slot := (projectFirst N_qSkelProgram ob).comp l
  let o := (projectSecond N_qSkelProgram ob).comp l
  let w := inWP.comp o
  let addC : Program (ℕ × ℕ) ℕ (prodBitEncoding N_qSkelProgram N_qSkelProgram) N_qSkelProgram := add
  let shiftL : Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding N_qSkelProgram NL_qSkelProgram) NL_qSkelProgram := retainedWordRow addC
  let outs := (retainedWordRow shiftL).comp (c.fanout (offsProgram.comp o))
  let ins := (takeFramedList NL_qSkelProgram).comp (w.fanout ((dropVariableFramedList NL_qSkelProgram).comp (slot.fanout st)))
  let st' := (appendFramedList NL_qSkelProgram).comp (((appendFramedList NL_qSkelProgram).comp
    (((takeFramedList NL_qSkelProgram).comp (slot.fanout st)).fanout outs)).fanout
    ((dropVariableFramedList NL_qSkelProgram).comp ((add.comp (slot.fanout w)).fanout st)))
  let emit := (appendFramedList N_qSkelProgram).comp (((flattenFramedList N_qSkelProgram).comp outs).fanout ((flattenFramedList N_qSkelProgram).comp ins))
  let acc' := (appendFramedList NL_qSkelProgram).comp (acc.fanout ((singletonFramedList NL_qSkelProgram).comp emit))
  exact ((add.comp (c.fanout (bitsP.comp o))).fanout st').fanout acc'

/-- The scan step program performs one scan step. -/
theorem scanStepProgram_run (x : (ℕ × List (List ℕ)) × List (List ℕ)) (l : ℕ × Oc) :
    (scanStepProgram ob inWP offsProgram bitsP).run (x, l) = scanStep inWP.run offsProgram.run bitsP.run x l := by
  simp [scanStepProgram, scanStep, add_run]

/-! ## The size of the states of the pass -/

variable {inW : Oc → ℕ} {outOffs : Oc → List (List ℕ)} {outBits : Oc → ℕ}

/-- **The tables of the codes are bounded** by `K`: input strands, output bits, output strands and offsets. -/
structure TablesBounded (inW : Oc → ℕ) (outOffs : Oc → List (List ℕ)) (outBits : Oc → ℕ) (K : ℕ) : Prop where
  inW : ∀ o, inW o ≤ K
  bits : ∀ o, outBits o ≤ K
  len : ∀ o, (outOffs o).length ≤ K
  inner : ∀ o, ∀ l ∈ outOffs o, l.length ≤ K ∧ ∀ y ∈ l, y < outBits o

/-- The invariant of the pass after `k` layers. -/
def ScanInv (K k : ℕ) (x : (ℕ × List (List ℕ)) × List (List ℕ)) : Prop :=
  x.1.1 ≤ 1 + K * k ∧ x.1.2.length ≤ K * k ∧ (∀ l ∈ x.1.2, l.length ≤ K ∧ ∀ y ∈ l, y < x.1.1) ∧
    x.2.length = k ∧ ∀ l ∈ x.2, l.length ≤ 2 * K * K ∧ ∀ y ∈ l, y < x.1.1

/-- Flattening a list of lists of length at most `K` gives a list of length at most `length * K`. -/
theorem length_flatten_le (K : ℕ) : ∀ L : List (List ℕ), (∀ l ∈ L, l.length ≤ K) → L.flatten.length ≤ L.length * K
  | [], _ => by simp
  | l :: L, h => by
    have h1 := h l List.mem_cons_self
    have h2 := length_flatten_le K L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    nlinarith

/-- The scan invariant is preserved by one step. -/
theorem scanInv_step {K : ℕ} (hB : TablesBounded inW outOffs outBits K) {k : ℕ}
    {x : (ℕ × List (List ℕ)) × List (List ℕ)} (h : ScanInv K k x) (l : ℕ × Oc) :
    ScanInv K (k + 1) (scanStep inW outOffs outBits x l) := by
  obtain ⟨⟨c, st⟩, acc⟩ := x
  obtain ⟨p, o⟩ := l
  obtain ⟨hc, hst, hmem, hacc, haccm⟩ := h
  simp only at hc hst hmem hacc haccm
  have hw := hB.inW o
  have hb := hB.bits o
  have hlen := hB.len o
  have houts : ∀ l ∈ (outOffs o).map (List.map (c + ·)), l.length ≤ K ∧ ∀ y ∈ l, y < c + outBits o := by
    intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2⟩ := hB.inner o l₀ hl₀
    refine ⟨by simpa using h1, fun y hy => ?_⟩
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.1 hy
    have := h2 y₀ hy₀
    omega
  have hins : ∀ l ∈ (st.drop p).take (inW o), l.length ≤ K ∧ ∀ y ∈ l, y < c + outBits o := by
    intro l hl
    obtain ⟨h1, h2⟩ := hmem l (List.mem_of_mem_drop (List.mem_of_mem_take hl))
    exact ⟨h1, fun y hy => by have := h2 y hy; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show c + outBits o ≤ 1 + K * (k + 1)
    rw [Nat.mul_succ]
    omega
  · show (st.take p ++ (outOffs o).map (List.map (c + ·)) ++ st.drop (p + inW o)).length ≤ K * (k + 1)
    simp only [List.length_append, List.length_take, List.length_map, List.length_drop, Nat.mul_succ]
    omega
  · intro l hl
    show l.length ≤ K ∧ ∀ y ∈ l, y < c + outBits o
    rcases List.mem_append.1 hl with hl | hl
    · rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨h1, h2⟩ := hmem l (List.mem_of_mem_take hl)
        exact ⟨h1, fun y hy => by have := h2 y hy; omega⟩
      · exact houts l hl
    · obtain ⟨h1, h2⟩ := hmem l (List.mem_of_mem_drop hl)
      exact ⟨h1, fun y hy => by have := h2 y hy; omega⟩
  · show (acc ++ _).length = k + 1
    simp [hacc]
  · intro l hl
    show l.length ≤ 2 * K * K ∧ ∀ y ∈ l, y < c + outBits o
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨h1, h2⟩ := haccm l hl
      exact ⟨h1, fun y hy => by have := h2 y hy; omega⟩
    · rw [List.mem_singleton] at hl
      subst hl
      refine ⟨?_, fun y hy => ?_⟩
      · have e1 := length_flatten_le K _ fun l hl => (houts l hl).1
        have e2 := length_flatten_le K _ fun l hl => (hins l hl).1
        simp only [List.length_append, List.length_map, List.length_take] at e1 e2 ⊢
        have e3 : min (inW o) (st.drop p).length ≤ K := le_trans (min_le_left _ _) hw
        nlinarith
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨l, hl, hyl⟩ := List.mem_flatten.1 hy
          exact (houts l hl).2 y hyl
        · obtain ⟨l, hl, hyl⟩ := List.mem_flatten.1 hy
          exact (hins l hl).2 y hyl

/-- The scan invariant holds after any consumed layers. -/
theorem scanInv_stateAfter {K : ℕ} (hB : TablesBounded inW outOffs outBits K) :
    ∀ (consumed : List (ℕ × Oc)) (k : ℕ) (x : (ℕ × List (List ℕ)) × List (List ℕ)), ScanInv K k x →
      ScanInv K (k + consumed.length) (consumed.foldl (scanStep inW outOffs outBits) x)
  | [], k, x, h => by simpa using h
  | l :: L, k, x, h => by
    rw [List.foldl_cons, List.length_cons, show k + (L.length + 1) = (k + 1) + L.length by omega]
    exact scanInv_stateAfter hB L (k + 1) _ (scanInv_step hB h l)

/-- The size of the encoding of `y` is at most `y`. -/
theorem natBitEncoding_size_le_self (y : ℕ) : natBitEncoding.size y ≤ y := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self)

/-- A size bound for a list from bounds on its length and on its entries. -/
theorem listSize_le {α : Type} (enc : BitEncoding α) (l : List α) (a b : ℕ) (hl : l.length ≤ a)
    (hb : ∀ v ∈ l, enc.size v ≤ b) : (listBitEncoding enc).size l ≤ 2 * (a * (b + 1) + 1) := by
  rw [listBitEncoding_size]
  have := listEncodingTokenCount_le enc l b hb
  nlinarith

/-- **The states of the pass have polynomial size** in the number of layers. -/
theorem scanState_size_le (K k n : ℕ) (hkn : k ≤ n) (x : (ℕ × List (List ℕ)) × List (List ℕ))
    (h : ScanInv K k x) : scanStateBits.size x ≤ 64 * (K + 1) ^ 3 * (n + 1) ^ 2 := by
  obtain ⟨⟨c, st⟩, acc⟩ := x
  obtain ⟨hc, hst, hmem, hacc, haccm⟩ := h
  simp only at hc hst hmem hacc haccm
  set M := 1 + K * k with hM
  have hid : ∀ y, y < c → natBitEncoding.size y ≤ M := fun y hy =>
    (natBitEncoding_size_le_self y).trans (by omega)
  have hsc : natBitEncoding.size c ≤ M := (natBitEncoding_size_le_self c).trans hc
  have hinner : ∀ l ∈ st, NL_qSkelProgram.size l ≤ 2 * (K * (M + 1) + 1) := fun l hl =>
    listSize_le _ l K M (hmem l hl).1 fun y hy => hid y ((hmem l hl).2 y hy)
  have hst' : NLL.size st ≤ 2 * (K * k * (2 * (K * (M + 1) + 1) + 1) + 1) :=
    listSize_le _ st (K * k) _ hst hinner
  have hinner' : ∀ l ∈ acc, NL_qSkelProgram.size l ≤ 2 * (2 * K * K * (M + 1) + 1) := fun l hl =>
    listSize_le _ l (2 * K * K) M (haccm l hl).1 fun y hy => hid y ((haccm l hl).2 y hy)
  have hacc' : NLL.size acc ≤ 2 * (k * (2 * (2 * K * K * (M + 1) + 1) + 1) + 1) :=
    listSize_le _ acc k _ hacc.le hinner'
  have hsize : scanStateBits.size ((c, st), acc) =
      2 * (2 * natBitEncoding.size c + 1 + NLL.size st) + 1 + NLL.size acc := by
    simp only [scanStateBits, prodBitEncoding_size]
  rw [hsize]
  have hMn : M ≤ (K + 1) * (n + 1) := by
    rw [hM]
    nlinarith
  have hk : k ≤ n + 1 := by omega
  have hK : K ≤ K + 1 := by omega
  have e1 : K * k ≤ (K + 1) * (n + 1) := by nlinarith
  have hP : 1 ≤ (K + 1) * (n + 1) := by nlinarith
  nlinarith [Nat.mul_le_mul e1 (Nat.mul_le_mul hK (Nat.succ_le_succ hMn)),
    Nat.mul_le_mul hk (Nat.mul_le_mul (Nat.mul_le_mul hK hK) (Nat.succ_le_succ hMn)),
    Nat.mul_le_mul hP hP]

/-! ## The program -/

variable (K : ℕ)

/-- The pass over coded layers folded with the cap `64 (K + 1)^3 (|input| + 1)^2`. -/
def skelFold : Program (List (ℕ × Oc)) ((ℕ × List (List ℕ)) × List (List ℕ)) (listBitEncoding (prodBitEncoding N_qSkelProgram ob))
    scanStateBits := by
  let I := listBitEncoding (prodBitEncoding N_qSkelProgram ob)
  let cap := physicalMonomialBudget I (64 * (K + 1) ^ 3) 2
  let init := constant I scanStateBits (((1 : ℕ), ([] : List (List ℕ))), ([] : List (List ℕ)))
  let folded := (cappedThreadFold scanStateBits (prodBitEncoding N_qSkelProgram ob) (scanStepProgram ob inWP offsProgram bitsP)
    (((1 : ℕ), ([] : List (List ℕ))), ([] : List (List ℕ)))).comp ((cap.fanout init).fanout (Program.identity I))
  exact (projectSecond U_qSkelProgram scanStateBits).comp folded

/-- **The program printing the bit data from coded layers** (Lemma 17.27, Clifford summands): the folded pass, then
the width in unary and the codes with the recorded port variables. -/
def skelProgram : Program (List (ℕ × Oc)) (QSkel Oc) (listBitEncoding (prodBitEncoding N_qSkelProgram ob)) (qSkelBits ob) := by
  let I := listBitEncoding (prodBitEncoding N_qSkelProgram ob)
  let cap := physicalMonomialBudget I (64 * (K + 1) ^ 3) 2
  let r := skelFold ob inWP offsProgram bitsP K
  let c := (projectFirst N_qSkelProgram NLL).comp ((projectFirst (prodBitEncoding N_qSkelProgram NLL) NLL).comp r)
  let acc := (projectSecond (prodBitEncoding N_qSkelProgram NLL) NLL).comp r
  let width := boundedBinaryToUnary.comp (c.fanout cap)
  let codes := mapFramedList (projectSecond N_qSkelProgram ob)
  exact width.fanout ((zipFramedListsWithDefault ob NL_qSkelProgram []).comp (codes.fanout acc))

/-- The state after the scan step program folds the scan step. -/
theorem stateAfter_scanStepProgram (x : (ℕ × List (List ℕ)) × List (List ℕ)) (consumed : List (ℕ × Oc)) :
    stateAfter (scanStepProgram ob inWP offsProgram bitsP).run x consumed =
      consumed.foldl (scanStep inWP.run offsProgram.run bitsP.run) x := by
  unfold stateAfter
  simp only [scanStepProgram_run]

/-- The scan invariant holds initially. -/
theorem scanInv_init : ScanInv K 0 (((1 : ℕ), ([] : List (List ℕ))), ([] : List (List ℕ))) := by
  simp [ScanInv]

set_option backward.isDefEq.respectTransparency false in
/-- The skeleton fold program computes the skeleton. -/
theorem skelFold_run (hB : TablesBounded inWP.run offsProgram.run bitsP.run K) (Ls : List (ℕ × Oc)) :
    (skelFold ob inWP offsProgram bitsP K).run Ls = Ls.foldl (scanStep inWP.run offsProgram.run bitsP.run) ((1, []), []) := by
  set I := listBitEncoding (prodBitEncoding N_qSkelProgram ob)
  have hlen : Ls.length ≤ I.size Ls := length_le_listBitEncodingSize _ Ls
  have fit : ∀ consumed remaining, Ls = consumed ++ remaining →
      scanStateBits.size (stateAfter (scanStepProgram ob inWP offsProgram bitsP).run
        (((1 : ℕ), ([] : List (List ℕ))), ([] : List (List ℕ))) consumed) ≤
          64 * (K + 1) ^ 3 * (I.size Ls + 1) ^ 2 := by
    intro consumed remaining hsplit
    rw [stateAfter_scanStepProgram]
    have hinv := scanInv_stateAfter hB consumed 0 _ (scanInv_init K)
    rw [Nat.zero_add] at hinv
    have : consumed.length ≤ I.size Ls := by
      have : consumed.length ≤ Ls.length := by rw [hsplit]; simp
      omega
    exact scanState_size_le K _ _ this _ hinv
  have hfold := cappedThreadFold_run_of_prefixBound scanStateBits (prodBitEncoding N_qSkelProgram ob)
    (scanStepProgram ob inWP offsProgram bitsP) (((1 : ℕ), ([] : List (List ℕ))), ([] : List (List ℕ)))
    (((1 : ℕ), ([] : List (List ℕ))), ([] : List (List ℕ))) _ Ls fit
  rw [foldWords_eq_stateAfter, stateAfter_scanStepProgram] at hfold
  unfold skelFold
  simp only [Program.comp_run, Program.fanout_run, physicalMonomialBudget_run, constant_run, Program.identity_run]
  rw [hfold]
  rfl

/-- **The program prints the bit data `skelOfLayers`** when the tables of the codes are bounded. -/
theorem skelProgram_run (hB : TablesBounded inWP.run offsProgram.run bitsP.run K) (Ls : List (ℕ × Oc)) :
    (skelProgram ob inWP offsProgram bitsP K).run Ls = skelOfLayers inWP.run offsProgram.run bitsP.run Ls := by
  set I := listBitEncoding (prodBitEncoding N_qSkelProgram ob)
  have hlen : Ls.length ≤ I.size Ls := length_le_listBitEncodingSize _ Ls
  have hinv := scanInv_stateAfter hB Ls 0 _ (scanInv_init K)
  rw [Nat.zero_add] at hinv
  obtain ⟨hc, -, -, hacc, -⟩ := hinv
  have hcle : (Ls.foldl (scanStep inWP.run offsProgram.run bitsP.run) (((1 : ℕ), []), [])).1.1 ≤
      64 * (K + 1) ^ 3 * (I.size Ls + 1) ^ 2 := by
    refine hc.trans ?_
    have h1 : K ≤ (K + 1) ^ 3 := le_trans (Nat.le_succ K) (Nat.le_self_pow (by norm_num) _)
    have h2 : Ls.length ≤ (I.size Ls + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : 1 ≤ (K + 1) ^ 3 * (I.size Ls + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 64 * (K + 1) ^ 3 * (I.size Ls + 1) ^ 2 = 64 * ((K + 1) ^ 3 * (I.size Ls + 1) ^ 2) := by ring
    omega
  simp only [skelProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    physicalMonomialBudget_run, mapFramedList_run, skelFold_run ob inWP offsProgram bitsP K hB, skelOfLayers]
  rw [boundedBinaryToUnary_run_of_le _ _ hcle, zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _
    (by simp [hacc])]
  rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

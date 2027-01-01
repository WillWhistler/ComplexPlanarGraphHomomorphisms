module

public import SymPlGH.Paper.RealHadamard.PairingProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Ranks of the fixed points in polynomial time

Structured programs for `rankCode` and `unrankCode`: the shore classes as a threaded fold over
the edges, the radices and digits as maps, the mixed radix value as a fold over the reversed
list, the decoding as a fold over the radices, and the backward reading of the indices as a
fold over the reversed coded steps.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement SymPlGH.Paper.Example

noncomputable section

abbrev PairingRankProgram.N := natBitEncoding
open PairingRankProgram
abbrev B_pairingRankProgram := boolBitEncoding
abbrev PairingRankProgram.L {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev PairingRankProgram.P {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev PairingRankProgram.S := stepCodeEncoding
abbrev PairingRankProgram.EL := L (P N N)
abbrev PairingRankProgram.CE := colourCodeEncoding
abbrev LE_pairingRankProgram := L (P N B_pairingRankProgram)
abbrev PairingRankProgram.XE := P unaryNatBitEncoding EL

abbrev PairingRankProgram.fstQ {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I α IE A := (projectFirst A Bt).comp p

abbrev PairingRankProgram.sndQ {I α β : Type} {IE : BitEncoding I} {A : BitEncoding α} {Bt : BitEncoding β}
    (p : Program I (α × β) IE (P A Bt)) : Program I β IE Bt := (projectSecond A Bt).comp p

variable {q : ℕ}

section Combinators

variable {I : Type} {IE : BitEncoding I}

def bXor (a b : Program I Bool IE B_pairingRankProgram) : Program I Bool IE B_pairingRankProgram :=
  (ofFiniteDomain (P B_pairingRankProgram B_pairingRankProgram) B_pairingRankProgram fun p : Bool × Bool => xor p.1 p.2).comp (a.fanout b)

def PairingRankProgram.nEq (a b : Program I ℕ IE N) : Program I Bool IE B_pairingRankProgram := equal.comp (a.fanout b)

end Combinators

/-! ### Threaded folds with list states -/

theorem list_size_le_of {α : Type} (E : BitEncoding α) (l : List α) {len bound : ℕ}
    (hlen : l.length ≤ len) (h : ∀ a ∈ l, E.size a ≤ bound) :
    (listBitEncoding E).size l ≤ 2 * (len * (bound + 1) + 1) := by
  have := listBitEncoding_size_le E l bound h
  have : l.length * (bound + 1) ≤ len * (bound + 1) := Nat.mul_le_mul_right _ hlen
  omega

/-! ### Shore classes -/

/-- One relabelled entry of the shore classes. -/
def shoreEntryFn (p : (ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) : ℕ × Bool :=
  if p.1.1 = p.2.2.1 then (p.2.1.1, xor p.1.2 (xor p.2.2.2 (xor p.2.1.2 true))) else p.1

/-- `shoreEntryFn` as a program. -/
def shoreEntryProgram :
    Program ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))) (ℕ × Bool) (P (P N B_pairingRankProgram) (P (P N B_pairingRankProgram) (P N B_pairingRankProgram)))
      (P N B_pairingRankProgram) := by
  let IE := P (P N B_pairingRankProgram) (P (P N B_pairingRankProgram) (P N B_pairingRankProgram))
  let l : Program _ (ℕ × Bool) IE (P N B_pairingRankProgram) := projectFirst _ _
  let lx := fstQ (projectSecond (P N B_pairingRankProgram) (P (P N B_pairingRankProgram) (P N B_pairingRankProgram)))
  let ly := sndQ (projectSecond (P N B_pairingRankProgram) (P (P N B_pairingRankProgram) (P N B_pairingRankProgram)))
  let new : Program _ (ℕ × Bool) IE (P N B_pairingRankProgram) :=
    (fstQ lx).fanout (bXor (sndQ l) (bXor (sndQ ly) (bXor (sndQ lx) (constant IE B_pairingRankProgram true))))
  exact ((selectByBool (P N B_pairingRankProgram)).comp ((nEq (fstQ l) (fstQ ly)).fanout (new.fanout l))).transport
    shoreEntryFn (by
      rintro ⟨⟨r, b⟩, ⟨rx, bx⟩, ry, by'⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run,
        constant_run, selectByBool_run, ofFiniteDomain_run, equal_run, nEq, bXor, shoreEntryFn]
      by_cases h : r = ry <;> simp [h])

/-- One edge of the shore classes, as a function of the state and the edge. -/
def shoreStepFn (p : List (ℕ × Bool) × (ℕ × ℕ)) : List (ℕ × Bool) := shoreStepC p.1 p.2

/-- `shoreStepFn` as a program. -/
def shoreStepProgram : Program (List (ℕ × Bool) × (ℕ × ℕ)) (List (ℕ × Bool)) (P LE_pairingRankProgram (P N N)) LE_pairingRankProgram := by
  let IE := P LE_pairingRankProgram (P N N)
  let st : Program _ (List (ℕ × Bool)) IE LE_pairingRankProgram := projectFirst _ _
  let e : Program _ (ℕ × ℕ) IE (P N N) := projectSecond _ _
  let lx := (selectFramedListGetD (P N B_pairingRankProgram) (0, false)).comp ((fstQ e).fanout st)
  let ly := (selectFramedListGetD (P N B_pairingRankProgram) (0, false)).comp ((sndQ e).fanout st)
  let mapped := (mapFramedList shoreEntryProgram).comp
    ((attachRetainedToFramedList (P N B_pairingRankProgram) (P (P N B_pairingRankProgram) (P N B_pairingRankProgram))).comp (st.fanout (lx.fanout ly)))
  exact ((selectByBool LE_pairingRankProgram).comp ((nEq (fstQ lx) (fstQ ly)).fanout (st.fanout mapped))).transport
    shoreStepFn (by
      rintro ⟨st, x, y⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run,
        selectByBool_run, selectFramedListGetD_run, mapFramedList_run,
        attachRetainedToFramedList_run, List.map_map, shoreStepFn, shoreStepC, labelAt,
        List.getD_eq_getElem?_getD]
      split_ifs <;> simp_all [Function.comp_def, shoreEntryProgram, shoreEntryFn, nEq, bXor])

theorem shoreStep_inv (initial : List (ℕ × Bool)) :
    ∀ consumed : List (ℕ × ℕ),
      (stateAfter shoreStepFn initial consumed).length = initial.length ∧
      ∀ l ∈ stateAfter shoreStepFn initial consumed, l.1 = 0 ∨ ∃ l₀ ∈ initial, l.1 = l₀.1 := by
  intro consumed
  induction consumed using List.reverseRecOn with
  | nil => exact ⟨rfl, fun l hl => Or.inr ⟨l, hl, rfl⟩⟩
  | append_singleton used e ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [stateAfter_append_singleton]
    set st := stateAfter shoreStepFn initial used
    have hlab : ∀ k, (labelAt st k).1 = 0 ∨ ∃ l₀ ∈ initial, (labelAt st k).1 = l₀.1 := by
      intro k
      unfold labelAt
      rw [List.getD_eq_getElem?_getD]
      cases hk : st[k]? with
      | none => left; rfl
      | some l => exact h2 l (List.mem_of_getElem? hk)
    unfold shoreStepFn shoreStepC
    split_ifs
    · exact ⟨h1, h2⟩
    · refine ⟨by simp [h1], fun l hl => ?_⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      split_ifs
      · exact hlab e.1
      · exact h2 l' hl'

theorem shoreStep_prefixBound :
    IntermediateStateSizeBound LE_pairingRankProgram (P N N) shoreStepFn (monomialMajorant 16 2) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval]
  obtain ⟨h1, h2⟩ := shoreStep_inv initial consumed
  have hinit : (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)).size initial ≤
      (inputEncoding LE_pairingRankProgram (P N N)).size (initial, entries) :=
    prod_size_fst _ _ (initial, entries)
  generalize (inputEncoding LE_pairingRankProgram (P N N)).size (initial, entries) = X at hinit ⊢
  have hel : ∀ l ∈ stateAfter shoreStepFn initial consumed,
      (prodBitEncoding natBitEncoding boolBitEncoding).size l ≤ 2 * X + 2 := by
    intro l hl
    rw [prodBitEncoding_size, boolBitEncoding_size]
    rcases h2 l hl with h | ⟨l₀, hl₀, h⟩
    · rw [h, natBitEncoding_size_eq_natSize, Nat.size_zero]; omega
    · have := (prod_size_fst natBitEncoding boolBitEncoding l₀).trans
        (elementSize_le_listBitEncodingSize (prodBitEncoding natBitEncoding boolBitEncoding) hl₀)
      rw [h]; omega
  have hlen : (stateAfter shoreStepFn initial consumed).length ≤ X := by
    rw [h1]; exact (length_le_listBitEncodingSize _ _).trans hinit
  have := list_size_le_of (prodBitEncoding natBitEncoding boolBitEncoding) _ hlen hel
  change (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)).size _ ≤ _
  nlinarith

/-- **The shore classes of a graph code as a program.** -/
def shoreLabelsProgram : Program (ℕ × List (ℕ × ℕ)) (List (ℕ × Bool)) XE LE_pairingRankProgram := by
  let rn := unaryRange.comp (projectFirst unaryNatBitEncoding EL)
  let edges : Program _ (List (ℕ × ℕ)) XE EL := projectSecond _ _
  let init := (mapFramedList ((Program.identity N).fanout (constant N B_pairingRankProgram false))).comp rn
  exact ((threadedListFold LE_pairingRankProgram (P N N) shoreStepProgram 16 2 shoreStep_prefixBound).comp
    (init.fanout edges)).transport (fun p => shoreLabelsCode p.1 p.2) (by
      rintro ⟨n, edges⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run,
        mapFramedList_run, unaryRange_run, shoreLabelsCode]
      rfl)

@[simp] theorem shoreLabelsProgram_run (n : ℕ) (edges : List (ℕ × ℕ)) :
    shoreLabelsProgram.run (n, edges) = shoreLabelsCode n edges := rfl

/-! ### Reversal -/

/-- Reverse a list by a fold. -/
def revStepFn {α : Type} (p : List α × α) : List α := p.2 :: p.1

/-- `revStepFn` as a program. -/
def revStepProgram {α : Type} (E : BitEncoding α) : Program (List α × α) (List α) (P (L E) E)
    (L E) :=
  (consFramedList E).comp ((projectSecond (L E) E).fanout (projectFirst (L E) E))

theorem revStep_state {α : Type} (initial : List α) (consumed : List α) :
    stateAfter revStepFn initial consumed = consumed.reverse ++ initial := by
  induction consumed using List.reverseRecOn with
  | nil => rfl
  | append_singleton used a ih => rw [stateAfter_append_singleton, ih]; simp [revStepFn]

theorem revStep_prefixBound {α : Type} (E : BitEncoding α) :
    IntermediateStateSizeBound (L E) E revStepFn (monomialMajorant 8 2) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval]
  rw [revStep_state]
  have hinit : (listBitEncoding E).size initial ≤ (inputEncoding (L E) E).size (initial, entries) :=
    prod_size_fst _ _ (initial, entries)
  have hcons : consumed.length ≤ (inputEncoding (L E) E).size (initial, entries) := by
    have := entriesLength_le_inputSize (L E) E initial entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hel : ∀ a ∈ consumed.reverse, E.size a ≤ (inputEncoding (L E) E).size
      (initial, entries) := by
    intro a ha
    have hae : a ∈ entries := by rw [hsplit]; exact List.mem_append_left _ (List.mem_reverse.mp ha)
    exact entrySize_le_inputSize (L E) E initial hae
  generalize (inputEncoding (L E) E).size (initial, entries) = X at hinit hcons hel ⊢
  have hrev := list_size_le_of E _ (by simpa using hcons) hel
  have := listBitEncoding_size_append E consumed.reverse initial
  change (listBitEncoding E).size _ ≤ _
  nlinarith

/-- List reversal as a program. -/
def reverseProgram {α : Type} (E : BitEncoding α) : Program (List α) (List α) (L E) (L E) :=
  ((threadedListFold (L E) E (revStepProgram E) 8 2 (revStep_prefixBound E)).comp
    ((constant (L E) (L E) []).fanout (Program.identity (L E)))).transport List.reverse (by
      intro l
      have h := revStep_state ([] : List α) l
      simp only [stateAfter, List.append_nil] at h
      exact h)

@[simp] theorem reverseProgram_run {α : Type} (E : BitEncoding α) (l : List α) :
    (reverseProgram E).run l = l.reverse := rfl

/-! ### Mixed radix -/

theorem mixedValue_eq_foldl (l : List (ℕ × ℕ)) :
    mixedValue l = l.reverse.foldl (fun acc p => p.2 + p.1 * acc) 0 := by
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons p l ih => simp [mixedValue, ih]

/-- One digit of the mixed radix value. -/
def valueStepFn (p : ℕ × (ℕ × ℕ)) : ℕ := p.2.2 + p.2.1 * p.1

/-- `valueStepFn` as a program. -/
def valueStepProgram : Program (ℕ × (ℕ × ℕ)) ℕ (P N (P N N)) N :=
  add.comp ((sndQ (projectSecond N (P N N))).fanout
    (multiplication.comp ((fstQ (projectSecond N (P N N))).fanout (projectFirst N (P N N)))))

theorem valueStep_size (initial : ℕ) :
    ∀ consumed : List (ℕ × ℕ), natBitEncoding.size (stateAfter valueStepFn initial consumed) ≤
      natBitEncoding.size initial +
        (consumed.map fun p => natBitEncoding.size p.1 + natBitEncoding.size p.2 + 1).sum := by
  intro consumed
  induction consumed using List.reverseRecOn with
  | nil => simp
  | append_singleton used p ih =>
    rw [stateAfter_append_singleton]
    have h1 := natBitEncoding_size_add_le p.2 (p.1 * stateAfter valueStepFn initial used)
    have h2 := natBitEncoding_size_mul_le p.1 (stateAfter valueStepFn initial used)
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, valueStepFn]
    omega

theorem valueStep_prefixBound :
    IntermediateStateSizeBound N (P N N) valueStepFn (monomialMajorant 4 2) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval]
  have hinit : natBitEncoding.size initial ≤ (inputEncoding N (P N N)).size (initial, entries) :=
    prod_size_fst _ _ (initial, entries)
  have hcons : consumed.length ≤ (inputEncoding N (P N N)).size (initial, entries) := by
    have := entriesLength_le_inputSize N (P N N) initial entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hel : ∀ x ∈ consumed.map (fun p => natBitEncoding.size p.1 + natBitEncoding.size p.2 + 1),
      x ≤ (inputEncoding N (P N N)).size (initial, entries) + 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hpe : p ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hp
    have h1 := entrySize_le_inputSize N (P N N) initial hpe
    have h2 : (prodBitEncoding natBitEncoding natBitEncoding).size p =
        2 * natBitEncoding.size p.1 + 1 + natBitEncoding.size p.2 := prodBitEncoding_size _ _ p
    change (prodBitEncoding natBitEncoding natBitEncoding).size p ≤ _ at h1
    omega
  have hst := valueStep_size initial consumed
  generalize (inputEncoding N (P N N)).size (initial, entries) = X at hinit hcons hel ⊢
  have hsum := List.sum_le_length_nsmul _ _ hel
  simp only [List.length_map, smul_eq_mul] at hsum
  change natBitEncoding.size _ ≤ _
  have : consumed.length * (X + 1) ≤ X * (X + 1) := Nat.mul_le_mul_right _ hcons
  nlinarith

/-- The mixed radix value as a program. -/
def mixedValueProgram : Program (List (ℕ × ℕ)) ℕ (L (P N N)) N :=
  ((threadedListFold N (P N N) valueStepProgram 4 2 valueStep_prefixBound).comp
    ((constant (L (P N N)) N 0).fanout (reverseProgram (P N N)))).transport mixedValue (by
      intro l
      rw [mixedValue_eq_foldl]
      rfl)

@[simp] theorem mixedValueProgram_run (l : List (ℕ × ℕ)) : mixedValueProgram.run l = mixedValue l :=
  rfl

/-- One digit of the decoding. -/
def decodeStepFn (p : (ℕ × List ℕ) × ℕ) : ℕ × List ℕ := (p.1.1 / p.2, p.1.2 ++ [p.1.1 % p.2])

/-- `decodeStepFn` as a program. -/
def decodeStepProgram : Program ((ℕ × List ℕ) × ℕ) (ℕ × List ℕ) (P (P N (L N)) N) (P N (L N)) := by
  let IE := P (P N (L N)) N
  let m := fstQ (projectFirst (P N (L N)) N)
  let ds := sndQ (projectFirst (P N (L N)) N)
  let r : Program _ ℕ IE N := projectSecond _ _
  let qr := naturalDivMod.comp (m.fanout r)
  exact (fstQ qr).fanout ((appendFramedList N).comp
      (ds.fanout ((singletonFramedList N).comp (sndQ qr))))

theorem decode_foldl (rs : List ℕ) :
    ∀ (M : ℕ) (acc : List ℕ), (rs.foldl (fun st r => decodeStepFn (st, r)) (M, acc)).2 =
      acc ++ mixedDecode rs M := by
  induction rs with
  | nil => intro M acc; simp [mixedDecode]
  | cons r rs ih =>
    intro M acc
    rw [List.foldl_cons, show decodeStepFn ((M, acc), r) = (M / r, acc ++ [M % r]) from rfl, ih]
    simp [mixedDecode]

theorem decodeStep_inv (initial : ℕ × List ℕ) :
    ∀ consumed : List ℕ,
      (stateAfter decodeStepFn initial consumed).1 ≤ initial.1 ∧
      (stateAfter decodeStepFn initial consumed).2.length = initial.2.length + consumed.length ∧
      ∀ d ∈ (stateAfter decodeStepFn initial consumed).2, d ∈ initial.2 ∨ d ≤ initial.1 := by
  intro consumed
  induction consumed using List.reverseRecOn with
  | nil => exact ⟨le_rfl, by simp, fun d hd => Or.inl hd⟩
  | append_singleton used r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [stateAfter_append_singleton]
    refine ⟨(Nat.div_le_self _ _).trans h1, by simp [decodeStepFn, h2, Nat.add_assoc],
        fun d hd => ?_⟩
    simp only [decodeStepFn, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact h3 d hd
    · exact Or.inr ((Nat.mod_le _ _).trans h1)

theorem decodeStep_prefixBound :
    IntermediateStateSizeBound (P N (L N)) N decodeStepFn (monomialMajorant 16 2) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval]
  obtain ⟨h1, h2, h3⟩ := decodeStep_inv initial consumed
  have hinit : (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)).size initial ≤
      (inputEncoding (P N (L N)) N).size (initial, entries) := prod_size_fst _ _ (initial, entries)
  have hi : (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)).size initial =
      2 * natBitEncoding.size initial.1 + 1 + (listBitEncoding natBitEncoding).size initial.2 :=
    prodBitEncoding_size _ _ _
  have hcons : consumed.length ≤ (inputEncoding (P N (L N)) N).size (initial, entries) := by
    have := entriesLength_le_inputSize (P N (L N)) N initial entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  generalize (inputEncoding (P N (L N)) N).size (initial, entries) = X at hinit hcons ⊢
  have hm : natBitEncoding.size (stateAfter decodeStepFn initial consumed).1 ≤ X := by
    have := natBitEncoding_size_mono h1
    omega
  have hl0 := length_le_listBitEncodingSize natBitEncoding initial.2
  have hds : (listBitEncoding natBitEncoding).size (stateAfter decodeStepFn initial consumed).2 ≤
      2 * ((X + X) * (X + 1) + 1) := by
    refine list_size_le_of natBitEncoding _ (by rw [h2]; omega) fun d hd => ?_
    rcases h3 d hd with hd | hd
    · have := elementSize_le_listBitEncodingSize natBitEncoding hd
      omega
    · have := natBitEncoding_size_mono hd
      omega
  have hst : (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)).size
      (stateAfter decodeStepFn initial consumed) = 2 * natBitEncoding.size
        (stateAfter decodeStepFn initial consumed).1 + 1 +
        (listBitEncoding natBitEncoding).size (stateAfter decodeStepFn initial consumed).2 :=
    prodBitEncoding_size _ _ _
  change (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)).size _ ≤ _
  rw [hst]
  nlinarith

/-- The mixed radix digits as a program, on the radices and the natural. -/
def mixedDecodeProgram : Program (List ℕ × ℕ) (List ℕ) (P (L N) N) (L N) := by
  let IE := P (L N) N
  let rs : Program _ (List ℕ) IE (L N) := projectFirst _ _
  let m : Program _ ℕ IE N := projectSecond _ _
  exact (sndQ ((threadedListFold (P N (L N)) N decodeStepProgram 16 2 decodeStep_prefixBound).comp
    ((m.fanout (constant IE (L N) [])).fanout rs))).transport (fun p => mixedDecode p.1 p.2) (by
      rintro ⟨rs, m⟩
      have h := decode_foldl rs m []
      simp only [List.nil_append] at h
      exact h)

@[simp] theorem mixedDecodeProgram_run (rs : List ℕ) (m : ℕ) :
    mixedDecodeProgram.run (rs, m) = mixedDecode rs m := rfl

/-! ### Reading the indices backwards -/

/-- Pair a list with a second one in the order of the first, with a default. -/
def zipD {α β : Type} (l₁ : List α) (l₂ : List β) (d : β) : List (α × β) :=
  l₁.mapIdx fun i a => (a, l₂[i]?.getD d)

theorem zipD_eq_zip {α β : Type} (l₁ : List α) (l₂ : List β) (d : β)
    (h : l₂.length = l₁.length) : zipD l₁ l₂ d = l₁.zip l₂ := by
  apply List.ext_getElem (by simp [zipD, h])
  intro i h₁ h₂
  simp only [zipD, List.getElem_mapIdx, List.getElem_zip]
  have : i < l₂.length := by simp [zipD] at h₁; omega
  simp [List.getElem?_eq_getElem this]

/-- One coded step read backwards, as a function of the state and the step. -/
def reconStepFn (p : List ℕ × (StepCode × ℕ)) : List ℕ := reconStep p.2 p.1

/-- `reconStepFn` as a program. -/
def reconStepProgram : Program (List ℕ × (StepCode × ℕ)) (List ℕ) (P (L N) (P S N)) (L N) := by
  let IE := P (L N) (P S N)
  let acc : Program _ (List ℕ) IE (L N) := projectFirst _ _
  let sd : Program _ (StepCode × ℕ) IE (P S N) := projectSecond _ _
  let s := fstQ sd
  let d := sndQ sd
  let tag := fstQ s
  let z := fstQ (sndQ s)
  let u := fstQ (sndQ (sndQ s))
  let v := fstQ (sndQ (sndQ (sndQ s)))
  let gu := (selectFramedListGetD N 0).comp (u.fanout acc)
  let one := (setFramedList N).comp ((z.fanout d).fanout acc)
  let mid := (setFramedList N).comp ((v.fanout gu).fanout acc)
  let two := (setFramedList N).comp ((z.fanout d).fanout mid)
  exact ((selectByBool (L N)).comp ((nEq tag (constant IE N 1)).fanout (one.fanout
    ((selectByBool (L N)).comp ((nEq tag (constant IE N 2)).fanout (two.fanout acc)))))).transport
    reconStepFn (by
      rintro ⟨acc, ⟨t, z, u, v, e, f⟩, d⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run,
        constant_run, selectByBool_run, selectFramedListGetD_run, setFramedList_run, nEq,
        equal_run, reconStepFn, reconStep, List.getD_eq_getElem?_getD]
      split_ifs <;> simp_all)

theorem reconStep_inv (initial : List ℕ) :
    ∀ consumed : List (StepCode × ℕ),
      (stateAfter reconStepFn initial consumed).length = initial.length ∧
      ∀ c ∈ stateAfter reconStepFn initial consumed,
        c = 0 ∨ c ∈ initial ∨ ∃ p ∈ consumed, c = p.2 := by
  intro consumed
  induction consumed using List.reverseRecOn with
  | nil => exact ⟨rfl, fun c hc => Or.inr (Or.inl hc)⟩
  | append_singleton used p ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [stateAfter_append_singleton]
    set st := stateAfter reconStepFn initial used
    have hold : ∀ c, c = 0 ∨ c ∈ initial ∨ (∃ p ∈ used, c = p.2) →
        c = 0 ∨ c ∈ initial ∨ ∃ p' ∈ used ++ [p], c = p'.2 := by
      rintro c (h | h | ⟨p', hp', h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨p', List.mem_append_left _ hp', h⟩)
    have hnew : p.2 = 0 ∨ p.2 ∈ initial ∨ ∃ p' ∈ used ++ [p], p.2 = p'.2 :=
      Or.inr (Or.inr ⟨p, by simp, rfl⟩)
    have hget : ∀ k, st.getD k 0 = 0 ∨ st.getD k 0 ∈ initial ∨ ∃ p ∈ used, st.getD k 0 = p.2 := by
      intro k
      rw [List.getD_eq_getElem?_getD]
      cases hk : st[k]? with
      | none => exact Or.inl rfl
      | some c => exact h2 c (List.mem_of_getElem? hk)
    have hset : ∀ (l : List ℕ) (i c : ℕ) (x : ℕ), x ∈ l.set i c → x ∈ l ∨ x = c := fun l i c x hx =>
      (List.mem_or_eq_of_mem_set hx)
    unfold reconStepFn reconStep
    split_ifs
    · refine ⟨by simp [h1], fun c hc => ?_⟩
      rcases hset _ _ _ _ hc with hc | rfl
      · exact hold c (h2 c hc)
      · exact hnew
    · refine ⟨by simp [h1], fun c hc => ?_⟩
      rcases hset _ _ _ _ hc with hc | rfl
      · rcases hset _ _ _ _ hc with hc | rfl
        · exact hold c (h2 c hc)
        · exact hold _ (hget _)
      · exact hnew
    · exact ⟨h1, fun c hc => hold c (h2 c hc)⟩

theorem reconStep_prefixBound :
    IntermediateStateSizeBound (L N) (P S N) reconStepFn (monomialMajorant 8 2) := by
  intro initial entries consumed remaining hsplit
  simp only [monomialMajorant_eval]
  obtain ⟨h1, h2⟩ := reconStep_inv initial consumed
  have hinit : (listBitEncoding natBitEncoding).size initial ≤
      (inputEncoding (L N) (P S N)).size (initial, entries) := prod_size_fst _ _ (initial, entries)
  have hent : ∀ p ∈ consumed, natBitEncoding.size p.2 ≤
      (inputEncoding (L N) (P S N)).size (initial, entries) := by
    intro p hp
    have hpe : p ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hp
    exact (prod_size_snd stepCodeEncoding natBitEncoding p).trans
      (entrySize_le_inputSize (L N) (P S N) initial hpe)
  generalize (inputEncoding (L N) (P S N)).size (initial, entries) = X at hinit hent ⊢
  have hel : ∀ c ∈ stateAfter reconStepFn initial consumed, natBitEncoding.size c ≤ X := by
    intro c hc
    rcases h2 c hc with rfl | hc | ⟨p, hp, rfl⟩
    · rw [natBitEncoding_size_eq_natSize, Nat.size_zero]; omega
    · have := elementSize_le_listBitEncodingSize natBitEncoding hc
      omega
    · exact hent p hp
  have hlen : (stateAfter reconStepFn initial consumed).length ≤ X := by
    rw [h1]; exact (length_le_listBitEncodingSize _ _).trans hinit
  have := list_size_le_of natBitEncoding _ hlen hel
  change (listBitEncoding natBitEncoding).size _ ≤ _
  nlinarith

/-- The backward reading of the indices as a program, on the coded steps, the digits and the
initial entries. -/
def colourReconProgram :
    Program ((List StepCode × List ℕ) × List ℕ) (List ℕ) (P (P (L S) (L N)) (L N)) (L N) := by
  let IE := P (P (L S) (L N)) (L N)
  let codes := fstQ (projectFirst (P (L S) (L N)) (L N))
  let cds := sndQ (projectFirst (P (L S) (L N)) (L N))
  let init : Program _ (List ℕ) IE (L N) := projectSecond _ _
  let zipped := (zipFramedListsWithDefault S N 0).comp (codes.fanout cds)
  exact ((threadedListFold (L N) (P S N) reconStepProgram 8 2 reconStep_prefixBound).comp
    (init.fanout ((reverseProgram (P S N)).comp zipped))).transport
    (fun p => (zipD p.1.1 p.1.2 0).foldr reconStep p.2) (by
      rintro ⟨⟨codes, cds⟩, init⟩
      show List.foldl (fun st e => reconStepFn (st, e)) init (zipD codes cds 0).reverse = _
      rw [List.foldl_reverse]
      rfl)

@[simp] theorem colourReconProgram_run (codes : List StepCode) (cds init : List ℕ) :
    colourReconProgram.run ((codes, cds), init) = (zipD codes cds 0).foldr reconStep init := rfl

/-! ### Ranks and fixed points -/

/-- The radix of the shore digit of a vertex: `2` at a root. -/
def rootRadixProgram : Program (ℕ × List (ℕ × Bool)) ℕ (P N LE_pairingRankProgram) N :=
  (selectByBool N).comp ((nEq (fstQ ((selectFramedListGetD (P N B_pairingRankProgram) (0, false)).comp
    (Program.identity (P N LE_pairingRankProgram)))) (projectFirst N LE_pairingRankProgram)).fanout
      ((constant (P N LE_pairingRankProgram) N 2).fanout (constant (P N LE_pairingRankProgram) N 1)))

theorem rootRadixProgram_run (w : ℕ) (lab : List (ℕ × Bool)) :
    rootRadixProgram.run (w, lab) = if (labelAt lab w).1 = w then 2 else 1 := by
  simp only [rootRadixProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    constant_run, selectByBool_run, selectFramedListGetD_run,
    Program.identity_run, nEq, equal_run, labelAt, List.getD_eq_getElem?_getD]
  by_cases h : (lab[w]?.getD (0, false)).1 = w <;> simp [h]

/-- The radix of the index digit of a coded step. -/
def colourRadixProgram (q : ℕ) : Program StepCode ℕ S N :=
  (selectByBool N).comp ((nEq (projectFirst N (P N (P N (P N (P N N))))) (constant S N 0)).fanout
    ((constant S N 1).fanout (constant S N q)))

theorem colourRadixProgram_run (s : StepCode) : (colourRadixProgram q).run s = colourRadix q s := by
  simp only [colourRadixProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    constant_run, selectByBool_run, nEq, equal_run, colourRadix]
  by_cases h : s.1 = 0 <;> simp [h]

theorem colourRadixProgram_run_fun : (colourRadixProgram q).run = colourRadix q :=
  funext colourRadixProgram_run

theorem map_constant_range (n v : ℕ) :
    (List.range n).map (constant N N v).run = List.replicate n v := by
  rw [show (constant N N v).run = fun _ => v from rfl, List.map_const', List.length_range]

/-- The radices of the fixed points of a graph code, as a program. -/
def radicesProgram (q : ℕ) (runP : Program (ℕ × List (ℕ × ℕ)) (List StepCode) XE (L S)) :
    Program (ℕ × List (ℕ × ℕ)) (List ℕ) XE (L N) := by
  let rn := unaryRange.comp (projectFirst unaryNatBitEncoding EL)
  let r₁ := (mapFramedList (constant N N 2)).comp rn
  let r₂ := (mapFramedList rootRadixProgram).comp
    ((attachRetainedToFramedList N LE_pairingRankProgram).comp (rn.fanout shoreLabelsProgram))
  let r₃ := (mapFramedList (colourRadixProgram q)).comp runP
  exact ((appendFramedList N).comp (((appendFramedList N).comp (r₁.fanout r₂)).fanout r₃)).transport
    (fun x => rankRadices q x.1 (shoreLabelsCode x.1 x.2) (runP.run x)) (by
      rintro ⟨n, edges⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        appendFramedList_run, mapFramedList_run, unaryRange_run,
        attachRetainedToFramedList_run, shoreLabelsProgram_run, List.map_map, rankRadices,
        Function.comp_def, rootRadixProgram_run, colourRadixProgram_run_fun, map_constant_range])

@[simp] theorem radicesProgram_run (q : ℕ)
    (runP : Program (ℕ × List (ℕ × ℕ)) (List StepCode) XE (L S))
    (x : ℕ × List (ℕ × ℕ)) :
    (radicesProgram q runP).run x = rankRadices q x.1 (shoreLabelsCode x.1 x.2) (runP.run x) := rfl

/-- The digit of a twin bit. -/
def bitDigitProgram : Program ColourCode ℕ CE N :=
  (selectByBool N).comp ((sndQ (projectSecond B_pairingRankProgram (P N B_pairingRankProgram))).fanout
    ((constant CE N 1).fanout (constant CE N 0)))

theorem bitDigitProgram_run (c : ColourCode) : bitDigitProgram.run c = if c.2.2 then 1 else 0 := rfl

abbrev RE := P N (P LE_pairingRankProgram (L CE))

/-- The digit of the shore of a vertex: its shore at a root, `0` elsewhere. -/
def rootDigitProgram : Program (ℕ × (List (ℕ × Bool) × List ColourCode)) ℕ RE N :=
  (selectByBool N).comp ((nEq (fstQ ((selectFramedListGetD (P N B_pairingRankProgram) (0, false)).comp
    ((projectFirst N (P LE_pairingRankProgram (L CE))).fanout (fstQ (projectSecond N (P LE_pairingRankProgram (L CE)))))))
      (projectFirst N (P LE_pairingRankProgram (L CE)))).fanout
    (((selectByBool N).comp ((fstQ ((selectFramedListGetD CE (false, 0, false)).comp
      ((projectFirst N (P LE_pairingRankProgram (L CE))).fanout (sndQ (projectSecond N (P LE_pairingRankProgram (L CE))))))).fanout
        ((constant RE N 1).fanout (constant RE N 0)))).fanout (constant RE N 0)))

theorem rootDigitProgram_run (i : ℕ) (lab : List (ℕ × Bool)) (w : List ColourCode) :
    rootDigitProgram.run (i, lab, w) = if (labelAt lab i).1 = i then
      (if (w.getD i (false, 0, false)).1 then 1 else 0) else 0 := by
  simp only [rootDigitProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, selectByBool_run, selectFramedListGetD_run, nEq, equal_run,
    labelAt, List.getD_eq_getElem?_getD]
  by_cases h : (lab[i]?.getD (0, false)).1 = i <;> simp [h]

/-- The index digit of a coded step. -/
def colourDigitProgram : Program (StepCode × List ℕ) ℕ (P S (L N)) N :=
  (selectByBool N).comp ((nEq (fstQ (projectFirst S (L N))) (constant (P S (L N)) N 0)).fanout
    ((constant (P S (L N)) N 0).fanout ((selectFramedListGetD N 0).comp
      ((fstQ (sndQ (projectFirst S (L N)))).fanout (projectSecond S (L N))))))

theorem colourDigitProgram_run (s : StepCode) (col : List ℕ) :
    colourDigitProgram.run (s, col) = colourDigit s col := by
  simp only [colourDigitProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, selectByBool_run, selectFramedListGetD_run, nEq, equal_run,
    colourDigit, List.getD_eq_getElem?_getD]
  by_cases h : s.1 = 0 <;> simp [h]

/-- The digits of a coded colouring, as a program. -/
def digitsProgram (runP : Program (ℕ × List (ℕ × ℕ)) (List StepCode) XE (L S)) :
    Program ((ℕ × List (ℕ × ℕ)) × List ColourCode) (List ℕ) (P XE (L CE)) (L N) := by
  let IE := P XE (L CE)
  let x : Program _ (ℕ × List (ℕ × ℕ)) IE XE := projectFirst _ _
  let w : Program _ (List ColourCode) IE (L CE) := projectSecond _ _
  let rn := unaryRange.comp (fstQ x)
  let lab := shoreLabelsProgram.comp x
  let codes := runP.comp x
  let d₁ := (mapFramedList bitDigitProgram).comp w
  let d₂ := (mapFramedList rootDigitProgram).comp
    ((attachRetainedToFramedList N (P LE_pairingRankProgram (L CE))).comp (rn.fanout (lab.fanout w)))
  let colList := (mapFramedList (fstQ (projectSecond B_pairingRankProgram (P N B_pairingRankProgram)))).comp w
  let d₃ := (mapFramedList colourDigitProgram).comp
    ((attachRetainedToFramedList S (L N)).comp (codes.fanout colList))
  exact ((appendFramedList N).comp (((appendFramedList N).comp (d₁.fanout d₂)).fanout d₃)).transport
    (fun p => rankDigits p.1.1 (shoreLabelsCode p.1.1 p.1.2) (runP.run p.1) p.2) (by
      rintro ⟨⟨n, edges⟩, w⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
        projectSecond_run, appendFramedList_run, mapFramedList_run, unaryRange_run,
        attachRetainedToFramedList_run, shoreLabelsProgram_run, List.map_map, rankDigits,
        Function.comp_def, rootDigitProgram_run, colourDigitProgram_run]
      rfl)

/-- The rank of a coded colouring, the radices and digits paired in the order of the radices. -/
def rankFn (q : ℕ) (run : ℕ × List (ℕ × ℕ) → List StepCode) (x : ℕ × List (ℕ × ℕ))
    (w : List ColourCode) : ℕ :=
  mixedValue (zipD (rankRadices q x.1 (shoreLabelsCode x.1 x.2) (run x))
    (rankDigits x.1 (shoreLabelsCode x.1 x.2) (run x) w) 0)

/-- **The rank as a program.** -/
def rankProgram (q : ℕ) (runP : Program (ℕ × List (ℕ × ℕ)) (List StepCode) XE (L S)) :
    Program ((ℕ × List (ℕ × ℕ)) × List ColourCode) ℕ (P XE (L CE)) N :=
  (mixedValueProgram.comp ((zipFramedListsWithDefault N N 0).comp
    (((radicesProgram q runP).comp (projectFirst XE (L CE))).fanout
        (digitsProgram runP)))).transport
    (fun p => rankFn q runP.run p.1 p.2) (fun _ => rfl)

theorem rankFn_eq (q : ℕ) (run : ℕ → List (ℕ × ℕ) → List StepCode) (x : ℕ × List (ℕ × ℕ))
    (w : List ColourCode) (hw : w.length = x.1) :
    rankFn q (fun x => run x.1 x.2) x w = rankCode q run x w := by
  unfold rankFn rankCode
  rw [zipD_eq_zip]
  rw [length_rankRadices, length_rankDigits _ _ _ _ hw]

/-- The fixed point of a rank, with the indices read backwards along the steps paired with the
digits in the order of the steps. -/
def unrankFn (q : ℕ) (run : ℕ × List (ℕ × ℕ) → List StepCode) (x : ℕ × List (ℕ × ℕ)) (M : ℕ) :
    List ColourCode :=
  (List.range x.1).map fun w =>
    (xor (decide ((((mixedDecode (rankRadices q x.1 (shoreLabelsCode x.1 x.2) (run x)) M).drop
        x.1).take
        x.1).getD (labelAt (shoreLabelsCode x.1 x.2) w).1 0 = 1))
      (labelAt (shoreLabelsCode x.1 x.2) w).2,
      ((zipD (run x) ((mixedDecode (rankRadices q x.1 (shoreLabelsCode x.1 x.2) (run x)) M).drop
        (x.1 + x.1)) 0).foldr reconStep (List.replicate x.1 0)).getD w 0,
      decide (((mixedDecode (rankRadices q x.1 (shoreLabelsCode x.1 x.2) (run x)) M).take x.1).getD
        w 0 = 1))

theorem unrankFn_eq (q : ℕ) (run : ℕ → List (ℕ × ℕ) → List StepCode) (x : ℕ × List (ℕ × ℕ))
    (M : ℕ) : unrankFn q (fun x => run x.1 x.2) x M = unrankCode q run x M := by
  unfold unrankFn unrankCode unrankDigits colourRecon
  rw [zipD_eq_zip]
  simp [length_mixedDecode, length_rankRadices]

/-- One entry of the fixed point of a rank. -/
def unrankEntryProgram :
    Program (ℕ × ((List (ℕ × Bool) × List ℕ) × (List ℕ × List ℕ))) ColourCode
      (P N (P (P LE_pairingRankProgram (L N)) (P (L N) (L N)))) CE := by
  let IE := P N (P (P LE_pairingRankProgram (L N)) (P (L N) (L N)))
  let w : Program _ ℕ IE N := projectFirst _ _
  let ctx := projectSecond N (P (P LE_pairingRankProgram (L N)) (P (L N) (L N)))
  let lab := fstQ (fstQ ctx)
  let d₁ := sndQ (fstQ ctx)
  let d₂ := fstQ (sndQ ctx)
  let rc := sndQ (sndQ ctx)
  let lw := (selectFramedListGetD (P N B_pairingRankProgram) (0, false)).comp (w.fanout lab)
  let t := nEq ((selectFramedListGetD N 0).comp ((fstQ lw).fanout d₂)) (constant IE N 1)
  let b := nEq ((selectFramedListGetD N 0).comp (w.fanout d₁)) (constant IE N 1)
  exact (bXor t (sndQ lw)).fanout (((selectFramedListGetD N 0).comp (w.fanout rc)).fanout b)

/-- **The fixed point of a rank as a program.** -/
def unrankProgram (q : ℕ) (runP : Program (ℕ × List (ℕ × ℕ)) (List StepCode) XE (L S)) :
    Program ((ℕ × List (ℕ × ℕ)) × ℕ) (List ColourCode) (P XE N) (L CE) := by
  let IE := P XE N
  let x : Program _ (ℕ × List (ℕ × ℕ)) IE XE := projectFirst _ _
  let m : Program _ ℕ IE N := projectSecond _ _
  let rn := unaryRange.comp (fstQ x)
  let nB := (lengthFramedList N).comp rn
  let lab := shoreLabelsProgram.comp x
  let codes := runP.comp x
  let ds := mixedDecodeProgram.comp (((radicesProgram q runP).comp x).fanout m)
  let d₁ := (takeFramedList N).comp (nB.fanout ds)
  let d₂ := (takeFramedList N).comp (nB.fanout ((dropVariableFramedList N).comp (nB.fanout ds)))
  let d₃ := (dropVariableFramedList N).comp ((add.comp (nB.fanout nB)).fanout ds)
  let zeros := (mapFramedList (constant N N 0)).comp rn
  let rc := colourReconProgram.comp ((codes.fanout d₃).fanout zeros)
  let ctx : Program _ ((List (ℕ × Bool) × List ℕ) × (List ℕ × List ℕ)) IE
      (P (P LE_pairingRankProgram (L N)) (P (L N) (L N))) := (lab.fanout d₁).fanout (d₂.fanout rc)
  exact ((mapFramedList unrankEntryProgram).comp
    ((attachRetainedToFramedList N (P (P LE_pairingRankProgram (L N)) (P (L N) (L N)))).comp
        (rn.fanout ctx))).transport
    (fun p => unrankFn q runP.run p.1 p.2) (by
      rintro ⟨⟨n, edges⟩, M⟩
      simp +zetaDelta only [Program.comp_run, Program.fanout_run, projectFirst_run,
          projectSecond_run,
        mapFramedList_run, attachRetainedToFramedList_run, unaryRange_run, lengthFramedList_run,
        List.length_range, takeFramedList_run, dropVariableFramedList_run, add_run,
        mixedDecodeProgram_run, radicesProgram_run, colourReconProgram_run,
        shoreLabelsProgram_run, List.map_map, unrankFn]
      apply List.map_congr_left
      intro w _
      simp [Function.comp, unrankEntryProgram, nEq, bXor, labelAt, List.getD_eq_getElem?_getD,
        map_constant_range])

end

end SymPlGH.Paper.RealHadamard

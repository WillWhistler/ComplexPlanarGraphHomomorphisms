module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesProgram

/-!
# The size of the stack of the vertex reading

The encoded size of a stack is at most a constant times the number of its entries, vertices,
outputs, slots, twists and descriptor entries times the bit bound of its naturals (`stackSize_le`
for the plain coded vertices, `xstackSize_le` for the vertices with grow positions and twists).
Both grow at most polynomially along any word of tokens: a token step adds at most the number of
outputs and twist lists of the stack and a constant (`foldStep_count`), which bounds every
intermediate stack (`foldStep_prefixBound`) and gives the vertex program `treeVerticesProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "OB" => optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "OL" => listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "VL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "EnB" => prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "StB" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))

/-- The size of a list encoding is two plus twice the sum of the element sizes plus one each. -/
theorem list_size {α : Type} (E : BitEncoding α) (l : List α) :
    (listBitEncoding E).size l = 2 + 2 * (l.map fun v => E.size v + 1).sum := by
  rw [listBitEncoding_size]
  induction l with
  | nil => simp [listEncodingTokenCount]
  | cons v l ih => simp only [listEncodingTokenCount, List.map_cons, List.sum_cons]; omega

/-! ## Counts and bit bounds -/

/-- The count of an output. -/
def cO (o : Option (ℕ × List ℕ)) : ℕ := match o with
  | none => 1
  | some y => 2 + y.2.length

/-- The count of a coded vertex. -/
def cV (x : VCode) : ℕ := 2 + x.2.1.length + (x.2.2.map cO).sum + x.2.2.length

/-- The count of a descriptor. -/
def cD (d : Desc) : ℕ := 2 + d.2.length

/-- The count of an entry. -/
def cE (e : Entry) : ℕ := 2 + (e.2.1.map cV).sum + e.2.1.length + cD e.2.2

/-- **The count of a stack.** -/
def cS (st : List Entry) : ℕ := 1 + (st.map cE).sum + st.length

/-- The number of outputs of a stack. -/
def oS (st : List Entry) : ℕ := (st.map fun e => (e.2.1.map fun x => x.2.2.length).sum).sum

/-- The naturals of an output lie below `2 ^ β`. -/
def OkO (β : ℕ) (o : Option (ℕ × List ℕ)) : Prop := ∀ y, o = some y → y.1 < 2 ^ β ∧ ∀ n ∈ y.2, n < 2 ^ β

/-- The naturals of a coded vertex lie below `2 ^ β`. -/
def OkV (β : ℕ) (x : VCode) : Prop := x.1 < 2 ^ β ∧ (∀ n ∈ x.2.1, n < 2 ^ β) ∧ ∀ o ∈ x.2.2, OkO β o

/-- The naturals of a descriptor lie below `2 ^ β`. -/
def OkD (β : ℕ) (d : Desc) : Prop := d.1 < 2 ^ β ∧ ∀ n ∈ d.2, n < 2 ^ β

/-- The naturals of an entry lie below `2 ^ β`. -/
def okE (β : ℕ) (e : Entry) : Prop := e.1 < 2 ^ β ∧ (∀ x ∈ e.2.1, OkV β x) ∧ OkD β e.2.2

/-- **The naturals of a stack lie below `2 ^ β`.** -/
def okS (β : ℕ) (st : List Entry) : Prop := ∀ e ∈ st, okE β e

/-- A natural below `2 ^ β` has size at most `β`. -/
theorem nat_size_le {β n : ℕ} (h : n < 2 ^ β) : BitEncoding.size NB n ≤ β := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr h

/-- Pointwise bounded summands give bounded sums. -/
theorem sum_le_sum_map {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum h

/-- A list of naturals below `2 ^ β` has size bounded by its length and `β`. -/
theorem natList_size_le {β : ℕ} (l : List ℕ) (h : ∀ n ∈ l, n < 2 ^ β) :
    BitEncoding.size NL l ≤ 2 * (1 + l.length) * (β + 2) := by
  rw [list_size]
  have : (l.map fun v => BitEncoding.size NB v + 1).sum ≤ (l.map fun _ => β + 1).sum :=
    sum_le_sum_map l _ _ fun n hn => by have := nat_size_le (h n hn); omega
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at this
  nlinarith

/-- The size of a bounded output is bounded by its count. -/
theorem out_size_le {β : ℕ} (o : Option (ℕ × List ℕ)) (h : OkO β o) : BitEncoding.size OB o ≤ 4 * cO o * (β + 2) := by
  cases o with
  | none => simp [optionBitEncoding_size_none, cO]; nlinarith
  | some y =>
    obtain ⟨h1, h2⟩ := h y rfl
    rw [optionBitEncoding_size_some, prodBitEncoding_size]
    have := nat_size_le h1
    have := natList_size_le y.2 h2
    simp only [cO]
    nlinarith

/-- The size of a bounded vertex code is bounded by its count. -/
theorem vertex_size_le {β : ℕ} (x : VCode) (h : OkV β x) : BitEncoding.size VB x ≤ 16 * cV x * (β + 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [prodBitEncoding_size, prodBitEncoding_size, list_size OB x.2.2]
  have hk := nat_size_le h1
  have hl := natList_size_le x.2.1 h2
  have ho : (x.2.2.map fun o => BitEncoding.size OB o + 1).sum ≤ (x.2.2.map fun o => 4 * (β + 2) * cO o + 1).sum :=
    sum_le_sum_map _ _ _ fun o hmem => by have := out_size_le o (h3 o hmem); nlinarith
  have hs : (x.2.2.map fun o => 4 * (β + 2) * cO o + 1).sum = 4 * (β + 2) * (x.2.2.map cO).sum + x.2.2.length := by
    rw [List.sum_map_add, List.sum_map_mul_left]; simp
  have h4 : x.2.2.length ≤ x.2.2.length * (β + 2) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [cV]
  rw [hs] at ho
  generalize (x.2.2.map fun o => BitEncoding.size OB o + 1).sum = A at ho ⊢
  generalize (x.2.2.map cO).sum = C at ho ⊢
  generalize x.2.2.length = O at ho h4 ⊢
  generalize x.2.1.length = Ln at hl ⊢
  generalize BitEncoding.size NL x.2.1 = SL at hl ⊢
  generalize BitEncoding.size NB x.1 = SK at hk ⊢
  nlinarith

/-- The size of a bounded description is bounded by its count. -/
theorem desc_size_le {β : ℕ} (d : Desc) (h : OkD β d) : BitEncoding.size DB d ≤ 4 * cD d * (β + 2) := by
  rw [prodBitEncoding_size]
  have := nat_size_le h.1
  have := natList_size_le d.2 h.2
  simp only [cD]
  nlinarith

/-- The size of a bounded entry is bounded by its count. -/
theorem entry_size_le {β : ℕ} (e : Entry) (h : okE β e) : BitEncoding.size EnB e ≤ 64 * cE e * (β + 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [prodBitEncoding_size, prodBitEncoding_size, list_size VB e.2.1]
  have hv := nat_size_le h1
  have hd := desc_size_le e.2.2 h3
  have hx : (e.2.1.map fun x => BitEncoding.size VB x + 1).sum ≤ (e.2.1.map fun x => 16 * (β + 2) * cV x + 1).sum :=
    sum_le_sum_map _ _ _ fun x hmem => by have := vertex_size_le x (h2 x hmem); nlinarith
  have hs : (e.2.1.map fun x => 16 * (β + 2) * cV x + 1).sum = 16 * (β + 2) * (e.2.1.map cV).sum + e.2.1.length := by
    rw [List.sum_map_add, List.sum_map_mul_left]; simp
  simp only [cE]
  nlinarith

/-- **The size of a stack** is at most a constant times its count times its bit bound. -/
theorem stackSize_le {β : ℕ} (st : List Entry) (h : okS β st) : BitEncoding.size StB st ≤ 128 * cS st * (β + 2) := by
  rw [list_size]
  have hx : (st.map fun e => BitEncoding.size EnB e + 1).sum ≤ (st.map fun e => 64 * (β + 2) * cE e + 1).sum :=
    sum_le_sum_map _ _ _ fun e hmem => by have := entry_size_le e (h e hmem); nlinarith
  have hs : (st.map fun e => 64 * (β + 2) * cE e + 1).sum = 64 * (β + 2) * (st.map cE).sum + st.length := by
    rw [List.sum_map_add, List.sum_map_mul_left]; simp
  simp only [cS]
  nlinarith

/-! ## The operations on coded vertices -/

/-- Mapping an output by a function keeping reader lengths keeps its count. -/
theorem cO_map (f : ℕ × List ℕ → ℕ × List ℕ) (hf : ∀ y, (f y).2.length = y.2.length) (o : Option (ℕ × List ℕ)) :
    cO (o.map f) = cO o := by
  cases o <;> simp [cO, hf]

/-- Moving positions keeps the vertex count. -/
theorem cV_moveC (f : ℕ → ℕ) (x : VCode) : cV (moveC f x) = cV x := by
  unfold cV moveC
  simp only [List.length_map, List.map_map]
  congr 2
  exact congrArg List.sum (List.map_congr_left fun o _ => cO_map (fun y => (f y.1, y.2)) (fun _ => rfl) o)

/-- Moving positions keeps the number of outputs. -/
theorem length_moveC (f : ℕ → ℕ) (x : VCode) : (moveC f x).2.2.length = x.2.2.length := by
  simp [moveC]

/-- Closing a position does not increase the vertex count. -/
theorem cV_closeC (p : ℕ) (x : VCode) : cV (closeC p x) ≤ cV x := by
  unfold cV closeC
  simp only [List.length_map, List.map_map]
  have : ((x.2.2.map (cO ∘ fun o => o.bind fun y => if y.1 = p then none else some y))).sum ≤
      (x.2.2.map cO).sum := by
    apply List.sum_le_sum
    intro o _
    cases o with
    | none => simp [cO]
    | some y =>
      by_cases h : y.1 = p
      · simp [cO, h]
        omega
      · simp [cO, h]
  omega

/-- Closing a position keeps the number of outputs. -/
theorem length_closeC (p : ℕ) (x : VCode) : (closeC p x).2.2.length = x.2.2.length := by
  simp [closeC]

variable (T : FoldTables)

/-- Transport keeps the vertex count. -/
theorem cV_transportC (L c : ℕ) (x : VCode) : cV (transportC T L c x) = cV x := by
  unfold cV transportC
  simp only [List.length_mapIdx]
  congr 2
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx]
    apply cO_map
    intro y
    split_ifs
    · split <;> simp
    · rfl

/-- Transport keeps the number of outputs. -/
theorem length_transportC (L c : ℕ) (x : VCode) : (transportC T L c x).2.2.length = x.2.2.length := by
  simp [transportC]

/-- Reading at a position increases the count by at most the number of outputs. -/
theorem cV_readC (p i : ℕ) (x : VCode) : cV (readC p i x) ≤ cV x + x.2.2.length := by
  unfold cV readC
  simp only [List.length_map, List.map_map]
  have : ((x.2.2.map (cO ∘ fun o => o.map fun y => if y.1 = p then (y.1, y.2 ++ [i]) else y))).sum ≤
      (x.2.2.map fun o => cO o + 1).sum := by
    apply List.sum_le_sum
    intro o _
    cases o with
    | none => simp [cO]
    | some y =>
      by_cases h : y.1 = p
      · simp [cO, h]
        omega
      · simp [cO, h]
  rw [List.sum_map_add] at this
  simp at this
  omega

/-- Reading at a position keeps the number of outputs. -/
theorem length_readC (p i : ℕ) (x : VCode) : (readC p i x).2.2.length = x.2.2.length := by
  simp [readC]

/-- A fresh vertex code has count `2 + |labs| + 3 m`. -/
theorem cV_freshC (k : ℕ) (labs : List ℕ) (p m : ℕ) : cV (freshC k labs p m) = 2 + labs.length + 3 * m := by
  unfold cV freshC
  simp only [List.length_map, List.length_range, List.map_map]
  have : (List.map (cO ∘ fun j => some (p + j, ([] : List ℕ))) (List.range m)).sum = 2 * m := by
    simp [cO, Function.comp_def, List.sum_replicate]
    omega
  omega

/-- A fresh vertex code has `m` outputs. -/
theorem length_freshC (k : ℕ) (labs : List ℕ) (p m : ℕ) : (freshC k labs p m).2.2.length = m := by
  simp [freshC]

/-- The vertex bound is monotone. -/
theorem okV_mono {β β' : ℕ} (h : β ≤ β') {x : VCode} (hx : OkV β x) : OkV β' x := by
  have hp : 2 ^ β ≤ 2 ^ β' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by omega, fun n hn => by have := h2 n hn; omega, fun o ho y hy => ?_⟩
  obtain ⟨h4, h5⟩ := h3 o ho y hy
  exact ⟨by omega, fun n hn => by have := h5 n hn; omega⟩

/-- Moving positions into the larger bound keeps the vertex bound. -/
theorem okV_moveC {β β' : ℕ} (h : β ≤ β') (f : ℕ → ℕ) (hf : ∀ q, q < 2 ^ β → f q < 2 ^ β') {x : VCode}
    (hx : OkV β x) : OkV β' (moveC f x) := by
  have hp : 2 ^ β ≤ 2 ^ β' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by simp [moveC]; omega, fun n hn => by simp [moveC] at hn; have := h2 n hn; omega, ?_⟩
  intro o ho y hy
  simp only [moveC, List.mem_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  cases o' with
  | none => simp at hy
  | some y' =>
    simp only [Option.map_some, Option.some.injEq] at hy
    subst hy
    obtain ⟨h4, h5⟩ := h3 _ ho' y' rfl
    exact ⟨hf _ h4, fun n hn => by have := h5 n hn; omega⟩

/-- Closing a position keeps the vertex bound. -/
theorem okV_closeC {β : ℕ} (p : ℕ) {x : VCode} (hx : OkV β x) : OkV β (closeC p x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨h1, h2, ?_⟩
  intro o ho y hy
  simp only [closeC, List.mem_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  cases o' with
  | none => simp at hy
  | some y' =>
    simp only [Option.bind_some] at hy
    split_ifs at hy
    cases hy
    exact h3 _ ho' _ rfl

/-- Reading a value below `2 ^ β` keeps the vertex bound. -/
theorem okV_readC {β : ℕ} (p i : ℕ) (hi : i < 2 ^ β) {x : VCode} (hx : OkV β x) : OkV β (readC p i x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨h1, h2, ?_⟩
  intro o ho y hy
  simp only [readC, List.mem_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  cases o' with
  | none => simp at hy
  | some y' =>
    simp only [Option.map_some, Option.some.injEq] at hy
    subst hy
    obtain ⟨h4, h5⟩ := h3 _ ho' y' rfl
    split_ifs
    · refine ⟨h4, fun n hn => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hn
      rcases hn with hn | rfl
      · exact h5 n hn
      · exact hi
    · exact ⟨h4, h5⟩

/-- Transport keeps the vertex bound in the larger width. -/
theorem okV_transportC {β β' : ℕ} (h : β ≤ β') (L c : ℕ)
    (hact : ∀ a i, i < 2 ^ β → T.actNat c a i < 2 ^ β') {x : VCode} (hx : OkV β x) :
    OkV β' (transportC T L c x) := by
  have hp : 2 ^ β ≤ 2 ^ β' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by simp [transportC]; omega, fun n hn => by simp [transportC] at hn; have := h2 n hn; omega, ?_⟩
  intro o ho y hy
  simp only [transportC, List.mem_mapIdx] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  cases ho' : x.2.2[j] with
  | none => simp [ho'] at hy
  | some y' =>
    simp only [ho', Option.map_some, Option.some.injEq] at hy
    subst hy
    obtain ⟨h4, h5⟩ := h3 _ (List.getElem_mem hj) y' (by rw [ho'])
    split_ifs
    · split
      · refine ⟨by omega, fun n hn => ?_⟩
        simp only [List.mem_map] at hn
        obtain ⟨i, hi, rfl⟩ := hn
        exact hact _ _ (h5 i hi)
      · exact ⟨by omega, fun n hn => by have := h5 n hn; omega⟩
    · exact ⟨by omega, fun n hn => by have := h5 n hn; omega⟩

/-- A fresh vertex with positions below `2 ^ β` satisfies the vertex bound. -/
theorem okV_freshC {β : ℕ} (k : ℕ) (labs : List ℕ) (p m : ℕ) (hk : k < 2 ^ β) (hl : ∀ n ∈ labs, n < 2 ^ β)
    (hpm : p + m ≤ 2 ^ β) : OkV β (freshC k labs p m) := by
  refine ⟨hk, hl, ?_⟩
  intro o ho y hy
  simp only [freshC, List.mem_map, List.mem_range] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  simp only [Option.some.injEq] at hy
  subst hy
  exact ⟨by simp; omega, fun n hn => by simp at hn⟩

/-! ## The step of a composition -/

/-- The number of outputs of a list of coded vertices. -/
def oV (vs : List VCode) : ℕ := (vs.map fun x => x.2.2.length).sum

/-- **Bounds of the tables**: at most `M` outputs per coupon, and table values below `2 ^ B`. -/
structure TableBound (M B : ℕ) : Prop where
  out_len : ∀ k, (T.outLetters k).length ≤ M
  M_lt : M < 2 ^ B
  act_lt : ∀ key, T.actVal key < 2 ^ B

/-- Every default read of a bounded list is bounded. -/
theorem getD_lt {B : ℕ} (l : List ℕ) (h : ∀ n ∈ l, n < 2 ^ B) (i : ℕ) : l.getD i 0 < 2 ^ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some n => simpa using h n (List.mem_of_getElem? hi)

variable {T}

/-- The table action keeps values below `2 ^ B`. -/
theorem actNat_lt {M B : ℕ} (hT : TableBound T M B) (c a i : ℕ) (hi : i < 2 ^ B) : T.actNat c a i < 2 ^ B := by
  unfold FoldTables.actNat
  split_ifs
  · exact hT.act_lt _
  · exact hi

/-! ## The token step -/

/-- The naturals of a token with its label symbols lie below `2 ^ B`. -/
def OkI (B : ℕ) (it : ExprToken × List ℕ) : Prop :=
  it.1.1 < 2 ^ B ∧ (∀ n ∈ it.1.2, n < 2 ^ B) ∧ it.1.2.length < 2 ^ B ∧ ∀ n ∈ it.2, n < 2 ^ B

/-- The leaf description of a bounded item is bounded. -/
theorem okD_leafDesc {B : ℕ} (h9 : 9 < 2 ^ B) (tok : ExprToken) (labs : List ℕ)
    (h : OkI B (tok, labs)) : OkD B (leafDesc tok labs) := by
  obtain ⟨_, h2, h3, h4⟩ := h
  simp only at h2 h3 h4
  have a := getD_lt tok.2 h2 0
  have b := getD_lt labs h4 0
  have c := getD_lt labs h4 1
  unfold leafDesc
  split_ifs <;> refine ⟨by omega, ?_⟩ <;> intro n hn <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn <;> omega

/-- The leaf description has count at most four. -/
theorem cD_leafDesc (tok : ExprToken) (labs : List ℕ) : cD (leafDesc tok labs) ≤ 4 := by
  unfold leafDesc cD
  split_ifs <;> simp

/-- The tensor description of bounded descriptions is bounded. -/
theorem okD_tensorDesc {B : ℕ} (h9 : 9 < 2 ^ B) (c : ℕ) (hc : c < 2 ^ B) (df dg : Desc) (hf : OkD B df)
    (hg : OkD B dg) : OkD B (tensorDesc c df dg) := by
  have f0 := getD_lt df.2 hf.2 0
  have f1 := getD_lt df.2 hf.2 1
  have f2 := getD_lt df.2 hf.2 2
  have f3 := getD_lt df.2 hf.2 3
  have f4 := getD_lt df.2 hf.2 4
  have g0 := getD_lt dg.2 hg.2 0
  have g1 := getD_lt dg.2 hg.2 1
  unfold tensorDesc
  split_ifs <;> refine ⟨by omega, ?_⟩ <;> intro n hn <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn <;> omega

/-- The tensor description has count at most nine. -/
theorem cD_tensorDesc (c : ℕ) (df dg : Desc) : cD (tensorDesc c df dg) ≤ 9 := by
  unfold tensorDesc cD
  split_ifs <;> simp

local notation "dflt" => ((0, ([], (0, []))) : Entry)

/-- The default entry is bounded. -/
theorem okE_dflt (B : ℕ) : okE B dflt :=
  ⟨Nat.two_pow_pos B, by simp, Nat.two_pow_pos B, by simp⟩

/-- The entry bound is monotone. -/
theorem okE_mono {B B' : ℕ} (h : B ≤ B') {e : Entry} (he : okE B e) : okE B' e := by
  have hp : 2 ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3, h4⟩ := he
  exact ⟨by omega, fun x hx => okV_mono h (h2 x hx), by omega, fun n hn => by have := h4 n hn; omega⟩

/-- The stack measure splits off the top two entries. -/
theorem stack_parts (st : List Entry) :
    cE (st[0]?.getD dflt) + cE (st[1]?.getD dflt) + ((st.drop 2).map cE).sum + (st.drop 2).length + 1 ≤
      cS st + 10 ∧
    oV (st[0]?.getD dflt).2.1 + oV (st[1]?.getD dflt).2.1 + oS (st.drop 2) = oS st := by
  rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [cS, cE, cD, oV, oS]
  · simp [cS, oS, oV, cE, cD]; omega
  · simp [cS, oS, oV]; omega

/-- A bounded stack has bounded top entries and a bounded rest. -/
theorem stack_ok {B : ℕ} {st : List Entry} (h : okS B st) :
    okE B (st[0]?.getD dflt) ∧ okE B (st[1]?.getD dflt) ∧ okS B (st.drop 2) := by
  rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact ⟨okE_dflt B, okE_dflt B, by simp [okS]⟩
  · exact ⟨h a (by simp), okE_dflt B, by simp [okS]⟩
  · exact ⟨h a (by simp), h b (by simp), fun e he => h e (by simp at he ⊢; right; right; exact he)⟩

/-- Moving positions keeps the sum of the vertex counts. -/
theorem sum_cV_move (f : ℕ → ℕ) (vs : List VCode) : ((vs.map (moveC f)).map cV).sum = (vs.map cV).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => cV_moveC f x)

/-- Moving positions keeps the output measure. -/
theorem oV_move (f : ℕ → ℕ) (vs : List VCode) : oV (vs.map (moveC f)) = oV vs := by
  unfold oV
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => length_moveC f x)

/-- The description bound is monotone. -/
theorem okD_mono' {B B' : ℕ} (h : B ≤ B') {d : Desc} (hd : OkD B d) : OkD B' d := by
  have hp : 2 ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by omega) h
  exact ⟨by have := hd.1; omega, fun n hn => by have := hd.2 n hn; omega⟩

/-- The stack count of `e :: st` adds the count of `e` and one. -/
theorem cS_cons (e : Entry) (st : List Entry) : cS (e :: st) = cS st + cE e + 1 := by
  simp [cS]; ring

/-- The output measure of `e :: st` adds that of `e`. -/
theorem oS_cons (e : Entry) (st : List Entry) : oS (e :: st) = oS st + oV e.2.1 := by
  simp [oS, oV]; ring

/-! ## Along a word of tokens -/

/-- The table bound is monotone in the width. -/
theorem TableBound.mono {M B B' : ℕ} (hT : TableBound T M B) (h : B ≤ B') : TableBound T M B' := by
  have hp : 2 ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by omega) h
  exact ⟨hT.out_len, by have := hT.M_lt; omega, fun k => by have := hT.act_lt k; omega⟩

/-- The item bound is monotone. -/
theorem okI_mono {B B' : ℕ} (h : B ≤ B') {it : ExprToken × List ℕ} (hi : OkI B it) : OkI B' it := by
  have hp : 2 ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3, h4⟩ := hi
  exact ⟨by omega, fun n hn => by have := h2 n hn; omega, by omega, fun n hn => by have := h4 n hn; omega⟩

/-- The stack bound is monotone. -/
theorem okS_mono {B B' : ℕ} (h : B ≤ B') {st : List Entry} (hs : okS B st) : okS B' st :=
  fun e he => okE_mono h (hs e he)

/-! ## From the size of the input -/

/-- The size of a list member is at most the size of the list. -/
theorem mem_size_le {α : Type} (E : BitEncoding α) {l : List α} {a : α} (h : a ∈ l) :
    E.size a ≤ (listBitEncoding E).size l :=
  SymPlGH.elementSize_le_listBitEncodingSize E h

/-- A natural of size at most `B` is below `2 ^ B`. -/
theorem lt_pow_size {n B : ℕ} (h : BitEncoding.size NB n ≤ B) : n < 2 ^ B := by
  rw [natBitEncoding_size_eq_natSize] at h
  exact Nat.size_le.mp h

/-- Every stack satisfies the bound at its own size. -/
theorem okS_size (st : List Entry) : okS (BitEncoding.size StB st) st := by
  intro e he
  have he' := mem_size_le EnB he
  rw [prodBitEncoding_size, prodBitEncoding_size] at he'
  refine ⟨lt_pow_size (by omega), fun x hx => ?_, ?_⟩
  · have hx' := mem_size_le VB hx
    rw [prodBitEncoding_size, prodBitEncoding_size] at hx'
    refine ⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega), ?_⟩
    intro o ho y hy
    subst hy
    have ho' := mem_size_le OB ho
    rw [optionBitEncoding_size_some, prodBitEncoding_size] at ho'
    exact ⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega)⟩
  · rw [prodBitEncoding_size] at he'
    exact ⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega)⟩

/-- Summing ones over a list gives its length. -/
theorem sum_ones {α : Type} (l : List α) : (l.map fun _ => (1 : ℕ)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- The size of a list encoding is at least two plus twice its length. -/
theorem len_le_size {α : Type} (E : BitEncoding α) (l : List α) : 2 + 2 * l.length ≤ (listBitEncoding E).size l := by
  rw [list_size]
  have : (l.map fun _ => (1 : ℕ)).sum ≤ (l.map fun v => E.size v + 1).sum := List.sum_le_sum fun _ _ => by omega
  rw [sum_ones] at this
  omega

/-- The count of an output is at most its size. -/
theorem cO_le (o : Option (ℕ × List ℕ)) : cO o ≤ BitEncoding.size OB o := by
  cases o with
  | none => simp [cO, optionBitEncoding_size_none]
  | some y =>
    rw [optionBitEncoding_size_some, prodBitEncoding_size]
    have := len_le_size NB y.2
    simp only [cO]; omega

/-- The count of a vertex code is at most its size. -/
theorem cV_le (x : VCode) : cV x ≤ BitEncoding.size VB x := by
  rw [prodBitEncoding_size, prodBitEncoding_size, list_size OB x.2.2]
  have h1 := len_le_size NB x.2.1
  have h2 : (x.2.2.map fun o => cO o + 1).sum ≤ (x.2.2.map fun o => BitEncoding.size OB o + 1).sum :=
    List.sum_le_sum fun o _ => by have := cO_le o; omega
  rw [List.sum_map_add] at h2
  simp only [cV]
  rw [sum_ones] at h2
  omega

/-- The count of an entry is at most its size. -/
theorem cE_le (e : Entry) : cE e ≤ BitEncoding.size EnB e := by
  rw [prodBitEncoding_size, prodBitEncoding_size, list_size VB e.2.1, prodBitEncoding_size]
  have h1 := len_le_size NB e.2.2.2
  have h2 : (e.2.1.map fun x => cV x + 1).sum ≤ (e.2.1.map fun x => BitEncoding.size VB x + 1).sum :=
    List.sum_le_sum fun x _ => by have := cV_le x; omega
  rw [List.sum_map_add] at h2
  simp only [cE, cD]
  rw [sum_ones] at h2
  omega

/-- The count of a stack is at most its size. -/
theorem cS_le (st : List Entry) : cS st ≤ BitEncoding.size StB st := by
  rw [list_size]
  have h2 : (st.map fun e => cE e + 1).sum ≤ (st.map fun e => BitEncoding.size EnB e + 1).sum :=
    List.sum_le_sum fun e _ => by have := cE_le e; omega
  rw [List.sum_map_add] at h2
  simp only [cS]
  rw [sum_ones] at h2
  omega

/-- The output measure of a stack is at most its count. -/
theorem oS_le_cS (st : List Entry) : oS st ≤ cS st := by
  unfold oS cS
  have : (st.map fun e => (e.2.1.map fun x => x.2.2.length).sum).sum ≤ (st.map cE).sum := by
    apply List.sum_le_sum
    intro e _
    unfold cE
    have : (e.2.1.map fun x => x.2.2.length).sum ≤ (e.2.1.map cV).sum :=
      List.sum_le_sum fun x _ => by unfold cV; omega
    omega
  omega

local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)

/-- Every input item satisfies the bound at the size of the items. -/
theorem okI_size {entries : List (ExprToken × List ℕ)} {it : ExprToken × List ℕ} (h : it ∈ entries) :
    OkI ((listBitEncoding TLB).size entries) it := by
  have hs := mem_size_le TLB h
  rw [prodBitEncoding_size, prodBitEncoding_size] at hs
  have hl := len_le_size NB it.1.2
  refine ⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega), ?_,
    fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega)⟩
  calc it.1.2.length < 2 ^ it.1.2.length := Nat.lt_two_pow_self
    _ ≤ 2 ^ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-! ## Coded vertices with grow positions and twists -/

local notation "ON" => optionBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "GB" => prodBitEncoding (optionBitEncoding natBitEncoding)
  (listBitEncoding (listBitEncoding natBitEncoding))
local notation "XB" => prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))
local notation "XL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding))))
local notation "XEnB" => prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
    (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
    (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "XStB" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
    (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
    (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))

/-- The count of a grow position with twists. -/
def cG (g : Option ℕ × List (List ℕ)) : ℕ := 3 + g.2.length + (g.2.map List.length).sum

/-- The count of a coded vertex with its grow position and twists. -/
def cX (x : XCode) : ℕ := cV x.1 + cG x.2

/-- The count of an entry of the tree reading. -/
def cXE (e : XEntry) : ℕ := 2 + (e.2.1.map cX).sum + e.2.1.length + cD e.2.2

/-- **The count of a stack of the tree reading.** -/
def cXS (st : List XEntry) : ℕ := 1 + (st.map cXE).sum + st.length

/-- The number of outputs and twist lists of a list of coded vertices. -/
def oX (vs : List XCode) : ℕ := (vs.map fun x => x.1.2.2.length + x.2.2.length).sum

/-- The number of outputs and twist lists of a stack. -/
def oXS (st : List XEntry) : ℕ := (st.map fun e => oX e.2.1).sum

/-- The naturals of a grow position with twists lie below `2 ^ β`. -/
def okG (β : ℕ) (g : Option ℕ × List (List ℕ)) : Prop :=
  (∀ q, g.1 = some q → q < 2 ^ β) ∧ ∀ tw ∈ g.2, ∀ n ∈ tw, n < 2 ^ β

/-- The naturals of a coded vertex with its grow position and twists lie below `2 ^ β`. -/
def OkX (β : ℕ) (x : XCode) : Prop := OkV β x.1 ∧ okG β x.2

/-- The naturals of an entry of the tree reading lie below `2 ^ β`. -/
def OkXE (β : ℕ) (e : XEntry) : Prop := e.1 < 2 ^ β ∧ (∀ x ∈ e.2.1, OkX β x) ∧ OkD β e.2.2

/-- **The naturals of a stack of the tree reading lie below `2 ^ β`.** -/
def OkXS (β : ℕ) (st : List XEntry) : Prop := ∀ e ∈ st, OkXE β e

/-- The size of a bounded growth record is bounded by its count. -/
theorem grow_size_le {β : ℕ} (g : Option ℕ × List (List ℕ)) (h : okG β g) :
    BitEncoding.size GB g ≤ 8 * cG g * (β + 2) := by
  obtain ⟨h1, h2⟩ := h
  rw [prodBitEncoding_size, list_size NL g.2]
  have hg : BitEncoding.size ON g.1 ≤ β + 1 := by
    cases hq : g.1 with
    | none => simp
    | some q => have := nat_size_le (h1 q hq); rw [optionBitEncoding_size_some]; omega
  have ht : (g.2.map fun tw => BitEncoding.size NL tw + 1).sum ≤
      (g.2.map fun tw => 2 * (β + 2) * tw.length + (2 * (β + 2) + 1)).sum :=
    sum_le_sum_map _ _ _ fun tw hmem => by have := natList_size_le tw (h2 tw hmem); nlinarith
  have hs : (g.2.map fun tw => 2 * (β + 2) * tw.length + (2 * (β + 2) + 1)).sum =
      2 * (β + 2) * (g.2.map List.length).sum + (2 * (β + 2) + 1) * g.2.length := by
    rw [List.sum_map_add, List.sum_map_mul_left]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  rw [hs] at ht
  simp only [cG]
  generalize (g.2.map fun tw => BitEncoding.size NL tw + 1).sum = A at ht ⊢
  generalize (g.2.map List.length).sum = C at ht ⊢
  generalize g.2.length = N at ht ⊢
  nlinarith

/-- The size of a bounded extended vertex is bounded by its count. -/
theorem xvertex_size_le {β : ℕ} (x : XCode) (h : OkX β x) : BitEncoding.size XB x ≤ 64 * cX x * (β + 2) := by
  rw [prodBitEncoding_size]
  have := vertex_size_le x.1 h.1
  have := grow_size_le x.2 h.2
  have : 3 ≤ cG x.2 := by simp only [cG]; omega
  simp only [cX]
  nlinarith

/-- The size of a bounded extended entry is bounded by its count. -/
theorem xentry_size_le {β : ℕ} (e : XEntry) (h : OkXE β e) : BitEncoding.size XEnB e ≤ 256 * cXE e * (β + 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [prodBitEncoding_size, prodBitEncoding_size, list_size XB e.2.1]
  have hv := nat_size_le h1
  have hd := desc_size_le e.2.2 h3
  have hx : (e.2.1.map fun x => BitEncoding.size XB x + 1).sum ≤ (e.2.1.map fun x => 64 * (β + 2) * cX x + 1).sum :=
    sum_le_sum_map _ _ _ fun x hmem => by have := xvertex_size_le x (h2 x hmem); nlinarith
  have hs : (e.2.1.map fun x => 64 * (β + 2) * cX x + 1).sum = 64 * (β + 2) * (e.2.1.map cX).sum + e.2.1.length := by
    rw [List.sum_map_add, List.sum_map_mul_left]; simp
  simp only [cXE]
  nlinarith

/-- **The size of a stack of the tree reading** is at most a constant times its count times its
bit bound. -/
theorem xstackSize_le {β : ℕ} (st : List XEntry) (h : OkXS β st) :
    BitEncoding.size XStB st ≤ 512 * cXS st * (β + 2) := by
  rw [list_size]
  have hx : (st.map fun e => BitEncoding.size XEnB e + 1).sum ≤ (st.map fun e => 256 * (β + 2) * cXE e + 1).sum :=
    sum_le_sum_map _ _ _ fun e hmem => by have := xentry_size_le e (h e hmem); nlinarith
  have hs : (st.map fun e => 256 * (β + 2) * cXE e + 1).sum = 256 * (β + 2) * (st.map cXE).sum + st.length := by
    rw [List.sum_map_add, List.sum_map_mul_left]; simp
  simp only [cXS]
  nlinarith

/-- Moving positions keeps the extended count. -/
theorem cX_moveX (f : ℕ → ℕ) (x : XCode) : cX (moveX f x) = cX x := by
  simp [cX, moveX, cV_moveC, cG]

/-- Closing a position does not increase the extended count. -/
theorem cX_closeX (p : ℕ) (x : XCode) : cX (closeX p x) ≤ cX x := by
  simp only [cX, closeX]
  have := cV_closeC p x.1
  omega

/-- Reading at a position increases the extended count by at most the number of outputs. -/
theorem cX_readX (p i : ℕ) (x : XCode) : cX (readX p i x) ≤ cX x + x.1.2.2.length := by
  simp only [cX, readX]
  have := cV_readC p i x.1
  omega

/-- The twists keep their number. -/
theorem length_twistC (L c : ℕ) (outs : List (Option (ℕ × List ℕ))) (tws : List (List ℕ)) :
    (twistC L c outs tws).length = tws.length := by
  simp [twistC]

/-- Extending each list by at most one entry increases the total length by at most the number of
lists. -/
theorem sum_mapIdx_length (F : ℕ → List ℕ → List ℕ) (hF : ∀ j tw, (F j tw).length ≤ tw.length + 1) :
    ∀ tws : List (List ℕ), ((tws.mapIdx F).map List.length).sum ≤ (tws.map List.length).sum + tws.length
  | [] => by simp
  | tw :: tws => by
    have := sum_mapIdx_length (fun i => F (i + 1)) (fun j tw => hF (j + 1) tw) tws
    have := hF 0 tw
    simp only [List.mapIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The twists increase the total length by at most the number of lists. -/
theorem sum_twistC (L c : ℕ) (outs : List (Option (ℕ × List ℕ))) (tws : List (List ℕ)) :
    ((twistC L c outs tws).map List.length).sum ≤ (tws.map List.length).sum + tws.length :=
  sum_mapIdx_length _ (fun j tw => by split_ifs <;> simp) tws

/-- Every twist list is an old twist list, possibly extended by `c`. -/
theorem mem_twistC {L c : ℕ} {outs : List (Option (ℕ × List ℕ))} {tws : List (List ℕ)} {tw : List ℕ}
    (h : tw ∈ twistC L c outs tws) : ∃ tw' ∈ tws, tw = tw' ∨ tw = tw' ++ [c] := by
  unfold twistC at h
  rw [List.mem_mapIdx] at h
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨tws[j], List.getElem_mem hj, ?_⟩
  split_ifs <;> simp

variable (X : XTables)

/-- Transport increases the extended count by at most the number of outputs. -/
theorem cX_transportX (L c : ℕ) (x : XCode) : cX (transportX X L c x) ≤ cX x + x.2.2.length := by
  simp only [cX, transportX, cG, cV_transportC, length_twistC]
  have := sum_twistC L c x.1.2.2 x.2.2
  have h2 := cV_transportC X.toFoldTables L c x.1
  omega

/-- Transport keeps the number of outputs. -/
theorem length_transportX (L c : ℕ) (x : XCode) :
    (transportX X L c x).1.2.2.length = x.1.2.2.length ∧ (transportX X L c x).2.2.length = x.2.2.length := by
  simp [transportX, length_transportC, length_twistC]

/-- A fresh extended vertex has count `5 + |labs| + 4 m`. -/
theorem cX_freshX (k : ℕ) (labs : List ℕ) (p m : ℕ) (g : Option ℕ) :
    cX (freshX k labs p m g) = 5 + labs.length + 4 * m := by
  simp only [cX, freshX, cV_freshC, cG, List.length_replicate, List.map_replicate, List.length_nil,
    List.sum_replicate, smul_eq_mul, mul_zero]
  omega

/-- The extended vertex bound is monotone. -/
theorem okX_mono {β β' : ℕ} (h : β ≤ β') {x : XCode} (hx : OkX β x) : OkX β' x := by
  have hp : 2 ^ β ≤ 2 ^ β' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3⟩ := hx
  exact ⟨okV_mono h h1, fun q hq => by have := h2 q hq; omega,
    fun tw htw n hn => by have := h3 tw htw n hn; omega⟩

/-- Moving positions into the larger bound keeps the extended bound. -/
theorem okX_moveX {β β' : ℕ} (h : β ≤ β') (f : ℕ → ℕ) (hf : ∀ q, q < 2 ^ β → f q < 2 ^ β') {x : XCode}
    (hx : OkX β x) : OkX β' (moveX f x) := by
  have hp : 2 ^ β ≤ 2 ^ β' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨okV_moveC h f hf h1, fun q hq => ?_, fun tw htw n hn => by have := h3 tw htw n hn; omega⟩
  simp only [moveX, Option.map_eq_some_iff] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  exact hf _ (h2 q' hq')

/-- Closing a position keeps the extended bound. -/
theorem okX_closeX {β : ℕ} (p : ℕ) {x : XCode} (hx : OkX β x) : OkX β (closeX p x) :=
  ⟨okV_closeC p hx.1, hx.2⟩

/-- Reading a value below `2 ^ β` keeps the extended bound. -/
theorem okX_readX {β : ℕ} (p i : ℕ) (hi : i < 2 ^ β) {x : XCode} (hx : OkX β x) : OkX β (readX p i x) :=
  ⟨okV_readC p i hi hx.1, hx.2⟩

/-- Transport by a code below `2 ^ β` keeps the extended bound. -/
theorem okX_transportX {β : ℕ} (L c : ℕ) (hc : c < 2 ^ β)
    (hact : ∀ a i, i < 2 ^ β → X.actNat c a i < 2 ^ β) {x : XCode} (hx : OkX β x) :
    OkX β (transportX X L c x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨okV_transportC X.toFoldTables le_rfl L c hact h1, h2, fun tw htw n hn => ?_⟩
  obtain ⟨tw', htw', rfl | rfl⟩ := mem_twistC htw
  · exact h3 _ htw' n hn
  · simp only [List.mem_append, List.mem_singleton] at hn
    rcases hn with hn | rfl
    · exact h3 _ htw' n hn
    · exact hc

/-- A fresh extended vertex with positions below `2 ^ β` satisfies the bound. -/
theorem okX_freshX {β : ℕ} (k : ℕ) (labs : List ℕ) (p m : ℕ) (g : Option ℕ) (hk : k < 2 ^ β)
    (hl : ∀ n ∈ labs, n < 2 ^ β) (hpm : p + m ≤ 2 ^ β) (hg : ∀ q, g = some q → q < 2 ^ β) :
    OkX β (freshX k labs p m g) :=
  ⟨okV_freshC k labs p m hk hl hpm, hg, fun tw htw n hn => by
    simp only [freshX, List.mem_replicate] at htw
    rw [htw.2] at hn
    simp at hn⟩

variable {X}

/-- The step vertices of bounded data are bounded at the next width. -/
theorem stepVertsX_ok {M B : ℕ} (hT : TableBound X.toFoldTables M B) (vs : List XCode) (g₃ : ℕ) (d : Desc)
    (hvs : ∀ x ∈ vs, OkX B x) (hg : g₃ < 2 ^ B) (hd : OkD B d) :
    ∀ x ∈ stepVerts X vs g₃ d, OkX (B + 1) x := by
  have hp : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ]; ring
  have hgd := fun i => getD_lt d.2 hd.2 i
  have hm := hT.out_len (d.2.getD 1 0)
  have hM := hT.M_lt
  have h0 := hgd 0
  have h1 := hgd 1
  have h2 := hgd 2
  have h3 := hgd 3
  have h4 := hgd 4
  have h5 := hgd 5
  have h6 := hgd 6
  have hlabs : ∀ n ∈ [g₃, d.2.getD 2 0, d.2.getD 3 0, d.2.getD 4 0, d.2.getD 6 0, d.2.getD 5 0],
      n < 2 ^ (B + 1) := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  unfold stepVerts
  split_ifs with h7 he h8
  · intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨x', hx', rfl⟩ | rfl
    · apply okX_moveX (by omega) _ _ (okX_transportX X _ _ h5
        (fun a i hi => actNat_lt hT _ a i hi) (hvs x' hx'))
      intro q hq
      split_ifs <;> omega
    · exact okX_freshX _ _ _ _ _ (by omega) hlabs (by omega) (by simp)
  · intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨x', hx', rfl⟩ | rfl
    · apply okX_moveX (by omega) _ _ (okX_closeX _ (okX_transportX X _ _ h5
        (fun a i hi => actNat_lt hT _ a i hi) (hvs x' hx')))
      intro q hq
      split_ifs <;> omega
    · exact okX_freshX _ _ _ _ _ (by omega) hlabs (by omega)
        (fun q hq => by simp only [Option.some.injEq] at hq; omega)
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    exact okX_mono (by omega) (okX_readX _ _ h1 (hvs x' hx'))
  · exact fun x hx => okX_mono (by omega) (hvs x hx)

/-- The output measure of a concatenation is the sum. -/
theorem oX_append (vs ws : List XCode) : oX (vs ++ ws) = oX vs + oX ws := by
  simp [oX]

/-- The step vertices raise the summed count plus length by at most the output measure plus `12 + 4
    M`, and the output measure by at most `2 M`. -/
theorem stepVertsX_count {M B : ℕ} (hT : TableBound X.toFoldTables M B) (vs : List XCode) (g₃ : ℕ) (d : Desc) :
    ((stepVerts X vs g₃ d).map cX).sum + (stepVerts X vs g₃ d).length ≤
      (vs.map cX).sum + vs.length + oX vs + 12 + 4 * M ∧
    oX (stepVerts X vs g₃ d) ≤ oX vs + 2 * M := by
  have hm := hT.out_len (d.2.getD 1 0)
  have hlen : ∀ (F : XCode → XCode), (∀ x, (F x).1.2.2.length = x.1.2.2.length ∧
      (F x).2.2.length = x.2.2.length) → oX (vs.map F) = oX vs := fun F hF => by
    unfold oX; rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x _ => by simp [hF x])
  have hcount : ∀ (F : XCode → XCode), (∀ x, cX (F x) ≤ cX x + x.2.2.length) →
      ((vs.map F).map cX).sum ≤ (vs.map cX).sum + oX vs := fun F hF => by
    rw [List.map_map]
    have := List.sum_le_sum (l := vs) (f := cX ∘ F) (g := fun x => cX x + (x.1.2.2.length + x.2.2.length))
      (fun x _ => by have := hF x; simp only [Function.comp_apply]; omega)
    rw [List.sum_map_add] at this
    unfold oX
    exact this
  have hfresh : ∀ (g : Option ℕ), cX (freshX (d.2.getD 1 0) [g₃, d.2.getD 2 0, d.2.getD 3 0, d.2.getD 4 0,
      d.2.getD 6 0, d.2.getD 5 0] (d.2.getD 0 0) (X.outLetters (d.2.getD 1 0)).length g) ≤ 11 + 4 * M := by
    intro g; rw [cX_freshX]; simp only [List.length_cons, List.length_nil]; omega
  have hfo : ∀ (g : Option ℕ), oX [freshX (d.2.getD 1 0) [g₃, d.2.getD 2 0, d.2.getD 3 0, d.2.getD 4 0,
      d.2.getD 6 0, d.2.getD 5 0] (d.2.getD 0 0) (X.outLetters (d.2.getD 1 0)).length g] ≤ 2 * M := by
    intro g
    simp only [oX, freshX, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, length_freshC,
      List.length_replicate]
    omega
  unfold stepVerts
  split_ifs with h7 he h8
  · have a := hlen (fun x => moveX (fun q => if d.2.getD 0 0 ≤ q then q + (X.outLetters (d.2.getD 1 0)).length
      else q) (transportX X (d.2.getD 0 0) (d.2.getD 5 0) x)) (fun x => by
        simpa [moveX, length_moveC] using length_transportX X (d.2.getD 0 0) (d.2.getD 5 0) x)
    have b := hcount (fun x => moveX (fun q => if d.2.getD 0 0 ≤ q then q + (X.outLetters (d.2.getD 1 0)).length
      else q) (transportX X (d.2.getD 0 0) (d.2.getD 5 0) x)) (fun x => by
        rw [cX_moveX]; exact cX_transportX X _ _ x)
    have c := hfresh none
    have e := hfo none
    simp only [List.map_append, List.sum_append, List.length_append, List.length_map, oX_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at a b c e ⊢
    constructor <;> omega
  · have a := hlen (fun x => moveX (fun q => if d.2.getD 0 0 < q then q + (X.outLetters (d.2.getD 1 0)).length - 1
      else q) (closeX (d.2.getD 0 0) (transportX X (d.2.getD 0 0) (d.2.getD 5 0) x))) (fun x => by
        simpa [moveX, closeX, length_moveC, length_closeC] using
          length_transportX X (d.2.getD 0 0) (d.2.getD 5 0) x)
    have b := hcount (fun x => moveX (fun q => if d.2.getD 0 0 < q then q + (X.outLetters (d.2.getD 1 0)).length - 1
      else q) (closeX (d.2.getD 0 0) (transportX X (d.2.getD 0 0) (d.2.getD 5 0) x))) (fun x => by
        rw [cX_moveX]
        have := cX_closeX (d.2.getD 0 0) (transportX X (d.2.getD 0 0) (d.2.getD 5 0) x)
        have := cX_transportX X (d.2.getD 0 0) (d.2.getD 5 0) x
        omega)
    have c := hfresh (some (d.2.getD 0 0))
    have e := hfo (some (d.2.getD 0 0))
    simp only [List.map_append, List.sum_append, List.length_append, List.length_map, oX_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at a b c e ⊢
    constructor <;> omega
  · have a := hlen (readX (d.2.getD 0 0) (d.2.getD 1 0)) (fun x => by simp [readX, length_readC])
    rw [List.map_map]
    have := List.sum_le_sum (l := vs) (f := cX ∘ readX (d.2.getD 0 0) (d.2.getD 1 0))
      (g := fun x => cX x + (x.1.2.2.length + x.2.2.length))
      (fun x _ => by have := cX_readX (d.2.getD 0 0) (d.2.getD 1 0) x; simp only [Function.comp_apply]; omega)
    rw [List.sum_map_add] at this
    simp only [List.length_map]
    unfold oX at a ⊢
    constructor <;> omega
  · constructor <;> omega

local notation "xdflt" => ((0, ([], (0, []))) : XEntry)

/-- The default extended entry is bounded. -/
theorem okXE_dflt (B : ℕ) : OkXE B xdflt :=
  ⟨Nat.two_pow_pos B, by simp, Nat.two_pow_pos B, by simp⟩

/-- The extended entry bound is monotone. -/
theorem okXE_mono {B B' : ℕ} (h : B ≤ B') {e : XEntry} (he : OkXE B e) : OkXE B' e := by
  have hp : 2 ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by omega) h
  obtain ⟨h1, h2, h3, h4⟩ := he
  exact ⟨by omega, fun x hx => okX_mono h (h2 x hx), by omega, fun n hn => by have := h4 n hn; omega⟩

/-- The extended stack bound is monotone. -/
theorem okXS_mono {B B' : ℕ} (h : B ≤ B') {st : List XEntry} (hs : OkXS B st) : OkXS B' st :=
  fun e he => okXE_mono h (hs e he)

/-- The extended stack measure splits off the top two entries. -/
theorem xstack_parts (st : List XEntry) :
    cXE (st[0]?.getD xdflt) + cXE (st[1]?.getD xdflt) + ((st.drop 2).map cXE).sum + (st.drop 2).length + 1 ≤
      cXS st + 10 ∧
    oX (st[0]?.getD xdflt).2.1 + oX (st[1]?.getD xdflt).2.1 + oXS (st.drop 2) = oXS st := by
  rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [cXS, cXE, cD, oX, oXS]
  · simp [cXS, oXS, oX, cXE, cD]; omega
  · simp [cXS, oXS, oX]; omega

/-- A bounded extended stack has bounded top entries and a bounded rest. -/
theorem xstack_ok {B : ℕ} {st : List XEntry} (h : OkXS B st) :
    OkXE B (st[0]?.getD xdflt) ∧ OkXE B (st[1]?.getD xdflt) ∧ OkXS B (st.drop 2) := by
  rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact ⟨okXE_dflt B, okXE_dflt B, by simp [OkXS]⟩
  · exact ⟨h a (by simp), okXE_dflt B, by simp [OkXS]⟩
  · exact ⟨h a (by simp), h b (by simp), fun e he => h e (by simp at he ⊢; right; right; exact he)⟩

/-- Moving positions keeps the sum of the extended counts. -/
theorem sum_cX_move (f : ℕ → ℕ) (vs : List XCode) : ((vs.map (moveX f)).map cX).sum = (vs.map cX).sum := by
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => cX_moveX f x)

/-- Moving positions keeps the extended output measure. -/
theorem oX_move (f : ℕ → ℕ) (vs : List XCode) : oX (vs.map (moveX f)) = oX vs := by
  unfold oX
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by simp [moveX, length_moveC])

/-- **The token step keeps the naturals below the next power.** -/
theorem foldStep_ok {M B : ℕ} (hT : TableBound X.toFoldTables M B) (h9 : 9 < 2 ^ B) (st : List XEntry)
    (it : ExprToken × List ℕ) (hs : OkXS B st) (hi : OkI B it) : OkXS (B + 1) (foldStep X st it) := by
  obtain ⟨he0, he1, hrest⟩ := xstack_ok hs
  have hp : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ]; ring
  have hc : it.2.getD 0 0 < 2 ^ B := getD_lt it.2 hi.2.2.2 0
  have hk : it.1.2.getD 0 0 < 2 ^ B := getD_lt it.1.2 hi.2.1 0
  have hm := hT.out_len (it.1.2.getD 0 0)
  have hM := hT.M_lt
  have hrest' : ∀ e ∈ st.drop 2, OkXE (B + 1) e := fun e he => okXE_mono (by omega) (hrest e he)
  have hst' : ∀ e ∈ st, OkXE (B + 1) e := fun e he => okXE_mono (by omega) (hs e he)
  have hleaf := okD_leafDesc h9 it.1 it.2 hi
  unfold foldStep
  split_ifs with h3 h4 h0 h1
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨by have := he0.1; omega, stepVertsX_ok hT _ _ _ he1.2.1 hc he0.2.2, by simp; omega, by simp⟩
    · exact hrest' e he
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨by have := he0.1; have := he1.1; omega, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨x', hx', rfl⟩
        · exact okX_mono (by omega) (he1.2.1 x hx)
        · exact okX_moveX (by omega) _ (fun q hq => by have := he1.1; omega) (he0.2.1 x' hx')
      · exact okD_mono' (by omega) (okD_tensorDesc h9 _ hc _ _ he1.2.2 he0.2.2)
    · exact hrest' e he
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨by omega, ?_, okD_mono' (by omega) hleaf⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact okX_freshX _ _ _ _ _ (by omega) (fun n hn => by simp only [List.mem_singleton] at hn; omega)
        (by omega) (by simp)
    · exact hst' e he
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨by have := hi.2.2.1; omega, by simp, okD_mono' (by omega) hleaf⟩
    · exact hst' e he
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨by omega, by simp, okD_mono' (by omega) hleaf⟩
    · exact hst' e he

/-- The extended stack count of `e :: st` adds the count of `e` and one. -/
theorem cXS_cons (e : XEntry) (st : List XEntry) : cXS (e :: st) = cXS st + cXE e + 1 := by
  simp [cXS]; ring

/-- The extended output measure of `e :: st` adds that of `e`. -/
theorem oXS_cons (e : XEntry) (st : List XEntry) : oXS (e :: st) = oXS st + oX e.2.1 := by
  simp [oXS]; ring

/-- **The token step adds a bounded count and at most `2 M` outputs and twist lists.** -/
theorem foldStep_count {M B : ℕ} (hT : TableBound X.toFoldTables M B) (st : List XEntry)
    (it : ExprToken × List ℕ) :
    cXS (foldStep X st it) ≤ cXS st + oXS st + 40 + 4 * M ∧ oXS (foldStep X st it) ≤ oXS st + 2 * M := by
  obtain ⟨hp1, hp2⟩ := xstack_parts st
  have hm := hT.out_len (it.1.2.getD 0 0)
  unfold foldStep
  split_ifs with h3 h4 h0 h1
  · obtain ⟨hc1, hc2⟩ := stepVertsX_count hT (st[1]?.getD xdflt).2.1 (it.2.getD 0 0) (st[0]?.getD xdflt).2.2
    simp only [cXS, oXS, List.map_cons, List.sum_cons, List.length_cons] at hp1 hp2 ⊢
    simp only [cXE, cD, List.length_nil] at hp1 ⊢
    constructor <;> omega
  · simp only [cXS, oXS, List.map_cons, List.sum_cons, List.length_cons] at hp1 hp2 ⊢
    have h1 := sum_cX_move (· + (st[1]?.getD xdflt).1) (st[0]?.getD xdflt).2.1
    have h2 := oX_move (· + (st[1]?.getD xdflt).1) (st[0]?.getD xdflt).2.1
    have h3 := cD_tensorDesc (it.2.getD 0 0) (st[1]?.getD xdflt).2.2 (st[0]?.getD xdflt).2.2
    simp only [cXE, List.map_append, List.sum_append, List.length_append, List.length_map, oX_append] at hp1 ⊢
    unfold cD at h3 hp1 ⊢
    constructor <;> omega
  · rw [cXS_cons, oXS_cons]
    have := cD_leafDesc it.1 it.2
    have hf := cX_freshX (it.1.2.getD 0 0) [it.2.getD 0 0] 0 (X.outLetters (it.1.2.getD 0 0)).length none
    have ho : oX [freshX (it.1.2.getD 0 0) [it.2.getD 0 0] 0 (X.outLetters (it.1.2.getD 0 0)).length none] =
        2 * (X.outLetters (it.1.2.getD 0 0)).length := by
      simp only [oX, freshX, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, length_freshC,
        List.length_replicate]
      omega
    simp only [List.length_cons, List.length_nil] at hf
    simp only [cXE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil]
    constructor <;> omega
  · rw [cXS_cons, oXS_cons]
    have := cD_leafDesc it.1 it.2
    simp only [cXE, List.map_nil, List.sum_nil, List.length_nil, oX]
    constructor <;> omega
  · rw [cXS_cons, oXS_cons]
    have := cD_leafDesc it.1 it.2
    simp only [cXE, List.map_nil, List.sum_nil, List.length_nil, oX]
    constructor <;> omega

/-- **The bounds along a word of tokens.** -/
theorem fold_bounds {M : ℕ} : ∀ (cs : List (ExprToken × List ℕ)) (st : List XEntry) (B : ℕ),
    TableBound X.toFoldTables M B → 9 < 2 ^ B → OkXS B st → (∀ it ∈ cs, OkI B it) →
      OkXS (B + cs.length) (cs.foldl (foldStep X) st) ∧
      oXS (cs.foldl (foldStep X) st) ≤ oXS st + 2 * M * cs.length ∧
      cXS (cs.foldl (foldStep X) st) ≤ cXS st + cs.length * (oXS st + 2 * M * cs.length + 40 + 4 * M)
  | [], st, B, _, _, hs, _ => by simpa using hs
  | it :: cs, st, B, hT, h9, hs, hi => by
    have hok := foldStep_ok hT h9 st it hs (hi it (by simp))
    obtain ⟨hc, ho⟩ := foldStep_count hT st it
    have hp : 2 ^ B ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨r1, r2, r3⟩ := fold_bounds cs (foldStep X st it) (B + 1) (hT.mono (by omega)) (by omega) hok
      (fun it' hit => okI_mono (by omega) (hi it' (by simp [hit])))
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [show B + (cs.length + 1) = B + 1 + cs.length by ring]; exact r1, by nlinarith, ?_⟩
    have : cs.length * (oXS (foldStep X st it) + 2 * M * cs.length + 40 + 4 * M) ≤
        cs.length * (oXS st + 2 * M * (cs.length + 1) + 40 + 4 * M) := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith

/-- Every extended stack satisfies the bound at its own size. -/
theorem okXS_size (st : List XEntry) : OkXS (BitEncoding.size XStB st) st := by
  intro e he
  have he' := mem_size_le XEnB he
  rw [prodBitEncoding_size, prodBitEncoding_size] at he'
  refine ⟨lt_pow_size (by omega), fun x hx => ?_, ?_⟩
  · have hx' := mem_size_le XB hx
    rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size] at hx'
    refine ⟨⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega), ?_⟩, ?_, ?_⟩
    · intro o ho y hy
      subst hy
      have ho' := mem_size_le OB ho
      rw [optionBitEncoding_size_some, prodBitEncoding_size] at ho'
      exact ⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega)⟩
    · intro q hq
      rw [hq, optionBitEncoding_size_some] at hx'
      exact lt_pow_size (by omega)
    · intro tw htw n hn
      have := mem_size_le NL htw
      have := mem_size_le NB hn
      exact lt_pow_size (by omega)
  · rw [prodBitEncoding_size] at he'
    exact ⟨lt_pow_size (by omega), fun n hn => lt_pow_size (by have := mem_size_le NB hn; omega)⟩

/-- The count of a growth record is at most its size. -/
theorem cG_le (g : Option ℕ × List (List ℕ)) : cG g ≤ BitEncoding.size GB g := by
  rw [prodBitEncoding_size, list_size NL g.2]
  have h2 : (g.2.map fun tw => tw.length + 1).sum ≤ (g.2.map fun tw => BitEncoding.size NL tw + 1).sum :=
    List.sum_le_sum fun tw _ => by have := len_le_size NB tw; omega
  rw [List.sum_map_add, sum_ones] at h2
  have h3 : 1 ≤ BitEncoding.size ON g.1 := by cases g.1 <;> simp
  simp only [cG]
  omega

/-- The count of an extended vertex is at most its size. -/
theorem cX_le (x : XCode) : cX x ≤ BitEncoding.size XB x := by
  rw [prodBitEncoding_size]
  have := cV_le x.1
  have := cG_le x.2
  simp only [cX]
  omega

/-- The count of an extended entry is at most its size. -/
theorem cXE_le (e : XEntry) : cXE e ≤ BitEncoding.size XEnB e := by
  rw [prodBitEncoding_size, prodBitEncoding_size, list_size XB e.2.1, prodBitEncoding_size]
  have h1 := len_le_size NB e.2.2.2
  have h2 : (e.2.1.map fun x => cX x + 1).sum ≤ (e.2.1.map fun x => BitEncoding.size XB x + 1).sum :=
    List.sum_le_sum fun x _ => by have := cX_le x; omega
  rw [List.sum_map_add] at h2
  simp only [cXE, cD]
  rw [sum_ones] at h2
  omega

/-- The count of an extended stack is at most its size. -/
theorem cXS_le (st : List XEntry) : cXS st ≤ BitEncoding.size XStB st := by
  rw [list_size]
  have h2 : (st.map fun e => cXE e + 1).sum ≤ (st.map fun e => BitEncoding.size XEnB e + 1).sum :=
    List.sum_le_sum fun e _ => by have := cXE_le e; omega
  rw [List.sum_map_add] at h2
  simp only [cXS]
  rw [sum_ones] at h2
  omega

/-- The extended output measure of a stack is at most its count. -/
theorem oXS_le_cXS (st : List XEntry) : oXS st ≤ cXS st := by
  unfold oXS cXS
  have : (st.map fun e => oX e.2.1).sum ≤ (st.map cXE).sum := by
    apply List.sum_le_sum
    intro e _
    unfold cXE oX
    have : (e.2.1.map fun x => x.1.2.2.length + x.2.2.length).sum ≤ (e.2.1.map cX).sum :=
      List.sum_le_sum fun x _ => by unfold cX cV cG; omega
    omega
  omega

/-- **Every intermediate stack of the vertex reading is polynomial in the input.** -/
theorem foldStep_prefixBound {M tb : ℕ} (hT : TableBound X.toFoldTables M tb) :
    SymPlGH.Complexity.TM2ThreadedListFold.IntermediateStateSizeBound XStB TLB
      (fun p => foldStep X p.1 p.2) (monomialMajorant (512 * (42 + 6 * M) * (tb + 8)) 3) := by
  intro st entries consumed remaining hsplit
  change BitEncoding.size XStB (consumed.foldl (foldStep X) st) ≤ _
  subst hsplit
  set Y := (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding XStB TLB).size (st, consumed ++ remaining)
  have hY : Y = 2 * BitEncoding.size XStB st + 1 + (listBitEncoding TLB).size (consumed ++ remaining) :=
    prodBitEncoding_size _ _ _
  set E := (listBitEncoding TLB).size (consumed ++ remaining)
  set B := max (BitEncoding.size XStB st) (max E (max tb 4))
  have hB4 : 4 ≤ B := by omega
  have h9 : 9 < 2 ^ B := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by omega) hB4)
  obtain ⟨hok, -, hc⟩ := fold_bounds consumed st B (hT.mono (by omega)) h9
    (okXS_mono (by omega) (okXS_size st))
    (fun it hit => okI_mono (by omega) (okI_size (List.mem_append_left remaining hit)))
  have hsz := xstackSize_le _ hok
  have hcS := cXS_le st
  have hoS := oXS_le_cXS st
  have ht : consumed.length ≤ E := by
    have := length_le_listBitEncodingSize TLB (consumed ++ remaining)
    rw [List.length_append] at this
    omega
  rw [monomialMajorant_eval]
  set x := Y + 1
  have hx1 : 1 ≤ x := by omega
  have hcSx : cXS st ≤ x := by omega
  have hoSx : oXS st ≤ x := by omega
  have htx : consumed.length ≤ x := by omega
  have hBx : B + consumed.length + 2 ≤ (tb + 8) * x := by
    have : B ≤ x + tb + 4 := by omega
    have : tb ≤ tb * x := Nat.le_mul_of_pos_right _ hx1
    rw [Nat.add_mul]
    omega
  have hcf : cXS (consumed.foldl (foldStep X) st) ≤ (42 + 6 * M) * x ^ 2 := by
    have h1 : consumed.length * (oXS st + 2 * M * consumed.length + 40 + 4 * M) ≤
        x * (x + 2 * M * x + 40 + 4 * M) :=
      Nat.mul_le_mul htx (by have := Nat.mul_le_mul_left (2 * M) htx; omega)
    have h3 : x ≤ x ^ 2 := by nlinarith
    have h4 : M * x ≤ M * x ^ 2 := Nat.mul_le_mul_left M h3
    have h2 : x * (x + 2 * M * x + 40 + 4 * M) ≤ (41 + 6 * M) * x ^ 2 := by nlinarith
    nlinarith
  calc BitEncoding.size XStB (consumed.foldl (foldStep X) st)
      ≤ 512 * cXS (consumed.foldl (foldStep X) st) * (B + consumed.length + 2) := hsz
    _ ≤ 512 * ((42 + 6 * M) * x ^ 2) * ((tb + 8) * x) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hcf) hBx
    _ = 512 * (42 + 6 * M) * (tb + 8) * x ^ 3 := by ring

local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

/-- The token step as a fold with its size envelope. -/
def foldProgram {M tb : ℕ} (hT : TableBound X.toFoldTables M tb) :
    Program (List XEntry × List (ExprToken × List ℕ)) (List XEntry)
      (SymPlGH.Complexity.TM2ThreadedListFold.inputEncoding XStB TLB) XStB :=
  threadedListFold XStB TLB (foldStepProgram X) (512 * (42 + 6 * M) * (tb + 8)) 3 (by
    have h : (foldStepProgram X).run = fun p => foldStep X p.1 p.2 := funext fun p => by
      rcases p with ⟨st, tok, labs⟩
      exact foldStepProgram_run X st tok labs
    rw [h]
    exact foldStep_prefixBound hT)

/-- Running the fold program folds the step over the items. -/
theorem foldProgram_run {M tb : ℕ} (hT : TableBound X.toFoldTables M tb) (st : List XEntry)
    (items : List (ExprToken × List ℕ)) : (foldProgram hT).run (st, items) = items.foldl (foldStep X) st := by
  unfold foldProgram
  rw [threadedListFold_run]
  induction items generalizing st with
  | nil => rfl
  | cons it items ih =>
    rw [List.foldl_cons, ← ih]
    rcases it with ⟨tok, labs⟩
    change SymPlGH.Complexity.TM2ThreadedListFold.foldWords _ ((foldStepProgram X).run (st, (tok, labs)), items) = _
    rw [foldStepProgram_run]

/-- **The vertices of an expression** from its token word and its label word. -/
def treeVerticesProgram {M tb : ℕ} (hT : TableBound X.toFoldTables M tb) :
    Program (List ExprToken × List ℕ) (List XCode) (prodBitEncoding (listBitEncoding TKB) NL) XL := by
  let I := prodBitEncoding (listBitEncoding TKB) NL
  let toks : Program (List ExprToken × List ℕ) (List ExprToken) I (listBitEncoding TKB) :=
    projectFirst (listBitEncoding TKB) NL
  let labs := PostfixProgram.postLabelsProgram
  let items := (zipFramedListsWithDefault TKB NL []).comp (toks.fanout labs)
  let st := (foldProgram hT).comp ((constant I XStB []).fanout items)
  let top := (selectFramedListGetD XEnB (0, ([], (0, [])))).comp ((constant I NB 0).fanout st)
  exact (projectFirst XL DB).comp ((projectSecond NB (prodBitEncoding XL DB)).comp top)

/-- **The vertex program computes the coded vertices** (`treeVertices`) with their grow positions
and twists, for tables of the output letters, the slot action and the coupons with empty input. -/
theorem treeVerticesProgram_run {M tb : ℕ} (hT : TableBound X.toFoldTables M tb) {n : ℕ}
    {S : CouponSignature n} {G : Type}
    {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {act : G → Fin n → ℕ → ℕ}
    (hout : ∀ k : Fin S.coupons, X.outLetters k.val = (S.output k).map Fin.val)
    (hact : ∀ (g : G) (a : Fin n) (i : ℕ), X.actNat (code g).val a.val i = act g a i)
    (hin : ∀ k : Fin S.coupons, k.val ∈ X.emptyIn ↔ S.input k = [])
    {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    (treeVerticesProgram hT).run (e.tokens, (Expr.encode code hr e ℓ).map Fin.val) =
      (treeVertices act e ℓ).map (codeX code) := by
  have hlen := (Expr.prefix_align code hr e ℓ 0).2.2.1
  simp (config := { zetaDelta := true }) only [treeVerticesProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, selectFramedListGetD_run]
  rw [PostfixProgram.postLabelsProgram_run code hr e ℓ,
    zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hlen.symm, foldProgram_run,
    foldl_foldStep code hr X hout hact hin e ℓ []]
  rfl

end TreeFold

end SymPlGH.Evaluation.Odd.Record

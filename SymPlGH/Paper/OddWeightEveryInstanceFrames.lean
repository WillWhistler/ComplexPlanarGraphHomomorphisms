module

public import SymPlGH.Paper.OddWeightEveryInstanceLists
public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# A frame of a product of relations from frames of the factors

For relations `S i` on tuples of length `N i`, the product relation on the concatenated tuples
(`productRelation`) holds when every block lies in its relation. From frames of the factors, given
as lists of rows, the rows of a frame of the product (`productRows`) are: for each factor `i` and
each row `r` of its frame, the concatenation of `r` at the place of `i` with the first rows of the
other frames; and no row if some frame has no row. This is the product of witness sets of
Section 12 (the closure operations of the closed families), in the form of Mal'tsev frames.

* `productRows_frame`: the product rows form a Mal'tsev frame of the product relation;
* `productRows_length`: every product row has the length of the concatenation.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open scoped BigOperators
open SymPlGH.Core

variable {α : Type} {m : ℕ} (N : Fin m → ℕ)

/-- The `i`-th block of a concatenated tuple. -/
def slice (t : Fin (∑ i, N i) → α) (i : Fin m) : Fin (N i) → α := fun j => t (finSigmaFinEquiv ⟨i, j⟩)

/-- The concatenation of a family of blocks. -/
def glue (v : ∀ i, Fin (N i) → α) : Fin (∑ i, N i) → α :=
  fun p => v (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

theorem slice_glue (v : ∀ i, Fin (N i) → α) (i : Fin m) : slice N (glue N v) i = v i := by
  funext j
  simp only [slice, glue]
  rw [Equiv.symm_apply_apply]

/-- The product relation: every block lies in its relation. -/
def productRelation (S : ∀ i, (Fin (N i) → α) → Prop) (t : Fin (∑ i, N i) → α) : Prop :=
  ∀ i, S i (slice N t i)

/-- The rows of the frame of a product: the concatenation of the first rows, and for each factor
and each of its rows the concatenation with that row at its place and the first rows elsewhere; no
row if some factor has none. -/
def productRows (W : Fin m → List (List α)) : List (List α) :=
  if ∃ i, W i = [] then []
  else (List.ofFn fun i => (W i).headD []).flatten :: (List.ofFn fun i => (W i).map fun r =>
    (List.ofFn fun i' => if i' = i then r else (W i').headD []).flatten).flatten

/-- The function of a list of a given length. -/
def listFun (r : List α) {n : ℕ} (h : r.length = n) : Fin n → α := fun j => r[j.val]'(by omega)

theorem ofFn_listFun (r : List α) {n : ℕ} (h : r.length = n) : List.ofFn (listFun r h) = r := by
  subst h
  exact List.ofFn_getElem

/-! ## Positions in a concatenation -/

/-- The start of the `i`-th block. -/
def blockStart (i : Fin m) : ℕ := ∑ k ∈ Finset.range i.val, (fun k => if hk : k < m then N ⟨k, hk⟩ else 0) k

theorem fse_val (i : Fin m) (j : Fin (N i)) :
    ((finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (N i)) : Fin (∑ i, N i)) : ℕ) =
      blockStart N i + j.val := by
  rw [finSigmaFinEquiv_apply]
  congr 1
  unfold blockStart
  rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < m then N ⟨k, h⟩ else 0) i.val]
  apply Finset.sum_congr rfl
  intro k _
  simp only [lt_trans k.isLt i.isLt, ↓reduceDIte]
  rfl

theorem blockStart_add_le {i i' : Fin m} (h : i' < i) : blockStart N i' + N i' ≤ blockStart N i := by
  have hsucc : ∑ k ∈ Finset.range (i'.val + 1), (fun k => if hk : k < m then N ⟨k, hk⟩ else 0) k =
      blockStart N i' + N i' := by
    rw [Finset.sum_range_succ]
    simp only [i'.isLt, ↓reduceDIte]
    rfl
  rw [← hsucc]
  unfold blockStart
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

/-- The positions of a concatenation are ordered by block, then within the block. -/
theorem fse_lt_iff (i i' : Fin m) (j : Fin (N i)) (j' : Fin (N i')) :
    (finSigmaFinEquiv (⟨i', j'⟩ : (i : Fin m) × Fin (N i))).val <
        (finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (N i))).val ↔
      i' < i ∨ ∃ _ : i' = i, j'.val < j.val := by
  rw [fse_val, fse_val]
  constructor
  · intro hlt
    rcases lt_trichotomy i' i with hii | hii | hii
    · exact Or.inl hii
    · subst hii
      exact Or.inr ⟨rfl, by omega⟩
    · have := blockStart_add_le N hii
      have := j.isLt
      omega
  · rintro (hii | ⟨rfl, hjj⟩)
    · have := blockStart_add_le N hii
      have := j'.isLt
      omega
    · omega

/-! ## Rows and tuples -/

theorem ofFn_eq_flatten_slices (t : Fin (∑ i, N i) → α) :
    List.ofFn t = (List.ofFn fun i => List.ofFn (slice N t i)).flatten :=
  ofFn_eq_flatten_blocks t

/-- A tuple whose list is a concatenation of rows of the right lengths has these rows as blocks. -/
theorem ofFn_slice_of_flatten (t : Fin (∑ i, N i) → α) (r : Fin m → List α)
    (hr : ∀ i, (r i).length = N i) (ht : List.ofFn t = (List.ofFn r).flatten) (i : Fin m) :
    List.ofFn (slice N t i) = r i := by
  have := eq_of_flatten_eq (List.ofFn fun i => List.ofFn (slice N t i)) (List.ofFn r)
    (by simp [List.map_ofFn, Function.comp_def, hr]) (by rw [← ofFn_eq_flatten_slices, ht])
  have h2 := congrArg (fun L => L[i.val]?) this
  simpa using h2

/-- The glued tuple of rows of the right lengths. -/
theorem ofFn_glue_listFun (r : Fin m → List α) (hr : ∀ i, (r i).length = N i) :
    List.ofFn (glue N (fun i => listFun (r i) (hr i))) = (List.ofFn r).flatten := by
  rw [ofFn_eq_flatten_slices]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [slice_glue, ofFn_listFun]

/-! ## The frame -/

variable {N}

theorem headD_mem {W : List (List α)} (h : W ≠ []) : W.headD [] ∈ W := by
  cases W with
  | nil => exact absurd rfl h
  | cons a l => simp

theorem productRows_length (W : Fin m → List (List α)) (hW : ∀ i, ∀ r ∈ W i, r.length = N i) :
    ∀ row ∈ productRows W, row.length = ∑ i, N i := by
  intro row hrow
  unfold productRows at hrow
  split_ifs at hrow with hempty
  · simp at hrow
  · simp only [not_exists] at hempty
    have hb : ∀ i', ((W i').headD []).length = N i' := fun i' => hW i' _ (headD_mem (hempty i'))
    rcases List.mem_cons.mp hrow with rfl | hrow
    · rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl (fun i' _ => hb i')
    obtain ⟨_, hl, hrow⟩ := List.mem_flatten.mp hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i' _
    simp only [Function.comp_apply]
    split_ifs with h
    · subst h; exact hW _ r hr
    · exact hb i'

/-- **The product rows are a Mal'tsev frame of the product relation.** -/
theorem productRows_frame (S : ∀ i, (Fin (N i) → α) → Prop) (W : Fin m → List (List α))
    (hW : ∀ i, ∀ r ∈ W i, r.length = N i)
    (hF : ∀ i, MalTsevFrame (S i) (fun v => List.ofFn v ∈ W i)) :
    MalTsevFrame (productRelation N S) (fun t => List.ofFn t ∈ productRows W) := by
  by_cases hempty : ∃ i, W i = []
  · have hrows : productRows W = [] := by unfold productRows; simp only [hempty, ↓reduceIte]
    obtain ⟨i0, hi0⟩ := hempty
    refine ⟨fun t ht => by simp [hrows] at ht, fun t ht => ?_, fun p first second hf _ _ => ?_⟩
    · obtain ⟨w, hw⟩ := (hF i0).nonempty_of_nonempty _ (ht i0)
      simp [hi0] at hw
    · obtain ⟨w, hw⟩ := (hF i0).nonempty_of_nonempty _ (hf i0)
      simp [hi0] at hw
  have hne : ∀ i, W i ≠ [] := fun i h => hempty ⟨i, h⟩
  let base : Fin m → List α := fun i => (W i).headD []
  have hbase_mem : ∀ i, base i ∈ W i := fun i => headD_mem (hne i)
  have hbase_len : ∀ i, (base i).length = N i := fun i => hW i _ (hbase_mem i)
  let rowAt (i : Fin m) (r : List α) : Fin m → List α := fun i' => if i' = i then r else base i'
  have hrowAt_len : ∀ i r, r.length = N i → ∀ i', (rowAt i r i').length = N i' := by
    intro i r hr i'
    simp only [rowAt]
    split_ifs with h
    · subst h; exact hr
    · exact hbase_len i'
  have hrows : productRows W = (List.ofFn base).flatten ::
      (List.ofFn fun i => (W i).map fun r => (List.ofFn (rowAt i r)).flatten).flatten := by
    unfold productRows; simp only [hempty, ↓reduceIte]; rfl
  have hmem : ∀ t : Fin (∑ i, N i) → α, List.ofFn t ∈ productRows W →
      ∀ i', List.ofFn (slice N t i') ∈ W i' := by
    intro t ht i'
    rw [hrows] at ht
    rcases List.mem_cons.mp ht with ht | ht
    · rw [ofFn_slice_of_flatten N t base hbase_len ht i']
      exact hbase_mem i'
    obtain ⟨_, hl, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨r, hr, hrow⟩ := List.mem_map.mp ht
    rw [ofFn_slice_of_flatten N t (rowAt i r) (hrowAt_len i r (hW i r hr)) hrow.symm i']
    simp only [rowAt]
    split_ifs with h
    · subst h; exact hr
    · exact hbase_mem i'
  have hbuild : ∀ (i : Fin m) (v : Fin (N i) → α), List.ofFn v ∈ W i →
      ∃ t : Fin (∑ i, N i) → α, List.ofFn t ∈ productRows W ∧ slice N t i = v ∧
        ∀ i', i' ≠ i → List.ofFn (slice N t i') = base i' := by
    intro i v hv
    let r := rowAt i (List.ofFn v)
    have hr := hrowAt_len i (List.ofFn v) (by simp)
    refine ⟨glue N (fun i' => listFun (r i') (hr i')), ?_, ?_, ?_⟩
    · rw [ofFn_glue_listFun N r hr, hrows]
      refine List.mem_cons_of_mem _ ?_
      exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_map.mpr ⟨List.ofFn v, hv, rfl⟩⟩
    · rw [slice_glue]
      apply List.ofFn_injective
      rw [ofFn_listFun]
      simp [r, rowAt]
    · intro i' hi'
      rw [slice_glue, ofFn_listFun]
      simp [r, rowAt, hi']
  refine ⟨fun t ht i => (hF i).subset _ (hmem t ht i), fun _ _ => ?_, ?_⟩
  · refine ⟨glue N (fun i => listFun (base i) (hbase_len i)), ?_⟩
    rw [ofFn_glue_listFun N base hbase_len, hrows]
    exact List.mem_cons_self
  · intro p first second hfirst hsecond hagree
    obtain ⟨⟨i, j⟩, hp⟩ := finSigmaFinEquiv.surjective p
    subst hp
    have hagree_i : ∀ j' : Fin (N i), j'.val < j.val → slice N first i j' = slice N second i j' :=
      fun j' hj' => hagree _ ((fse_lt_iff N i i j j').mpr (Or.inr ⟨rfl, hj'⟩))
    obtain ⟨a, b, ha, hb, haj, hbj, hab⟩ :=
      (hF i).commonPrefix j _ _ (hfirst i) (hsecond i) hagree_i
    obtain ⟨ta, hta, hsa, hoa⟩ := hbuild i a ha
    obtain ⟨tb, htb, hsb, hob⟩ := hbuild i b hb
    refine ⟨ta, tb, hta, htb, ?_, ?_, ?_⟩
    · have := congrFun hsa j
      simp only [slice] at this
      rw [this, haj]; rfl
    · have := congrFun hsb j
      simp only [slice] at this
      rw [this, hbj]; rfl
    · intro q hq
      obtain ⟨⟨i', j'⟩, hq'⟩ := finSigmaFinEquiv.surjective q
      subst hq'
      rcases (fse_lt_iff N i i' j j').mp hq with hii | ⟨rfl, hjj⟩
      · have hne' : i' ≠ i := ne_of_lt hii
        have e : slice N ta i' = slice N tb i' :=
          List.ofFn_injective ((hoa i' hne').trans (hob i' hne').symm)
        exact congrFun e j'
      · have := hab j' hjj
        rw [← hsa, ← hsb] at this
        exact this

end SymPlGH.Paper.OddWeightEveryInstance

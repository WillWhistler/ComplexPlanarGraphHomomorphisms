module

public import SymPlGH.Paper.Witnesses.PathWitnesses

/-!
# Prefix sums of the path convention

The choice tree of the path convention reads the colour blocks in the reading
order and then one block of `Nat.size d` bits per index of the path, in edge
order (Section 48: interleave each chosen transition index). While
colours are read, its prefix sums are the colour prefix sums. Afterwards, for
the colouring read, the bits read restrict each index of the path to the values
whose blocks extend the corresponding chunk of the bits: one value for a
complete block, the values with given leading digits for a partial block, all
values afterwards. The prefix sum is the masked product of the tables applied
to the unit vector.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation

/-! ### Blocks and prefixes -/

/-- The blocks of an index path. -/
def indexCode (d : ℕ) (p : List ℕ) : List Bool := p.flatMap (colourCode (Nat.size d))

theorem indexCode_cons (d c : ℕ) (p : List ℕ) :
    indexCode d (c :: p) = colourCode (Nat.size d) c ++ indexCode d p := rfl

theorem length_indexCode (d : ℕ) (p : List ℕ) : (indexCode d p).length = p.length * Nat.size d := by
  induction p with
  | nil => simp [indexCode]
  | cons c p ih =>
    rw [indexCode_cons, List.length_append, colourCode_length, ih, List.length_cons]; ring

/-- The chunk of the bits `v` read for the block at position `t`. -/
def chunk (b t : ℕ) (v : List Bool) : List Bool := (v.drop (t * b)).take b

theorem chunk_succ (b t : ℕ) (v : List Bool) : chunk b (t + 1) v = chunk b t (v.drop b) := by
  simp only [chunk, List.drop_drop, Nat.succ_mul]
  congr 2
  omega

theorem prefix_append_block_iff {b : ℕ} {v B R : List Bool} (hB : B.length = b) :
    v <+: B ++ R ↔ v.take b <+: B ∧ v.drop b <+: R := by
  constructor
  · intro h
    rw [List.prefix_iff_eq_take] at h
    constructor
    · rw [h, List.take_take, List.take_append_of_le_length (by rw [hB]; omega)]
      exact List.take_prefix _ _
    · rw [h, List.drop_take, ← hB, List.drop_append_length]
      exact List.take_prefix _ _
  · rintro ⟨h1, h2⟩
    by_cases hv : v.length ≤ b
    · rw [List.take_of_length_le hv] at h1
      exact h1.trans (List.prefix_append _ _)
    · have hl : (v.take b).length = B.length := by simp; omega
      have e := h1.eq_of_length hl
      rw [← List.take_append_drop b v, e]
      exact (List.prefix_append_right_inj B).mpr h2

theorem prefix_flatMap_iff (b : ℕ) (g : ℕ → List Bool) (hg : ∀ c, (g c).length = b) :
    ∀ (p : List ℕ) (v : List Bool), v <+: p.flatMap g ↔
      (∀ t (ht : t < p.length), chunk b t v <+: g p[t]) ∧ v.length ≤ p.length * b
  | [], v => by
      simp only [List.flatMap_nil, List.prefix_nil, List.length_nil, Nat.zero_mul, Nat.le_zero,
        List.length_eq_zero_iff, not_lt_zero, IsEmpty.forall_iff, implies_true, true_and]
  | c :: p, v => by
      rw [List.flatMap_cons, prefix_append_block_iff (hg c), prefix_flatMap_iff b g hg p]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun t ht => ?_, by simp at h3 ⊢; rw [Nat.succ_mul]; omega⟩
        cases t with
        | zero => simpa [chunk] using h1
        | succ t => rw [chunk_succ]; exact h2 t (by simpa using ht)
      · rintro ⟨h1, h2⟩
        have h0 := h1 0 (by simp)
        rw [List.getElem_cons_zero] at h0
        refine ⟨by simpa [chunk] using h0, fun t ht => ?_, ?_⟩
        · have := h1 (t + 1) (by simpa using ht); rwa [chunk_succ] at this
        · simp at h2 ⊢; rw [Nat.succ_mul] at h2; omega

theorem lt_two_pow_size_of_lt {c d : ℕ} (h : c < d) : c < 2 ^ Nat.size d :=
  lt_of_lt_of_le h (Nat.lt_size_self d).le

/-! ### Masked sums along the tables -/

/-- The weights of the index paths from `i` through the tables `L` whose
indices satisfy the masks, summed. -/
def maskedSum (d : ℕ) (U : ℕ → ℤ) : List (ℕ → ℕ → ℤ) → List (ℕ → Bool) → ℕ → ℤ
  | [], _, i => U i
  | _ :: _, [], _ => 0
  | A :: L, S :: Ss, i => ∑ c ∈ Finset.range d, if S c then A i c * maskedSum d U L Ss c else 0

/-- **The masked sum is the sum of the masked path weights.** -/
theorem maskedSum_eq (d : ℕ) (U : ℕ → ℤ) :
    ∀ (L : List (ℕ → ℕ → ℤ)) (Ss : List (ℕ → Bool)) (i : ℕ), Ss.length = L.length →
      maskedSum d U L Ss i = ∑ p : Fin L.length → Fin d,
        if ∀ t : Fin L.length, Ss[t.val]?.getD (fun _ => false) (p t) = true then
          listPathWeight U L i (indexList p) else 0
  | [], Ss, i, _ => by
      simp only [maskedSum, List.length_nil]
      rw [Fintype.sum_unique]
      simp [indexList, listPathWeight]
  | A :: L, [], i, h => by simp at h
  | A :: L, S :: Ss, i, h => by
      simp only [List.length_cons] at h ⊢
      rw [← (Fin.consEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
      simp only [maskedSum, Fin.consEquiv_apply, indexList, List.ofFn_succ, Fin.cons_zero,
          Fin.cons_succ,
        listPathWeight]
      rw [Finset.sum_range (fun c => if S c = true then A i c * maskedSum d U L Ss c else 0)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have ih := maskedSum_eq d U L Ss c (by omega)
      simp only [indexList] at ih
      have hcond : ∀ p' : Fin L.length → Fin d,
          (∀ t : Fin (L.length + 1), (S :: Ss)[t.val]?.getD (fun _ => false)
            ((Fin.cons c p' : Fin (L.length + 1) → Fin d) t) = true) ↔
          (S c = true ∧ ∀ t : Fin L.length, Ss[t.val]?.getD (fun _ => false) (p' t) = true) := by
        intro p'
        rw [Fin.forall_fin_succ]
        simp
      simp only [hcond]
      by_cases hS : S c = true
      · simp only [hS, true_and, ↓reduceIte]
        rw [ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ => ?_
        split_ifs <;> simp
      · simp [hS]

/-- The masks of the bits `v` for `m` indices: an index value is allowed at
position `t` when its block extends the chunk read there. -/
def masksOf (d m : ℕ) (v : List Bool) : List (ℕ → Bool) :=
  (List.range m).map fun t c => decide (chunk (Nat.size d) t v <+: colourCode (Nat.size d) c)

theorem prefix_indexCode_iff_masks {d m : ℕ} (v : List Bool) (hv : v.length ≤ m * Nat.size d)
    (p : Fin m → Fin d) :
    v <+: indexCode d (indexList p) ↔
      ∀ t : Fin m, (masksOf d m v)[t.val]?.getD (fun _ => false) (p t) = true := by
  rw [indexCode, prefix_flatMap_iff (Nat.size d) _ (fun c => colourCode_length _ c)]
  simp only [indexList, List.length_ofFn, List.getElem_ofFn, masksOf]
  constructor
  · rintro ⟨h, -⟩ t
    simp [h t t.isLt]
  · intro h
    refine ⟨fun t ht => ?_, hv⟩
    have := h ⟨t, ht⟩
    simpa [List.getElem?_map, List.getElem?_range ht] using this

/-- The indices of the bits `v`, block by block. -/
def decodeIndices (d m : ℕ) (v : List Bool) : List ℕ := List.ofFn fun t : Fin m => bitsValue
    (chunk (Nat.size d) t v)

theorem decodeIndices_indexCode {d m : ℕ} (p : Fin m → Fin d) :
    decodeIndices d m (indexCode d (indexList p)) = indexList p := by
  unfold decodeIndices indexList
  congr 1
  funext t
  unfold indexCode chunk
  rw [flatMap_drop_take _ _ _ (fun x _ => colourCode_length _ x) t (by simp)]
  simp only [List.getElem_ofFn]
  exact bitsValue_colourCode _ _ (lt_two_pow_size_of_lt (p t).isLt)

/-! ### The prefix sums -/

variable {q : ℕ} (P : Presentation q) (j : Fin P.field.dimension)

/-- The leaf of a colouring and an index path: the colour blocks in the reading
order, then the index blocks in edge order. -/
def pathLeaf (G : PlaneGraphInput) (order : List ℕ) (σ : Fin G.val.vertices → Fin q)
    (p : Fin G.val.edges.length → Fin P.field.dimension) : List Bool :=
  readCode G.val.vertices order σ ++ indexCode P.field.dimension (indexList p)

/-- **The prefix sum** of the path convention: the sum of the path weights of
the leaves extending `u`. -/
noncomputable def pathSum (G : PlaneGraphInput) (order : List ℕ) (u : List Bool) : ℤ := by
  classical
  exact ∑ σ : Fin G.val.vertices → Fin q, ∑ p : Fin G.val.edges.length → Fin P.field.dimension,
    if u <+: pathLeaf P G order σ p then pathWeightAt P j G (σ, p) else 0

/-- The depth of the tree of the path convention. -/
def pathDepth (G : PlaneGraphInput) : ℕ :=
  G.val.vertices * colourBits q + G.val.edges.length * Nat.size P.field.dimension

theorem pathLeaf_length (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order)
    (σ : Fin G.val.vertices → Fin q) (p : Fin G.val.edges.length → Fin P.field.dimension) :
    (pathLeaf P G order σ p).length = pathDepth P G := by
  rw [pathLeaf, List.length_append, readCode_length ho, length_indexCode, indexList,
      List.length_ofFn,
    pathDepth]

theorem pathLeaf_injective (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order)
    {σ τ : Fin G.val.vertices → Fin q} {p p' : Fin G.val.edges.length → Fin P.field.dimension}
    (h : pathLeaf P G order σ p = pathLeaf P G order τ p') : σ = τ ∧ p = p' := by
  unfold pathLeaf at h
  have hl : (readCode G.val.vertices order σ).length =
      (readCode G.val.vertices order τ).length := by
    rw [readCode_length ho, readCode_length ho]
  obtain ⟨h1, h2⟩ := List.append_inj h hl
  refine ⟨readCode_injective ho h1, ?_⟩
  have h3 := congrArg (decodeIndices P.field.dimension G.val.edges.length) h2
  rw [decodeIndices_indexCode, decodeIndices_indexCode] at h3
  exact indexList_injective h3

theorem maskedSum_eq' (d : ℕ) (U : ℕ → ℤ) (L : List (ℕ → ℕ → ℤ)) (Ss : List (ℕ → Bool)) (i m : ℕ)
    (hL : L.length = m) (hS : Ss.length = m) :
    maskedSum d U L Ss i = ∑ p : Fin m → Fin d,
      if ∀ t : Fin m, Ss[t.val]?.getD (fun _ => false) (p t) = true then
        listPathWeight U L i (indexList p) else 0 := by
  subst hL
  exact maskedSum_eq d U L Ss i hS

theorem pathSum_additive (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order) :
    Additive (pathSum P j G order) (pathDepth P G) := by
  classical
  intro u hu
  unfold pathSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hl : u.length < (pathLeaf P G order σ p).length := by rw [pathLeaf_length P G ho]; exact hu
  obtain ⟨hiff, hnot⟩ := prefix_cases hl
  by_cases h0 : u ++ [false] <+: pathLeaf P G order σ p <;> by_cases h1 : u ++
      [true] <+: pathLeaf P G order σ p
  · exact absurd ⟨h0, h1⟩ hnot
  · simp [h0, h1, hiff.mpr (Or.inl h0)]
  · simp [h0, h1, hiff.mpr (Or.inr h1)]
  · have : ¬ u <+: pathLeaf P G order σ p := fun h => (hiff.mp h).elim h0 h1
    simp [h0, h1, this]

theorem pathSum_leaf (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order)
    (σ : Fin G.val.vertices → Fin q) (p : Fin G.val.edges.length → Fin P.field.dimension) :
    pathSum P j G order (pathLeaf P G order σ p) = pathWeightAt P j G (σ, p) := by
  classical
  unfold pathSum
  rw [← Fintype.sum_prod_type', Finset.sum_eq_single (σ, p)]
  · simp
  · rintro ⟨τ, p'⟩ _ hne
    have : ¬ pathLeaf P G order σ p <+: pathLeaf P G order τ p' := by
      intro h
      obtain ⟨h1, h2⟩ := pathLeaf_injective P G ho
        (h.eq_of_length (by rw [pathLeaf_length P G ho, pathLeaf_length P G ho]))
      exact hne (by rw [h1, h2])
    simp [this]
  · simp

theorem pathSum_leaf_eq_zero (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order)
    (u : List Bool) (hu : u.length = pathDepth P G)
    (hne : ∀ σ p, u ≠ pathLeaf P G order σ p) : pathSum P j G order u = 0 := by
  classical
  unfold pathSum
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun p _ => ?_
  have : ¬ u <+: pathLeaf P G order σ p := fun h =>
    hne σ p (h.eq_of_length (by rw [pathLeaf_length P G ho, hu]))
  simp [this]

/-- While colours are read the prefix sum is the colour prefix sum. -/
theorem pathSum_short (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order)
    (u : List Bool) (hu : u.length ≤ G.val.vertices * colourBits q) :
    pathSum P j G order u = condSum P j G order u := by
  classical
  unfold pathSum condSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : ∀ p, u <+: pathLeaf P G order σ p ↔ u <+: readCode G.val.vertices order σ := by
    intro p
    constructor
    · intro h
      exact List.prefix_of_prefix_length_le h (List.prefix_append _ _)
          (by rw [readCode_length ho]; exact hu)
    · intro h; exact h.trans (List.prefix_append _ _)
  simp only [hiff]
  split_ifs
  · rfl
  · simp

/-- After the colours, the prefix sum is the masked sum of the colouring read. -/
theorem pathSum_long (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order)
    (u : List Bool) (hu1 : G.val.vertices * colourBits q ≤ u.length)
        (hu2 : u.length ≤ pathDepth P G) :
    pathSum P j G order u = ∑ σ : Fin G.val.vertices → Fin q,
      if u.take (G.val.vertices * colourBits q) = readCode G.val.vertices order σ then
        maskedSum P.field.dimension (natUnitOf P) (edgeTables P (inputSrc G) (inputDst G) σ)
          (masksOf P.field.dimension G.val.edges.length (u.drop (G.val.vertices * colourBits q))) j
      else 0 := by
  classical
  unfold pathSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hR := readCode_length ho σ
  have hiff : ∀ p, u <+: pathLeaf P G order σ p ↔
      (u.take (G.val.vertices * colourBits q) = readCode G.val.vertices order σ ∧
        u.drop (G.val.vertices * colourBits q) <+: indexCode P.field.dimension (indexList p)) := by
    intro p
    rw [pathLeaf, prefix_append_block_iff hR]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.eq_of_length (by simp; omega), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], h2⟩
  simp only [hiff]
  have hv : (u.drop (G.val.vertices * colourBits q)).length ≤
      G.val.edges.length * Nat.size P.field.dimension := by
    simp [pathDepth] at hu2 ⊢; omega
  by_cases hc : u.take (G.val.vertices * colourBits q) = readCode G.val.vertices order σ
  · simp only [hc, true_and, ↓reduceIte]
    rw [maskedSum_eq' _ _ _ _ _ G.val.edges.length (by simp [edgeTables]) (by simp [masksOf])]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hiff := prefix_indexCode_iff_masks _ hv p
    by_cases h1 : u.drop (G.val.vertices * colourBits q) <+: indexCode P.field.dimension
        (indexList p)
    · simp only [eq_true h1, eq_true (hiff.mp h1), ite_true]
      simp only [pathWeightAt]
      rw [pathWeight_eq_listPathWeight]
    · have hq := fun h => h1 (hiff.mpr h)
      simp only [eq_false h1, eq_false hq, ite_false]
  · simp [hc]

end SymPlGH.Paper.Witnesses

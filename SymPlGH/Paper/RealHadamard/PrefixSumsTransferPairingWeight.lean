module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStageEval
public import SymPlGH.Paper.Witnesses.ColourWitnesses

/-!
# The native witnesses of a two-sorted input and the integer prefix sums

Lemma 49.4, with Theorem 48.2. Fix a coordinate `j` of the field. With `D₀` a
common denominator of the coordinates of one and `D` a common denominator of the entries of the
multiplication matrices of the entries of `A`, the integer `[D₀ D^|E| ∏ₑ A(σL, σR)]_j` is the
weight of a colouring `(σL, σR)` of a two-sorted input (`sortedWeightInt`, `cast_sortedWeightInt`),
the colour weight of the bipartite double. A native witness is a colouring, given by the colours
of the left and of the right vertices in vertex order, with a rank below the absolute value of
its weight; its sign is the sign of the weight (`sortedWitnesses`).

Summing the weights of the colourings whose recoded word extends a node gives an integer prefix
sum (`prefixInt`), equal to `D₀ D^|E|` times the coordinate `j` of the prefix sum in the field
(`cast_prefixInt`). It is additive at every node above the leaves (`prefixInt_additive`); at the
recoded word of a colouring it is the weight of the colouring (`prefixInt_sortedCode`), and at any
other leaf it is zero (`prefixInt_leaf_eq_zero`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

variable {F : ExactFieldPresentation} {l r e q : ℕ}

/-! ### The scales -/

/-- A common denominator of the entries of the multiplication matrices of the entries of `A`. -/
def sortedTableScale (A : Fin l → Fin r → F.K) : ℕ :=
  ∏ x : Fin l, ∏ y : Fin r, ∏ i : Fin F.dimension, ∏ k : Fin F.dimension, (mulMatrix F (A x y) i k).den

/-- A common denominator of the coordinates of one. -/
def sortedUnitScale (F : ExactFieldPresentation) : ℕ :=
  ∏ i : Fin F.dimension, (F.coordinates 1 i).den

/-- The integer multiplication matrix of an entry of `A`: `D` times its multiplication matrix. -/
def sortedIntTable (A : Fin l → Fin r → F.K) (x : Fin l) (y : Fin r) (i k : Fin F.dimension) : ℤ :=
  scaledInt (sortedTableScale A) (mulMatrix F (A x y) i k)

/-- The integer start vector: `D₀` times the coordinates of one. -/
def sortedIntUnit (F : ExactFieldPresentation) (i : Fin F.dimension) : ℤ :=
  scaledInt (sortedUnitScale F) (F.coordinates 1 i)

theorem cast_sortedIntTable (A : Fin l → Fin r → F.K) (x : Fin l) (y : Fin r) (i k : Fin F.dimension) :
    ((sortedIntTable A x y i k : ℤ) : ℚ) = sortedTableScale A * mulMatrix F (A x y) i k := by
  refine cast_scaledInt ?_
  unfold sortedTableScale
  refine (Finset.dvd_prod_of_mem (fun k => (mulMatrix F (A x y) i k).den) (Finset.mem_univ k)).trans ?_
  refine (Finset.dvd_prod_of_mem (fun i => ∏ k, (mulMatrix F (A x y) i k).den)
    (Finset.mem_univ i)).trans ?_
  refine (Finset.dvd_prod_of_mem (fun y => ∏ i, ∏ k, (mulMatrix F (A x y) i k).den)
    (Finset.mem_univ y)).trans ?_
  exact Finset.dvd_prod_of_mem (fun x => ∏ y, ∏ i, ∏ k, (mulMatrix F (A x y) i k).den)
    (Finset.mem_univ x)

theorem cast_sortedIntUnit (F : ExactFieldPresentation) (i : Fin F.dimension) :
    ((sortedIntUnit F i : ℤ) : ℚ) = sortedUnitScale F * F.coordinates 1 i :=
  cast_scaledInt (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-! ### The weight of a colouring -/

/-- **The weight of a colouring** of a two-sorted input: `[D₀ D^|E| ∏ₑ A(σL, σR)]_j`, as the
integer sum over the index paths `j = p₀, p₁, …, p_|E|` of the products of the integer matrix
entries along the path times the integer start vector at its end. -/
def sortedWeightInt (A : Fin l → Fin r → F.K) (j : Fin F.dimension) (g : PlaneInput)
    (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r) : ℤ :=
  ∑ p : Fin g.val.edges.length → Fin F.dimension,
    (∏ t : Fin g.val.edges.length, sortedIntTable A (σL (edgeLeft g t)) (σR (edgeRight g t))
      ((Fin.cons j p : Fin (g.val.edges.length + 1) → Fin F.dimension) t.castSucc)
      ((Fin.cons j p : Fin (g.val.edges.length + 1) → Fin F.dimension) t.succ)) *
    sortedIntUnit F ((Fin.cons j p : Fin (g.val.edges.length + 1) → Fin F.dimension)
      (Fin.last g.val.edges.length))

/-- **The weight is `D₀ D^|E|` times the coordinate `j` of the product of the entries.** -/
theorem cast_sortedWeightInt (A : Fin l → Fin r → F.K) (j : Fin F.dimension) (g : PlaneInput)
    (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r) :
    ((sortedWeightInt A j g σL σR : ℤ) : ℚ) =
      (sortedUnitScale F : ℚ) * (sortedTableScale A : ℚ) ^ g.val.edges.length *
        F.coordinates (sortedWeight g A σL σR) j := by
  rw [sortedWeightInt, sortedWeight]
  push_cast
  rw [← List.prod_ofFn, coordinates_listProd, List.map_ofFn, ofFn_prod_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, cast_sortedIntTable,
    cast_sortedIntUnit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-! ### The native witnesses -/

/-- The colour lists of a colouring of a two-sorted input, with a rank. -/
def sortedListEmbedding (nL nR : ℕ) :
    ((_ : (Fin nL → Fin l) × (Fin nR → Fin r)) × ℕ) ↪ (List ℕ × List ℕ) × ℕ where
  toFun w := ((Witnesses.colourList w.1.1, Witnesses.colourList w.1.2), w.2)
  inj' := by
    rintro ⟨⟨σL, σR⟩, k⟩ ⟨⟨τL, τR⟩, k'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    rw [Witnesses.colourList_injective h1, Witnesses.colourList_injective h2]

/-- **The native witnesses** of sign `pos` of the coordinate `j` at a two-sorted input: the
colours of the left and of the right vertices in vertex order, and a rank below the absolute
weight of the colouring, whose sign is `pos`. -/
def sortedWitnesses (A : Fin l → Fin r → F.K) (j : Fin F.dimension) (pos : Bool) (g : PlaneInput) :
    Finset ((List ℕ × List ℕ) × ℕ) :=
  (Witnesses.weightWitnesses (fun σ : (Fin g.val.leftVertices → Fin l) ×
      (Fin g.val.rightVertices → Fin r) => sortedWeightInt A j g σ.1 σ.2) pos).map
    (sortedListEmbedding g.val.leftVertices g.val.rightVertices)

/-- The encoding of native witnesses: two colour lists and a rank. -/
abbrev sortedWitnessBits : BitEncoding ((List ℕ × List ℕ) × ℕ) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))
    natBitEncoding

theorem mem_sortedWitnesses (A : Fin l → Fin r → F.K) (j : Fin F.dimension) (pos : Bool)
    (g : PlaneInput) (w : (List ℕ × List ℕ) × ℕ) :
    w ∈ sortedWitnesses A j pos g ↔
      ∃ (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r),
        w = ((Witnesses.colourList σL, Witnesses.colourList σR), w.2) ∧
        (if pos then 0 < sortedWeightInt A j g σL σR else sortedWeightInt A j g σL σR < 0) ∧
        w.2 < (sortedWeightInt A j g σL σR).natAbs := by
  constructor
  · intro h
    simp only [sortedWitnesses, Witnesses.weightWitnesses, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at h
    obtain ⟨⟨⟨σL, σR⟩, k⟩, ⟨hs, hk⟩, rfl⟩ := h
    exact ⟨σL, σR, rfl, hs, hk⟩
  · rintro ⟨σL, σR, hw, hs, hk⟩
    simp only [sortedWitnesses, Witnesses.weightWitnesses, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨⟨⟨σL, σR⟩, w.2⟩, ⟨hs, hk⟩, hw.symm⟩

/-- **The imbalance of the native witnesses** is `D₀ D^|E|` times the coordinate `j` of the value
of `A` at the input. -/
theorem imbalance_sortedWitnesses (A : Fin l → Fin r → F.K) (j : Fin F.dimension) (g : PlaneInput) :
    ((Witnesses.imbalance (sortedWitnesses A j true g) (sortedWitnesses A j false g) : ℤ) : ℚ) =
      (sortedUnitScale F : ℚ) * (sortedTableScale A : ℚ) ^ g.val.edges.length *
        F.coordinates (∑ σL : Fin g.val.leftVertices → Fin l, ∑ σR : Fin g.val.rightVertices → Fin r,
          sortedWeight g A σL σR) j := by
  unfold Witnesses.imbalance sortedWitnesses
  rw [Finset.card_map, Finset.card_map, Witnesses.card_weightWitnesses_sub, Fintype.sum_prod_type]
  push_cast
  simp only [cast_sortedWeightInt, map_sum, Finset.sum_apply, Finset.mul_sum]

/-! ### The integer prefix sums -/

section Prefix

variable (g : PlaneInput) (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) (A : Fin l → Fin r → F.K)
  (j : Fin F.dimension)

/-- **The integer prefix sum** at a node `u`: the sum of the weights of the colourings whose
recoded word extends `u`. -/
def prefixInt (orderW orderC : List ℕ) (u : List Bool) : ℤ :=
  ∑ σL : Fin g.val.leftVertices → Fin l, ∑ σR : Fin g.val.rightVertices → Fin r,
    if u <+: sortedCode SL SR orderW orderC σL σR then sortedWeightInt A j g σL σR else 0

/-- **The integer prefix sum is `D₀ D^|E|` times the coordinate `j` of the prefix sum.** -/
theorem cast_prefixInt (orderW orderC : List ℕ) (u : List Bool) :
    ((prefixInt g SL SR A j orderW orderC u : ℤ) : ℚ) =
      (sortedUnitScale F : ℚ) * (sortedTableScale A : ℚ) ^ g.val.edges.length *
        F.coordinates (prefixValue g SL SR A orderW orderC u) j := by
  unfold prefixInt prefixValue
  push_cast
  simp only [map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ => ?_
  split_ifs
  · exact cast_sortedWeightInt A j g σL σR
  · simp

/-- The depth of the reading tree: the length of a recoded word. -/
abbrev codeLength (e q l r : ℕ) (g : PlaneInput) : ℕ :=
  e * (g.val.leftVertices + g.val.rightVertices) +
    (g.val.leftVertices + g.val.rightVertices) * (q + 1) +
      (g.val.leftVertices + g.val.rightVertices) * (l + r + 1)

variable {g SL SR A j}

/-- **The integer prefix sums are additive** above the leaves. -/
theorem prefixInt_additive {orderW orderC : List ℕ}
    (hW : orderW.length = g.val.leftVertices + g.val.rightVertices)
    (hC : orderC.length = g.val.leftVertices + g.val.rightVertices) :
    Witnesses.Additive (prefixInt g SL SR A j orderW orderC) (codeLength e q l r g) := by
  intro u hu
  unfold prefixInt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σL _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σR _ => ?_
  have hl : u.length < (sortedCode SL SR orderW orderC σL σR).length := by
    rw [length_sortedCode SL SR hW hC]; exact hu
  obtain ⟨hiff, hnot⟩ := Witnesses.prefix_cases hl
  by_cases h0 : u ++ [false] <+: sortedCode SL SR orderW orderC σL σR <;>
    by_cases h1 : u ++ [true] <+: sortedCode SL SR orderW orderC σL σR
  · exact absurd ⟨h0, h1⟩ hnot
  · simp [h0, h1, hiff.mpr (Or.inl h0)]
  · simp [h0, h1, hiff.mpr (Or.inr h1)]
  · have : ¬ u <+: sortedCode SL SR orderW orderC σL σR := fun h => (hiff.mp h).elim h0 h1
    simp [h0, h1, this]

/-- **At the recoded word of a colouring** the integer prefix sum is its weight. -/
theorem prefixInt_sortedCode {orderW orderC : List ℕ}
    (hW : orderW.Perm (List.range (g.val.leftVertices + g.val.rightVertices)))
    (hC : orderC.Perm (List.range (g.val.leftVertices + g.val.rightVertices)))
    (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r) :
    prefixInt g SL SR A j orderW orderC (sortedCode SL SR orderW orderC σL σR) =
      sortedWeightInt A j g σL σR := by
  have hlW : orderW.length = g.val.leftVertices + g.val.rightVertices := by
    rw [hW.length_eq, List.length_range]
  have hlC : orderC.length = g.val.leftVertices + g.val.rightVertices := by
    rw [hC.length_eq, List.length_range]
  have hmW : ∀ v < g.val.leftVertices + g.val.rightVertices, v ∈ orderW :=
    fun v hv => hW.mem_iff.mpr (List.mem_range.mpr hv)
  have hmC : ∀ v < g.val.leftVertices + g.val.rightVertices, v ∈ orderC :=
    fun v hv => hC.mem_iff.mpr (List.mem_range.mpr hv)
  unfold prefixInt
  rw [Finset.sum_eq_single σL, Finset.sum_eq_single σR]
  · simp
  · intro τR _ hτ
    rw [ite_eq_right]
    intro h
    have := h.eq_of_length (by rw [length_sortedCode SL SR hlW hlC, length_sortedCode SL SR hlW hlC])
    exact hτ (sortedCode_injective SL SR hmW hmC this).2.symm
  · simp
  · intro τL _ hτ
    refine Finset.sum_eq_zero fun τR _ => ?_
    rw [ite_eq_right]
    intro h
    have := h.eq_of_length (by rw [length_sortedCode SL SR hlW hlC, length_sortedCode SL SR hlW hlC])
    exact hτ (sortedCode_injective SL SR hmW hmC this).1.symm
  · simp

/-- **At a leaf that is no recoded word** the integer prefix sum is zero. -/
theorem prefixInt_leaf_eq_zero {orderW orderC : List ℕ}
    (hW : orderW.length = g.val.leftVertices + g.val.rightVertices)
    (hC : orderC.length = g.val.leftVertices + g.val.rightVertices)
    (u : List Bool) (hu : u.length = codeLength e q l r g)
    (hne : ∀ (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r),
      u ≠ sortedCode SL SR orderW orderC σL σR) :
    prefixInt g SL SR A j orderW orderC u = 0 := by
  unfold prefixInt
  refine Finset.sum_eq_zero fun σL _ => Finset.sum_eq_zero fun σR _ => ?_
  rw [ite_eq_right]
  intro h
  exact absurd (h.eq_of_length (by rw [length_sortedCode SL SR hW hC, hu])) (hne σL σR)

end Prefix

end SymPlGH.Paper.RealHadamard

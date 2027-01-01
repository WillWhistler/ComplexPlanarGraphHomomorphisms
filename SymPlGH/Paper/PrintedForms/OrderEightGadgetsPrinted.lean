module

public import SymPlGH.Paper.OrderEight.Torsion
public import SymPlGH.Paper.BipartiteTransfer
public import SymPlGH.Paper.PrintedForms.ThirtyTwoPrinted
public import SymPlGH.Paper.PrintedForms.LeftRightPathsPrinted

@[expose] public section

noncomputable section

/-!
# Theorems 50.1 (b), (d) and 50.22 (b), and Lemma 50.9

* Theorem 50.1 (b): for every gadget of `C₈` with one or two terminals, any two nonzero entries of
  the value differ by a factor in `{±1, ±i}`; in particular the value is torsion.
* Theorem 50.1 (d): for each of the four forms of `C₈` (the matrices `C₈` and `C₈ ⊗ ε`, and the
  blocks of `C₈` and of `C₈ ⊗ ε`) the value of a planar multigraph, loops allowed, is computed in
  polynomial time; for the two blocks the multigraph is bipartite with its two sides named, and
  the value is the bipartite value `Z_B(G; L, R)`.
* Theorem 50.22 (b): the same as 50.1 (b) for each of the thirty-two matrices `C₈^{ε,j,k,l}`,
  over `ℚ(i)` and in `ℂ`.
* Lemma 50.9: the four properties (i) to (iv) of the left-right paths, (iv) for every `k ≥ 1`.

The roots of unity of `ℚ(i)` are `±1, ±i`: a root of unity `z` has `z⁴ = 1`
(`pow_four_of_isOfFinOrder`), and `z⁴ - 1 = (z - 1)(z + 1)(z - i)(z + i)`.
-/

namespace SymPlGH.Paper.PrintedForms

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open SymPlGH.Paper.OrderEightFamily

/-- The four units `{1, -1, i, -i}` of `ℚ(i)`. -/
def gaussUnits : Set GaussianRat := {1, -1, gaussI, -gaussI}

/-- The four units `{1, -1, i, -i}` of `ℂ`. -/
def complexGaussUnits : Set ℂ := {1, -1, Complex.I, -Complex.I}

theorem mem_gaussUnits_of_pow_four {z : GaussianRat} (h : z ^ 4 = 1) : z ∈ gaussUnits := by
  have hi : gaussI ^ 2 = -1 := gaussI_sq
  have key : (z - 1) * (z + 1) * (z - gaussI) * (z + gaussI) = 0 := by
    have : (z - 1) * (z + 1) * (z - gaussI) * (z + gaussI) = z ^ 4 - 1 + (z ^ 2 - 1) *
        (-(gaussI ^ 2) - 1) := by ring
    rw [this, h, hi]; ring
  simp only [gaussUnits, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases mul_eq_zero.1 key with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (sub_eq_zero.1 h3)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h3))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h2)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1)))

/-- **The roots of unity of `ℚ(i)` are `±1, ±i`.** -/
theorem mem_gaussUnits_of_isOfFinOrder {z : GaussianRat} (h : IsOfFinOrder z) : z ∈ gaussUnits :=
  mem_gaussUnits_of_pow_four (pow_four_of_isOfFinOrder h)

theorem toComplex_mem_complexGaussUnits {z : GaussianRat} (h : z ∈ gaussUnits) :
    toComplex z ∈ complexGaussUnits := by
  simp only [gaussUnits, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  simp only [complexGaussUnits, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp [toComplex_gaussI]
  · simp [toComplex_gaussI]

/-- A function whose nonzero entries pairwise have ratios of finite order has its ratios in
`{±1, ±i}`. -/
theorem ratio_mem_gaussUnits {X : Type} {f : X → GaussianRat}
    (h : ∀ x y, f x ≠ 0 → f y ≠ 0 → IsOfFinOrder (f x / f y)) :
    ∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ gaussUnits, f x = u * f y := fun x y hx hy =>
  ⟨f x / f y, mem_gaussUnits_of_isOfFinOrder (h x y hx hy), by field_simp⟩

/-! ### Theorem 50.1 (b) -/

/-- **Theorem 50.1 (b).** For every gadget of `C₈` with one or two terminals, any two nonzero
entries of the value differ by a factor in `{±1, ±i}`; in particular the value is torsion. -/
theorem theorem_50_1_b :
    (∀ f ∈ SymPlGH.Paper.gadgetValues orderEight 1,
      (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ gaussUnits, f x = u * f y) ∧
        SymPlGH.HasTorsionRatios f) ∧
    (∀ f ∈ SymPlGH.Paper.gadgetValues orderEight 2,
      (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ gaussUnits, f x = u * f y) ∧
        SymPlGH.HasTorsionRatios f) :=
  ⟨fun _ hf => ⟨ratio_mem_gaussUnits fun x y hx hy => orderEight_gadget_torsion_one hf x y hx hy,
      fun x y hx hy => orderEight_gadget_torsion_one hf x y hx hy⟩,
    fun _ hf => ⟨ratio_mem_gaussUnits fun x y hx hy => orderEight_gadget_torsion_two hf x y hx hy,
      fun x y hx hy => orderEight_gadget_torsion_two hf x y hx hy⟩⟩

/-! ### Theorem 50.1 (d) -/

/-- The bipartite problem of the block of `C₈`: input a plane bipartite multigraph with its two
sides named, output `Z_{C₈}(G; L, R)`. -/
theorem orderEightBlock_bipartite_fp :
    SymPlGH.TwoSorted.HasBarePolynomialTimeAlgorithm
      (SymPlGH.TwoSorted.unmarkedPresentation gaussianField orderEight) :=
  (bipartiteDouble_transfer gaussianField orderEight).1.1 orderEightDouble_fp

/-- The bipartite problem of the block of `C₈ ⊗ ε`, with the two sides named. -/
theorem orderEightTwinBlock_bipartite_fp :
    SymPlGH.TwoSorted.HasBarePolynomialTimeAlgorithm
      (SymPlGH.TwoSorted.unmarkedPresentation gaussianField orderEightTwin) :=
  (bipartiteDouble_transfer gaussianField orderEightTwin).1.1 orderEightTwinDouble_fp

/-- **Theorem 50.1 (d).** For each of the four forms of `C₈` the value of a planar multigraph,
loops allowed, is computed in polynomial time: for `C₈` and `C₈ ⊗ ε` on plane multigraphs with
loops and parallel edges; for the blocks of `C₈` and of `C₈ ⊗ ε` on plane bipartite multigraphs
with their two sides named. -/
theorem theorem_50_1_d :
    SymPlGH.GHStatement.HasPolynomialTimeAlgorithm orderEightPresentation ∧
      SymPlGH.GHStatement.HasPolynomialTimeAlgorithm orderEightTwinPresentation ∧
      SymPlGH.TwoSorted.HasBarePolynomialTimeAlgorithm
        (SymPlGH.TwoSorted.unmarkedPresentation gaussianField orderEight) ∧
      SymPlGH.TwoSorted.HasBarePolynomialTimeAlgorithm
        (SymPlGH.TwoSorted.unmarkedPresentation gaussianField orderEightTwin) :=
  ⟨orderEight_fp, orderEightTwin_fp, orderEightBlock_bipartite_fp,
    orderEightTwinBlock_bipartite_fp⟩

/-! ### Theorem 50.22 (b) -/

/-- **Theorem 50.22 (b), over `ℚ(i)`.** For every gadget of `L = C₈^{ε,j,k,l}` with one or two
terminals, any two nonzero entries of the value differ by a factor in `{±1, ±i}`; in particular
the value is torsion. -/
theorem theorem_50_22_b (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    (∀ f ∈ SymPlGH.Paper.gadgetValues (familyMatrix e j k l) 1,
      (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ gaussUnits, f x = u * f y) ∧
        SymPlGH.HasTorsionRatios f) ∧
    (∀ f ∈ SymPlGH.Paper.gadgetValues (familyMatrix e j k l) 2,
      (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ gaussUnits, f x = u * f y) ∧
        SymPlGH.HasTorsionRatios f) :=
  ⟨fun _ hf => ⟨ratio_mem_gaussUnits fun x y hx hy =>
        familyMatrix_gadget_torsion_one e j k l hf x y hx hy,
      fun x y hx hy => familyMatrix_gadget_torsion_one e j k l hf x y hx hy⟩,
    fun _ hf => ⟨ratio_mem_gaussUnits fun x y hx hy =>
        familyMatrix_gadget_torsion_two e j k l hf x y hx hy,
      fun x y hx hy => familyMatrix_gadget_torsion_two e j k l hf x y hx hy⟩⟩

theorem familyMatrix_ordinaryFRT (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    SymPlGH.FiniteType.OrdinaryFRT (familyMatrix e j k l) :=
  (SymPlGH.Paper.finiteType_iff_ordinaryFRT _).1 (familyMatrix_finiteType e j k l)

theorem complex_ratio_of_family (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (m : ℕ)
    (htor : ∀ g ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (familyMatrix e j k l) m,
      SymPlGH.HasTorsionRatios g)
    {f : (Fin m → Fin 8) → ℂ} (hf : f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) m) :
    ∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ complexGaussUnits, f x = u * f y := by
  rw [← familyMatrix_map, show (familyMatrix e j k l).map toComplex =
    (familyMatrix e j k l).map (toComplex.toRingHom : GaussianRat →+* ℂ) from rfl,
    SymPlGH.FiniteType.ordinaryMarkedTensors_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  intro x y hx hy
  have hx' : g x ≠ 0 := fun h => hx (by simp [h])
  have hy' : g y ≠ 0 := fun h => hy (by simp [h])
  obtain ⟨u, hu, hxy⟩ := ratio_mem_gaussUnits (htor g hg) x y hx' hy'
  refine ⟨toComplex u, toComplex_mem_complexGaussUnits hu, ?_⟩
  change toComplex.toRingHom (g x) = toComplex u * toComplex.toRingHom (g y)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hxy, map_mul]

/-- **Theorem 50.22 (b), in `ℂ`.** For every gadget of `L = C₈^{ε,j,k,l}` with one or two
terminals, any two nonzero entries of the value differ by a factor in `{±1, ±i}`; in particular
the value is torsion. -/
theorem theorem_50_22_b_complex (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    (∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 1,
      (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ complexGaussUnits, f x = u * f y) ∧
        SymPlGH.HasTorsionRatios f) ∧
    (∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 2,
      (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ complexGaussUnits, f x = u * f y) ∧
        SymPlGH.HasTorsionRatios f) :=
  ⟨fun _ hf => ⟨complex_ratio_of_family e j k l 1
        (SymPlGH.Paper.OpeningTorsion.ordinary_oneTerminal_torsion _
          (familyMatrix_ordinaryFRT e j k l)) hf,
      family_oneTerminal_torsion e j k l _ hf⟩,
    fun _ hf => ⟨complex_ratio_of_family e j k l 2
        (SymPlGH.Paper.OpeningTorsion.ordinary_twoTerminal_torsion _
          (familyMatrix_ordinaryFRT e j k l)) hf,
      family_twoTerminal_torsion e j k l _ hf⟩⟩

/-! ### Lemma 50.9 -/

open Classical Finset in
/-- **Lemma 50.9 (left-right paths).** For a plane multigraph `G` with its left-right paths:
(i) for every set `𝒫` of paths there is a harmonic vector `y_𝒫` whose cut is `X_𝒫`; (ii) the
cut of every harmonic vector is `X_𝒫` for some `𝒫`; (iii) for distinct paths `P`, `P'` the
number `cr(P, P')` is even; (iv) for every `k ≥ 1` and all sets `𝒫₁, …, 𝒫_k` of paths,
`|X_{𝒫₁} ∩ ⋯ ∩ X_{𝒫_k}| = ∑_{{P,P'}} cr(P,P') ∏_j [exactly one of P, P' is in 𝒫_j]`, the sum
being over the unordered pairs of distinct paths. -/
theorem lemma_50_9 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (hG : G.IsPlane) :
    let X := strandDescriptionOfPlane G hG
    (∀ Ps : Finset X.Strand, ∃ y : V → ZMod 2, IsHarmonic G y ∧
      ∀ e, cutVec G y e = 1 ↔ e ∈ branchCut X.first X.second Ps) ∧
    (∀ y : V → ZMod 2, IsHarmonic G y → ∃ Ps : Finset X.Strand,
      ∀ e, cutVec G y e = 1 ↔ e ∈ branchCut X.first X.second Ps) ∧
    (∀ P P' : X.Strand, P ≠ P' → Even (crossingNumber X.first X.second P P')) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ Ps : Fin k → Finset X.Strand,
      (univ.filter fun e => ∀ j, e ∈ branchCut X.first X.second (Ps j)).card =
        ∑ z ∈ (univ : Finset (Sym2 X.Strand)).filter (fun z => ¬ z.IsDiag),
          commonEdgeTermSym2 X.first X.second Ps z) :=
  leftRightPaths_printed_core.1 G hG

end SymPlGH.Paper.PrintedForms

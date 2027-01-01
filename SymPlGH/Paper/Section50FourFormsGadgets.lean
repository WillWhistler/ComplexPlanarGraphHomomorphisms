module

public import SymPlGH.Paper.PrintedForms.OrderEightGadgetsPrinted
public import SymPlGH.Paper.TwistedQuadFiniteType

/-!
# Theorem 50.1(b) for the four forms of `C₈`, and Corollary 50.13

* `theorem_50_1_b_fourForms`: Theorem 50.1(b). For every gadget of `C₈` with one or two
  terminals any two nonzero entries of the value differ by a factor in `{±1, ±i}`, so the value
  is torsion; the same holds for the twinned matrix `C₈ ⊗ ε` and, for gadgets with sides (a
  side declared at every vertex), for the blocks of `C₈` and of `C₈ ⊗ ε`.
* `corollary_50_13`: for every function `g` with `g(0) = 0` the matrix `Q_g` has finite type, and
  any two nonzero entries of a value of one of its gadgets with one or two terminals differ by a
  sign.

A gadget value of a block, at the declared sides, is the value of the same gadget for the
symmetric matrix if every edge joins two sides, and zero otherwise (`typedValue_eq`). A value
with one terminal is torsion because its juxtaposition with itself is a value with two terminals.
-/

@[expose] public section

namespace SymPlGH.Paper.PrintedForms

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight SymPlGH.Paper
open SymPlGH.FiniteType
open scoped Classical

/-! ### Gadget values as library values -/

section Library

variable {K : Type} [Field K]

theorem blockGadgetValue_eq_typedValue {L R : Type} [Fintype L] [Fintype R] {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (B : Matrix L R K) (G : MultiGraph (Fin n ⊕ V) E)
    (sort : Fin n ⊕ V → Fin 2) :
    blockGadgetValue B G sort = SymPlGH.typedBoundaryGraphValue (toLibGraph G)
      (fun _ => doubleTable B) shoreOf sort := by
  funext x
  rw [SymPlGH.typedBoundaryGraphValue_eq_taggedSum]
  unfold blockGadgetValue
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases same : f.val (.inl i) = x i <;> simp [same]

/-- A gadget value of a block is a value of its sorted library. -/
theorem blockGadgetValues_subset_sorted {L R : Type} [Fintype L] [Fintype R] (B : Matrix L R K)
    {m : ℕ} (word : Fin m → Fin 2) : blockGadgetValues B word ⊆ sortedMarkedTensors B word := by
  rintro f ⟨V, E, _, _, G, ⟨d⟩, sort, rfl⟩
  exact ⟨V, E, _, _, toLibGraph G, ⟨TerminalDrawing.toOrdered d⟩, sort,
    blockGadgetValue_eq_typedValue B G _⟩

/-- A gadget value is a value of the ordinary library. -/
theorem gadgetValues_subset_ordinary {C : Type} [Fintype C] (M : Matrix C C K) (m : ℕ) :
    gadgetValues M m ⊆ ordinaryMarkedTensors M m := by
  rintro f ⟨V, E, _, _, G, ⟨d⟩, rfl⟩
  refine ⟨V, E, inferInstance, inferInstance, toLibGraph G, ⟨TerminalDrawing.toOrdered d⟩,
    fun _ => M, fun _ => rfl, ?_⟩
  funext x
  simp only [gadgetValue, SymPlGH.boundaryGraphValue, Finset.prod_const_one, one_mul]
  rfl

/-- **One terminal from two**: if every two-terminal library value is torsion, so is every
one-terminal value. -/
theorem one_hasTorsionRatios_of_two {C : Type} [Fintype C] (M : Matrix C C K)
    (h2 : ∀ F ∈ ordinaryMarkedTensors M 2, SymPlGH.HasTorsionRatios F)
    {f : (Fin 1 → C) → K} (hf : f ∈ ordinaryMarkedTensors M 1) : SymPlGH.HasTorsionRatios f := by
  have hF := SymPlGH.juxtaposeBoundaryTensors_actual _ hf hf
  let F : (Fin 2 → C) → K := SymPlGH.juxtaposeBoundaryTensors f f
  have htor := h2 F hF
  intro x y hx hy
  have hxx : ∀ z : Fin 1 → C, F (fun _ => z 0) = f z * f z := by
    intro z
    simp only [F, SymPlGH.juxtaposeBoundaryTensors]
    congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  have h := htor (fun _ => x 0) (fun _ => y 0) (by rw [hxx]; exact mul_ne_zero hx hx)
    (by rw [hxx]; exact mul_ne_zero hy hy)
  rw [hxx, hxx, ← div_mul_div_comm, ← sq] at h
  obtain ⟨n, hn, hpow1⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by omega, by rw [pow_mul]; exact hpow1⟩

/-- **Two terminals from finitely many lines**: the powers of a two-terminal value are values. -/
theorem two_hasTorsionRatios_of_rays {C : Type} [Fintype C] (M : Matrix C C K)
    (hrays : (projectiveRay K '' ordinaryMarkedTensors M 2).Finite)
    {f : (Fin 2 → C) → K} (hf : f ∈ ordinaryMarkedTensors M 2) : SymPlGH.HasTorsionRatios f := by
  refine hasTorsionRatios_of_finite_powerRays f (hrays.subset ?_)
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨_, pow_mem_orderedBoundaryGraphValues_two _ hf j, rfl⟩

end Library

/-! ### Blocks of a symmetric matrix over `ℚ(i)` -/

section Blocks

variable {q : ℕ} (M : Matrix (Fin q) (Fin q) GaussianRat)

/-- **Every one-terminal value of the block of a symmetric matrix is torsion**, for a gadget
with a side declared at every vertex. -/
theorem sorted_one_hasTorsionRatios (hsym : ∀ a b, M a b = M b a)
    (hM : ∀ a b, M a b ^ 4 = 1)
    (hval : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → IsGaussValue (partitionFunction G M))
    {word : Fin 1 → Fin 2} {f : (Fin 1 → Fin q ⊕ Fin q) → GaussianRat}
    (hf : f ∈ sortedMarkedTensors M word) : SymPlGH.HasTorsionRatios f := by
  obtain ⟨V, E, _, _, G, hD, sort, rfl⟩ := hf
  have hg : SymPlGH.boundaryGraphValue G (fun _ => M) (fun _ => 1) ∈
      ordinaryMarkedTensors M 1 := ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M,
        fun _ => rfl, rfl⟩
  have hg1 := one_hasTorsionRatios_of_two M (fun F hF => marked_two_hasTorsionRatios M hM hval hF) hg
  intro x y hx hy
  rw [typedValue_eq M hsym G word sort] at hx hy ⊢
  split_ifs at hx hy ⊢
  · by_cases cx : ∀ i, shoreOf (x i) = word i
    swap
    · simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk, cx, ite_false] at hx
      exact absurd rfl hx
    by_cases cy : ∀ i, shoreOf (y i) = word i
    swap
    · simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk, cy, ite_false] at hy
      exact absurd rfl hy
    simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk, cx, cy, implies_true, ite_true]
      at hx hy ⊢
    exact hg1 _ _ hx hy
  · exact absurd rfl hx

/-- The conclusion of Theorem 50.1(b) for a function: nonzero entries differ by a factor in
`{±1, ±i}`, and the value is torsion. -/
def UnitRatios {X : Type} (f : X → GaussianRat) : Prop :=
  (∀ x y, f x ≠ 0 → f y ≠ 0 → ∃ u ∈ gaussUnits, f x = u * f y) ∧ SymPlGH.HasTorsionRatios f

theorem unitRatios_of_hasTorsionRatios {X : Type} {f : X → GaussianRat}
    (h : SymPlGH.HasTorsionRatios f) : UnitRatios f :=
  ⟨ratio_mem_gaussUnits h, h⟩

/-- Theorem 50.1(b) for the block of a symmetric matrix whose entries are fourth roots of unity
and whose planar values are Gauss values, at one and at two terminals on any sides. -/
theorem block_unitRatios (hsym : ∀ a b, M a b = M b a) (hM : ∀ a b, M a b ^ 4 = 1)
    (hval : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
      G.IsPlane → IsGaussValue (partitionFunction G M)) :
    (∀ (word : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues M word, UnitRatios f) ∧
    (∀ (word : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues M word, UnitRatios f) :=
  ⟨fun _ _ hf => unitRatios_of_hasTorsionRatios
      (sorted_one_hasTorsionRatios M hsym hM hval (blockGadgetValues_subset_sorted M _ hf)),
    fun _ _ hf => unitRatios_of_hasTorsionRatios
      (sorted_two_hasTorsionRatios M hsym hM hval (blockGadgetValues_subset_sorted M _ hf))⟩

end Blocks

/-! ### Theorem 50.1(b) -/

/-- **Theorem 50.1(b), the four forms.** For every gadget of `C₈` with one or two terminals, any
two nonzero entries of the value differ by a factor in `{±1, ±i}`; in particular the value is
torsion. The same holds for the twinned matrix `C₈ ⊗ ε` and, for gadgets with sides, for the two
blocks (of `C₈` and of `C₈ ⊗ ε`), at one or two terminals on any sides. -/
theorem theorem_50_1_b_fourForms :
    (∀ f ∈ gadgetValues orderEight 1, UnitRatios f) ∧
    (∀ f ∈ gadgetValues orderEight 2, UnitRatios f) ∧
    (∀ f ∈ gadgetValues orderEightTwin 1, UnitRatios f) ∧
    (∀ f ∈ gadgetValues orderEightTwin 2, UnitRatios f) ∧
    (∀ (word : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues orderEight word, UnitRatios f) ∧
    (∀ (word : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues orderEight word, UnitRatios f) ∧
    (∀ (word : Fin 1 → Fin 2), ∀ f ∈ blockGadgetValues orderEightTwin word, UnitRatios f) ∧
    (∀ (word : Fin 2 → Fin 2), ∀ f ∈ blockGadgetValues orderEightTwin word, UnitRatios f) := by
  have hB := block_unitRatios orderEight orderEight_symm orderEight_pow_four
    (fun G hG => orderEight_value G hG)
  have hBT := block_unitRatios orderEightTwin orderEightTwin_symm orderEightTwin_pow_four
    (fun G hG => orderEightTwin_value G hG)
  exact ⟨fun _ hf => unitRatios_of_hasTorsionRatios (orderEight_gadget_torsion_one hf),
    fun _ hf => unitRatios_of_hasTorsionRatios (orderEight_gadget_torsion_two hf),
    fun _ hf => unitRatios_of_hasTorsionRatios (orderEightTwin_gadget_torsion_one hf),
    fun _ hf => unitRatios_of_hasTorsionRatios (orderEightTwin_gadget_torsion_two hf),
    hB.1, hB.2, hBT.1, hBT.2⟩

/-! ### Corollary 50.13 -/

/-- A rational number of finite order is `±1`. -/
theorem rat_eq_one_or_neg_one_of_isOfFinOrder {z : ℚ} (h : IsOfFinOrder z) : z = 1 ∨ z = -1 := by
  obtain ⟨n, hn, hz⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have habs : |z| ^ n = 1 := by rw [← abs_pow, hz, abs_one]
  have h1 : |z| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg z) hn.ne').mp habs
  rcases abs_eq (zero_le_one) |>.mp h1 with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- A function over `ℚ` whose nonzero entries have ratios of finite order: any two nonzero
entries differ by a sign. -/
theorem sign_ratios {X : Type} {f : X → ℚ} (h : SymPlGH.HasTorsionRatios f) :
    ∀ x y, f x ≠ 0 → f y ≠ 0 → f x = f y ∨ f x = -f y := fun x y hx hy => by
  rcases rat_eq_one_or_neg_one_of_isOfFinOrder (h x y hx hy) with e | e
  · left; field_simp at e; exact e
  · right; field_simp at e; linarith

/-- **Corollary 50.13.** For every function `g` with `g(0) = 0` the matrix `Q_g` has finite type,
and any two nonzero entries of a value of one of its gadgets with one or two terminals differ by
a sign. -/
theorem corollary_50_13 {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) :
    FiniteType ((SymPlGH.Paper.twistedQuad r g).map (Int.cast : ℤ → ℂ)) ∧
    FiniteType ((SymPlGH.Paper.twistedQuad r g).map (Int.cast : ℤ → ℚ)) ∧
    (∀ f ∈ gadgetValues ((SymPlGH.Paper.twistedQuad r g).map (Int.cast : ℤ → ℚ)) 1,
      ∀ x y, f x ≠ 0 → f y ≠ 0 → f x = f y ∨ f x = -f y) ∧
    (∀ f ∈ gadgetValues ((SymPlGH.Paper.twistedQuad r g).map (Int.cast : ℤ → ℚ)) 2,
      ∀ x y, f x ≠ 0 → f y ≠ 0 → f x = f y ∨ f x = -f y) := by
  set M := (SymPlGH.Paper.twistedQuad r g).map (Int.cast : ℤ → ℚ)
  have hFT : FiniteType M := finiteType_twistedQuad_rat hg
  have hrays := (ordinaryFRT_iff_distinct M).1 ((finiteType_iff_ordinaryFRT M).1 hFT) 2
  have h2 : ∀ F ∈ ordinaryMarkedTensors M 2, SymPlGH.HasTorsionRatios F :=
    fun F hF => two_hasTorsionRatios_of_rays M hrays hF
  exact ⟨finiteType_twistedQuad hg, hFT,
    fun f hf => sign_ratios (one_hasTorsionRatios_of_two M h2 (gadgetValues_subset_ordinary M 1 hf)),
    fun f hf => sign_ratios (h2 f (gadgetValues_subset_ordinary M 2 hf))⟩

end SymPlGH.Paper.PrintedForms

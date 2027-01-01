module

public import SymPlGH.Paper.OrderEight.Block
public import SymPlGH.Paper.QuadraticPhaseModFour
public import SymPlGH.Paper.Statement.Lettered

/-!
# The matrix of order eight: twinned Hadamard structure, finite type and FP

`C` is a symmetric complex Hadamard matrix with fourth-root-of-unity entries, so it is a twinned
Hadamard matrix with trivial twin classes; `C ⊗ ε` is twinned Hadamard with core `C`, twin
classes of size two and twin phases `±1`; and `C`, `C ⊗ ε` read as rectangular blocks are
twinned Hadamard blocks. Given the two parities of plane multigraphs, the values of all four
matrices on plane multigraphs lie in `{0} ∪ {u 2^(k/2) : u⁸ = 1}`, every gadget of `C` or of
`C ⊗ ε` with one or two terminals has torsion ratios between its nonzero entries, all four have
finite type, and by Theorem C their problems are in FP on plane graphs.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper
open SymPlGH.Paper.QuadraticPhase (reFour imFour)
open scoped Classical

/-! ### Entries -/

theorem orderEight_pow_four (a b : Fin 8) : orderEight a b ^ 4 = 1 := ipow_pow_four _

theorem twinSign_pow_four (s t : Fin 2) : twinSign s t ^ 4 = 1 := by
  unfold twinSign; split_ifs <;> norm_num

/-- A colour of `C ⊗ ε` as a pair `(x, s)` of a colour of `C` and a twin bit. -/
def twinSplit : Fin 16 ≃ Fin 8 × Fin 2 := (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin (8 * 2)).symm

theorem orderEightTwin_apply (i j : Fin 16) :
    orderEightTwin i j = orderEight (twinSplit i).1 (twinSplit j).1 *
      twinSign (twinSplit i).2 (twinSplit j).2 := rfl

theorem orderEightTwin_pow_four (i j : Fin 16) : orderEightTwin i j ^ 4 = 1 := by
  rw [orderEightTwin_apply, mul_pow, orderEight_pow_four, twinSign_pow_four, one_mul]

/-! ### Rows of `C` are orthogonal -/

theorem ipow_eq_parts (k : ZMod 4) :
    ipow k = (reFour k : GaussianRat) + (imFour k : GaussianRat) * gaussI := by
  fin_cases k
  · change ipow 0 = ((reFour 0 : ℤ) : GaussianRat) + ((imFour 0 : ℤ) : GaussianRat) * gaussI
    rw [show reFour 0 = 1 by decide, show imFour 0 = 0 by decide]; simp
  · change ipow 1 = ((reFour 1 : ℤ) : GaussianRat) + ((imFour 1 : ℤ) : GaussianRat) * gaussI
    rw [ipow_one, show reFour 1 = 0 by decide, show imFour 1 = 1 by decide]; simp
  · change ipow 2 = ((reFour 2 : ℤ) : GaussianRat) + ((imFour 2 : ℤ) : GaussianRat) * gaussI
    rw [ipow_two, show reFour 2 = -1 by decide, show imFour 2 = 0 by decide]; simp
  · change ipow 3 = ((reFour 3 : ℤ) : GaussianRat) + ((imFour 3 : ℤ) : GaussianRat) * gaussI
    rw [ipow_three, show reFour 3 = 0 by decide, show imFour 3 = -1 by decide]; simp

theorem exponent_orthogonal : ∀ a b : Fin 8,
    (∑ k : Fin 8, reFour (exponent a k - exponent b k)) = (if a = b then 8 else 0) ∧
      (∑ k : Fin 8, imFour (exponent a k - exponent b k)) = 0 := by
  decide

theorem ipow_inv (k : ZMod 4) : (ipow k)⁻¹ = ipow (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [← ipow_add, add_neg_cancel, ipow_zero])

/-- The rows of `C` are orthogonal: `∑_k C(a,k) C(b,k)⁻¹ = 8 δ_ab`. -/
theorem orderEight_orthogonal (a b : Fin 8) :
    ∑ k, orderEight a k * (orderEight b k)⁻¹ = if a = b then 8 else 0 := by
  have hk : ∀ k, orderEight a k * (orderEight b k)⁻¹ = ipow (exponent a k - exponent b k) := by
    intro k
    show ipow (exponent a k) * (ipow (exponent b k))⁻¹ = _
    rw [ipow_inv, ← ipow_add, sub_eq_add_neg]
  simp only [hk, ipow_eq_parts, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum]
  obtain ⟨h1, h2⟩ := exponent_orthogonal a b
  rw [h1, h2]
  split_ifs <;> simp

theorem isRootOfUnity_toQbar {z : GaussianRat} (hz : z ^ 4 = 1) : IsRootOfUnity (toQbar z) :=
  ⟨4, by norm_num, by rw [← map_pow, hz, map_one]⟩

/-- `C` mapped into `Qbar` is a Butson Hadamard matrix. -/
theorem orderEight_isButsonHadamard :
    IsButsonHadamard (fun a b : Fin 8 => toQbar (orderEight a b)) := by
  refine ⟨fun a b => isRootOfUnity_toQbar (orderEight_pow_four a b), fun a b => ?_⟩
  have := congrArg toQbar (orderEight_orthogonal a b)
  simp only [map_sum, map_mul, map_inv₀] at this
  show ∑ k, toQbar (orderEight a k) * (toQbar (orderEight b k))⁻¹ = _
  rw [this]
  split_ifs <;> simp [map_ofNat]

/-! ### Twinned Hadamard structure -/

/-- `C` is a twinned Hadamard matrix (trivial twin classes). -/
theorem orderEight_isTwinnedHadamard : IsTwinnedHadamard orderEightPresentation :=
  ⟨{ order := 8
     order_pos := by norm_num
     core := fun a b => toQbar (orderEight a b)
     core_hadamard := orderEight_isButsonHadamard
     core_symmetric := fun a b => by rw [orderEight_symm]
     twinClass := id
     twinSize := 1
     twinSize_pos := one_pos
     twinClass_card := fun k => by simp
     scale := 1
     scale_ne_zero := one_ne_zero
     phase := fun _ => 1
     phase_root := fun _ => ⟨1, one_pos, by simp⟩
     entry := fun x y => by
       show toQbar (orderEight x y) = 1 * 1 * 1 * toQbar (orderEight (id x) (id y))
       simp }⟩

/-- The twin phase `(-1)^s`. -/
def twinPhase (s : Fin 2) : GaussianRat := if s = 0 then 1 else -1

theorem twinSign_eq_phase (s t : Fin 2) : twinSign s t = twinPhase s * twinPhase t := by
  fin_cases s <;> fin_cases t <;> simp [twinSign, twinPhase]

theorem twinClass_card (k : Fin 8) :
    Fintype.card {i : Fin 16 // (twinSplit i).1 = k} = 2 := by
  revert k; decide

/-- `C ⊗ ε` is a twinned Hadamard matrix with core `C`, twin classes of size two and twin
phases `±1`. -/
theorem orderEightTwin_isTwinnedHadamard : IsTwinnedHadamard orderEightTwinPresentation :=
  ⟨{ order := 8
     order_pos := by norm_num
     core := fun a b => toQbar (orderEight a b)
     core_hadamard := orderEight_isButsonHadamard
     core_symmetric := fun a b => by rw [orderEight_symm]
     twinClass := fun i => (twinSplit i).1
     twinSize := 2
     twinSize_pos := two_pos
     twinClass_card := twinClass_card
     scale := 1
     scale_ne_zero := one_ne_zero
     phase := fun i => toQbar (twinPhase (twinSplit i).2)
     phase_root := fun i => isRootOfUnity_toQbar (by unfold twinPhase; split_ifs <;> norm_num)
     entry := fun x y => by
       change toQbar (orderEightTwin x y) = _
       rw [orderEightTwin_apply, twinSign_eq_phase]
       simp only [map_mul, one_mul]
       ring }⟩

/-- `C` read as a rectangular block is a twinned Hadamard block. -/
theorem orderEight_isTwinnedHadamardBlock : IsTwinnedHadamardBlock gaussianField orderEight :=
  ⟨{ order := 8
     order_pos := by norm_num
     core := fun a b => toQbar (orderEight a b)
     core_hadamard := orderEight_isButsonHadamard
     rowClass := id
     colClass := id
     rowSize := 1
     colSize := 1
     rowSize_pos := one_pos
     colSize_pos := one_pos
     rowClass_card := fun k => by simp
     colClass_card := fun k => by simp
     scale := 1
     scale_ne_zero := one_ne_zero
     rowPhase := fun _ => 1
     colPhase := fun _ => 1
     rowPhase_root := fun _ => ⟨1, one_pos, by simp⟩
     colPhase_root := fun _ => ⟨1, one_pos, by simp⟩
     entry := fun x y => by
       show toQbar (orderEight x y) = 1 * 1 * 1 * toQbar (orderEight (id x) (id y))
       simp }⟩

/-- `C ⊗ ε` read as a rectangular block is a twinned Hadamard block. -/
theorem orderEightTwin_isTwinnedHadamardBlock :
    IsTwinnedHadamardBlock gaussianField orderEightTwin :=
  ⟨{ order := 8
     order_pos := by norm_num
     core := fun a b => toQbar (orderEight a b)
     core_hadamard := orderEight_isButsonHadamard
     rowClass := fun i => (twinSplit i).1
     colClass := fun i => (twinSplit i).1
     rowSize := 2
     colSize := 2
     rowSize_pos := two_pos
     colSize_pos := two_pos
     rowClass_card := twinClass_card
     colClass_card := twinClass_card
     scale := 1
     scale_ne_zero := one_ne_zero
     rowPhase := fun i => toQbar (twinPhase (twinSplit i).2)
     colPhase := fun i => toQbar (twinPhase (twinSplit i).2)
     rowPhase_root := fun i => isRootOfUnity_toQbar (by unfold twinPhase; split_ifs <;> norm_num)
     colPhase_root := fun i => isRootOfUnity_toQbar (by unfold twinPhase; split_ifs <;> norm_num)
     entry := fun x y => by
       change toQbar (orderEightTwin x y) = _
       rw [orderEightTwin_apply, twinSign_eq_phase]
       simp only [map_mul, one_mul]
       ring }⟩

/-! ### Gadgets with one or two terminals -/

section Gadgets

variable {q : ℕ} (M : Matrix (Fin q) (Fin q) GaussianRat)

theorem gadgetValues_subset (n : ℕ) :
    gadgetValues M n ⊆ SymPlGH.FiniteType.ordinaryMarkedTensors M n := by
  rintro f ⟨V, E, _, _, G, ⟨d⟩, rfl⟩
  refine ⟨V, E, inferInstance, inferInstance, toLibGraph G,
    ⟨TerminalDrawing.toOrdered d⟩, fun _ => M,
    fun _ => rfl, ?_⟩
  funext x
  simp only [gadgetValue, SymPlGH.boundaryGraphValue, Finset.prod_const_one, one_mul]
  rfl

/-- Finitely many lines at two distinct terminals give torsion ratios of every two-terminal
gadget value. -/
theorem torsion_two
    (hrays : (SymPlGH.projectiveRay GaussianRat ''
      SymPlGH.FiniteType.ordinaryMarkedTensors M 2).Finite)
    {f : (Fin 2 → Fin q) → GaussianRat} (hf : f ∈ gadgetValues M 2) :
    ∀ x y, f x ≠ 0 → f y ≠ 0 → IsOfFinOrder (f x / f y) := by
  have hf' := gadgetValues_subset M 2 hf
  refine SymPlGH.FiniteType.hasTorsionRatios_of_finite_powerRays f (hrays.subset ?_)
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨_, SymPlGH.FiniteType.pow_mem_orderedBoundaryGraphValues_two _ hf' j, rfl⟩

/-- Finitely many lines at two distinct terminals give torsion ratios of every one-terminal
gadget value. -/
theorem torsion_one
    (hrays : (SymPlGH.projectiveRay GaussianRat ''
      SymPlGH.FiniteType.ordinaryMarkedTensors M 2).Finite)
    {f : (Fin 1 → Fin q) → GaussianRat} (hf : f ∈ gadgetValues M 1) :
    ∀ x y, f x ≠ 0 → f y ≠ 0 → IsOfFinOrder (f x / f y) := by
  have hf' := gadgetValues_subset M 1 hf
  have hF := SymPlGH.juxtaposeBoundaryTensors_actual _ hf' hf'
  let F : (Fin 2 → Fin q) → GaussianRat := SymPlGH.juxtaposeBoundaryTensors f f
  have hpow : ∀ j : ℕ, (fun x => F x ^ (j + 1)) ∈
      SymPlGH.FiniteType.ordinaryMarkedTensors M 2 := fun j =>
    SymPlGH.FiniteType.pow_mem_orderedBoundaryGraphValues_two _ hF j
  have htor := SymPlGH.FiniteType.hasTorsionRatios_of_finite_powerRays F (hrays.subset (by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, hpow j, rfl⟩))
  intro x y hx hy
  have hxx : ∀ z : Fin 1 → Fin q, F (fun _ => z 0) = f z * f z := by
    intro z
    simp only [F, SymPlGH.juxtaposeBoundaryTensors]
    congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  have h := htor (fun _ => x 0) (fun _ => y 0) (by rw [hxx]; exact mul_ne_zero hx hx)
    (by rw [hxx]; exact mul_ne_zero hy hy)
  rw [hxx, hxx, ← div_mul_div_comm, ← sq] at h
  obtain ⟨n, hn, hpow1⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by omega, by rw [pow_mul]; exact hpow1⟩

end Gadgets

/-! ### Consequences of the two parities -/

section Parities

variable (four : FourCutsEven) (three : ThreeCutsDivisible)
include four three

theorem orderEight_values_of_parities {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (hG : G.IsPlane) : IsGaussValue (partitionFunction G orderEight) :=
  partitionFunction_isGaussValue G four three hG

theorem orderEightTwin_values_of_parities {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (hG : G.IsPlane) : IsGaussValue (partitionFunction G orderEightTwin) :=
  partitionFunction_twin_isGaussValue G four three hG

theorem orderEightDouble_values_of_parities {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (hG : G.IsPlane) :
    IsGaussValue (partitionFunction G (Matrix.of orderEightDouble.interaction.table)) := by
  have := partitionFunction_double G orderEight orderEight_symm
  change IsGaussValue (partitionFunction G (Matrix.of fun i j : Fin (8 + 8) =>
    SymPlGH.Paper.blockTable (Matrix.of orderEight) (finSumFinEquiv.symm i)
      (finSumFinEquiv.symm j)))
  rw [this]
  exact (card_properShores_isGaussValue G).mul (orderEight_values_of_parities four three G hG)

theorem orderEightTwinDouble_values_of_parities {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MultiGraph V E) (hG : G.IsPlane) :
    IsGaussValue (partitionFunction G (Matrix.of orderEightTwinDouble.interaction.table)) := by
  have := partitionFunction_double G orderEightTwin orderEightTwin_symm
  change IsGaussValue (partitionFunction G (Matrix.of fun i j : Fin (16 + 16) =>
    SymPlGH.Paper.blockTable (Matrix.of orderEightTwin) (finSumFinEquiv.symm i)
      (finSumFinEquiv.symm j)))
  rw [this]
  exact (card_properShores_isGaussValue G).mul (orderEightTwin_values_of_parities four three G hG)

theorem orderEight_rays_of_parities (m : ℕ) :
    (SymPlGH.projectiveRay GaussianRat '' SymPlGH.FiniteType.ordinaryMarkedTensors
      orderEight m).Finite :=
  finite_rays_of_isGaussValue orderEight orderEight_symm orderEight_pow_four
    (fun G hG => orderEight_values_of_parities four three G hG) m

theorem orderEightTwin_rays_of_parities (m : ℕ) :
    (SymPlGH.projectiveRay GaussianRat '' SymPlGH.FiniteType.ordinaryMarkedTensors
      orderEightTwin m).Finite :=
  finite_rays_of_isGaussValue orderEightTwin orderEightTwin_symm orderEightTwin_pow_four
    (fun G hG => orderEightTwin_values_of_parities four three G hG) m

end Parities

end SymPlGH.Paper.OrderEight

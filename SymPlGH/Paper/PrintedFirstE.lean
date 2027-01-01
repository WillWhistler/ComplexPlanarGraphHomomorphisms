module

public import SymPlGH.Structure.Rectangular.OrdinaryUnaryTest
public import SymPlGH.Hardness.Ordinary.ResidualTorsionProof
public import SymPlGH.Hardness.Ordinary.ResidualUnary
public import SymPlGH.Hardness.Ordinary.ClassNonnegative
public import SymPlGH.Paper.IsingTestAdjoinable
public import SymPlGH.Paper.IsingTestEvenGadget
public import SymPlGH.Hardness.Ordinary.Chart.Saturation
public import SymPlGH.Problem.OppositeDiamondTwinPhase
public import SymPlGH.Hardness.Ordinary.OuterSwap
public import SymPlGH.Paper.DiamondOfPump
public import SymPlGH.Paper.SliceMatrixFacts
public import SymPlGH.Hardness.Ordinary.Channel.Word

/-!
# Printed statements of Sections 31 to 33, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_31_1_printed`: Lemma 31.1 (the unary test).
* `lemma_31_2_printed`: Lemma 31.2 (the Ising test).
* `lemma_32_1_printed`: Lemma 32.1 (annihilators).
* `lemma_32_2_printed`: Lemma 32.2 (saturation).
* `lemma_32_3_printed`: Lemma 32.3 (the block form).
* `lemma_32_6_printed`: Lemma 32.6 (the diamond of a pump).
* `lemma_33_3_printed`: Lemma 33.3 (gauges and tensor products).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstE

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.FiniteType SymPlGH.Core
open scoped BigOperators Matrix ComplexConjugate Kronecker

/-! ### Lemma 31.1 and Lemma 31.2 -/

section Tests

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Lemma 31.1 (unary test)**: if the problem is not #P-hard, every one-terminal value has
torsion ratios, and so has every limit of even one-terminal values; and each of them with
nonnegative real entries is constant on its support. -/
theorem lemma_31_1_printed_core (nh : ¬ IsTuringHard P) :
    (∀ f ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 1,
      SymPlGH.HasTorsionRatios f) ∧
    (∀ T ∈ ApproxEven P L 1, ∀ a b : Fin 1 → Fin L.order, T a ≠ 0 → T b ≠ 0 →
      IsOfFinOrder (T a / T b)) ∧
    (∀ T ∈ ApproxEven P L 1, ∀ (a b : Fin 1 → Fin L.order) (ra rb : ℝ), T a = ra → T b = rb →
      0 < ra → 0 < rb → ra = rb) :=
  ⟨SymPlGH.Structure.Rectangular.ordinary_unaryTest P L nh,
    fun _ hT _ _ ha hb => ApproxEven.unary_torsion nh hT ha hb,
    fun _ hT _ _ _ _ ha hb hra hrb => ApproxEven.unary_eq nh hT ha hb hra hrb⟩

open Classical in
/-- **Lemma 31.2 (Ising test)**, clauses (a), (b) and (c): if the problem is not #P-hard,
(a) every insertable symmetric matrix on indices with nonnegative entries is in the nonnegative
class; (b) every even gadget value that is real, nonnegative, positive semidefinite and without
zero row is a nonnegative endpoint (constant diagonal, row classes of `t` indices, components of
`t 2^e`, a strict Ising product on each component); (c) the same holds for every such insertable
matrix, and for such a matrix and for the matrix of (b) the indicators of the row classes and of
the components are insertable, the entries are positive within the components and zero between
them, the rank times `t` is `m`, and the kernel is read by the sums over the row classes. -/
theorem lemma_31_2_printed_core (nh : ¬ IsTuringHard P) :
    (∀ {R : Matrix (Fin L.order) (Fin L.order) Qbar}, ClassAdjoinable L R →
      ∀ X : Matrix (Fin L.order) (Fin L.order) ℝ,
        (∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = (X a b : ℂ)) →
        (∀ a b, X a b = X b a) → (∀ a b, 0 ≤ X a b) →
        PlanarHom.Structures.NonnegativeClass X) ∧
    (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActual P L X → (∀ a b, 0 ≤ X a b) →
      X.PosSemidef → FullRow X → Nonempty (NonnegEndpoint X)) ∧
    (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, RealAdjoinable L X → (∀ a b, 0 ≤ X a b) →
      X.PosSemidef → FullRow X →
      ∃ E : NonnegEndpoint X,
        RealAdjoinable L (setoidIndicator L (Setoid.ker fun a => X a)) ∧
        RealAdjoinable L (setoidIndicator L E.supp) ∧
        (∀ a b, E.supp.r a b → 0 < X a b) ∧ (∀ a b, ¬ E.supp.r a b → X a b = 0) ∧
        X.rank * E.t = L.order ∧
        ∀ v : Fin L.order → ℝ,
          X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0) ∧
    (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActual P L X → (∀ a b, 0 ≤ X a b) →
      X.PosSemidef → FullRow X →
      ∃ E : NonnegEndpoint X,
        RealAdjoinable L (setoidIndicator L (Setoid.ker fun a => X a)) ∧
        RealAdjoinable L (setoidIndicator L E.supp) ∧
        (∀ a b, E.supp.r a b → 0 < X a b) ∧ (∀ a b, ¬ E.supp.r a b → X a b = 0) ∧
        X.rank * E.t = L.order ∧
        ∀ v : Fin L.order → ℝ,
          X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0) := by
  refine ⟨fun hR X hX hsym hnn => nonnegativeClass_of_adjoinable nh hR X hX hsym hnn,
    fun X hX nn psd full => ?_, fun X hX nn psd full => ?_,
    fun X hX nn psd full => SymPlGH.Paper.IsingTest.isingTest_classActual nh hX nn psd full⟩
  · obtain ⟨E, -⟩ := SymPlGH.Paper.IsingTest.isingTest_classActual nh hX nn psd full
    exact ⟨E⟩
  · obtain ⟨E, h1, h2, h3⟩ := SymPlGH.Paper.IsingTest.isingTest_realAdjoinable nh hX nn psd full
    obtain ⟨p, z⟩ := SymPlGH.Paper.IsingTest.nonnegEndpoint_pos_and_zero E nn
    have hr : X.rank * E.t = L.order := by simpa using E.rank_mul
    exact ⟨E, h1, h2, p, z, hr, h3⟩

end Tests

/-! ### Lemma 32.1 and Lemma 32.2 -/

section Annihilators

variable {C : Type} [Fintype C] [DecidableEq C] (H : Matrix C C ℂ) (hadamard : H.IsHadamard)

include hadamard in
/-- Two indices in one part of the annihilator of the support partition of a matrix give equal
rows of its diamond; no positivity is needed. -/
theorem diam_row_eq_of_dual (Y : Matrix C C ℝ) (X : Setoid C)
    (support : ∀ y y', Y y y' ≠ 0 → X.r y y') {i j : C}
    (hrel : (hadamardColumnDual H hadamard X).r i j) :
    realOppositeDiamond H Y i = realOppositeDiamond H Y j := by
  funext k
  unfold realOppositeDiamond
  rw [oppositeDiamond_apply, oppositeDiamond_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases live : Y a b = 0
  · simp [live]
  · have h := hrel a b (support a b live)
    simp only [diamondColumnPhase] at h
    have ua : H a i * star (H a i) = 1 := Unitary.mul_star_self_of_mem (hadamard.apply_mem a i)
    have vb : H b j * star (H b j) = 1 := Unitary.mul_star_self_of_mem (hadamard.apply_mem b j)
    have key : H a i * star (H b i) = H a j * star (H b j) := by
      linear_combination (-(H a i * star (H b j))) * h + (-(H a i * star (H b i))) * vb +
        (H a j * star (H b j)) * ua
    rw [key]

include hadamard in
/-- An entry of the diamond equals its diagonal entry exactly when its two indices lie in one
part of the annihilator of the support partition; no positivity is needed. -/
theorem diam_entry_eq_diag_iff (Y : Matrix C C ℝ) (nn : ∀ y y', 0 ≤ Y y y') (X : Setoid C)
    (support : ∀ y y', Y y y' ≠ 0 ↔ X.r y y') (i j : C) :
    realOppositeDiamond H Y i j = realOppositeDiamond H Y i i ↔
      (hadamardColumnDual H hadamard X).r i j := by
  constructor
  · intro diag
    have phase : ∀ a b, X.r a b →
        diamondColumnPhase H i j a = diamondColumnPhase H i j b := by
      intro a b hab
      have live : 0 < Y a b := (nn a b).lt_of_ne ((support a b).mpr hab).symm
      let w (x y : C) :=
        Y x y * Complex.normSq (diamondColumnPhase H i j x - diamondColumnPhase H i j y) / 2
      have sums : ∑ x, ∑ y, w x y = 0 := by
        rw [← realOppositeDiamond_diagonal_sub_entry H hadamard Y i j, diag, sub_self]
      have nnw (x y : C) : 0 ≤ w x y :=
        div_nonneg (mul_nonneg (nn x y) (Complex.normSq_nonneg _)) (by norm_num)
      have outer := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun x : C => ∑ y, w x y) (fun x _ => Finset.sum_nonneg (fun y _ => nnw x y))).mp
          sums a (Finset.mem_univ a)
      have term := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun y : C => w a y) (fun y _ => nnw a y)).mp outer b (Finset.mem_univ b)
      have zero : Complex.normSq (diamondColumnPhase H i j a - diamondColumnPhase H i j b) = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp term).resolve_right (by norm_num))).resolve_left
          live.ne'
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp zero)
    have hji : (hadamardColumnDual H hadamard X).r j i := fun a b hab => phase a b hab
    exact (hadamardColumnDual H hadamard X).symm hji
  · intro hrel
    have rows := diam_row_eq_of_dual H hadamard Y X (fun y y' h => (support y y').mp h) hrel
    rw [congrFun rows j]
    exact (realOppositeDiamond_diagonal H Y hadamard j).trans
      (realOppositeDiamond_diagonal H Y hadamard i).symm

/-- **Lemma 32.1 (annihilators)**: (a) if all parts of `X` have `a` indices, every part of
`ann(X)` has at most `m / a` indices; (b) for a real symmetric `Y` with nonnegative entries whose
nonzero entries are the pairs in one part of `X`, two rows of `◇(Y)` are equal exactly when their
indices lie in one part of `ann(X)`, and `◇(Y)(a, a')` equals the diagonal entry exactly then. -/
theorem lemma_32_1_printed (X : Setoid C) :
    (∀ a : ℕ, ClassAverageWidth X a → ∀ i : C,
      (matrixAverageClass (hadamardColumnDual H hadamard X) i).card * a ≤ Fintype.card C) ∧
    (∀ Y : Matrix C C ℝ, (∀ y y', Y y y' = Y y' y) → (∀ y y', 0 ≤ Y y y') →
      (∀ y y', Y y y' ≠ 0 ↔ X.r y y') →
      (∀ i j, realOppositeDiamond H Y i = realOppositeDiamond H Y j ↔
        (hadamardColumnDual H hadamard X).r i j) ∧
      (∀ i j, realOppositeDiamond H Y i j = realOppositeDiamond H Y i i ↔
        (hadamardColumnDual H hadamard X).r i j)) := by
  refine ⟨fun a hX i => dual_width_mul_le H hadamard X a hX i, fun Y _ nn support => ⟨?_, ?_⟩⟩
  · intro i j
    constructor
    · intro rows
      apply (diam_entry_eq_diag_iff H hadamard Y nn X support i j).mp
      rw [congrFun rows j]
      exact (realOppositeDiamond_diagonal H Y hadamard j).trans
        (realOppositeDiamond_diagonal H Y hadamard i).symm
    · exact diam_row_eq_of_dual H hadamard Y X (fun y y' h => (support y y').mp h)
  · exact diam_entry_eq_diag_iff H hadamard Y nn X support

/-- **Lemma 32.2 (saturation)**: if `X` is saturated, with parts of `a` indices, then the
annihilator of `ann(X)` is `X`, and `ann(X)` is saturated, with parts of `m / a` indices. -/
theorem lemma_32_2_printed (symmetric : ∀ a b, H a b = H b a) {X : Setoid C} {a : ℕ}
    (sat : IsSaturated H hadamard X a) :
    hadamardColumnDual H hadamard (hadamardColumnDual H hadamard X) = X ∧
      IsSaturated H hadamard (hadamardColumnDual H hadamard X) (Fintype.card C / a) := by
  rcases isEmpty_or_nonempty C with hC | ⟨⟨i⟩⟩
  · exact ⟨Setoid.ext fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  · have a_pos : 0 < a := by
      have := card_class_pos X i
      rwa [sat.1 i] at this
    have hdvd : a ∣ Fintype.card C := ⟨_, by rw [← sat.2 i, mul_comm]⟩
    have hab : a * (Fintype.card C / a) = Fintype.card C := Nat.mul_div_cancel' hdvd
    exact ⟨dual_dual_of_saturated H hadamard symmetric a_pos sat,
      isSaturated_dual H hadamard symmetric a_pos sat hab⟩

end Annihilators

/-! ### Lemma 32.3 -/

section BlockForm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard)

open Classical in
include hH in
/-- **Lemma 32.3 (sums over a part of the annihilator)**: for `X` saturated, with parts of `a` indices and the parts
of `ann(X)` of `e` indices, for every part of `ann(X)` (the part of `k`), every index `y₀` in it
and all indices `v, v'`, the sum over the part of `H(v, y) H̄(v', y)` is `e H(v, y₀) H̄(v', y₀)`
if `v` and `v'` lie in one part of `X`, and `0` otherwise. -/
theorem lemma_32_3_printed {X : Setoid ι} (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (k y₀ : ι) (hy₀ : (hadamardColumnDual H hH X).r k y₀) (v v' : ι) :
    ∑ z, (if (hadamardColumnDual H hH X).r k z then H v z * conj (H v' z) else 0) =
      if X.r v v' then (e : ℂ) * (H v y₀ * conj (H v' y₀)) else 0 := by
  rw [Outer.sum_outerClass hH (X := X) a e wX wE sat k v v']
  split_ifs with hv
  · rw [Outer.row_parallel hH (X := X) hv hy₀]
  · rfl

end BlockForm

/-! ### Lemma 32.6 -/

section DiamondPump

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Lemma 32.6 (diamond of a pump)**: if the problem is not #P-hard and `X` is a pump,
then `◇(X)` is a pump without zero row; and if `X` has no zero row, the row classes of `◇(X)` are
the parts of the annihilator of the partition into the components of `X`. -/
theorem lemma_32_6_printed (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hX : ClassActualPump P L X) :
    (ClassActualPump P L (realDiam L.core X) ∧ FullRow (realDiam L.core X)) ∧
      (FullRow X →
        twinSetoid (realDiam L.core X) =
          hadamardColumnDual L.core core_isHadamard (supportRel X)) :=
  ⟨SymPlGH.Paper.FourCycle.diamond_isPump nh hX,
    fun full => SymPlGH.Paper.FourCycle.diamond_rowClasses nh hX full⟩

end DiamondPump

/-! ### Lemma 33.3 -/

section Gauges

open SymPlGH.Hardness.Ordinary.Channel SymPlGH.Paper.SliceFacts

/-- **Lemma 33.3 (signs; tensor products)**: for `γ` and `c₀` of absolute value one, the
matrix `c₀ γ_a γ_{a'} U(a, a')` has the same slices as `U`, hence the same `Y₂`; the slices of
`U ⊗ V` are the tensor products of a slice of `U` and a slice of `V`, and
`Y₂(U ⊗ V) = Y₂(U) ⊗ Y₂(V)`. -/
theorem lemma_33_3_printed :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (k : ℂ) (g : ι → ℂ),
      star k * k = 1 → (∀ a, star (g a) * g a = 1) →
      (∀ a, triangleSlice (gauge k g U) a = triangleSlice U a) ∧
        ∀ a b, bTwo (gauge k g U) a b = bTwo U a b) ∧
    (∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ),
      (∀ (a : ι) (b : κ), triangleSlice (U ⊗ₖ V) (a, b) = triangleSlice U a ⊗ₖ triangleSlice V b) ∧
        ∀ a b : ι × κ, bTwo (U ⊗ₖ V) a b = bTwo U a.1 b.1 * bTwo V a.2 b.2) :=
  ⟨fun U _ _ hk hg => ⟨fun a => triangleSlice_gauge hk hg U a, fun a b => bTwo_gauge hk hg U a b⟩,
    fun U V => ⟨fun a b => triangleSlice_kronecker U V a b, fun a b => bTwo_kronecker U V a b⟩⟩

end Gauges

end SymPlGH.Paper.PrintedFirstE

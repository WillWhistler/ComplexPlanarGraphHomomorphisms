module

public import SymPlGH.Problem.HadamardBlowupRows
public import SymPlGH.Core.ComplexGramEquality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Oscillation
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Order.Filter.AtTopBot.Floor
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.IsUniformGroup.Order
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.Separation.CountableSeparatingOn

/-!
# Character tables from odd-period star readouts

A saturated universal star identifies the reflection of two
dephased rows. Reflections make the row set a group when every entry
has odd order. The Hadamard orthogonality then gives the full dual
group as its columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix

/-- The normalized value of the star with signed exponents
`(-1, 2, -1)` on its three exposed rows. -/
def universalStar {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ) (a b c : Fin q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ j, star (H a j) * H b j ^ 2 * star (H c j)

/-- A full-magnitude star entry identifies a reflected row exactly
in the dephased chart. -/
theorem reflectedRow_of_universalStar_norm_eq_one {q : ℕ}
    (H : Matrix (Fin q) (Fin q) ℂ) (period : ℕ) (positive : 0 < period)
    (torsion : ∀ i j, H i j ^ period = 1)
    (j₀ : Fin q) (firstColumn : ∀ i, H i j₀ = 1)
    (a b c : Fin q) (h : ‖universalStar H a b c‖ = 1) :
    ∀ j, H c j = H b j ^ 2 / H a j := by
  let row (j : Fin q) := star (H a j) * H b j ^ 2
  have unit (i j) : ‖H i j‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (torsion i j) positive.ne'
  have qPos : (0 : ℝ) < q := by exact_mod_cast j₀.isLt.pos
  have hsum : ‖∑ j, star (H c j) * row j‖ = q := by
    simp only [universalStar, norm_mul, norm_inv, Complex.norm_natCast] at h
    have hs : ‖∑ j, star (H c j) * row j‖ =
        ‖∑ j, star (H a j) * H b j ^ 2 * star (H c j)‖ := by
      apply congrArg norm
      exact Finset.sum_congr rfl fun j _ => by dsimp [row]; ring
    rw [hs]
    exact ((inv_mul_eq_one₀ qPos.ne').mp h).symm
  obtain ⟨scalar, _, reflects⟩ := SymPlGH.complexCoordinateRows_proportional_of_maximalGram
    (H c) row (q : ℝ) qPos (by simp [unit]) (by simp [row, norm_pow, unit]) hsum
  have hscalar : scalar = 1 := by simpa [row, firstColumn] using (reflects j₀).symm
  intro j
  have relation := reflects j
  change star (H a j) * H b j ^ 2 = scalar * H c j at relation
  rw [hscalar, one_mul] at relation
  rw [← relation, div_eq_mul_inv, Complex.inv_eq_conj (unit a j)]
  exact mul_comm _ _

private theorem reflectClosed_mul_of_oddPeriod {G : Type*} [CommGroup G] (S : Set G)
    (one : 1 ∈ S) {n : ℕ} (odd : Odd n) (period : ∀ a ∈ S, a ^ n = 1)
    (reflect : ∀ a ∈ S, ∀ b ∈ S, b ^ 2 / a ∈ S) : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
  have inv (a : G) (ha : a ∈ S) : a⁻¹ ∈ S := by simpa using reflect a ha 1 one
  intro a ha b hb
  have all (k : ℕ) : b ^ (2 * k) * a ∈ S := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have before := reflect _ (inv _ ih) b hb
      simpa only [Nat.mul_succ, pow_add, div_inv_eq_mul, mul_assoc, mul_left_comm] using before
  obtain ⟨k, hk⟩ := odd
  have succ : 2 * (k + 1) = n + 1 := by omega
  simpa only [succ, pow_succ, period b hb, one_mul, mul_one, mul_comm] using all (k + 1)

/-- A reflection-closed set containing zero in a group of odd
exponent is the carrier of an additive subgroup. -/
theorem exists_addSubgroup_of_oddPeriod_reflections {G : Type*} [AddCommGroup G]
    (S : Set G) (zero : 0 ∈ S) {N : ℕ} (odd : Odd N) (period : ∀ a ∈ S, N • a = 0)
    (reflect : ∀ a ∈ S, ∀ b ∈ S, 2 • b - a ∈ S) :
    ∃ L : AddSubgroup G, (L : Set G) = S := by
  have add (a b : G) (aIn : a ∈ S) (bIn : b ∈ S) : a + b ∈ S :=
    reflectClosed_mul_of_oddPeriod (G := Multiplicative G) S zero odd period reflect a aIn b bIn
  let L : AddSubgroup G := {
    carrier := S
    zero_mem' := zero
    add_mem' := add _ _
    neg_mem' := fun {a} aIn => by simpa using reflect a aIn 0 zero }
  exact ⟨L, rfl⟩

private theorem hadamard_rows_injective {q : ℕ}
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard) :
    Function.Injective H := by
  intro i j same
  by_contra different
  have eq : complexRowPairing H i j = complexRowPairing H j j := by
    unfold complexRowPairing
    exact Finset.sum_congr rfl fun k _ => by rw [show H i k = H j k from congrFun same k]
  rw [complexRowPairing_hadamard _ hadamard, complexRowPairing_hadamard _ hadamard,
    ite_eq_right different, ite_eq_left rfl] at eq
  exact (Nat.cast_ne_zero.mpr j.isLt.pos.ne') eq.symm

/-- A dephased Hadamard matrix with odd-period entries and saturated
universal stars is the full character table of its finite row group. -/
theorem exists_oddCharacterTable_of_universalStars {q : ℕ}
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (period : ℕ) (odd : Odd period) (torsion : ∀ i j, H i j ^ period = 1)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (stars : ∀ a b, ∃ c, ‖universalStar H a b c‖ = 1) :
    ∃ (G : Subgroup (Fin q → ℂˣ)) (row : Fin q ≃ G) (column : Fin q ≃ (G →* ℂˣ)),
      Odd q ∧ ∀ i j, H i j = (column j (row i) : ℂ) := by
  classical
  let basisRow (i : Fin q) (j : Fin q) : ℂˣ := Units.mk0 (H i j)
    (nonzero_of_unitary (hadamard.apply_mem i j))
  let rows := Set.range basisRow
  have one : (1 : Fin q → ℂˣ) ∈ rows := by
    refine ⟨i₀, ?_⟩
    funext j
    exact Units.ext (firstRow j)
  have periodic : ∀ a ∈ rows, a ^ period = 1 := by
    rintro a ⟨i, rfl⟩
    funext j
    exact Units.ext (torsion i j)
  have reflects : ∀ a ∈ rows, ∀ b ∈ rows, b ^ 2 / a ∈ rows := by
    rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩
    obtain ⟨c, saturated⟩ := stars i j
    refine ⟨c, ?_⟩
    funext k
    exact Units.ext (reflectedRow_of_universalStar_norm_eq_one H period odd.pos torsion
      j₀ firstColumn i j c saturated k)
  let G : Subgroup (Fin q → ℂˣ) := {
    carrier := rows
    one_mem' := one
    mul_mem' := fun {a b} ha hb => reflectClosed_mul_of_oddPeriod rows one odd periodic reflects a ha b hb
    inv_mem' := fun {a} ha => by simpa using reflects a ha 1 one }
  let label (i : Fin q) : G := ⟨basisRow i, ⟨i, rfl⟩⟩
  have labelInjective : Function.Injective label := by
    intro i j equal
    apply hadamard_rows_injective H hadamard
    funext k
    exact congrArg (fun z : G => (z.val k : ℂ)) equal
  have labelSurjective : Function.Surjective label := by
    rintro ⟨g, i, rfl⟩
    exact ⟨i, rfl⟩
  let row : Fin q ≃ G := Equiv.ofBijective label ⟨labelInjective, labelSurjective⟩
  let _ : Finite G := Finite.of_equiv _ row
  let column (j : Fin q) : G →* ℂˣ := {
    toFun := fun g => g.val j
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have columnInjective : Function.Injective column := by
    intro j k equal
    apply hadamard_rows_injective Hᵀ hadamard.transpose
    funext i
    exact congrArg (fun χ : G →* ℂˣ => (χ (row i) : ℂ)) equal
  have hp (g : G) : g ^ period = 1 := Subtype.ext (periodic g.val g.property)
  have exponentPos := Monoid.exponent_pos_of_exists period odd.pos hp
  let _ : NeZero ((Monoid.exponent G : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr exponentPos.ne'⟩
  have dual := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  let _ : Finite (G →* ℂˣ) := Finite.of_equiv G
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.symm.toEquiv
  have cardG : Nat.card G = q := (Nat.card_congr row).symm.trans (Nat.card_fin q)
  have columns : Function.Bijective column := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨columnInjective, (Nat.card_fin q).trans ((dual.trans cardG).symm)⟩
  have oddG : Odd (Nat.card G) := by
    by_contra even
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at even
    obtain ⟨g, order⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 even
    have div := orderOf_dvd_of_pow_eq_one (hp g)
    rw [order] at div
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr div)
  exact ⟨G, row, Equiv.ofBijective column columns, cardG ▸ oddG, fun _ _ => rfl⟩

end SymPlGH.TwoSorted

module

public import SymPlGH.Paper.DiamondEntriesPartition
public import SymPlGH.Problem.Native.NativeClassDiamondRawType
public import SymPlGH.Problem.PoweredColumnNativeCoupon
public import SymPlGH.Problem.Native.NativeNeutralReturnPositivePowers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chord test from finite type at two row terminals

Lemma 9.8 of the paper. Let `H` be a Hadamard matrix whose entries are roots of unity of a common
period, and `j` a power. If the gadgets with two row terminals have finitely many rays, then:

* any two columns of `H^{∘j}` (the entrywise power) are proportional or orthogonal;
* the classes of proportional columns have one size;
* for any two rows `a, a'` of `H`, the quotient `h_a ∘ \bar h_{a'}` is constant on every class, or it
  sums to zero on every class (`chordTest_of_finiteType`).

The proof follows the paper. The matrix `Z(y, y') = |⟨c_y, c_{y'}⟩|²` of the columns `c_y` of
`H^{∘j}` is the value of the powered-column four-cycle, a gadget with two column terminals
(`poweredColumnNativeCoupon_table_embed`). It is real, symmetric, nonnegative, with diagonal `m²`,
and positive semidefinite as a Gram matrix (`poweredColumnGram_posSemidef`). Its opposite diamond
is a gadget with two row terminals; finite type makes each of its entries `0` or its diagonal,
the sum of the entries of `Z`; so by Lemma 9.7(iv) (`oppositeDiamondEntries_partition`) `Z` is
`m²` times the indicator of a partition into classes of one size. An entry `m²` of `Z` is
proportionality (equality in the triangle inequality, `eq_of_norm_sum_eq_card`), an entry `0` is
orthogonality. The alternative for two rows is then the saturation theorem of the library
(`restrictedPairings_saturated_of_finiteRawType`) at these classes.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Hardness.Ordinary
open scoped Classical BigOperators Matrix ComplexConjugate ComplexOrder

/-- Two columns `x, y` of the entrywise power `H^{∘j}` are proportional: the column `y` is a unit
multiple of the column `x`. -/
def PoweredColumnsProportional {L R : Type} (H : Matrix L R ℂ) (power : ℕ) (x y : R) : Prop :=
  ∃ u : ℂ, u ∈ unitary ℂ ∧ ∀ i, H i y ^ power = u * H i x ^ power

/-- **Equality in the triangle inequality for unit numbers**: if numbers of modulus one on a finite
set have a sum of modulus the size of the set, they are all equal. -/
theorem eq_of_norm_sum_eq_card {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (unit : ∀ x ∈ s, ‖z x‖ = 1) (full : ‖∑ x ∈ s, z x‖ = s.card) :
    ∀ x ∈ s, ∀ y ∈ s, z x = z y := by
  intro x hx y hy
  set S := ∑ x ∈ s, z x with hS
  set m : ℝ := (s.card : ℝ) with hm
  have hmpos : 0 < m := by rw [hm]; exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have hSne : S ≠ 0 := fun h => by rw [h, norm_zero] at full; linarith
  have hnorm : ∀ x ∈ s, ‖z x * conj S‖ = m := fun x hx => by
    rw [norm_mul, Complex.norm_conj, unit x hx, one_mul, full]
  have hsum : ∑ x ∈ s, (z x * conj S).re = m * m := by
    rw [← Complex.re_sum, ← Finset.sum_mul, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, full, sq]
  have hzero : ∑ x ∈ s, (m - (z x * conj S).re) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, ← hm]; ring
  have hle : ∀ x ∈ s, (z x * conj S).re ≤ m := fun x hx =>
    (Complex.re_le_norm _).trans_eq (hnorm x hx)
  have heach : ∀ x ∈ s, z x * conj S = (m : ℂ) := by
    intro x hx
    have hre : (z x * conj S).re = m := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x hx => sub_nonneg.mpr (hle x hx)).mp hzero x hx
      linarith
    have hnn : (0 : ℂ) ≤ z x * conj S := by
      rw [← Complex.re_eq_norm, hre, hnorm x hx]
    have hreal := Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hnn)
    rw [hreal, hre]
  exact mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hSne)
    ((heach x hx).trans (heach y hy).symm)

section Gram

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]

/-- The Gram matrix `Z(y, y') = |⟨c_y, c_{y'}⟩|²` of the columns of the entrywise power. -/
def poweredColumnGram (H : Matrix L R ℂ) (power : ℕ) : Matrix R R ℝ :=
  fun x y => Complex.normSq (poweredColumnPairing H power x y)

theorem poweredColumnPairing_swap (H : Matrix L R ℂ) (power : ℕ) (x y : R) :
    poweredColumnPairing H power y x = conj (poweredColumnPairing H power x y) := by
  simp only [poweredColumnPairing, map_sum, map_mul, Complex.conj_conj, RCLike.star_def]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ x, ∑ y, ∑ i, ∑ k, f x y i k = ∑ i, ∑ k, ∑ x, ∑ y, f x y i k := by
  calc ∑ x, ∑ y, ∑ i, ∑ k, f x y i k = ∑ x, ∑ i, ∑ y, ∑ k, f x y i k :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ k, ∑ y, f x y i k :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ k, ∑ y, f x y i k := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ x, ∑ y, f x y i k := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **The Gram matrix is positive semidefinite**: it is the Gram matrix of the vectors
`c_y ⊗ \bar c_y`. -/
theorem poweredColumnGram_posSemidef (H : Matrix L R ℂ) (power : ℕ) :
    (poweredColumnGram H power).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial, poweredColumnGram]
    rw [poweredColumnPairing_swap, Complex.normSq_conj]
  · let c : R → L → ℂ := fun x i => H i x ^ power
    let a : R → L → L → ℂ := fun x i k => (t x : ℂ) * (star (c x i) * c x k)
    let w : L → L → ℂ := fun i k => ∑ x, a x i k
    have hp : ∀ x y, ((poweredColumnGram H power x y : ℝ) : ℂ) =
        ∑ i, ∑ k, (star (c x i) * c y i) * conj (star (c x k) * c y k) := by
      intro x y
      rw [poweredColumnGram, ← Complex.mul_conj]
      change (∑ i, star (c x i) * c y i) * conj (∑ k, star (c x k) * c y k) = _
      rw [map_sum, Finset.sum_mul_sum]
    have hw : ∀ i k, w i k * conj (w i k) = ∑ x, ∑ y, a x i k * conj (a y i k) := by
      intro i k
      change (∑ x, a x i k) * conj (∑ y, a y i k) = _
      rw [map_sum, Finset.sum_mul_sum]
    have key : ((star t ⬝ᵥ (poweredColumnGram H power *ᵥ t) : ℝ) : ℂ) =
        ∑ i, ∑ k, w i k * conj (w i k) := by
      have e1 : ((star t ⬝ᵥ (poweredColumnGram H power *ᵥ t) : ℝ) : ℂ) =
          ∑ x, ∑ y, ∑ i, ∑ k, (t x : ℂ) * (t y : ℂ) *
            ((star (c x i) * c y i) * conj (star (c x k) * c y k)) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hp, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [e1, sum4_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hw]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [a, map_mul, Complex.conj_ofReal, RCLike.star_def, Complex.conj_conj]
      ring
    have hnn : (0 : ℝ) ≤ ∑ i, ∑ k, Complex.normSq (w i k) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    have : ((star t ⬝ᵥ (poweredColumnGram H power *ᵥ t) : ℝ) : ℂ) =
        ((∑ i, ∑ k, Complex.normSq (w i k) : ℝ) : ℂ) := by
      rw [key]; push_cast; simp only [Complex.mul_conj]
    rw [Complex.ofReal_inj.mp this]; exact hnn

theorem poweredColumnGram_nonneg (H : Matrix L R ℂ) (power : ℕ) (x y : R) :
    0 ≤ poweredColumnGram H power x y := Complex.normSq_nonneg _

/-- Unimodular entries give the diagonal `m²` of the Gram matrix. -/
theorem poweredColumnPairing_self (H : Matrix L R ℂ) (power : ℕ)
    (unit : ∀ i x, ‖H i x‖ = 1) (x : R) :
    poweredColumnPairing H power x x = (Fintype.card L : ℂ) := by
  unfold poweredColumnPairing
  have each (i : L) : star (H i x ^ power) * H i x ^ power = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', norm_pow, unit, one_pow]; simp
  rw [Finset.sum_congr rfl fun i _ => each i]
  simp

theorem poweredColumnGram_self (H : Matrix L R ℂ) (power : ℕ)
    (unit : ∀ i x, ‖H i x‖ = 1) (x : R) :
    poweredColumnGram H power x x = (Fintype.card L : ℝ) ^ 2 := by
  simp only [poweredColumnGram, poweredColumnPairing_self H power unit, Complex.normSq_natCast, sq]

/-- A full entry `m²` of the Gram matrix is proportionality of the two powered columns. -/
theorem proportional_of_poweredColumnGram_eq (H : Matrix L R ℂ) (power : ℕ)
    (unit : ∀ i x, ‖H i x‖ = 1) [Nonempty L] {x y : R}
    (full : poweredColumnGram H power x y = (Fintype.card L : ℝ) ^ 2) :
    PoweredColumnsProportional H power x y := by
  set z : L → ℂ := fun i => star (H i x ^ power) * H i y ^ power with hz
  have hunit : ∀ i ∈ (Finset.univ : Finset L), ‖z i‖ = 1 := fun i _ => by
    simp [hz, norm_pow, unit]
  have hnorm : ‖∑ i ∈ (Finset.univ : Finset L), z i‖ = (Finset.univ : Finset L).card := by
    have h : Complex.normSq (poweredColumnPairing H power x y) = (Fintype.card L : ℝ) ^ 2 := full
    rw [Complex.normSq_eq_norm_sq] at h
    rw [Finset.card_univ]
    exact (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp h
  have hall := eq_of_norm_sum_eq_card _ z hunit hnorm
  let i0 : L := Classical.choice ‹Nonempty L›
  refine ⟨z i0, ?_, fun i => ?_⟩
  · apply Unitary.mem_iff_self_mul_star.mpr
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit i0 (Finset.mem_univ _)]
    simp
  · rw [← hall i (Finset.mem_univ _) i0 (Finset.mem_univ _), hz]
    simp only
    have hx : H i x ^ power * star (H i x ^ power) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, unit, one_pow]
      simp
    calc H i y ^ power = (H i x ^ power * star (H i x ^ power)) * H i y ^ power := by
          rw [hx, one_mul]
      _ = _ := by ring

/-- Proportional powered columns give the full entry `m²`. -/
theorem poweredColumnGram_eq_of_proportional (H : Matrix L R ℂ) (power : ℕ)
    (unit : ∀ i x, ‖H i x‖ = 1) {x y : R} (prop : PoweredColumnsProportional H power x y) :
    poweredColumnGram H power x y = (Fintype.card L : ℝ) ^ 2 := by
  obtain ⟨u, hu, hy⟩ := prop
  have hpair : poweredColumnPairing H power x y = (Fintype.card L : ℂ) * u := by
    unfold poweredColumnPairing
    simp only [hy]
    have each (i : L) : star (H i x ^ power) * (u * H i x ^ power) = u := by
      have : star (H i x ^ power) * H i x ^ power = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', norm_pow, unit, one_pow]; simp
      linear_combination u * this
    rw [Finset.sum_congr rfl fun i _ => each i]
    simp
  have hu1 : Complex.normSq u = 1 := by
    have := Unitary.star_mul_self_of_mem hu
    rw [RCLike.star_def, Complex.conj_mul'] at this
    rw [Complex.normSq_eq_norm_sq]; exact_mod_cast this
  simp only [poweredColumnGram, hpair, Complex.normSq_mul, Complex.normSq_natCast, hu1, mul_one, sq]

end Gram

/-- The powered-column four-cycle reads the Gram matrix `Z` at its two column terminals. -/
theorem poweredColumnNativeCoupon_table_embed {q r : ℕ} (P : Presentation r q)
    (R : ResiduePalette P) (power period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (H : Matrix (Fin q) (Fin r) ℂ)
    (read : ∀ i x, P.field.complexEmbedding (P.block x i) = H i x)
    (torsion : ∀ i x, H i x ^ period = 1) (x y : Fin r) :
    P.field.complexEmbedding
        ((poweredColumnNativeCoupon P R power period positive leftPeriod rightPeriod).table x y) =
      (poweredColumnGram H power x y : ℂ) := by
  let A : Matrix (Fin q) (Fin r) P.field.K := fun i x => P.block x i
  have physical : (poweredColumnNativeCoupon P R power period positive leftPeriod rightPeriod).table x y =
      (poweredColumnCycleTyped power period).privateMarkedPhysicalSum A (fun _ _ => 1)
        (.inr x) (.inr y) := by
    have weight : ShoreTyped.privateMarkWeight P
        (fun _ : PoweredColumnCyclePrivate => []) (fun _ => []) = (fun _ _ => 1) := by
      funext v a
      cases a <;> rfl
    change (poweredColumnCycleTyped power period).privateMarkedPhysicalSum A
      (ShoreTyped.privateMarkWeight P (fun _ : PoweredColumnCyclePrivate => []) (fun _ => []))
      (.inr x) (.inr y) = _
    rw [weight]
  rw [physical, poweredColumnCycle_embed P.field.complexEmbedding A H read power period positive
    torsion, poweredColumnPairing_swap H power x y, Complex.mul_conj]
  rfl

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- **Lemma 9.8, the chord test.** Let `H` be a Hadamard matrix whose entries are roots of unity of
a period `period`, read off the presentation, and let `power` be the exponent `j`. If the
gadgets with two row terminals have finitely many rays, then any two columns of `H^{∘j}` are
proportional or orthogonal; the classes of proportional columns all have one size; and for any two
rows `a, a'` of `H` the quotient `h_a ∘ \bar h_{a'}` (the function `x ↦ H a x · \bar{H a' x}`) is
constant on every class, or sums to zero on every class. -/
theorem chordTest_of_finiteType
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (read : ∀ i x, P.field.complexEmbedding (P.block x i) = H i x)
    (power period : ℕ) (positive : 0 < period) (roots : ∀ i x, H i x ^ period = 1)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => true)).Finite) :
    (∀ x y, PoweredColumnsProportional H power x y ∨ poweredColumnPairing H power x y = 0) ∧
    (∃ k : ℕ, ∀ x, (Finset.univ.filter (PoweredColumnsProportional H power x)).card = k) ∧
    (∀ a a' : Fin q,
      (∀ x y, PoweredColumnsProportional H power x y → H a x * star (H a' x) = H a y * star (H a' y)) ∨
      (∀ x, ∑ y ∈ Finset.univ.filter (PoweredColumnsProportional H power x),
        H a y * star (H a' y) = 0)) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    refine ⟨fun x => x.elim0, ⟨0, fun x => x.elim0⟩, fun a => a.elim0⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have unit : ∀ i x, ‖H i x‖ = 1 := fun i x => Complex.norm_eq_one_of_pow_eq_one (roots i x)
    positive.ne'
  set Z := poweredColumnGram H power with hZ
  set m2 : ℝ := (Fintype.card (Fin q) : ℝ) ^ 2 with hm2
  have hm2pos : 0 < m2 := by rw [hm2, Fintype.card_fin]; exact pow_pos (Nat.cast_pos.mpr hq) 2
  have hZpsd : Z.PosSemidef := poweredColumnGram_posSemidef H power
  have hZnn : ∀ a b, 0 ≤ Z a b := poweredColumnGram_nonneg H power
  have hZdiag : ∀ x, Z x x = m2 := poweredColumnGram_self H power unit
  -- the opposite diamond of the four-cycle
  let chord := poweredColumnNativeCoupon P R power period positive leftPeriod rightPeriod
  let diamond := chord.oppositeDiamond period positive leftPeriod rightPeriod
  let D := realOppositeDiamond Hᵀ Z
  have readDiamond : ∀ i j, P.field.complexEmbedding (diamond.table i j) = (D i j : ℂ) :=
    chord.oppositeDiamond_table_represents period positive leftPeriod rightPeriod Hᵀ
      hadamard.transpose Z hZpsd (fun j a => read j a)
      (poweredColumnNativeCoupon_table_embed P R power period positive leftPeriod rightPeriod H
        read roots)
      (fun a j => roots j a)
  have hDdiag : ∀ i, D i i = ∑ c, ∑ d, Z c d := fun i =>
    realOppositeDiamond_diagonal Hᵀ Z hadamard.transpose i
  have hσpos : 0 < ∑ c, ∑ d, Z c d := by
    let x0 : Fin q := ⟨0, hq⟩
    have h1 : Z x0 x0 ≤ ∑ d, Z x0 d := Finset.single_le_sum (fun d _ => hZnn x0 d) (Finset.mem_univ _)
    have h2 : ∑ d, Z x0 d ≤ ∑ c, ∑ d, Z c d := Finset.single_le_sum (f := fun c => ∑ d, Z c d)
      (fun c _ => Finset.sum_nonneg fun d _ => hZnn c d) (Finset.mem_univ x0)
    rw [hZdiag] at h1; linarith
  have hvals : ∀ i j, D i j = 0 ∨ D i j = ∑ c, ∑ d, Z c d := by
    intro i j
    have := diamond.nonnegative_table_eq_zero_or_of_finite_parallelPowers finite D readDiamond
      (realOppositeDiamond_nonnegative Hᵀ Z hZpsd) i j i i (by rw [hDdiag]; exact hσpos)
    rwa [hDdiag] at this
  have hne : Z ≠ 0 := fun h => by
    have := hZdiag ⟨0, hq⟩; rw [h] at this; simp at this; linarith
  obtain ⟨c, hc, cls, k, hform, hpart⟩ := oppositeDiamondEntries_partition hadamard.transpose hZpsd
    hZnn hne (fun a b _ _ => by rw [hZdiag, hZdiag]) hvals
  have hlive : ∀ a, Z a a ≠ 0 := fun a => by rw [hZdiag]; exact hm2pos.ne'
  have hcm : c = m2 := by
    have := hform ⟨0, hq⟩ ⟨0, hq⟩
    rw [ite_eq_left ⟨hlive _, (hpart _ (hlive _)).1⟩, hZdiag] at this
    exact this.symm
  have hZval : ∀ a b, Z a b = if b ∈ cls a then m2 else 0 := fun a b => by
    rw [hform a b, hcm]; simp only [hlive a, ne_eq, not_false_eq_true, true_and]
  have hmem : ∀ x y, y ∈ cls x ↔ PoweredColumnsProportional H power x y := by
    intro x y
    constructor
    · intro h
      apply proportional_of_poweredColumnGram_eq H power unit
      have := hZval x y; rw [ite_eq_left h] at this; exact this
    · intro h
      by_contra hn
      have h1 := hZval x y; rw [ite_eq_right hn] at h1
      have h2 := poweredColumnGram_eq_of_proportional H power unit h
      rw [hZ] at h1; rw [h1] at h2; linarith
  have horth : ∀ x y, y ∉ cls x → poweredColumnPairing H power x y = 0 := by
    intro x y h
    have h1 := hZval x y; rw [ite_eq_right h] at h1
    exact Complex.normSq_eq_zero.mp h1
  have hsame : ∀ x y, cls y = cls x ↔ y ∈ cls x := by
    intro x y
    constructor
    · intro h; rw [← h]; exact (hpart y (hlive y)).1
    · intro h; exact ((hpart x (hlive x)).2.2 y h).2
  have hfilter : ∀ x, Finset.univ.filter (PoweredColumnsProportional H power x) = cls x := by
    intro x; ext y; simp [hmem]
  -- the classes, as the values of a class map
  let W := {s : Finset (Fin q) // ∃ x, cls x = s}
  let classOf : Fin q → W := fun x => ⟨cls x, x, rfl⟩
  have hclassOf : ∀ x y, classOf y = classOf x ↔ y ∈ cls x := fun x y => by
    rw [← hsame]; exact Subtype.ext_iff
  have hk : ∀ x, (cls x).card = k := fun x => (hpart x (hlive x)).2.1
  have hkpos : 0 < k := by
    rw [← hk ⟨0, hq⟩]; exact Finset.card_pos.mpr ⟨_, (hpart _ (hlive _)).1⟩
  have hclassSet : ∀ x, Finset.univ.filter (fun y => classOf y = classOf x) = cls x := by
    intro x; ext y; simp [hclassOf]
  have sizes : ∀ w : W, Nat.card {x // classOf x = w} = k := by
    rintro ⟨s, x, rfl⟩
    change Nat.card {y // classOf y = classOf x} = k
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun y => hclassOf x y)), Nat.card_eq_fintype_card,
      Fintype.card_coe, hk x]
  have : Nonempty W := ⟨classOf ⟨0, hq⟩⟩
  have sat := restrictedPairings_saturated_of_finiteRawType R H hadamard read power period positive
    roots leftPeriod rightPeriod classOf k hkpos sizes
    (fun x y h => (hmem x y).mp (by rw [← hclassOf]; exact h.symm))
    (fun x y h => horth x y (fun hy => h ((hclassOf x y).mpr hy).symm)) finite
  refine ⟨fun x y => ?_, ⟨k, fun x => by rw [hfilter, hk]⟩, fun a a' => ?_⟩
  · by_cases h : y ∈ cls x
    · exact Or.inl ((hmem x y).mp h)
    · exact Or.inr (horth x y h)
  · have hpair : ∀ x, classRowPairing H classOf (classOf x) a a' =
        ∑ y ∈ cls x, H a y * star (H a' y) := fun x => by
      unfold classRowPairing
      exact Finset.sum_congr (by ext y; simp [hclassOf]) fun _ _ => rfl
    rcases sat a a' with zero | full
    · right
      intro x
      rw [hfilter, ← hpair]; exact zero _
    · left
      intro x y hxy
      have hy : y ∈ cls x := (hmem x y).mpr hxy
      have hx : x ∈ cls x := (hpart x (hlive x)).1
      have hn : ‖∑ y ∈ cls x, H a y * star (H a' y)‖ = (cls x).card := by
        rw [← hpair, full, hk]
      exact eq_of_norm_sum_eq_card (cls x) (fun y => H a y * star (H a' y))
        (fun y _ => by simp [unit]) hn x hx y hy

end SymPlGH.TwoSorted

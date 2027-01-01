module

public import SymPlGH.Hardness.Ordinary.Channel.TopBTwo
public import SymPlGH.Paper.YTwoMatrix
public import SymPlGH.Paper.CommutingSlicesDual
public import SymPlGH.Paper.EvenPlaneHardness
public import SymPlGH.Hardness.Ordinary.Channel.Stable
public import SymPlGH.Hardness.Ordinary.Channel.StableDual

/-!
# Printed statements of Section 33, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_33_2_printed`: Lemma 33.2 (the matrix `Y₂`).
* `theorem_33_4_printed`: Theorem 33.4 (no dual is hard).
* `lemma_33_5_printed`: Lemma 33.5 (stabilisation).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstE

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.FiniteType SymPlGH.Hardness.Ordinary.Channel SymPlGH.TwoSorted
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Hardness.Ordinary
open scoped BigOperators Classical Matrix

/-! ### Lemma 33.2 -/

section YTwo

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)

include hdiag in
/-- For the Hadamard factor with unit diagonal, `Y₂` is a nonzero multiple of an even gadget
value: the ring of four bowties, read on one colour per class. -/
theorem classActual_bTwoRe : ClassActual P L (bTwoRe L.core) := by
  let ι := P.field.complexEmbedding
  let M : Matrix (Fin q) (Fin q) P.field.K := Matrix.of P.interaction.table
  let L' : OrdinaryLift fun x y => ι (M x y) := L
  have hdiag' : ∀ a, L'.core a a = 1 := hdiag
  obtain ⟨d, ⟨hd0, hd1⟩, N⟩ := bTwo_classNet_period L' hdiag'
  obtain ⟨hw, -, f, hf, κ, hκ, hval⟩ := N
  have hn : (L'.order : ℂ) ≠ 0 := (triangleDataOfLift L' hdiag').n_ne_zero
  have hG : ∀ x y : Fin L'.order,
      (L'.order : ℂ) ^ 8 * chainX L' (triangleDataOfLift L' hdiag') 4 x y x y =
      (L'.order : ℂ) ^ 7 * (triangleDataOfLift L' hdiag').B2 x y := by
    intro x y
    rw [chainX_four, TriangleData.B2, TriangleData.ip_unit]
    field_simp
  let T : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun x y => f ![x, y]
  have read : ∀ x y, ι (T x y) =
      κ * ((L'.order : ℂ) ^ 7 *
        (triangleDataOfLift L' hdiag').B2 (L'.rowClass x) (L'.rowClass y)) := by
    intro x y
    change ι (f ![x, y]) = _
    rw [hval]
    have one : ∏ i, L'.rowPhase (![x, y] i) ^ d ([0, 1].get i) = 1 := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, List.get_eq_getElem,
        Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [L'.toPeriodicLift.period_dvd_rowPhase x hd0, L'.toPeriodicLift.period_dvd_rowPhase y hd1,
        one_mul]
    have a0 : assign L' [0, 1] ![x, y] 0 = L'.rowClass x := assign_get L' hw ![x, y] 0
    have a1 : assign L' [0, 1] ![x, y] 1 = L'.rowClass y := assign_get L' hw ![x, y] 1
    simp only [a0, a1, hG]
    refine (congrArg (fun t => (κ * t) *
      ((L'.order : ℂ) ^ 7 * (triangleDataOfLift L' hdiag').B2 (L'.rowClass x)
        (L'.rowClass y))) one).trans ?_
    rw [mul_one]
  have hT : T ∈ Lib P L 0 0 := by
    refine ⟨?_, fun x x' z hx => ?_, fun z y y' hy => ?_⟩
    · obtain ⟨V, E, _, _, G, ⟨R⟩, -, rfl⟩ := hf
      exact planarBinaryGraphValue_of_ordered G R M
    · change ι (T x z) * _ = ι (T x' z) * _
      have hx' : L'.rowClass x = L'.rowClass x' := hx
      simp only [read, hx', pow_zero]
    · change ι (T z y) * _ = ι (T z y') * _
      have hy' : L'.rowClass y = L'.rowClass y' := hy
      simp only [read, hy', pow_zero]
  refine ⟨T, hT, κ * (L'.order : ℂ) ^ 7, mul_ne_zero hκ (pow_ne_zero _ hn), ?_⟩
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  change ι (T (classRep P L a) (classRep P L b)) = _
  rw [read]
  have ra : L'.rowClass (classRep P L a) = a := classRep_spec P L a
  have rb : L'.rowClass (classRep P L b) = b := classRep_spec P L b
  rw [ra, rb]
  have e : bTwo L'.core a b = (triangleDataOfLift L' hdiag').B2 a b :=
    TriangleBridge.bTwo_eq_B2 (triangleDataOfLift L' hdiag') a b
  have core : ((bTwoRe L.core a b : ℝ) : ℂ) = bTwo L.core a b :=
    bTwo_re (core_isHadamard L) (fun i j => lift_core_symm L' i j) hdiag a b
  change _ = κ * (L'.order : ℂ) ^ 7 * (((bTwoRe L.core a b : ℝ) : ℂ))
  rw [core]
  change _ = κ * (L'.order : ℂ) ^ 7 * bTwo L'.core a b
  rw [e]
  ring

end YTwo

/-- **Lemma 33.2 (the matrix `Y₂`)**: for a symmetric Hadamard matrix `U` with any diagonal,
`Y₂(U)` is real and symmetric, its entries are positive and at most `1`, its diagonal entries are
`1`, and it is positive semidefinite; for the Hadamard factor with unit diagonal, `Y₂` is a
nonzero multiple of an even gadget value, and in particular it is insertable. -/
theorem lemma_33_2_printed :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ), U.IsHadamard →
      (∀ a b, U a b = U b a) →
      (∀ a b, ((bTwoRe U a b : ℝ) : ℂ) = bTwo U a b) ∧
      (bTwoRe U).IsSymm ∧
      (∀ a b, 0 < bTwoRe U a b ∧ bTwoRe U a b ≤ 1) ∧
      (∀ a, bTwoRe U a a = 1) ∧
      (bTwoRe U).PosSemidef) ∧
    (∀ {q : ℕ} {P : Presentation q} (L : OrdLift P), (∀ a, L.core a a = 1) →
      ClassActual P L (bTwoRe L.core) ∧ ExactAdjoinable L (bTwoRe L.core)) :=
  ⟨SymPlGH.Paper.YTwoMatrix.lemma_33_2.1,
    fun L hdiag => ⟨classActual_bTwoRe L hdiag, SymPlGH.Paper.YTwoMatrix.lemma_33_2.2 L hdiag⟩⟩

/-! ### Theorem 33.4 -/

/-- **Theorem 33.4 (`H` has a dual)**: if the problem of a twinned Hadamard matrix is not
#P-hard, the slices of its Hadamard factor commute, in every choice of the factor (every lift);
and if `U` is a symmetric Hadamard matrix with unit diagonal whose entries are roots of unity and
which has no dual, then computing its partition function on the planar graphs all of whose
degrees are even is #P-hard. -/
theorem theorem_33_4_printed :
    (∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), ¬ IsTuringHard P →
      ∀ c d : Fin L.order, Commute (slice L.core c) (slice L.core d)) ∧
    (∀ {m : ℕ} (U : Presentation m),
      (∀ a b, ∃ n, 0 < n ∧ SymPlGH.Paper.DualEulerian.complexMatrix U a b ^ n = 1) →
      SymPlGH.Paper.DualEulerian.complexMatrix U *
          (SymPlGH.Paper.DualEulerian.complexMatrix U)ᴴ =
        (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) →
      (∀ a, U.interaction.table a a = 1) →
      ¬ (∀ c d, Commute (slice (SymPlGH.Paper.DualEulerian.complexMatrix U) c)
        (slice (SymPlGH.Paper.DualEulerian.complexMatrix U) d)) →
      SymPlGH.Paper.EvenPlaneHardness.IsEvenTuringHard U) :=
  ⟨fun P L nh c d => SymPlGH.Paper.DualAnyChoice.slices_commute_of_notHard_any P L nh c d,
    fun U hroot hhad hdiag nodual =>
      (SymPlGH.Paper.EvenPlaneHardness.isEvenTuringHard_of_noDual U hroot hhad hdiag nodual).1⟩

/-! ### Lemma 33.5 -/

section Stabilisation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Lv : ChannelLevel ι)

/-- Some iterate `R_n` of a stage has its support unchanged by the squared diamond. -/
theorem exists_stable_iterate {R₀ : Matrix ι ι ℝ} (h : Stage Lv R₀) :
    ∃ n, ∀ a b, (iterate Lv R₀ n a b ≠ 0 ↔
      realOppositeDiamond Lv.H (realOppositeDiamond Lv.H (iterate Lv R₀ n)) a b ≠ 0) := by
  have sub : ∀ k, suppPairs (iterate Lv R₀ k) ⊆ suppPairs (iterate Lv R₀ (k + 1)) := by
    intro k p hp
    simp only [suppPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact support_mono Lv (stage_iterate Lv h k) hp
  by_contra hno
  have strict : ∀ k, suppPairs (iterate Lv R₀ k) ⊂ suppPairs (iterate Lv R₀ (k + 1)) := by
    intro k
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub k, fun heq => hno ⟨k, fun a b => ?_⟩⟩
    have mem : (a, b) ∈ suppPairs (iterate Lv R₀ k) ↔ (a, b) ∈ suppPairs (iterate Lv R₀ (k + 1)) :=
      by rw [heq]
    simp only [suppPairs, Finset.mem_filter, Finset.mem_univ, true_and] at mem
    exact mem
  have grow : ∀ k, k ≤ (suppPairs (iterate Lv R₀ k)).card := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact lt_of_le_of_lt ih (Finset.card_lt_card (strict k))
  have := grow (Fintype.card (ι × ι) + 1)
  have le := Finset.card_le_univ (suppPairs (iterate Lv R₀ (Fintype.card (ι × ι) + 1)))
  omega

/-- **Lemma 33.5 (stabilisation)**: at a factor at which the tests hold (a level `Lv`), if `Y₂`
has an entry different from `1`, put `R₀ = Δ(Y₂)` and `R_{n+1} = Δ(Δ(R_n))`. Every `R_n` is
insertable, symmetric, positive definite, with nonnegative entries and a constant diagonal smaller
than its constant row sum; for some `n` the support of `R = R_n` is that of `Δ(Δ(R))`; and for
this `R` the support is a partition `F` into parts of one size `f ≥ 2`, saturated
(`f · |ann F| = m`, `ann(ann F) = F`), with the indicators of `F` and of `ann F` insertable. -/
theorem lemma_33_5_printed (fail : ¬ ∀ a b, bTwo Lv.H a b = 1) :
    (∀ n, Stage Lv (iterate Lv (realOppositeDiamond Lv.H (bTwoRe Lv.H)) n)) ∧
    ∃ n, (∀ a b, (iterate Lv (realOppositeDiamond Lv.H (bTwoRe Lv.H)) n a b ≠ 0 ↔
        realOppositeDiamond Lv.H
          (realOppositeDiamond Lv.H (iterate Lv (realOppositeDiamond Lv.H (bTwoRe Lv.H)) n)) a b ≠ 0)) ∧
      Nonempty (StableDual Lv (iterate Lv (realOppositeDiamond Lv.H (bTwoRe Lv.H)) n)) := by
  have h0 := stage_zero Lv fail
  obtain ⟨n, hn⟩ := exists_stable_iterate Lv h0
  exact ⟨stage_iterate Lv h0, n, hn, stableDual_of_stable Lv (stage_iterate Lv h0 n) hn⟩

end Stabilisation

end SymPlGH.Paper.PrintedFirstE

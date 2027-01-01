module

public import SymPlGH.Paper.MomentLawsPrinted
public import SymPlGH.Paper.QuadraticPhaseClosure

/-!
# The odd part of a moment is a quadratic phase (Lemma 10.10)

In the setting of Theorem 10.1 let `g_d` be functions of the product form of the
moments (`μ_d = c_d g_d f_d` with `g_d` taking `N_odd`th roots of unity as values
on its support), with `g_d = 1` for a moment that is zero. For all degrees
`d₁, …, d_k` the product `g_{d₁} ⋯ g_{d_k}` (for one side), read on the group `Ξ`
(on `Ξ^` for the right side), is zero, or it is a quadratic phase on a coset of a
subgroup and zero outside that coset.

* `isQuadraticPhase_of_mark`: a function of the form (Q) whose nonzero values
  have absolute value one is zero or a quadratic phase on a coset, zero outside.
* `TwinnedHadamardBlock.leftOddPart_quadratic`, `rightOddPart_quadratic`:
  Lemma 10.10 for the two sides.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH SymPlGH.TwoSorted SymPlGH SymPlGH.Core
open SymPlGH.Paper.QuadraticPhase
open scoped Classical Matrix BigOperators

/-- **A function of the form (Q) with values of absolute value one on its support
is zero or a quadratic phase on a coset of a subgroup, zero outside.** -/
theorem isQuadraticPhase_of_mark {A : Type*} [AddCommGroup A] {z : A → ℂ}
    (h : IsQuadraticMark z) (norm : ∀ a, z a ≠ 0 → ‖z a‖ = 1) :
    (∀ a, z a = 0) ∨ ∃ (K : AddSubgroup A) (a₀ : A),
      (∀ a, z a ≠ 0 ↔ a - a₀ ∈ K) ∧ IsQuadraticPhase K a₀ z := by
  rcases h with zero | ⟨K, a₀, c, w, hc, hw, hon, hoff⟩
  · exact .inl fun a => by rw [zero]; rfl
  have live (u : A) (hu : u ∈ K) : z (a₀ + u) ≠ 0 := by
    rw [hon u hu]
    exact mul_ne_zero hc (ne_zero_of_norm hw.norm_one hu)
  refine .inr ⟨K, a₀, fun a => ⟨fun ha => ?_, fun ha => ?_⟩, ⟨fun u hu => norm _ (live u hu),
    fun c' hc' u hu v hv => ?_⟩⟩
  · by_contra hk; exact ha (hoff a hk)
  · have := live (a - a₀) ha
    rwa [add_sub_cancel] at this
  · have e (x : A) (hx : x ∈ K) : z (a₀ + x) = c * w (a₀ + x) := hon x hx
    have sd (b : A) (hb : b ∈ K) : secondDiff z (a₀ + b) u v = secondDiff w (a₀ + b) u v := by
      unfold secondDiff
      rw [show a₀ + b + u + v = a₀ + (b + u + v) by abel, show a₀ + b + u = a₀ + (b + u) by abel,
        show a₀ + b + v = a₀ + (b + v) by abel,
        e _ (K.add_mem (K.add_mem hb hu) hv), e _ hb, e _ (K.add_mem hb hu), e _ (K.add_mem hb hv)]
      rw [show (a₀ + (b + u + v)) = a₀ + b + u + v by abel, show a₀ + (b + u) = a₀ + b + u by abel,
        show a₀ + (b + v) = a₀ + b + v by abel]
      field_simp
    have := sd c' hc'
    have h0 := sd 0 (K.zero_mem)
    rw [add_zero] at h0
    rw [this, h0, hw.base c' hc' u hu v hv]

/-- A nonzero constant is of the form (Q). -/
theorem isQuadraticMark_const {A : Type*} [AddCommGroup A] {c : ℂ} (hc : c ≠ 0) :
    IsQuadraticMark (fun _ : A => c) :=
  .inr ⟨⊤, 0, c, fun _ => 1, hc, isQuadraticPhase_const (by simp) ⊤ 0, fun _ _ => by simp,
    fun a ha => absurd (AddSubgroup.mem_top _) ha⟩

/-- Products of functions of the form (Q) are of the form (Q). -/
theorem isQuadraticMark_listProd {A : Type*} [AddCommGroup A] {ι : Type*} (fs : List ι)
    (z : ι → A → ℂ) (hz : ∀ i ∈ fs, IsQuadraticMark (z i)) :
    IsQuadraticMark (fun a => (fs.map fun i => z i a).prod) := by
  induction fs with
  | nil => simpa using isQuadraticMark_const (A := A) one_ne_zero
  | cons i fs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hz i (by simp)).mul (ih fun j hj => hz j (by simp [hj]))

namespace TwinnedHadamardBlock

open SymPlGH.TwoSorted.TwinPhaseCompletionData

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock Ψ}

/-- **The odd factor of one moment is of the form (Q)**, on either side: if
`μ_d = c g f` with `c ≠ 0`, then `g`, read on `Ξ` on the left and on `Ξ^` on the
right, is a function of the form (Q). -/
theorem oddFactor_isQuadraticMark (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (d : ℕ) (c : Qbar) (g : Fin m → Qbar) (f : Fin n → Qbar) (hc : c ≠ 0)
    (live : ∃ a b, g a ≠ 0 ∧ f b ≠ 0) :
    ((∀ a b, T.sideMoment 0 (row.symm (a, b)) d = c * g a * f b) →
      IsQuadraticMark (fun a : Additive G => SymPlGH.Bridge.qbarComplexEmbedding (g (oddRows.symm a.toMul)))) ∧
    ((∀ a b, T.sideMoment 1 (column.symm (a, b)) d = c * g a * f b) →
      IsQuadraticMark (fun a : Additive (G →* ℂˣ) =>
        SymPlGH.Bridge.qbarComplexEmbedding (g (oddColumns.symm a.toMul)))) := by
  let S : Finset Qbar := Finset.univ.image (fun p : Fin m × Fin m => χ p.1 p.2) ∪
    Finset.univ.image (fun p : Fin n × Fin n => Cm p.1 p.2)
  obtain ⟨C, hS⟩ := T.exists_completion S hN
  have χmem (i j : Fin m) : χ i j ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have Cmem (i j : Fin n) : Cm i j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  let A : Matrix (Fin m) (Fin m) C.field.K := fun i j => (hS _ (χmem i j)).choose
  let Cf : Matrix (Fin n) (Fin n) C.field.K := fun i j => (hS _ (Cmem i j)).choose
  have Aread (i j : Fin m) : C.field.intoQbar (A i j) = χ i j := (hS _ (χmem i j)).choose_spec
  have Cread (i j : Fin n) : C.field.intoQbar (Cf i j) = Cm i j := (hS _ (Cmem i j)).choose_spec
  have inj := C.intoQbar_injective
  have nPos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).2.elim0
    · exact h
  have tensorF (i j : Fin T.order) :
      C.data.core i j = A (row i).1 (column j).1 * Cf (row i).2 (column j).2 :=
    inj (by rw [map_mul, Aread, Cread, C.core_read, tensor])
  have outerF (i j : Fin m) : A i j ^ oddPeriod = 1 :=
    inj (by rw [map_pow, map_one, Aread, outerRoots])
  have innerF (i j : Fin n) : Cf i j ^ (2 ^ t : ℕ) = 1 :=
    inj (by rw [map_pow, map_one, Cread, innerRoots])
  have readF (i j : Fin m) : C.field.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ) := by
    rw [C.complexEmbedding_eq, Aread, read]
  have hadCF : (Cf.map C.field.complexEmbedding).IsHadamard := by
    let φ := SymPlGH.Bridge.qbarComplexEmbedding
    have Ltors (a b : Fin n) : (Cm.map φ) a b ^ (2 ^ t) = 1 := by
      rw [Matrix.map_apply, ← map_pow, innerRoots a b, map_one]
    exact SymPlGH.Structure.Primary.hadamard_of_gauge (by positivity) nPos Cf (Cm.map φ)
      (IsButsonHadamard.map φ hadC) Ltors (fun _ => 1) (fun _ => 1)
      (fun _ => one_pow _) (fun _ => one_pow _)
      (fun a b => by rw [C.complexEmbedding_eq, Cread]; simp [φ])
  have roots (side' : Bool) (d' : ℕ) (i : Fin T.order) :
      C.data.normalizedMomentAt side' d' i = 0 ∨
        C.data.normalizedMomentAt side' d' i ^ (oddPeriod * 2 ^ t) = 1 := by
    rw [← period]; exact C.roots hN ft side' d' i
  have periodic : ∀ i j, C.data.core i j ^ C.data.period = 1 := C.periodic hN
  have wide : 2 ≤ C.data.period := by rw [C.period_eq]; exact hN.two_le
  have divides : C.data.period ∣ oddPeriod * 2 ^ t := by rw [C.period_eq, period]
  obtain ⟨rect, leftCoset, rightCoset⟩ := C.data.momentSupport_of_binaryTorsion A Cf row column
    oddRows oddColumns (N := oddPeriod * 2 ^ t) (Nat.mul_pos oddPeriodOdd.pos (by positivity)) oddG
    tensorF innerF readF (C.hadamard hN) T.order_pos periodic wide roots (C.torsion ft)
    (C.twinLeft hN) (C.twinRight hN) C.leftOnto C.rightOnto
  have laws := SymPlGH.Evaluation.Sorted.phaseNecessity C.data A Cf row column
    oddRows oddColumns oddPeriod t T.order_pos oddPeriodOdd (C.coupon_eq.trans C.period_eq.symm)
    (C.reduced hN) C.zeroth periodic (C.hadamard hN) tensorF outerF innerF hadCF oddG readF divides
    roots (fun _ word => C.finiteRays hN ft word) rect leftCoset rightCoset
  have odd3 : Odd (oddPeriod * 3) := oddPeriodOdd.mul (by decide)
  have wide3 : 1 < oddPeriod * 3 := by have := oddPeriodOdd.pos; omega
  have outer3 (i j : Fin m) : A i j ^ (oddPeriod * 3) = 1 := by rw [pow_mul, outerF, one_pow]
  have parent3 : C.data.period ∣ oddPeriod * 3 * 2 ^ t := divides.trans ⟨3, by ring⟩
  have roots3 (side : Bool) (d' : ℕ) (i : Fin T.order) : C.data.normalizedMomentAt side d' i = 0 ∨
      C.data.normalizedMomentAt side d' i ^ (oddPeriod * 3 * 2 ^ t) = 1 := by
    rcases roots side d' i with zero | one
    · exact .inl zero
    · exact .inr (by rw [show oddPeriod * 3 * 2 ^ t = oddPeriod * 2 ^ t * 3 by ring, pow_mul, one,
        one_pow])
  obtain ⟨L, O, W, oddMark, -, -, -, -, discarded, retained, gauge, -, -, -, leftEasy, rightEasy⟩ :=
    C.data.exists_twoPrimaryOddWordCertificates_of_momentLaws A Cf row column T.order_pos
      (oddPeriod * 3) odd3 t tensorF outer3 innerF hadCF oddRows oddColumns oddG readF parent3 roots3
      (MomentLaws.mul C.data row column laws 3) wide3 (fun side => C.finiteRays hN ft _)
  let φ := SymPlGH.Bridge.qbarComplexEmbedding
  let ι := C.field.intoQbar
  obtain ⟨a₀, b₀, ga, fb⟩ := live
  constructor
  · intro hprod
    let mark : ShoreMark C.data.normalizedCompletedPresentation false :=
      Fin.cast C.data.normalizedCompleted_leftFields_length.symm (C.data.degreeResidue d)
    let deg := EffectiveProduct.markGrade C.data.normalizedCompletedPalette false [mark]
    have factor (a : Fin m) (b : Fin n) : C.data.normalizedMomentAt false d (row.symm (a, b)) =
        (W.weight false [mark] deg a : C.field.K) *
          ((L.projectedWordValue false [mark] b : C.field.K) * (L.phase false b : C.field.K) ^ deg) := by
      have e := W.datum_eq false [mark] deg (row.symm (a, b)) (Nat.ModEq.refl _)
      have hd : L.discarded false (row.symm (a, b)) = a := by
        rw [discarded]; simp
      have hr : L.retained false (row.symm (a, b)) = b := by
        rw [retained]; simp
      rw [hd, hr] at e
      rw [← e]
      simp only [TwoPrimaryMarkLift.fullDatum, gauge, one_pow, mul_one, TwoPrimaryMarkLift.sourceWordValue,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, numberedMarkTable]
      simp only [mark, normalizedCompletedPresentation, List.get_ofFn]
      rfl
    have mom (a : Fin m) (b : Fin n) : T.sideMoment 0 (row.symm (a, b)) d =
        ι (C.divisor false d) * ι (W.weight false [mark] deg a) *
          ι ((L.projectedWordValue false [mark] b : C.field.K) * (L.phase false b : C.field.K) ^ deg) := by
      have e := C.moment_eq false d (row.symm (a, b))
      simp only [Bool.false_eq_true, ite_false] at e
      rw [e, factor]
      have hm : ∀ x y : C.field.K, ι (x * y) = ι x * ι y := map_mul ι
      exact ((hm _ _).trans (congrArg (ι (C.divisor _ d) * ·) (hm _ _))).trans (by ring)
    have h0 : ι ((L.projectedWordValue false [mark] b₀ : C.field.K) *
        (L.phase false b₀ : C.field.K) ^ deg) ≠ 0 := by
      intro h
      have := mom a₀ b₀
      rw [hprod, h, mul_zero] at this
      exact mul_ne_zero (mul_ne_zero hc ga) fb this
    let κ := ι (C.divisor false d) * ι ((L.projectedWordValue false [mark] b₀ : C.field.K) *
      (L.phase false b₀ : C.field.K) ^ deg) /
      (c * f b₀)
    have hκ : κ ≠ 0 := div_ne_zero (mul_ne_zero ((map_ne_zero ι).2 (C.divisor_ne_zero false d)) h0)
      (mul_ne_zero hc fb)
    have hg (a : Fin m) : g a = κ * ι (W.weight false [mark] deg a : C.field.K) := by
      have key := (hprod a b₀).symm.trans (mom a b₀)
      have cf : c * f b₀ ≠ 0 := mul_ne_zero hc fb
      simp only [κ]
      rw [div_mul_eq_mul_div, eq_div_iff cf]
      linear_combination key
    have := (isQuadraticMark_const (A := Additive G) ((map_ne_zero φ).2 hκ)).mul
      ((isQuadraticMark_iff _).2 (leftEasy [mark] deg))
    convert this using 2 with a
    rw [hg, map_mul]
    rfl
  · intro hprod
    let mark : ShoreMark C.data.normalizedCompletedPresentation true :=
      Fin.cast C.data.normalizedCompleted_rightFields_length.symm (C.data.degreeResidue d)
    let deg := EffectiveProduct.markGrade C.data.normalizedCompletedPalette true [mark]
    have factor (a : Fin m) (b : Fin n) : C.data.normalizedMomentAt true d (column.symm (a, b)) =
        (W.weight true [mark] deg a : C.field.K) *
          ((L.projectedWordValue true [mark] b : C.field.K) * (L.phase true b : C.field.K) ^ deg) := by
      have e := W.datum_eq true [mark] deg (column.symm (a, b)) (Nat.ModEq.refl _)
      have hd : L.discarded true (column.symm (a, b)) = a := by
        rw [discarded]; simp
      have hr : L.retained true (column.symm (a, b)) = b := by
        rw [retained]; simp
      rw [hd, hr] at e
      rw [← e]
      simp only [TwoPrimaryMarkLift.fullDatum, gauge, one_pow, mul_one, TwoPrimaryMarkLift.sourceWordValue,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, numberedMarkTable]
      simp only [mark, normalizedCompletedPresentation, List.get_ofFn]
      rfl
    have mom (a : Fin m) (b : Fin n) : T.sideMoment 1 (column.symm (a, b)) d =
        ι (C.divisor true d) * ι (W.weight true [mark] deg a) *
          ι ((L.projectedWordValue true [mark] b : C.field.K) * (L.phase true b : C.field.K) ^ deg) := by
      have e := C.moment_eq true d (column.symm (a, b))
      simp only [ite_true] at e
      rw [e, factor]
      have hm : ∀ x y : C.field.K, ι (x * y) = ι x * ι y := map_mul ι
      exact ((hm _ _).trans (congrArg (ι (C.divisor _ d) * ·) (hm _ _))).trans (by ring)
    have h0 : ι ((L.projectedWordValue true [mark] b₀ : C.field.K) *
        (L.phase true b₀ : C.field.K) ^ deg) ≠ 0 := by
      intro h
      have := mom a₀ b₀
      rw [hprod, h, mul_zero] at this
      exact mul_ne_zero (mul_ne_zero hc ga) fb this
    let κ := ι (C.divisor true d) * ι ((L.projectedWordValue true [mark] b₀ : C.field.K) *
      (L.phase true b₀ : C.field.K) ^ deg) /
      (c * f b₀)
    have hκ : κ ≠ 0 := div_ne_zero (mul_ne_zero ((map_ne_zero ι).2 (C.divisor_ne_zero true d)) h0)
      (mul_ne_zero hc fb)
    have hg (a : Fin m) : g a = κ * ι (W.weight true [mark] deg a : C.field.K) := by
      have key := (hprod a b₀).symm.trans (mom a b₀)
      have cf : c * f b₀ ≠ 0 := mul_ne_zero hc fb
      simp only [κ]
      rw [div_mul_eq_mul_div, eq_div_iff cf]
      linear_combination key
    have := (isQuadraticMark_const (A := Additive (G →* ℂˣ)) ((map_ne_zero φ).2 hκ)).mul
      ((isQuadraticMark_iff _).2 (rightEasy [mark] deg))
    convert this using 2 with a
    rw [hg, map_mul]
    rfl

private theorem norm_listProd {ι : Type*} (ds : List ι) (x : ι → Qbar) {P : ℕ} (hP : 0 < P)
    (hx : ∀ d ∈ ds, x d ≠ 0 → x d ^ P = 1)
    (live : SymPlGH.Bridge.qbarComplexEmbedding (ds.map x).prod ≠ 0) :
    ‖SymPlGH.Bridge.qbarComplexEmbedding (ds.map x).prod‖ = 1 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, norm_mul] at live ⊢
    have h1 : x d ≠ 0 := fun h => live (by simp [h])
    have h2 : SymPlGH.Bridge.qbarComplexEmbedding (ds.map x).prod ≠ 0 := fun h => live (by
      rw [h, mul_zero])
    rw [ih (fun e he => hx e (by simp [he])) h2, mul_one]
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hx d (by simp) h1, map_one]) hP.ne'

/-- **Lemma 10.10, the odd part of a moment is a quadratic phase (left side).**
In the setting of Theorem 10.1, let `g_d` be the functions of the product forms of
the left moments: for a moment that is not zero, `μ_{(α,x)}(d) = c g_d(α) f(x)` with
`c ≠ 0` and `N_odd`th roots of unity as the nonzero values of `g_d`; for a moment
that is zero, `g_d = 1`. Then for all degrees `d₁, …, d_k` the product
`g_{d₁} ⋯ g_{d_k}`, read on `Ξ`, is zero, or it is a quadratic phase on a coset of
a subgroup and zero outside that coset. -/
theorem leftOddPart_quadratic (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (g : ℕ → Fin m → Qbar)
    (zero : ∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ a, g d a = 1)
    (form : ∀ d, (∃ i, T.sideMoment 0 i d ≠ 0) → ∃ (c : Qbar) (f : Fin n → Qbar), c ≠ 0 ∧
      (∀ a b, T.sideMoment 0 (row.symm (a, b)) d = c * g d a * f b) ∧
      (∀ a, g d a ≠ 0 → g d a ^ oddPeriod = 1))
    (ds : List ℕ) :
    let z := fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding ((ds.map fun d => g d (oddRows.symm a.toMul)).prod)
    (∀ a, z a = 0) ∨ ∃ (K : AddSubgroup (Additive G)) (a₀ : Additive G),
      (∀ a, z a ≠ 0 ↔ a - a₀ ∈ K) ∧ IsQuadraticPhase K a₀ z := by
  intro z
  have roots (d : ℕ) (a : Fin m) : g d a ≠ 0 → g d a ^ oddPeriod = 1 := by
    by_cases h : ∃ i, T.sideMoment 0 i d ≠ 0
    · obtain ⟨c, f, -, -, hr⟩ := form d h
      exact hr a
    · push Not at h
      intro _; rw [zero d h a, one_pow]
  refine isQuadraticPhase_of_mark ?_ fun a ha => norm_listProd ds _ oddPeriodOdd.pos
    (fun d _ => roots d _) ha
  have each (d : ℕ) : IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))) := by
    by_cases h : ∃ i, T.sideMoment 0 i d ≠ 0
    · obtain ⟨c, f, hc, hprod, -⟩ := form d h
      obtain ⟨i, hi⟩ := h
      have e := hprod (row i).1 (row i).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at e
      rw [e] at hi
      have live : ∃ a b, g d a ≠ 0 ∧ f b ≠ 0 :=
        ⟨_, _, fun h => hi (by rw [h]; ring), fun h => hi (by rw [h]; ring)⟩
      exact (oddFactor_isQuadraticMark ft hN oddPeriodOdd period χ Cm row column oddRows oddColumns
        oddG read outerRoots hadC innerRoots tensor d c (g d) f hc live).1 hprod
    · push Not at h
      have : (fun a : Additive G => SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))) =
          fun _ => 1 := by funext a; rw [zero d h, map_one]
      rw [this]; exact isQuadraticMark_const one_ne_zero
  have := isQuadraticMark_listProd ds _ fun d _ => each d
  convert this using 2 with a
  simp only [z, map_list_prod, List.map_map, Function.comp_def]

/-- **Lemma 10.10 for the right side**: the same for the functions `g'_d` of the
product forms of the right moments, read on the group `Ξ^` of characters. -/
theorem rightOddPart_quadratic (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (g : ℕ → Fin m → Qbar)
    (zero : ∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ a, g d a = 1)
    (form : ∀ d, (∃ i, T.sideMoment 1 i d ≠ 0) → ∃ (c : Qbar) (f : Fin n → Qbar), c ≠ 0 ∧
      (∀ a b, T.sideMoment 1 (column.symm (a, b)) d = c * g d a * f b) ∧
      (∀ a, g d a ≠ 0 → g d a ^ oddPeriod = 1))
    (ds : List ℕ) :
    let z := fun a : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding ((ds.map fun d => g d (oddColumns.symm a.toMul)).prod)
    (∀ a, z a = 0) ∨ ∃ (K : AddSubgroup (Additive (G →* ℂˣ))) (a₀ : Additive (G →* ℂˣ)),
      (∀ a, z a ≠ 0 ↔ a - a₀ ∈ K) ∧ IsQuadraticPhase K a₀ z := by
  intro z
  have roots (d : ℕ) (a : Fin m) : g d a ≠ 0 → g d a ^ oddPeriod = 1 := by
    by_cases h : ∃ i, T.sideMoment 1 i d ≠ 0
    · obtain ⟨c, f, -, -, hr⟩ := form d h
      exact hr a
    · push Not at h
      intro _; rw [zero d h a, one_pow]
  refine isQuadraticPhase_of_mark (A := Additive (G →* ℂˣ)) ?_ fun a ha =>
    norm_listProd ds _ oddPeriodOdd.pos (fun d _ => roots d _) ha
  have each (d : ℕ) : IsQuadraticMark (fun a : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddColumns.symm a.toMul))) := by
    by_cases h : ∃ i, T.sideMoment 1 i d ≠ 0
    · obtain ⟨c, f, hc, hprod, -⟩ := form d h
      obtain ⟨i, hi⟩ := h
      have e := hprod (column i).1 (column i).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply] at e
      rw [e] at hi
      have live : ∃ a b, g d a ≠ 0 ∧ f b ≠ 0 :=
        ⟨_, _, fun h => hi (by rw [h]; ring), fun h => hi (by rw [h]; ring)⟩
      exact (oddFactor_isQuadraticMark ft hN oddPeriodOdd period χ Cm row column oddRows oddColumns
        oddG read outerRoots hadC innerRoots tensor d c (g d) f hc live).2 hprod
    · push Not at h
      have : (fun a : Additive (G →* ℂˣ) =>
          SymPlGH.Bridge.qbarComplexEmbedding (g d (oddColumns.symm a.toMul))) = fun _ => 1 := by
        funext a; rw [zero d h, map_one]
      rw [this]; exact isQuadraticMark_const one_ne_zero
  have := isQuadraticMark_listProd ds _ fun d _ => each d
  convert this using 2 with a
  simp only [z, map_list_prod, List.map_map, Function.comp_def]

end TwinnedHadamardBlock

end SymPlGH.Paper

module

public import SymPlGH.Hardness.Ordinary.GaussCircuit
public import SymPlGH.FiniteType.Neutral

/-!
# The units of the chart (Section 38)

See Section 38.

The compiler exports, besides its factorization, that every active
matrix `G_a` is a nonzero constant times a pure Gauss circuit
(`GaussData`). The residual calculus (S2, Theorem 36.5) exports the record
bank of Lemma 38.5 (`RecordBank`): the records
`W(a_1..a_k) = κ^k Π (m c_a) |Tr(R_{a_k}⋯R_{a_1})|²` on matching words, with
entries in one finitely generated ring, finitely many rays of their pointwise
powers (finite raw type through the `O`-crossings and equalities), nonzero
closed values that are units (Theorem 30.3), and torsion ratios of the tag tables
along partial sums. From these:

* `isRingUnit_of_powerRays` (Section 38): a table with entries in the ring,
  finitely many rays of its pointwise powers and unit closed values has all
  nonzero entries units;
* `chartUnits_of` : `ChartUnits`, with C4 (`activeTrace_isRingUnit`) for the
  active traces and T112 for the residual traces.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators Matrix ComplexConjugate

open CompilerFactorization

/-! ### Section 38, the algebraic step -/

section T112

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- If a product of two elements of a subring is a unit there, so is the first factor. -/
theorem isRingUnit_left_of_mul {R : Subring K} {a b : K} (ha : a ∈ R) (hb : b ∈ R)
    (hab : IsRingUnit R (a * b)) : IsRingUnit R a := by
  refine ⟨left_ne_zero_of_mul hab.1, ha, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab.1
    field_simp [left_ne_zero_of_mul hab.1]
  rw [this]
  exact R.mul_mem hb hab.2.2

/-- **(Lemma 38.4)**: a table whose entries lie in a subring, whose pointwise
powers lie on finitely many rays, and whose nonzero closed values
`Σ_x f(x)^j` are units, has every nonzero entry a unit. -/
theorem isRingUnit_of_powerRays {A : Type} [Fintype A] (f : A → K) {R : Subring K}
    (hmem : ∀ x, f x ∈ R)
    (hrays : (projectiveRay K '' Set.range (fun j : ℕ => fun x => f x ^ (j + 1))).Finite)
    (hclosed : ∀ j : ℕ, (∑ x, f x ^ (j + 1)) ≠ 0 → IsRingUnit R (∑ x, f x ^ (j + 1))) :
    ∀ x, f x ≠ 0 → IsRingUnit R (f x) := by
  classical
  intro x0 hx0
  have htor := hasTorsionRatios_of_finite_powerRays f hrays
  -- a common order `N` of all ratios to `f x0`
  have hord : ∀ x, f x ≠ 0 → ∃ n : ℕ, 0 < n ∧ (f x / f x0) ^ n = 1 := fun x hx =>
    isOfFinOrder_iff_pow_eq_one.mp (htor x x0 hx hx0)
  choose! n hn hpow using hord
  let S := Finset.univ.filter fun x => f x ≠ 0
  let N : ℕ := ∏ x ∈ S, n x
  have hN : 0 < N := Finset.prod_pos fun x hx => hn x (Finset.mem_filter.mp hx).2
  have hsupp : ∀ x, f x ≠ 0 → f x ^ N = f x0 ^ N := by
    intro x hx
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    obtain ⟨d, hd⟩ : n x ∣ N := Finset.dvd_prod_of_mem n hxS
    have h1 : (f x / f x0) ^ N = 1 := by rw [hd, pow_mul, hpow x hx, one_pow]
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hx0)] at h1
    exact h1
  have hsum : ∑ x, f x ^ N = (S.card : K) * f x0 ^ N := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => f x ≠ 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => ¬ f x ≠ 0)
      (fun x hx => by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_pow hN.ne']), add_zero]
    rw [Finset.sum_congr rfl fun x hx => hsupp x (Finset.mem_filter.mp hx).2, Finset.sum_const,
      nsmul_eq_mul]
  have hcard : (S.card : K) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    exact_mod_cast this.ne'
  have hne : ∑ x, f x ^ N ≠ 0 := by
    rw [hsum]; exact mul_ne_zero hcard (pow_ne_zero _ hx0)
  have hN' : N = N - 1 + 1 := by omega
  have hu := hclosed (N - 1) (by rw [← hN']; exact hne)
  rw [← hN', hsum] at hu
  have hcardR : (S.card : K) ∈ R := by
    exact natCast_mem R S.card
  have hpowu : IsRingUnit R (f x0 ^ N) := by
    rw [mul_comm] at hu
    exact isRingUnit_left_of_mul (R.pow_mem (hmem x0) N) hcardR hu
  rw [hN', pow_succ] at hpowu
  exact isRingUnit_left_of_mul (hmem x0) (R.pow_mem (hmem x0) _) (by rwa [mul_comm])

end T112

/-! ### Words with entries in a subring -/

section WordsMem

variable {K : Type} [Field K] {n ι : Type} [Fintype n] [DecidableEq n]

/-- Every entry of a word product of matrices with entries in a subring lies in that subring. -/
theorem wordProd_mem (T : ι → Matrix n n K) (S : Subring K) (hT : ∀ a i j, T a i j ∈ S) :
    ∀ (k : ℕ) (w : Fin k → ι) i j, wordProd T k w i j ∈ S
  | 0, w, i, j => by
    simp only [wordProd, Matrix.one_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | k + 1, w, i, j => by
    simp only [wordProd, Matrix.mul_apply]
    exact S.sum_mem fun l _ => S.mul_mem (wordProd_mem T S hT k _ i l) (hT _ l j)

/-- The trace of a word product of matrices with entries in a subring lies in that subring. -/
theorem trace_wordProd_mem (T : ι → Matrix n n K) (S : Subring K) (hT : ∀ a i j, T a i j ∈ S)
    (k : ℕ) (w : Fin k → ι) : Matrix.trace (wordProd T k w) ∈ S :=
  S.sum_mem fun i _ => wordProd_mem T S hT k w i i

/-- A ring homomorphism commutes with word products of matrices. -/
theorem map_wordProd (σ : K →+* K) (T : ι → Matrix n n K) :
    ∀ (k : ℕ) (w : Fin k → ι), (wordProd T k w).map σ = wordProd (fun a => (T a).map σ) k w
  | 0, w => by simp [wordProd]
  | k + 1, w => by simp only [wordProd, Matrix.map_mul, map_wordProd σ T k]

end WordsMem

/-! ### The exports of the compiler and of the residual calculus -/

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K}

/-- **Gauss data of the compiler** (for Lemma 38.5): an `i` of `K'`
over `i ∈ ℂ`, and every active matrix `G_a` a nonzero constant times a pure
Gauss circuit. -/
structure GaussData (F : CompilerFactorization C M) where
  iK : F.K'
  iK_map : F.φ iK = Complex.I
  const : F.Tag → F.K'
  const_ne : ∀ a, const a ≠ 0
  pure : F.Tag → Matrix (Cube C.e) (Cube C.e) F.K'
  G_eq : ∀ a, F.G a = const a • pure a
  pure_circuit : ∀ a, PureCircuit iK (pure a)

/-- **The record bank** (for Lemma 38.5): a
conjugation `σ` of `K'` over complex conjugation; records on matching words
`W(a) = κ^k Π (m c_a) Tr(R-word) σ(Tr(R-word))`; one ring containing the
residual entries, their conjugates and all record entries, in which `κ`,
the `m c_a` and every nonzero closed value of a pointwise power of a record
are units; finitely many rays of the pointwise powers of every record; and
torsion ratios of the tag tables along partial sums. -/
structure RecordBank (F : CompilerFactorization C M) where
  T2 : Finset F.K'
  σ : F.K' →+* F.K'
  σ_conj : ∀ z, F.φ (σ z) = conj (F.φ z)
  R_mem : ∀ a p r, F.R a p r ∈ Subring.closure (T2 : Set F.K')
  R_conj_mem : ∀ a p r, σ (F.R a p r) ∈ Subring.closure (T2 : Set F.K')
  κ : F.K'
  κ_unit : IsRingUnit (Subring.closure (T2 : Set F.K')) κ
  mc : F.Tag → F.K'
  mc_unit : ∀ a, IsRingUnit (Subring.closure (T2 : Set F.K')) (mc a)
  W : (k : ℕ) → (Fin k → F.Tag) → F.K'
  W_eq : ∀ k (w : Fin k → F.Tag), F.Matching w →
    W k w = κ ^ k * (∏ t, mc (w t)) *
      (Matrix.trace (wordProd F.R k w) * σ (Matrix.trace (wordProd F.R k w)))
  W_mem : ∀ k w, W k w ∈ Subring.closure (T2 : Set F.K')
  rays : ∀ k, (projectiveRay F.K' '' Set.range (fun j : ℕ => fun w => W k w ^ (j + 1))).Finite
  closed : ∀ k (j : ℕ), (∑ w, W k w ^ (j + 1)) ≠ 0 →
    IsRingUnit (Subring.closure (T2 : Set F.K')) (∑ w, W k w ^ (j + 1))
  tableTorsion : ∀ k, ChainTorsion k (F.traceTable k)

/-- **S5**: the units of the chart from the Gauss data and the record bank. -/
theorem chartUnits_of (F : CompilerFactorization C M) (gd : GaussData F) (rb : RecordBank F) :
    ChartUnits F := by
  classical
  have : CharZero F.K' := RingHom.charZero F.φ
  let T1 : Finset F.K' := rb.T2 ∪ {gd.iK, (2 : F.K')⁻¹, (C.s : F.K'), (C.s : F.K')⁻¹} ∪
    Finset.univ.image gd.const ∪ Finset.univ.image fun a => (gd.const a)⁻¹
  let R := Subring.closure (T1 : Set F.K')
  have hmono : Subring.closure (rb.T2 : Set F.K') ≤ R := Subring.closure_mono (by
    intro z hz; simp [T1, Finset.mem_coe.mp hz])
  have mem : ∀ z ∈ T1, z ∈ R := fun z hz => Subring.subset_closure hz
  refine ⟨T1, ?_, ?_, rb.tableTorsion⟩
  · intro k w hm hne
    rcases k with _ | k
    · have e1 : Matrix.trace (wordProd F.R 0 w) = (C.s : F.K') := by
        simp [wordProd, Matrix.trace_one]
      rw [e1] at hne ⊢
      exact ⟨hne, mem _ (by simp [T1]), mem _ (by simp [T1])⟩
    · set τ := Matrix.trace (wordProd F.R (k + 1) w)
      have hσ : rb.σ τ ≠ 0 := fun h => hne (rb.σ.injective (by rw [h, map_zero]))
      let S2 := Subring.closure (rb.T2 : Set F.K')
      have hτmem : τ ∈ S2 := trace_wordProd_mem F.R S2 rb.R_mem (k + 1) w
      have hστmem : rb.σ τ ∈ S2 := by
        have e : rb.σ τ = Matrix.trace (wordProd (fun a => (F.R a).map rb.σ) (k + 1) w) := by
          simp only [τ, Matrix.trace, Matrix.diag, map_sum]
          rw [← map_wordProd]
          rfl
        rw [e]
        exact trace_wordProd_mem _ S2 (fun a i j => rb.R_conj_mem a i j) (k + 1) w
      have hW := rb.W_eq (k + 1) w hm
      have hWne : rb.W (k + 1) w ≠ 0 := by
        rw [hW]
        refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ rb.κ_unit.1)
          (Finset.prod_ne_zero_iff.mpr fun t _ => (rb.mc_unit _).1)) (mul_ne_zero hne hσ)
      have hWu := isRingUnit_of_powerRays (rb.W (k + 1)) (rb.W_mem (k + 1)) (rb.rays (k + 1))
        (rb.closed (k + 1)) w hWne
      rw [hW] at hWu
      have hrest : rb.κ ^ (k + 1) * (∏ t, rb.mc (w t)) * rb.σ τ ∈ S2 :=
        S2.mul_mem (S2.mul_mem (S2.pow_mem rb.κ_unit.2.1 _)
          (S2.prod_mem fun t _ => (rb.mc_unit _).2.1)) hστmem
      have hτu : IsRingUnit S2 τ := isRingUnit_left_of_mul hτmem hrest (by
        convert hWu using 1; ring)
      exact isRingUnit_mono hmono hτu
  · intro k w hne
    exact activeTrace_isRingUnit F.φ gd.iK_map F.G gd.pure gd.const gd.const_ne gd.G_eq
      gd.pure_circuit (mem _ (by simp [T1])) (mem _ (by simp [T1]))
      (fun a => ⟨mem _ (by simp [T1]), mem _ (by simp [T1])⟩) k w hne

/-- **S4 with S2** (Lemmas 38.1 and 38.3 and Section 34 for the factorization and its
Gauss data; Sections 36 and 38 and Lemma 7.9 for its record
bank): from the separated chart and the moment form, every positive reading
of the selected pump has a compiler factorization with Gauss data and a
record bank. -/
def CompilerBankTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X, MomentForm C →
      ∀ (M : Matrix (Fin L.order) (Fin L.order) P.field.K) (r : ℝ), 0 < r →
        M.map P.field.complexEmbedding = (r : ℂ) • X.map Complex.ofRealHom →
          ∃ F : CompilerFactorization C M, Nonempty (GaussData F) ∧ Nonempty (RecordBank F)

/-- `CompilerTheorem` from the compiler with its Gauss data and record bank. -/
theorem compilerTheorem_of (h : CompilerBankTheorem) : CompilerTheorem := by
  intro q P L hdiag hord nh X hX C hC M r hr hM
  obtain ⟨F, ⟨gd⟩, ⟨rb⟩⟩ := h P L hdiag hord nh X hX C hC M r hr hM
  exact ⟨F, chartUnits_of F gd rb⟩

/-- **Ordinary necessity** from S1, S3 and the compiler with its record bank. -/
theorem ordinaryNecessity_of_chartData (s1 : SeparatedChartTheorem) (s3 : MomentFormTheorem)
    (s45 : CompilerBankTheorem) :
    ∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
      ¬ IsTuringHard P → EdgeProblem.FRT (.ordinary P) :=
  ordinaryNecessity_of_expansion
    (chartTraceExpansion_of s1 s3 (compilerTheorem_of s45) chartAssembly)

end SymPlGH.Hardness.Ordinary

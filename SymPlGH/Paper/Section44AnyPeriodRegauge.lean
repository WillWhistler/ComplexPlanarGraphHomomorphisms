module

public import SymPlGH.Paper.Section44AnyPeriodCert

/-!
# Re-gauging candidate data to the class of colour `0`

Candidate data (Section 42.1) are a choice of `(H, θ)` whose Hadamard factor is dephased, with
an even period `N = N_odd 2^t`, `t ≥ 1`, the factorization `H = X ⊗ C` and the factorization of the
moments. The certificates of Lemma 45.1 dephase at the colour `0` of each shore. Every printed
candidate datum `P`, dephased at any class, is re-gauged here to a datum `P'` dephased at the
classes of the colours `0`: the classes are renumbered so that the colour `0` lies in the class `0`,
the core is multiplied on its rows and columns by roots of unity of the period, the moments change by
nonzero factors whose class parts are roots of unity of the period, and the order, the index, the
odd period and the period are those of `P`. The datum `P'` has a passing certificate in normal form
describing it.

* `PrimaryData.PrintedLaws`: the printed laws of candidate data;
* `PrimaryData.Regauge`: `P'` is a re-gauge of `P`;
* `PrimaryData.exists_regauge_cert`: every printed candidate datum has a re-gauge with a passing
  normal certificate describing it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

variable {A : Type*} [AddCommGroup A]

/-- The easy marks are closed under translation. -/
theorem groupCopyEasyMark_translate {mark : A → ℂ} (h : GroupCopyEasyMark mark) (g : A) :
    GroupCopyEasyMark (fun a => mark (a + g)) := by
  rcases h with h0 | ⟨q⟩
  · left
    funext a
    simp [h0]
  · obtain ⟨q⟩ := q
    right
    exact ⟨{
      subgroup := q.subgroup
      shift := q.shift - g
      scalar := q.scalar
      scalar_ne_zero := q.scalar_ne_zero
      phase := q.phase
      phase_quadratic := q.phase_quadratic
      on_coset := fun x => by
        show mark (q.shift - g + x.val + g) = _
        rw [show q.shift - g + x.val + g = q.shift + x.val by abel]
        exact q.on_coset x
      outside_coset := fun a ha => q.outside_coset _ (by
        rwa [show a + g - q.shift = a - (q.shift - g) by abel]) }⟩

/-- A character of absolute value one is an easy mark. -/
theorem groupCopyEasyMark_char (χ : A → ℂ) (h0 : χ 0 = 1) (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (hn : ∀ x, ‖χ x‖ = 1) : GroupCopyEasyMark χ := by
  have hz : ∀ x, χ x ≠ 0 := fun x h => by have := hn x; rw [h, norm_zero] at this; exact zero_ne_one this
  have hphase : GroupCopyQuadraticPhase (⊤ : AddSubgroup A) (fun x => χ x.val) := by
    constructor
    · simpa using h0
    · intro x; exact hn _
    · intro x y z
      simp only [groupCopyPolarization, AddSubgroup.coe_add, hadd]
      field_simp [hz]
    · intro x y z
      simp only [groupCopyPolarization, AddSubgroup.coe_add, hadd]
      field_simp [hz]
  right
  exact ⟨{
    subgroup := ⊤
    shift := 0
    scalar := 1
    scalar_ne_zero := one_ne_zero
    phase := fun x => χ x.val
    phase_quadratic := hphase
    on_coset := fun x => by simp
    outside_coset := fun a ha => absurd (AddSubgroup.mem_top _) ha }⟩

end SymPlGH.Core

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record (CandidateDataAny)
open scoped Matrix

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- Multiplying the rows and the columns of a Hadamard matrix by numbers of absolute value one
gives a Hadamard matrix. -/
theorem isHadamard_scale {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHadamard) {f g : Fin n → ℂ}
    (hf : ∀ u, f u ∈ unitary ℂ) (hg : ∀ v, g v ∈ unitary ℂ) :
    (Matrix.of fun u v => f u * M u v * g v).IsHadamard := by
  have e : (Matrix.of fun u v => f u * M u v * g v) = Matrix.diagonal f * M * Matrix.diagonal g := by
    ext u v
    simp [Matrix.mul_apply, Matrix.diagonal, mul_assoc]
  have df : Matrix.diagonal f * (Matrix.diagonal f)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext u; exact Unitary.mul_star_self_of_mem (hf u)
  have df' : (Matrix.diagonal f)ᴴ * Matrix.diagonal f = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext u; exact Unitary.star_mul_self_of_mem (hf u)
  have dg : Matrix.diagonal g * (Matrix.diagonal g)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext u; exact Unitary.mul_star_self_of_mem (hg u)
  have dg' : (Matrix.diagonal g)ᴴ * Matrix.diagonal g = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext u; exact Unitary.star_mul_self_of_mem (hg u)
  rw [e]
  refine ⟨fun u v => ?_, ?_, ?_⟩
  · rw [← e]
    exact mul_mem (mul_mem (hf u) (hM.apply_mem u v)) (hg v)
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc Matrix.diagonal f * M * Matrix.diagonal g * ((Matrix.diagonal g)ᴴ * (Mᴴ * (Matrix.diagonal f)ᴴ))
        = Matrix.diagonal f * M * (Matrix.diagonal g * (Matrix.diagonal g)ᴴ) * Mᴴ * (Matrix.diagonal f)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal f * (M * Mᴴ) * (Matrix.diagonal f)ᴴ := by rw [dg]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hM.mul_conjTranspose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, df]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (Matrix.diagonal g)ᴴ * (Mᴴ * (Matrix.diagonal f)ᴴ) * (Matrix.diagonal f * M * Matrix.diagonal g)
        = (Matrix.diagonal g)ᴴ * Mᴴ * ((Matrix.diagonal f)ᴴ * Matrix.diagonal f) * M * Matrix.diagonal g := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal g)ᴴ * (Mᴴ * M) * Matrix.diagonal g := by rw [df']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hM.conjTranspose_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, dg']

/-- A class map whose classes all have the same positive size has a representative in every class,
taking a given colour as the representative of its class. -/
theorem exists_rep_at {p q : ℕ} (cl : Fin p → Fin q)
    (hs : ∃ s, 0 < s ∧ ∀ i, Fintype.card {x // cl x = i} = s) (x₀ : Fin p) :
    ∃ rep : Fin q → Fin p, (∀ i, cl (rep i) = i) ∧ rep (cl x₀) = x₀ := by
  classical
  obtain ⟨s, hpos, hcard⟩ := hs
  have h : ∀ i, ∃ x, cl x = i := by
    intro i
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {x // cl x = i} by rw [hcard]; exact hpos)
    exact ⟨x.val, x.property⟩
  refine ⟨fun i => if i = cl x₀ then x₀ else (h i).choose, fun i => ?_, by simp⟩
  beta_reduce
  split
  · exact (Eq.symm ‹_›)
  · exact (h i).choose_spec

/-- A root of unity of order dividing `N ≥ 1` has the power `N - 1` equal to its inverse. -/
theorem pow_pred_eq_inv {K : Type*} [Field K] {z : K} {N : ℕ} (hN : 0 < N) (h : z ^ N = 1) :
    z ^ (N - 1) = z⁻¹ := by
  have hz : z ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at h; exact zero_ne_one h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, Nat.sub_add_cancel hN, h]

namespace PrimaryData

variable (P : PrimaryData F B)

/-- **The printed laws of candidate data** (Sections 6, 11.1 and 42.1): both shores have colours;
the Hadamard factor is dephased at some class on each shore; the index is `t ≥ 1` and `2^t` divides the
period `N = N_odd 2^t`; each class has the same number of colours on each shore; the entries of the
Hadamard factor are `N`th roots of unity, and its rows and columns are orthogonal. -/
structure PrintedLaws : Prop where
  hl : 0 < l
  hr : 0 < r
  dephased : ∃ i₀ j₀ : Fin P.q, (∀ b, P.D.core i₀ b = 1) ∧ ∀ a, P.D.core a j₀ = 1
  index : 1 ≤ P.t
  divides : 2 ^ P.t ∣ P.D.period
  leftSize : ∃ s, 0 < s ∧ ∀ i, Fintype.card {x // P.D.leftClass x = i} = s
  rightSize : ∃ s, 0 < s ∧ ∀ j, Fintype.card {y // P.D.rightClass y = j} = s
  periodic : ∀ i j, P.D.core i j ^ P.D.period = 1
  rows : ∀ i i', ∑ j, P.D.core i j * P.D.core i' j ^ (P.D.period - 1) =
    if i = i' then (P.q : F.K) else 0
  columns : ∀ j j', ∑ i, P.D.core i j * P.D.core i j' ^ (P.D.period - 1) =
    if j = j' then (P.q : F.K) else 0

/-- **`P'` is a re-gauge of `P`**: the classes of `P'` are those of `P` renumbered by bijections `σ`,
`τ`; the core of `P'` is the core of `P` multiplied on its rows and its columns by roots of unity
`α`, `β` of the period; the orders, the index, the odd period and the period agree; and the class
moments of `P'` at every degree `s` are those of `P` multiplied by the roots of unity `α⁻ˢ`, `β⁻ˢ` of
the class and a nonzero constant. -/
def Regauge (P' : PrimaryData F B) : Prop :=
  ∃ (σ τ : Fin P.q ≃ Fin P'.q) (α β : Fin P.q → F.K),
    (∀ x, P'.D.leftClass x = σ (P.D.leftClass x)) ∧ (∀ y, P'.D.rightClass y = τ (P.D.rightClass y)) ∧
    (∀ i, α i ^ P.D.period = 1) ∧ (∀ j, β j ^ P.D.period = 1) ∧
    (∀ i j, P'.D.core (σ i) (τ j) = α i * P.D.core i j * β j) ∧
    P'.m = P.m ∧ P'.n = P.n ∧ P'.t = P.t ∧ P'.oddPeriod = P.oddPeriod ∧ P'.D.period = P.D.period ∧
    (∀ s, ∃ k : F.K, k ≠ 0 ∧ ∀ i, classMom P'.D false s (σ i) = k * (α i)⁻¹ ^ s * classMom P.D false s i) ∧
    (∀ s, ∃ k : F.K, k ≠ 0 ∧ ∀ j, classMom P'.D true s (τ j) = k * (β j)⁻¹ ^ s * classMom P.D true s j)

variable {P} (H : P.PrintedLaws)

/-- The renumbering of the left classes exchanging the class of the colour `0` with the class `0`. -/
abbrev regSwapL : Equiv.Perm (Fin P.q) := Equiv.swap (P.D.leftClass ⟨0, H.hl⟩) ⟨0, P.positive⟩

/-- The renumbering of the right classes exchanging the class of the colour `0` with the class `0`. -/
abbrev regSwapR : Equiv.Perm (Fin P.q) := Equiv.swap (P.D.rightClass ⟨0, H.hr⟩) ⟨0, P.positive⟩

variable (L : Fin P.q → Fin l) (R : Fin P.q → Fin r)

/-- **The re-gauged choices**: the classes renumbered by `regSwapL`, `regSwapR`, representatives `L`, `R`
of the classes, the colours `0` as base points, the splits of `P` renumbered, and the odd period, the
index and the period of `P`. -/
abbrev regaugeIn : PrimIn l r where
  q := P.q
  m := P.m
  n := P.n
  q_pos := P.positive
  lcl x := regSwapL H (P.D.leftClass x)
  rcl y := regSwapR H (P.D.rightClass y)
  lrep i := L (regSwapL H i)
  rrep j := R (regSwapR H j)
  x₀ := ⟨0, H.hl⟩
  y₀ := ⟨0, H.hr⟩
  row := (regSwapL H).trans P.row
  col := (regSwapR H).trans P.column
  oddPeriod := P.oddPeriod
  t := P.t
  period := P.D.period
  coupon := P.D.period

include H in
theorem core_ne (i j : Fin P.q) : P.D.core i j ≠ 0 := by
  intro h
  have := H.periodic i j
  rw [h, zero_pow P.D.period_pos.ne'] at this
  exact zero_ne_one this

variable (hL : ∀ i, P.D.leftClass (L i) = i) (hR : ∀ j, P.D.rightClass (R j) = j)

include hL hR in
/-- The core of the re-gauged choices: the core of `P`, renumbered and dephased at the classes of
the colours `0`. -/
theorem regauge_core (i j : Fin P.q) : (regaugeIn H L R).core B i j =
    P.D.core (regSwapL H i) (regSwapR H j) * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩) /
      (P.D.core (regSwapL H i) (P.D.rightClass ⟨0, H.hr⟩) * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j)) := by
  simp only [PrimIn.core, PrimIn.kap, P.factor, hL, hR]
  have h1 := leftPhase_ne P.D (L (regSwapL H i)); have h2 := rightPhase_ne P.D (R (regSwapR H j))
  have h3 := leftPhase_ne P.D ⟨0, H.hl⟩; have h4 := rightPhase_ne P.D ⟨0, H.hr⟩
  have h5 := core_ne H (regSwapL H i) (P.D.rightClass ⟨0, H.hr⟩)
  have h6 := core_ne H (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j)
  have h7 := P.κ_ne
  field_simp

/-- The row multipliers of the re-gauged choices. -/
theorem regauge_xi (x : Fin l) : (regaugeIn H L R).xi B x =
    P.D.leftPhase x * P.D.core (P.D.leftClass x) (P.D.rightClass ⟨0, H.hr⟩) /
      (P.D.leftPhase ⟨0, H.hl⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)) := by
  simp only [PrimIn.xi, PrimIn.kap, P.factor]
  have h3 := leftPhase_ne P.D ⟨0, H.hl⟩; have h4 := rightPhase_ne P.D ⟨0, H.hr⟩
  have h5 := core_ne H (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)
  have h7 := P.κ_ne
  field_simp

/-- The column multipliers of the re-gauged choices. -/
theorem regauge_eta (y : Fin r) : (regaugeIn H L R).eta B y =
    P.D.rightPhase y * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass y) /
      (P.D.rightPhase ⟨0, H.hr⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)) := by
  simp only [PrimIn.eta, PrimIn.kap, P.factor]
  have h3 := leftPhase_ne P.D ⟨0, H.hl⟩; have h4 := rightPhase_ne P.D ⟨0, H.hr⟩
  have h5 := core_ne H (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)
  have h7 := P.κ_ne
  field_simp

theorem swap_eq_iff (σ : Equiv.Perm (Fin P.q)) (hσ : ∀ i, σ (σ i) = i) (a i : Fin P.q) :
    σ a = i ↔ a = σ i :=
  ⟨fun h => by rw [← h, hσ], fun h => by rw [h, hσ]⟩

/-- The left class moments of the re-gauged choices. -/
theorem regauge_momL (s : ℕ) (i : Fin P.q) : (regaugeIn H L R).mom B false s i =
    ((P.D.leftPhase ⟨0, H.hl⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)) ^ s)⁻¹ *
      P.D.core (regSwapL H i) (P.D.rightClass ⟨0, H.hr⟩) ^ s * classMom P.D false s (regSwapL H i) := by
  simp only [PrimIn.mom, Bool.false_eq_true, ↓reduceIte, classMom, SymPlGH.TwoSorted.classMoment,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P.D.leftClass x = regSwapL H i
  · have h' : regSwapL H (P.D.leftClass x) = i := (swap_eq_iff (regSwapL H) (fun i => Equiv.swap_apply_self _ _ _) _ _).2 h
    rw [ite_eq_left h', ite_eq_left h, regauge_xi, h, div_pow, mul_pow]
    ring
  · have h' : ¬ regSwapL H (P.D.leftClass x) = i := fun e => h ((swap_eq_iff (regSwapL H) (fun i => Equiv.swap_apply_self _ _ _) _ _).1 e)
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

/-- The right class moments of the re-gauged choices. -/
theorem regauge_momR (s : ℕ) (j : Fin P.q) : (regaugeIn H L R).mom B true s j =
    ((P.D.rightPhase ⟨0, H.hr⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)) ^ s)⁻¹ *
      P.D.core (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j) ^ s * classMom P.D true s (regSwapR H j) := by
  simp only [PrimIn.mom, ↓reduceIte, classMom, SymPlGH.TwoSorted.classMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : P.D.rightClass y = regSwapR H j
  · have h' : regSwapR H (P.D.rightClass y) = j := (swap_eq_iff (regSwapR H) (fun i => Equiv.swap_apply_self _ _ _) _ _).2 h
    rw [ite_eq_left h', ite_eq_left h, regauge_eta, h, div_pow, mul_pow]
    ring
  · have h' : ¬ regSwapR H (P.D.rightClass y) = j := fun e => h ((swap_eq_iff (regSwapR H) (fun i => Equiv.swap_apply_self _ _ _) _ _).1 e)
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

/-- The odd label of the class of the left colour `0`. -/
abbrev a₀ : Fin P.m := (P.row (P.D.leftClass ⟨0, H.hl⟩)).1
/-- The two-power label of the class of the left colour `0`. -/
abbrev u₀ : Fin P.n := (P.row (P.D.leftClass ⟨0, H.hl⟩)).2
/-- The odd label of the class of the right colour `0`. -/
abbrev b₀ : Fin P.m := (P.column (P.D.rightClass ⟨0, H.hr⟩)).1
/-- The two-power label of the class of the right colour `0`. -/
abbrev v₀ : Fin P.n := (P.column (P.D.rightClass ⟨0, H.hr⟩)).2

/-- The odd factor dephased at the labels of the colours `0`. -/
def regA (a b : Fin P.m) : F.K := P.A a b * P.A (a₀ H) (b₀ H) / (P.A a (b₀ H) * P.A (a₀ H) b)

/-- The two-power factor dephased at the labels of the colours `0`. -/
def regC (u v : Fin P.n) : F.K := P.C u v * P.C (u₀ H) (v₀ H) / (P.C u (v₀ H) * P.C (u₀ H) v)

theorem A_ne (a b : Fin P.m) : P.A a b ≠ 0 := by
  intro h; have := P.outerRoots a b; rw [h, zero_pow P.oddPeriodOdd.pos.ne'] at this; exact zero_ne_one this

theorem C_ne (u v : Fin P.n) : P.C u v ≠ 0 := by
  intro h; have := P.innerRoots u v; rw [h, zero_pow (by positivity)] at this; exact zero_ne_one this

theorem regA_pow (a b : Fin P.m) : regA H a b ^ P.oddPeriod = 1 := by
  simp only [regA, div_pow, mul_pow, P.outerRoots]; norm_num

theorem regC_pow (u v : Fin P.n) : regC H u v ^ (2 ^ P.t) = 1 := by
  simp only [regC, div_pow, mul_pow, P.innerRoots]; norm_num

include hL hR in
/-- The core of the re-gauged choices splits into the dephased factors. -/
theorem regauge_core_dec (i j : Fin P.q) : (regaugeIn H L R).core B i j =
    regA H ((regaugeIn H L R).row i).1 ((regaugeIn H L R).col j).1 *
      regC H ((regaugeIn H L R).row i).2 ((regaugeIn H L R).col j).2 := by
  rw [regauge_core H L R hL hR]
  simp only [P.tensor, regA, regC, Equiv.trans_apply]
  have := A_ne (P := P); have := C_ne (P := P)
  field_simp

theorem eo_facts : (regaugeIn H L R).eo ≡ 1 [MOD P.oddPeriod] ∧ 2 ^ P.t ∣ (regaugeIn H L R).eo ∧
    (regaugeIn H L R).e2 ≡ 1 [MOD 2 ^ P.t] ∧ P.oddPeriod ∣ (regaugeIn H L R).e2 := by
  have hp : Nat.Coprime (2 ^ P.t) P.oddPeriod :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr P.oddPeriodOdd)
  exact ⟨Nat.ModEq.pow_totient hp, dvd_pow_self _ (Nat.totient_pos.mpr P.oddPeriodOdd.pos).ne',
    Nat.ModEq.pow_totient hp.symm, dvd_pow_self _ (Nat.totient_pos.mpr (show 0 < 2 ^ P.t by positivity)).ne'⟩

include hL hR in
theorem regauge_oddTab (a b : Fin P.m) : (regaugeIn H L R).oddTab B a b = regA H a b := by
  obtain ⟨h1, h2, -, -⟩ := eo_facts H L R
  show (regaugeIn H L R).core B ((regaugeIn H L R).row.symm (a, (regaugeIn H L R).u₀))
    ((regaugeIn H L R).col.symm (b, (regaugeIn H L R).u₀)) ^ (regaugeIn H L R).eo = _
  rw [regauge_core_dec H L R hL hR, Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_pow,
    pow_eq_one_of_dvd' (regC_pow H _ _) h2, mul_one, pow_eq_pow_of_modEq (regA_pow H a b) h1, pow_one]

include hL hR in
theorem regauge_twoTab (u v : Fin P.n) : (regaugeIn H L R).twoTab B u v = regC H u v := by
  obtain ⟨-, -, h1, h2⟩ := eo_facts H L R
  show (regaugeIn H L R).core B ((regaugeIn H L R).row.symm ((regaugeIn H L R).a₀, u))
    ((regaugeIn H L R).col.symm ((regaugeIn H L R).a₀, v)) ^ (regaugeIn H L R).e2 = _
  rw [regauge_core_dec H L R hL hR, Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_pow,
    pow_eq_one_of_dvd' (regA_pow H _ _) h2, one_mul, pow_eq_pow_of_modEq (regC_pow H u v) h1, pow_one]

theorem inv_mem_unitaryC {z : ℂ} (h : z ∈ unitary ℂ) : z⁻¹ ∈ unitary ℂ := by
  have e : z * star z = 1 := Unitary.mul_star_self_of_mem h
  rw [show z⁻¹ = star z from (eq_inv_of_mul_eq_one_right e).symm]
  exact Unitary.star_mem h

theorem regC_hadamard : ((Matrix.of (regC H)).map F.complexEmbedding).IsHadamard := by
  have hu : ∀ u v, F.complexEmbedding (P.C u v) ∈ unitary ℂ := fun u v => P.hadC.apply_mem u v
  have e : (Matrix.of (regC H)).map F.complexEmbedding = Matrix.of fun u v =>
      (F.complexEmbedding (P.C (u₀ H) (v₀ H)) * (F.complexEmbedding (P.C u (v₀ H)))⁻¹) *
        (P.C.map F.complexEmbedding) u v * (F.complexEmbedding (P.C (u₀ H) v))⁻¹ := by
    ext u v
    simp only [Matrix.map_apply, Matrix.of_apply, regC, map_div₀, map_mul]
    have h1 : F.complexEmbedding (P.C u (v₀ H)) ≠ 0 := (map_ne_zero _).2 (C_ne _ _)
    have h2 : F.complexEmbedding (P.C (u₀ H) v) ≠ 0 := (map_ne_zero _).2 (C_ne _ _)
    field_simp
  rw [e]
  exact isHadamard_scale P.hadC (fun u => mul_mem (hu _ _) (inv_mem_unitaryC (hu _ _)))
    (fun v => inv_mem_unitaryC (hu _ _))

/-- The numbering of the odd rows of the re-gauged choices: the group element of the row, shifted by
that of the class of the left colour `0`. -/
def regRows : Fin P.m ≃ P.G := P.oddRows.trans (Equiv.mulRight (P.oddRows (a₀ H))⁻¹)

/-- The numbering of the odd columns of the re-gauged choices. -/
def regCols : Fin P.m ≃ (P.G →* ℂˣ) := P.oddColumns.trans (Equiv.mulRight (P.oddColumns (b₀ H))⁻¹)

theorem regA_read (a b : Fin P.m) :
    F.complexEmbedding (regA H a b) = (regCols H b (regRows H a) : ℂ) := by
  simp only [regA, regRows, regCols, Equiv.trans_apply, Equiv.coe_mulRight, map_div₀, map_mul, P.read,
    MonoidHom.mul_apply, MonoidHom.inv_apply, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  have := fun (g : P.G) (χ : P.G →* ℂˣ) => (χ g).ne_zero
  field_simp

/-- The left class moments of the re-gauged choices against the normalized moments of `P`. -/
theorem regauge_nmL (s : ℕ) : ∃ k : F.K, k ≠ 0 ∧ ∀ i, (regaugeIn H L R).mom B false s i =
    k * P.D.core (regSwapL H i) (P.D.rightClass ⟨0, H.hr⟩) ^ s * P.D.normalizedMomentAt false s (regSwapL H i) := by
  obtain ⟨ρ, hρ, e2, -⟩ := normalizedMomentAt_eq_div P.D false s
  have hmod : ∀ i, classMom P.D false (s % P.D.period) i = classMom P.D false s i := fun i =>
    classMoment_eq_of_modEq _ _ _ P.D.leftPhase_pow (Nat.mod_mod _ _) i
  have h0 : P.D.leftPhase ⟨0, H.hl⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩) ≠ 0 :=
    mul_ne_zero (leftPhase_ne P.D _) (core_ne H _ _)
  refine ⟨((P.D.leftPhase ⟨0, H.hl⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)) ^ s)⁻¹ * ρ,
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ h0)) hρ, fun i => ?_⟩
  rw [regauge_momL, e2, hmod]
  field_simp

/-- The right class moments of the re-gauged choices against the normalized moments of `P`. -/
theorem regauge_nmR (s : ℕ) : ∃ k : F.K, k ≠ 0 ∧ ∀ j, (regaugeIn H L R).mom B true s j =
    k * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j) ^ s * P.D.normalizedMomentAt true s (regSwapR H j) := by
  obtain ⟨ρ, hρ, e2, -⟩ := normalizedMomentAt_eq_div P.D true s
  have hmod : ∀ i, classMom P.D true (s % P.D.period) i = classMom P.D true s i := fun i =>
    classMoment_eq_of_modEq _ _ _ P.D.rightPhase_pow (Nat.mod_mod _ _) i
  have h0 : P.D.rightPhase ⟨0, H.hr⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩) ≠ 0 :=
    mul_ne_zero (rightPhase_ne P.D _) (core_ne H _ _)
  refine ⟨((P.D.rightPhase ⟨0, H.hr⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)) ^ s)⁻¹ * ρ,
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ h0)) hρ, fun j => ?_⟩
  rw [regauge_momR, e2, hmod]
  field_simp

theorem regSwap_sp (side : Bool) (z : Fin P.m × Fin P.n) :
    (if side then regSwapR H else regSwapL H) ((regaugeIn H L R).sp side z) =
      (if side then P.column else P.row).symm z := by
  cases side
  · show regSwapL H ((regSwapL H).symm (P.row.symm z)) = _
    simp
  · show regSwapR H ((regSwapR H).symm (P.column.symm z)) = _
    simp

/-- The class moments of the re-gauged choices against the normalized moments of `P`, on both
shores. -/
theorem regauge_nm (side : Bool) (s : ℕ) : ∃ k : F.K, k ≠ 0 ∧ ∀ i, (regaugeIn H L R).mom B side s i =
    k * (if side then P.D.core (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H i)
      else P.D.core (regSwapL H i) (P.D.rightClass ⟨0, H.hr⟩)) ^ s *
      P.D.normalizedMomentAt side s ((if side then regSwapR H else regSwapL H) i) := by
  cases side
  · exact regauge_nmL H L R s
  · exact regauge_nmR H L R s

/-- The factor of a moment at a split label: on the left `A(a, b₀) C(u, v₀)`, on the right
`A(a₀, a) C(u₀, u)`. -/
theorem regauge_lam (side : Bool) (a : Fin P.m) (u : Fin P.n) :
    (if side then P.D.core (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H ((regaugeIn H L R).sp side (a, u)))
      else P.D.core (regSwapL H ((regaugeIn H L R).sp side (a, u))) (P.D.rightClass ⟨0, H.hr⟩)) =
    if side then P.A (a₀ H) a * P.C (u₀ H) u else P.A a (b₀ H) * P.C u (v₀ H) := by
  have := regSwap_sp H L R side (a, u)
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
    rw [this, P.tensor, Equiv.apply_symm_apply]
  · simp only [↓reduceIte] at this ⊢
    rw [this, P.tensor, Equiv.apply_symm_apply]

theorem regauge_lam_odd (side : Bool) (a a' : Fin P.m) (u : Fin P.n) (s : ℕ) :
    ((if side then P.A (a₀ H) a * P.C (u₀ H) u else P.A a (b₀ H) * P.C u (v₀ H)) ^ s) ^ P.oddPeriod =
    ((if side then P.A (a₀ H) a' * P.C (u₀ H) u else P.A a' (b₀ H) * P.C u (v₀ H)) ^ s) ^ P.oddPeriod := by
  rw [← pow_mul, ← pow_mul, mul_comm s, pow_mul, pow_mul _ P.oddPeriod]
  cases side <;> simp [mul_pow, P.outerRoots]

theorem regauge_lam_two (side : Bool) (a : Fin P.m) (u u' : Fin P.n) (s : ℕ) :
    ((if side then P.A (a₀ H) a * P.C (u₀ H) u else P.A a (b₀ H) * P.C u (v₀ H)) ^ s) ^ (2 ^ P.t) =
    ((if side then P.A (a₀ H) a * P.C (u₀ H) u' else P.A a (b₀ H) * P.C u' (v₀ H)) ^ s) ^ (2 ^ P.t) := by
  rw [← pow_mul, ← pow_mul, mul_comm s, pow_mul, pow_mul _ (2 ^ P.t)]
  cases side <;> simp [mul_pow, P.innerRoots]

/-- Every value of a character of a finite group has absolute value one. -/
theorem unit_norm_one {G : Type*} [CommGroup G] [Fintype G] (χ : G →* ℂˣ) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G) ?_ Fintype.card_ne_zero
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]

include hL hR in
/-- **The re-gauged choices pass the finite tests of Lemma 45.1.** -/
theorem regauge_buildFacts (nzB : ∀ x y, B x y ≠ 0) : BuildFacts B (regaugeIn H L R) := by
  have hcore := regauge_core_dec H L R hL hR
  have hA := regauge_oddTab H L R hL hR
  have hC := regauge_twoTab H L R hL hR
  have readT : ∀ a b, F.complexEmbedding ((regaugeIn H L R).oddTab B a b) =
      (regCols H b (regRows H a) : ℂ) := fun a b => by rw [hA, regA_read]
  have sep : ∀ g g' : P.G, (∀ b, (regCols H b g : ℂ) = regCols H b g') → g = g' := by
    intro g g' h
    refine (CommGroup.forall_apply_eq_apply_iff P.G (M := ℂ)).1 fun φ => ?_
    obtain ⟨b, rfl⟩ := (regCols H).surjective φ
    exact Units.ext (h b)
  have hrelL : ∀ x g a, regRows H x * regRows H g = regRows H a ↔
      SRel (oddC B (regaugeIn H L R)) x g a := by
    intro x g a
    simp only [SRel, oddC, readT]
    constructor
    · intro h β; rw [← Units.val_mul, ← map_mul, h]
    · intro h
      exact sep _ _ fun b => by rw [map_mul, Units.val_mul]; exact h b
  have hrelR : ∀ x g a, regCols H x * regCols H g = regCols H a ↔
      SRel (fun b α => oddC B (regaugeIn H L R) α b) x g a := by
    intro x g a
    simp only [SRel, oddC, readT]
    constructor
    · intro h β; rw [← Units.val_mul, ← MonoidHom.mul_apply, h]
    · intro h
      refine MonoidHom.ext fun γ => Units.ext ?_
      obtain ⟨β, rfl⟩ := (regRows H).surjective γ
      rw [MonoidHom.mul_apply, Units.val_mul]; exact h β
  have nzi : ∀ side s, ∀ i, (regaugeIn H L R).mom B side s i ≠ 0 ↔
      P.D.normalizedMomentAt side s ((if side then regSwapR H else regSwapL H) i) ≠ 0 := by
    intro side s i
    obtain ⟨k, hk, e⟩ := regauge_nm H L R side s
    rw [e, mul_ne_zero_iff, and_iff_right (mul_ne_zero hk (pow_ne_zero _ (by
      cases side <;> exact core_ne H _ _)))]
  refine {
    nz := nzB
    repL := fun i => by simp [hL]
    repR := fun j => by simp [hR]
    factor := fun x y => by
      change B x y * B (L (regSwapL H (regSwapL H (P.D.leftClass x)))) ⟨0, H.hr⟩ *
          B ⟨0, H.hl⟩ (R (regSwapR H (regSwapR H (P.D.rightClass y)))) =
        B x ⟨0, H.hr⟩ * B ⟨0, H.hl⟩ y * B (L (regSwapL H (regSwapL H (P.D.leftClass x))))
          (R (regSwapR H (regSwapR H (P.D.rightClass y))))
      simp only [Equiv.swap_apply_self, P.factor, hL, hR]
      ring
    period_pos := P.D.period_pos
    phL := fun x => by
      change _ ^ P.D.period = _
      rw [regauge_xi, div_pow, mul_pow, mul_pow, P.D.leftPhase_pow, P.D.leftPhase_pow, H.periodic,
        H.periodic]
      norm_num
    phR := fun y => by
      change _ ^ P.D.period = _
      rw [regauge_eta, div_pow, mul_pow, mul_pow, P.D.rightPhase_pow, P.D.rightPhase_pow, H.periodic,
        H.periodic]
      norm_num
    kRoots := fun i j => by
      rw [hcore, mul_pow, pow_mul, regA_pow, one_pow, one_mul, mul_comm P.oddPeriod, pow_mul, regC_pow,
        one_pow]
    oddP := P.oddPeriodOdd
    wide := P.wide
    parent := P.parentPeriod
    oddm := by
      have h := Nat.card_congr P.oddRows
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
      show Odd P.m
      rw [h]; exact P.odd
    tensor := fun i j => by rw [hcore, hA, hC]
    hadC := by
      have e : Matrix.of ((regaugeIn H L R).twoTab B) = Matrix.of (regC H) := by ext u v; exact hC u v
      rw [e]; exact regC_hadamard H
    rowsMul := fun a a' => ⟨(regRows H).symm (regRows H a * regRows H a'), fun b => by
      apply F.complexEmbedding.injective
      rw [map_mul, readT, readT, readT, Equiv.apply_symm_apply, map_mul, Units.val_mul]⟩
    rowsDist := fun a a' h => by
      apply (regRows H).injective
      exact sep _ _ fun b => by rw [← readT, ← readT, h b]
    colsDist := fun b b' h => by
      apply (regCols H).injective
      refine MonoidHom.ext fun γ => Units.ext ?_
      obtain ⟨a, rfl⟩ := (regRows H).surjective γ
      rw [← readT, ← readT, h a]
    momRoots := fun side s _ i i' h1 h2 => by
      obtain ⟨k, hk, e⟩ := regauge_nm H L R side s
      have v1 := (nzi side s i).1 h1
      have v2 := (nzi side s i').1 h2
      change _ ^ (P.oddPeriod * 2 ^ P.t) = _ ^ (P.oddPeriod * 2 ^ P.t)
      have hc : ∀ i j, (P.D.core i j ^ s) ^ (P.oddPeriod * 2 ^ P.t) = 1 := fun i j => by
        rw [← pow_mul, mul_comm, pow_mul, pow_eq_one_of_dvd' (H.periodic i j) P.parentPeriod, one_pow]
      rw [e, e, mul_pow, mul_pow, mul_pow, mul_pow, (P.roots side s _).resolve_left v1,
        (P.roots side s _).resolve_left v2]
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, hc]
    rect := fun side s _ a u => by
      simp only [nzi, regSwap_sp]
      exact P.laws.rectangle side s a u
    twoPart := fun side s _ u a a' h1 h2 => by
      obtain ⟨k, hk, e⟩ := regauge_nm H L R side s
      rw [nzi, regSwap_sp] at h1 h2
      rw [e, e, regSwap_sp, regSwap_sp, regauge_lam, regauge_lam, mul_pow, mul_pow, mul_pow, mul_pow,
        regauge_lam_odd H side a a' u s, P.laws.twoPart side s u a a' h1 h2]
    oddPart := fun side s _ a u u' h1 h2 => by
      obtain ⟨k, hk, e⟩ := regauge_nm H L R side s
      rw [nzi, regSwap_sp] at h1 h2
      rw [e, e, regSwap_sp, regSwap_sp, regauge_lam, regauge_lam, mul_pow, mul_pow, mul_pow, mul_pow,
        regauge_lam_two H side a u u' s, P.laws.oddPart side s a u u' h1 h2]
    quadL := fun s _ u => by
      obtain ⟨k, _, e⟩ := regauge_nm H L R false s
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      refine quadIdx_of_easyMark (regRows H) hrelL ?_
      set g₀ := P.oddRows (a₀ H)
      set χ := P.oddColumns (b₀ H)
      have hch := SymPlGH.Core.groupCopyEasyMark_char
        (fun j : Additive P.G => ((χ j.toMul : ℂ)) ^ (s * 2 ^ P.t)) (by simp)
        (fun x y => by simp only [toMul_add, map_mul, Units.val_mul, mul_pow])
        (fun x => by rw [norm_pow, unit_norm_one χ x.toMul, one_pow])
      convert SymPlGH.Core.groupCopyEasyMark_scale (SymPlGH.Core.groupCopyEasyMark_mul hch
        (SymPlGH.Core.groupCopyEasyMark_translate (P.quadraticLeft s u) (Additive.ofMul g₀)))
        (F.complexEmbedding k ^ (2 ^ P.t) * (((χ g₀ : ℂ)) * F.complexEmbedding (P.C u (v₀ H))) ^ (s * 2 ^ P.t))
        using 1
      funext j
      have ha : (regRows H).symm j.toMul = P.oddRows.symm (j.toMul * g₀) := by
        simp [regRows, g₀, Equiv.mulRight_symm]
      have hm := e ((regaugeIn H L R).sp false (P.oddRows.symm (j.toMul * g₀), u))
      have hl := regauge_lam H L R false (P.oddRows.symm (j.toMul * g₀)) u
      have hsp := regSwap_sp H L R false (P.oddRows.symm (j.toMul * g₀), u)
      simp only [Bool.false_eq_true, ↓reduceIte] at hl hsp
      rw [ha]
      change F.complexEmbedding ((regaugeIn H L R).mom B false s
        ((regaugeIn H L R).sp false (P.oddRows.symm (j.toMul * g₀), u))) ^ (2 ^ P.t) = _
      rw [hm, hl, hsp]
      simp only [toMul_add, toMul_ofMul, map_mul, map_pow, P.read, Equiv.apply_symm_apply, Units.val_mul]
      ring
    quadR := fun s _ u => by
      obtain ⟨k, _, e⟩ := regauge_nm H L R true s
      simp only [↓reduceIte] at e
      refine quadIdx_of_easyMark (regCols H) hrelR ?_
      set g₀ := P.oddRows (a₀ H)
      set χ := P.oddColumns (b₀ H)
      have hch := SymPlGH.Core.groupCopyEasyMark_char
        (fun j : Additive (P.G →* ℂˣ) => ((j.toMul g₀ : ℂ)) ^ (s * 2 ^ P.t)) (by simp)
        (fun x y => by simp only [toMul_add, MonoidHom.mul_apply, Units.val_mul, mul_pow])
        (fun x => by rw [norm_pow, unit_norm_one x.toMul g₀, one_pow])
      convert SymPlGH.Core.groupCopyEasyMark_scale (SymPlGH.Core.groupCopyEasyMark_mul hch
        (SymPlGH.Core.groupCopyEasyMark_translate (P.quadraticRight s u) (Additive.ofMul χ)))
        (F.complexEmbedding k ^ (2 ^ P.t) * (((χ g₀ : ℂ)) * F.complexEmbedding (P.C (u₀ H) u)) ^ (s * 2 ^ P.t))
        using 1
      funext j
      have ha : (regCols H).symm j.toMul = P.oddColumns.symm (j.toMul * χ) := by
        show P.oddColumns.symm ((Equiv.mulRight (P.oddColumns (b₀ H))⁻¹).symm j.toMul) = _
        rw [Equiv.mulRight_symm]
        exact congrArg P.oddColumns.symm (congrArg (j.toMul * ·) (inv_inv (P.oddColumns (b₀ H))))
      have hm := e ((regaugeIn H L R).sp true (P.oddColumns.symm (j.toMul * χ), u))
      have hl := regauge_lam H L R true (P.oddColumns.symm (j.toMul * χ)) u
      have hsp := regSwap_sp H L R true (P.oddColumns.symm (j.toMul * χ), u)
      simp only [↓reduceIte] at hl hsp
      rw [ha]
      change F.complexEmbedding ((regaugeIn H L R).mom B true s
        ((regaugeIn H L R).sp true (P.oddColumns.symm (j.toMul * χ), u))) ^ (2 ^ P.t) = _
      rw [hm, hl, hsp]
      simp only [toMul_add, toMul_ofMul, map_mul, map_pow, P.read, Equiv.apply_symm_apply, Units.val_mul,
        MonoidHom.mul_apply]
      ring
  }

theorem regauge_core_pow (i j : Fin P.q) (hL : ∀ i, P.D.leftClass (L i) = i)
    (hR : ∀ j, P.D.rightClass (R j) = j) : (regaugeIn H L R).core B i j ^ P.D.period = 1 := by
  rw [regauge_core H L R hL hR]
  simp only [div_pow, mul_pow, H.periodic]
  norm_num

include hL hR in
/-- **The re-gauged choices have the laws of a choice** with the period of `P`. -/
theorem regauge_witLaws : WitLaws B (regaugeIn H L R) := by
  have hN := P.D.period_pos
  have pc := fun i j => regauge_core_pow H L R i j hL hR
  have hσ : ∀ i, regSwapL H (regSwapL H i) = i := fun i => Equiv.swap_apply_self _ _ _
  have hτ : ∀ i, regSwapR H (regSwapR H i) = i := fun i => Equiv.swap_apply_self _ _ _
  have hK := core_ne H
  exact {
    coupon := rfl
    wide := by
      have ht : 2 ∣ 2 ^ P.t := dvd_pow_self _ (by have := H.index; omega)
      exact Nat.le_of_dvd P.D.period_pos (ht.trans H.divides)
    leftSize := by
      obtain ⟨s, hs, hc⟩ := H.leftSize
      exact ⟨s, hs, fun i => by
        rw [← hc (regSwapL H i)]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => swap_eq_iff (regSwapL H) hσ _ i)⟩
    rightSize := by
      obtain ⟨s, hs, hc⟩ := H.rightSize
      exact ⟨s, hs, fun j => by
        rw [← hc (regSwapR H j)]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => swap_eq_iff (regSwapR H) hτ _ j)⟩
    periodic := pc
    rows := fun i i' => by
      have key : ∀ j, (regaugeIn H L R).core B i j * (regaugeIn H L R).core B i' j ^ (P.D.period - 1) =
          (P.D.core (regSwapL H i') (P.D.rightClass ⟨0, H.hr⟩) / P.D.core (regSwapL H i) (P.D.rightClass ⟨0, H.hr⟩)) *
            (P.D.core (regSwapL H i) (regSwapR H j) * P.D.core (regSwapL H i') (regSwapR H j) ^ (P.D.period - 1)) := by
        intro j
        rw [pow_pred_eq_inv hN (pc i' j), pow_pred_eq_inv hN (H.periodic _ _),
          regauge_core H L R hL hR, regauge_core H L R hL hR]
        have := hK (regSwapL H i) (P.D.rightClass ⟨0, H.hr⟩); have := hK (regSwapL H i') (P.D.rightClass ⟨0, H.hr⟩)
        have := hK (regSwapL H i') (regSwapR H j); have := hK (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j)
        have := hK (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)
        field_simp
      rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum,
        Equiv.sum_comp (regSwapR H) (fun j => P.D.core (regSwapL H i) j * P.D.core (regSwapL H i') j ^ (P.D.period - 1)),
        H.rows]
      by_cases h : i = i'
      · subst h
        rw [div_self (hK _ _), one_mul, ite_eq_left rfl, ite_eq_left rfl]
      · have h' : regSwapL H i ≠ regSwapL H i' := (regSwapL H).injective.ne h
        rw [ite_eq_right h', ite_eq_right h, mul_zero]
    columns := fun j j' => by
      have key : ∀ i, (regaugeIn H L R).core B i j * (regaugeIn H L R).core B i j' ^ (P.D.period - 1) =
          (P.D.core (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j') / P.D.core (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j)) *
            (P.D.core (regSwapL H i) (regSwapR H j) * P.D.core (regSwapL H i) (regSwapR H j') ^ (P.D.period - 1)) := by
        intro i
        rw [pow_pred_eq_inv hN (pc i j'), pow_pred_eq_inv hN (H.periodic _ _),
          regauge_core H L R hL hR, regauge_core H L R hL hR]
        have := hK (regSwapL H i) (P.D.rightClass ⟨0, H.hr⟩); have := hK (regSwapL H i) (regSwapR H j')
        have := hK (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j); have := hK (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H j')
        have := hK (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)
        field_simp
      rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum,
        Equiv.sum_comp (regSwapL H) (fun i => P.D.core i (regSwapR H j) * P.D.core i (regSwapR H j') ^ (P.D.period - 1)),
        H.columns]
      by_cases h : j = j'
      · subst h
        rw [div_self (hK _ _), one_mul, ite_eq_left rfl, ite_eq_left rfl]
      · have h' : regSwapR H j ≠ regSwapR H j' := (regSwapR H).injective.ne h
        rw [ite_eq_right h', ite_eq_right h, mul_zero] }

include hL hR in
/-- The datum read from the re-gauged choices is a re-gauge of `P`. -/
theorem regauge_rel (hf : BuildFacts B (regaugeIn H L R)) : P.Regauge (buildData hf) := by
  have hK := core_ne H
  refine ⟨regSwapL H, regSwapR H, fun i => (P.D.core i (P.D.rightClass ⟨0, H.hr⟩))⁻¹,
    fun j => P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩) *
      (P.D.core (P.D.leftClass ⟨0, H.hl⟩) j)⁻¹,
    fun x => rfl, fun y => rfl, fun i => by rw [inv_pow, H.periodic, inv_one],
    fun j => by rw [mul_pow, inv_pow, H.periodic, H.periodic, inv_one, mul_one], fun i j => ?_,
    rfl, rfl, rfl, rfl, rfl, fun s => ?_, fun s => ?_⟩
  · change (regaugeIn H L R).core B (regSwapL H i) (regSwapR H j) = _
    rw [regauge_core H L R hL hR, Equiv.swap_apply_self, Equiv.swap_apply_self]
    have := hK i (P.D.rightClass ⟨0, H.hr⟩); have := hK (P.D.leftClass ⟨0, H.hl⟩) j
    have := hK (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)
    field_simp
  · have h0 : P.D.leftPhase ⟨0, H.hl⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩) ≠ 0 :=
      mul_ne_zero (leftPhase_ne P.D _) (hK _ _)
    refine ⟨((P.D.leftPhase ⟨0, H.hl⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)) ^ s)⁻¹,
      inv_ne_zero (pow_ne_zero _ h0), fun i => ?_⟩
    change (regaugeIn H L R).mom B false s (regSwapL H i) = _
    rw [regauge_momL, Equiv.swap_apply_self, inv_inv]
  · have h0 : P.D.rightPhase ⟨0, H.hr⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩) ≠ 0 :=
      mul_ne_zero (rightPhase_ne P.D _) (hK _ _)
    refine ⟨((P.D.rightPhase ⟨0, H.hr⟩ * P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)) ^ s)⁻¹ *
      P.D.core (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩) ^ s,
      mul_ne_zero (inv_ne_zero (pow_ne_zero _ h0)) (pow_ne_zero _ (hK _ _)), fun j => ?_⟩
    change (regaugeIn H L R).mom B true s (regSwapR H j) = _
    rw [regauge_momR, Equiv.swap_apply_self]
    have := hK (P.D.leftClass ⟨0, H.hl⟩) j; have := hK (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)
    have := rightPhase_ne P.D ⟨0, H.hr⟩
    field_simp
    rw [div_pow]
    field_simp

include hL hR in
/-- The datum read from the re-gauged choices has the printed laws, and its core is dephased at the
classes of the colours `0`. -/
theorem regauge_printed (hf : BuildFacts B (regaugeIn H L R)) :
    (buildData hf).PrintedLaws ∧
      (∀ b, (buildData hf).D.core ((buildData hf).D.leftClass ⟨0, H.hl⟩) b = 1) ∧
      ∀ a, (buildData hf).D.core a ((buildData hf).D.rightClass ⟨0, H.hr⟩) = 1 := by
  have laws := regauge_witLaws H L R hL hR
  have hK := core_ne H
  have row1 : ∀ b, (regaugeIn H L R).core B ⟨0, P.positive⟩ b = 1 := fun b => by
    rw [regauge_core H L R hL hR, Equiv.swap_apply_right]
    have := hK (P.D.leftClass ⟨0, H.hl⟩) (regSwapR H b); have := hK (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)
    field_simp
  have col1 : ∀ a, (regaugeIn H L R).core B a ⟨0, P.positive⟩ = 1 := fun a => by
    rw [regauge_core H L R hL hR, Equiv.swap_apply_right]
    have := hK (regSwapL H a) (P.D.rightClass ⟨0, H.hr⟩); have := hK (P.D.leftClass ⟨0, H.hl⟩) (P.D.rightClass ⟨0, H.hr⟩)
    field_simp
  have l0 : (regaugeIn H L R).lcl ⟨0, H.hl⟩ = ⟨0, P.positive⟩ := Equiv.swap_apply_left _ _
  have r0 : (regaugeIn H L R).rcl ⟨0, H.hr⟩ = ⟨0, P.positive⟩ := Equiv.swap_apply_left _ _
  refine ⟨⟨H.hl, H.hr, ⟨⟨0, P.positive⟩, ⟨0, P.positive⟩, row1, col1⟩, H.index, H.divides,
    laws.leftSize, laws.rightSize, laws.periodic, laws.rows, laws.columns⟩, fun b => ?_, fun a => ?_⟩
  · change (regaugeIn H L R).core B ((regaugeIn H L R).lcl ⟨0, H.hl⟩) b = 1
    rw [l0]; exact row1 b
  · change (regaugeIn H L R).core B a ((regaugeIn H L R).rcl ⟨0, H.hr⟩) = 1
    rw [r0]; exact col1 a

end PrimaryData

/-- **Every printed candidate datum has a re-gauge with a passing normal certificate describing
it.** At a sorted sheet, for every candidate datum `P` with the printed laws, dephased at any class,
there is a re-gauge `P'` of `P` with the printed laws, dephased at the classes of the colours `0`, and a
certificate `w` of Lemma 45.1 that is candidate data in normal form and describes `P'`, at the order,
the index and the period of `P`. -/
theorem PrimaryData.exists_regauge_cert {c : SheetCode} (hd : Denotes c (.sorted F B))
    (hs : (EdgeProblem.sorted F B).IsSheet) (P : PrimaryData F B) (H : P.PrintedLaws) :
    ∃ P' : PrimaryData F B, P.Regauge P' ∧ P'.PrintedLaws ∧
      (∀ b, P'.D.core (P'.D.leftClass ⟨0, H.hl⟩) b = 1) ∧
      (∀ a, P'.D.core a (P'.D.rightClass ⟨0, H.hr⟩) = 1) ∧
      ∃ w : PrimCert, CandidateDataAny c (.sorted F B) w ∧ CertMatches w P' ∧
        w.t = P.t ∧ w.n = P.n ∧ w.period = P.D.period := by
  obtain ⟨L, hL, hL0⟩ := exists_rep_at P.D.leftClass H.leftSize ⟨0, H.hl⟩
  obtain ⟨R, hR, hR0⟩ := exists_rep_at P.D.rightClass H.rightSize ⟨0, H.hr⟩
  obtain ⟨_, _, E⟩ := entryVals_of_denotes hd hs
  have nz : ∀ x y, B x y ≠ 0 := fun x y h0 => E.nz x y (by rw [h0, map_zero])
  have hf := PrimaryData.regauge_buildFacts H L R hL hR nz
  have laws := PrimaryData.regauge_witLaws H L R hL hR
  have ha : (PrimaryData.regaugeIn H L R).Anchored := ⟨rfl, rfl,
    by show L (PrimaryData.regSwapL H ⟨0, P.positive⟩) = _; rw [Equiv.swap_apply_right]; exact hL0,
    by show R (PrimaryData.regSwapR H ⟨0, P.positive⟩) = _; rw [Equiv.swap_apply_right]; exact hR0⟩
  obtain ⟨hc, hm⟩ := normalCert_complete hd hs hf laws ha H.index H.divides
  obtain ⟨hp, h1, h2⟩ := PrimaryData.regauge_printed H L R hL hR hf
  exact ⟨buildData hf, PrimaryData.regauge_rel H L R hL hR hf, hp, h1, h2, _, hc, hm, rfl, rfl, rfl⟩

end SymPlGH.Decision.Branch

module

public import SymPlGH.Decision.Branch.PrimIdx
public import SymPlGH.Decision.Branch.PrimDerived
public import SymPlGH.Decision.Branch.PrimaryData

/-!
# The outcome of Lemma 45.1 from passing finite tests

Lemma 45.1. At a sorted edge `B` and
finite choices `I : PrimIn l r`, the identities `BuildFacts B I` (all of them finite
tests on the numbers of `B`) give the outcome `PrimaryData F B` (`buildData`):

* the dephased datum `D` (classes, phases `ξ`, `η`, core `K`, period) and the scalar
  `κ`, with the factorization of `B`;
* the split `K = A ⊗ C` with `A = K^{e_o}`, `C = K^{e_2}`; the odd group is the group
  of rows of `A` (`rowGroup`), its characters are the columns (`colEquiv`);
* the moment laws for the normalized moments, which are the class moments divided by
  one nonzero constant per shore and degree (`normalizedMomentAt_eq_div`), so that the
  laws of the class moments at the residues below the period transfer;
* the quadratic tests (`QuadIdx` on the numbered groups).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Core
open scoped ComplexConjugate

variable {F : ExactFieldPresentation} {l r : ℕ} (B : Fin l → Fin r → F.K) (I : PrimIn l r)

/-- The classes of a shore read through the split. -/
def PrimIn.sp (side : Bool) : Fin I.m × Fin I.n → Fin I.q :=
  if side then I.col.symm else I.row.symm

/-- The odd table in the complex numbers. -/
def oddC : Fin I.m → Fin I.m → ℂ := fun a b => F.complexEmbedding (I.oddTab B a b)

/-- **The finite tests of Lemma 45.1** at `B` and `I`. -/
structure BuildFacts : Prop where
  nz : ∀ x y, B x y ≠ 0
  repL : ∀ i, I.lcl (I.lrep i) = i
  repR : ∀ j, I.rcl (I.rrep j) = j
  factor : ∀ x y, B x y * B (I.lrep (I.lcl x)) I.y₀ * B I.x₀ (I.rrep (I.rcl y)) =
    B x I.y₀ * B I.x₀ y * B (I.lrep (I.lcl x)) (I.rrep (I.rcl y))
  period_pos : 0 < I.period
  phL : ∀ x, I.xi B x ^ I.period = 1
  phR : ∀ y, I.eta B y ^ I.period = 1
  kRoots : ∀ i j, I.core B i j ^ (I.oddPeriod * 2 ^ I.t) = 1
  oddP : Odd I.oddPeriod
  wide : 1 < I.oddPeriod
  parent : I.period ∣ I.oddPeriod * 2 ^ I.t
  oddm : Odd I.m
  tensor : ∀ i j, I.core B i j = I.oddTab B (I.row i).1 (I.col j).1 * I.twoTab B (I.row i).2 (I.col j).2
  hadC : ((Matrix.of (I.twoTab B)).map F.complexEmbedding).IsHadamard
  rowsMul : ∀ a a', ∃ a'', ∀ b, I.oddTab B a b * I.oddTab B a' b = I.oddTab B a'' b
  rowsDist : ∀ a a', (∀ b, I.oddTab B a b = I.oddTab B a' b) → a = a'
  colsDist : ∀ b b', (∀ a, I.oddTab B a b = I.oddTab B a b') → b = b'
  momRoots : ∀ side s, s < I.period → ∀ i i', I.mom B side s i ≠ 0 → I.mom B side s i' ≠ 0 →
    I.mom B side s i ^ (I.oddPeriod * 2 ^ I.t) = I.mom B side s i' ^ (I.oddPeriod * 2 ^ I.t)
  rect : ∀ side s, s < I.period → ∀ a u, I.mom B side s (I.sp side (a, u)) ≠ 0 ↔
    (∃ v, I.mom B side s (I.sp side (a, v)) ≠ 0) ∧ (∃ x, I.mom B side s (I.sp side (x, u)) ≠ 0)
  twoPart : ∀ side s, s < I.period → ∀ u a a', I.mom B side s (I.sp side (a, u)) ≠ 0 →
    I.mom B side s (I.sp side (a', u)) ≠ 0 →
    I.mom B side s (I.sp side (a, u)) ^ I.oddPeriod = I.mom B side s (I.sp side (a', u)) ^ I.oddPeriod
  oddPart : ∀ side s, s < I.period → ∀ a u u', I.mom B side s (I.sp side (a, u)) ≠ 0 →
    I.mom B side s (I.sp side (a, u')) ≠ 0 →
    I.mom B side s (I.sp side (a, u)) ^ (2 ^ I.t) = I.mom B side s (I.sp side (a, u')) ^ (2 ^ I.t)
  quadL : ∀ s, s < I.period → ∀ u, QuadIdx (oddC B I)
    (fun a => F.complexEmbedding (I.mom B false s (I.row.symm (a, u))) ^ (2 ^ I.t))
  quadR : ∀ s, s < I.period → ∀ u, QuadIdx (fun b α => oddC B I α b)
    (fun a => F.complexEmbedding (I.mom B true s (I.col.symm (a, u))) ^ (2 ^ I.t))

variable {B I}

/-- The split of a shore is the inverse of its row or column numbering. -/
theorem PrimIn.sp_eq (side : Bool) : (if side then I.col else I.row).symm = I.sp side := by
  cases side <;> rfl

/-- If `z ^ N = 1` and `N ∣ M`, then `z ^ M = 1`. -/
theorem pow_eq_one_of_dvd {K : Type*} [Monoid K] {z : K} {N M : ℕ} (h : z ^ N = 1) (hd : N ∣ M) :
    z ^ M = 1 := by
  obtain ⟨c, rfl⟩ := hd; rw [pow_mul, h, one_pow]

/-- Under the finite tests, every entry of the odd table is a root of unity of the odd period. -/
theorem BuildFacts.oddTab_pow (h : BuildFacts B I) (a b : Fin I.m) : I.oddTab B a b ^ I.oddPeriod = 1 := by
  unfold PrimIn.oddTab
  rw [← pow_mul]
  refine pow_eq_one_of_dvd (h.kRoots _ _) ?_
  rw [mul_comm I.eo]
  refine mul_dvd_mul_left _ ?_
  unfold PrimIn.eo
  exact dvd_pow_self _ (Nat.totient_pos.2 (by have := h.wide; omega)).ne'

/-- Under the finite tests of Lemma 45.1, every entry of the two-power table is a `2^t`-th root of
    unity. -/
theorem BuildFacts.twoTab_pow (h : BuildFacts B I) (u v : Fin I.n) : I.twoTab B u v ^ (2 ^ I.t) = 1 := by
  unfold PrimIn.twoTab
  rw [← pow_mul]
  refine pow_eq_one_of_dvd (h.kRoots _ _) ?_
  refine mul_dvd_mul_right ?_ _
  unfold PrimIn.e2
  exact dvd_pow_self _ (Nat.totient_pos.2 (by positivity)).ne'

/-- The odd table satisfies the hypotheses of the group of rows. -/
theorem BuildFacts.rowTable (h : BuildFacts B I) : RowTable (oddC B I) I.oddPeriod where
  pos := I.m_pos
  period_pos := by have := h.wide; omega
  roots a b := by simp only [oddC]; rw [← map_pow, h.oddTab_pow, map_one]
  mul a a' := by
    obtain ⟨a'', h''⟩ := h.rowsMul a a'
    exact ⟨a'', fun b => by simp only [oddC]; rw [← map_mul, h'' b]⟩
  rows a a' e := h.rowsDist a a' fun b => F.complexEmbedding.injective (e b)
  cols b b' e := h.colsDist b b' fun a => F.complexEmbedding.injective (e a)

/-- The dephased datum. -/
def buildD (h : BuildFacts B I) : TwinPhaseCompletionData F l r I.q I.q where
  leftClass := I.lcl
  rightClass := I.rcl
  core := I.core B
  leftPhase := I.xi B
  rightPhase := I.eta B
  period := I.period
  period_pos := h.period_pos
  leftPhase_pow := h.phL
  rightPhase_pow := h.phR
  couponExponent := I.coupon

/-- The class moments of the built cyclic datum are the moments computed from the edge. -/
theorem classMom_buildD (h : BuildFacts B I) (side : Bool) (s : ℕ) (i : Fin I.q) :
    classMom (buildD h) side s i = I.mom B side s i := by
  cases side <;> rfl

/-- The normalized moments of the datum in terms of the class moments. -/
theorem nm_buildD (h : BuildFacts B I) (side : Bool) (d : ℕ) :
    ∃ ρ : F.K, ρ ≠ 0 ∧ (∀ i, (buildD h).normalizedMomentAt side d i = I.mom B side (d % I.period) i / ρ) ∧
      ((∃ i, I.mom B side (d % I.period) i ≠ 0) →
        ∃ i₀, I.mom B side (d % I.period) i₀ ≠ 0 ∧ ρ = I.mom B side (d % I.period) i₀) := by
  obtain ⟨ρ, hρ, h1, h2⟩ := normalizedMomentAt_eq_div (buildD h) side d
  simp only [classMom_buildD] at h1 h2
  exact ⟨ρ, hρ, h1, h2⟩

/-- Every residue modulo the period is below the period. -/
theorem mod_period_lt (h : BuildFacts B I) (d : ℕ) : d % I.period < I.period :=
  Nat.mod_lt _ h.period_pos

/-- The QuadCheck of the row marks of a passing certificate, on the group of rows. -/
theorem quadL_check (h : BuildFacts B I) (s : ℕ) (hs : s < I.period) (u : Fin I.n) :
    QuadCheck (fun j : Additive (rowGroup h.rowTable) =>
      F.complexEmbedding (I.mom B false s (I.row.symm ((rowEquiv h.rowTable).symm j.toMul, u))) ^ (2 ^ I.t)) :=
  quadCheck_of_quadIdx (rowEquiv h.rowTable) (rowEquiv_rel h.rowTable) (h.quadL s hs u)

/-- The QuadCheck of the column marks, on the characters. -/
theorem quadR_check (h : BuildFacts B I) (s : ℕ) (hs : s < I.period) (u : Fin I.n) :
    QuadCheck (fun j : Additive (rowGroup h.rowTable →* ℂˣ) =>
      F.complexEmbedding (I.mom B true s (I.col.symm ((colEquiv h.rowTable).symm j.toMul, u))) ^ (2 ^ I.t)) :=
  quadCheck_of_quadIdx (colEquiv h.rowTable) (colEquiv_rel h.rowTable) (h.quadR s hs u)

/-- **The moment laws** of the dephased datum. -/
theorem build_laws (h : BuildFacts B I) :
    (buildD h).MomentLaws I.row I.col (rowEquiv h.rowTable) (colEquiv h.rowTable) I.oddPeriod I.t where
  rectangle side d a b := by
    obtain ⟨ρ, hρ, e, -⟩ := nm_buildD h side d
    simp only [e, PrimIn.sp_eq, ne_eq, div_eq_zero_iff, hρ, or_false]
    exact h.rect side _ (mod_period_lt h d) a b
  twoPart side d b a a' h1 h2 := by
    obtain ⟨ρ, hρ, e, -⟩ := nm_buildD h side d
    simp only [e, PrimIn.sp_eq, ne_eq, div_eq_zero_iff, hρ, or_false] at h1 h2 ⊢
    rw [div_pow, div_pow, h.twoPart side _ (mod_period_lt h d) b a a' h1 h2]
  oddPart side d a b b' h1 h2 := by
    obtain ⟨ρ, hρ, e, -⟩ := nm_buildD h side d
    simp only [e, PrimIn.sp_eq, ne_eq, div_eq_zero_iff, hρ, or_false] at h1 h2 ⊢
    rw [div_pow, div_pow, h.oddPart side _ (mod_period_lt h d) a b b' h1 h2]
  leftCoset d b := by
    obtain ⟨ρ, hρ, e, -⟩ := nm_buildD h false d
    refine cosetSupport_of_quadCheck (rowEquiv h.rowTable) _
      (fun z => F.complexEmbedding (z * ρ) ^ (2 ^ I.t)) (fun z => by simp [hρ]) ?_
    convert quadL_check h _ (mod_period_lt h d) b using 2 with j
    simp only [e]
    rw [div_mul_cancel₀ _ hρ]
  rightCoset d b := by
    obtain ⟨ρ, hρ, e, -⟩ := nm_buildD h true d
    refine cosetSupport_of_quadCheck (colEquiv h.rowTable) _
      (fun z => F.complexEmbedding (z * ρ) ^ (2 ^ I.t)) (fun z => by simp [hρ]) ?_
    convert quadR_check h _ (mod_period_lt h d) b using 2 with j
    simp only [e]
    rw [div_mul_cancel₀ _ hρ]

/-- Under the finite tests of Lemma 45.1, every entry of the edge factors as `κ · ξ_x · core(class
    x, class y) · η_y`. Lemma 45.1 -/
theorem buildFactor (h : BuildFacts B I) (x : Fin l) (y : Fin r) :
    B x y = I.kap B * (I.xi B x * I.core B (I.lcl x) (I.rcl y) * I.eta B y) := by
  have e := h.factor x y
  have n1 := h.nz (I.lrep (I.lcl x)) I.y₀
  have n2 := h.nz I.x₀ (I.rrep (I.rcl y))
  have n3 := h.nz I.x₀ I.y₀
  simp only [PrimIn.kap, PrimIn.xi, PrimIn.eta, PrimIn.core, PrimIn.kap]
  field_simp
  linear_combination e

/-- Every normalized moment of the built datum is zero or a root of unity. -/
theorem build_roots (h : BuildFacts B I) (side : Bool) (d : ℕ) (i : Fin I.q) :
    (buildD h).normalizedMomentAt side d i = 0 ∨
      (buildD h).normalizedMomentAt side d i ^ (I.oddPeriod * 2 ^ I.t) = 1 := by
  obtain ⟨ρ, hρ, e, act⟩ := nm_buildD h side d
  rw [e]
  by_cases hi : I.mom B side (d % I.period) i = 0
  · left; rw [hi, zero_div]
  · right
    obtain ⟨i₀, h₀, rfl⟩ := act ⟨i, hi⟩
    rw [div_pow, h.momRoots side _ (mod_period_lt h d) i i₀ hi h₀, div_self (pow_ne_zero _ h₀)]

/-- Every left grade function of the built datum is quadratic on the row group. -/
theorem build_quad_l (h : BuildFacts B I) (d : ℕ) (b : Fin I.n) :
    GroupCopyEasyMark (fun a : Additive (rowGroup h.rowTable) =>
      F.complexEmbedding ((buildD h).normalizedMomentAt false d
        (I.row.symm ((rowEquiv h.rowTable).symm a.toMul, b))) ^ (2 ^ I.t)) := by
  obtain ⟨ρ, hρ, e, -⟩ := nm_buildD h false d
  have hm := groupCopyEasyMark_scale (easyMark_of_quadCheck (quadL_check h _ (mod_period_lt h d) b))
    ((F.complexEmbedding ρ ^ (2 ^ I.t))⁻¹)
  convert hm using 2 with a
  rw [e, map_div₀, div_pow, div_eq_inv_mul]

/-- Every right grade function of the built datum is quadratic on the character group. -/
theorem build_quad_r (h : BuildFacts B I) (d : ℕ) (b : Fin I.n) :
    GroupCopyEasyMark (fun a : Additive (rowGroup h.rowTable →* ℂˣ) =>
      F.complexEmbedding ((buildD h).normalizedMomentAt true d
        (I.col.symm ((colEquiv h.rowTable).symm a.toMul, b))) ^ (2 ^ I.t)) := by
  obtain ⟨ρ, hρ, e, -⟩ := nm_buildD h true d
  have hm := groupCopyEasyMark_scale (easyMark_of_quadCheck (quadR_check h _ (mod_period_lt h d) b))
    ((F.complexEmbedding ρ ^ (2 ^ I.t))⁻¹)
  convert hm using 2 with a
  rw [e, map_div₀, div_pow, div_eq_inv_mul]

/-- **The outcome of Lemma 45.1** from passing finite tests. -/
def buildData (h : BuildFacts B I) : PrimaryData F B where
  q := I.q
  m := I.m
  n := I.n
  D := buildD h
  κ := I.kap B
  κ_ne := h.nz _ _
  factor := buildFactor h
  A := Matrix.of (I.oddTab B)
  C := Matrix.of (I.twoTab B)
  row := I.row
  column := I.col
  G := rowGroup h.rowTable
  positive := I.q_pos
  oddPeriod := I.oddPeriod
  oddPeriodOdd := h.oddP
  t := I.t
  tensor := h.tensor
  outerRoots := h.oddTab_pow
  innerRoots := h.twoTab_pow
  hadC := h.hadC
  oddRows := rowEquiv h.rowTable
  oddColumns := colEquiv h.rowTable
  odd := by rw [card_rowGroup]; exact h.oddm
  read i j := (colEquiv_rowEquiv h.rowTable i j).symm
  parentPeriod := h.parent
  roots := build_roots h
  laws := build_laws h
  wide := h.wide
  quadraticLeft := build_quad_l h
  quadraticRight := build_quad_r h

end SymPlGH.Decision.Branch

module

public import SymPlGH.Decision.Branch.Of
public import SymPlGH.Decision.Branch.CycDenoteRight
public import SymPlGH.Decision.Branch.PrimMatch
public import SymPlGH.FiniteType.ReturnTranspose
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import SymPlGH.Problem.Cyclic.CyclicBoundaryGadgets

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd moments of the outcome of Theorem 11.1 and the even degrees of the even branch

Section 42: both core indices and all nonzero tags are even, and the zero case of a zero placement is
discarded. All degrees are even (Section 42, Lemma 45.1 and Theorem 11.1).

* `vanishingOddMoments`: at a code of the branch `sortedEven` the odd class moments of every lift of the sheet
  vanish (`branchOf_sorted`). The outcome `P` of Theorem 11.1 factors the same matrix with its own classes and
  phases, and its core `A ⊗ C` has no two proportional rows or columns (the characters of `A` separate the
  points of the group, `C` is Hadamard). Two such factorizations have the same classes, and on each class
  their phases differ by one constant (`RowFactor.class_iff`, `RowFactor.phase_ratio`), so the odd class
  moments of `P` vanish too.
* `momentPat_odd`, `cycLeft_grade_even`, `cycRight_grade_even`: the certificate's moment pattern at an odd
  degree is the zero pattern, so a label of the cyclic datum whose field is not identically zero is a word of
  even degrees, and its grade is even when the modulus of the grades is even.
* `leftDegree_even`, `rightDegree_even`, `portDegree_even`: an inner vertex of a gadget of the cyclic datum
  whose marks all have fields not identically zero has even degree (its tags are even and sum to the degree
  modulo the even tag period), and so has a bare port of terminal tag zero. A vertex of odd degree therefore
  carries a zero field, and its table is zero.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.TwoSorted PlanarCounting.Statement

/-! ### Two factorizations of one matrix -/

section Factor

variable {l r : ℕ} {M : Fin l → Fin r → ℂ}

/-- **A factorization of the rows of a matrix** `M x y = s ρ_x σ_y K(a x, b y)` with nonzero factors, a
core without two proportional rows and column classes covering the core. -/
structure RowFactor (M : Fin l → Fin r → ℂ) where
  k : ℕ
  a : Fin l → Fin k
  b : Fin r → Fin k
  s : ℂ
  ρ : Fin l → ℂ
  σ : Fin r → ℂ
  K : Fin k → Fin k → ℂ
  eq : ∀ x y, M x y = s * ρ x * σ y * K (a x) (b y)
  s_ne : s ≠ 0
  ρ_ne : ∀ x, ρ x ≠ 0
  σ_ne : ∀ y, σ y ≠ 0
  K_ne : ∀ u v, K u v ≠ 0
  b_surj : Function.Surjective b
  rows : ∀ u u' (μ : ℂ), (∀ v, K u v = μ * K u' v) → u = u'

namespace RowFactor

variable (f g : RowFactor M)

/-- Every entry of a matrix with a row factor is nonzero. -/
theorem entry_ne (f : RowFactor M) (x : Fin l) (y : Fin r) : M x y ≠ 0 := by
  rw [f.eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero f.s_ne (f.ρ_ne x)) (f.σ_ne y)) (f.K_ne _ _)

/-- Rows of one class are proportional. -/
theorem prop_of_class {x x' : Fin l} (h : f.a x = f.a x') (y : Fin r) :
    M x y * f.ρ x' = M x' y * f.ρ x := by
  rw [f.eq, f.eq, h]; ring

/-- Proportional rows lie in one class. -/
theorem class_of_prop {x x' : Fin l} {c c' : ℂ} (hc : c ≠ 0) (h : ∀ y, M x y * c = M x' y * c') :
    f.a x = f.a x' := by
  apply f.rows (f.a x) (f.a x') (f.ρ x' * c' / (f.ρ x * c))
  intro v
  obtain ⟨y, rfl⟩ := f.b_surj v
  have e := h y
  rw [f.eq, f.eq] at e
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (f.ρ_ne x) hc)]
  apply mul_left_cancel₀ (mul_ne_zero f.s_ne (f.σ_ne y))
  linear_combination e

/-- **Two factorizations have the same classes.** -/
theorem class_iff (x x' : Fin l) : f.a x = f.a x' ↔ g.a x = g.a x' :=
  ⟨fun h => g.class_of_prop (f.ρ_ne x') (f.prop_of_class h),
    fun h => f.class_of_prop (g.ρ_ne x') (g.prop_of_class h)⟩

/-- **On a class the phases of two factorizations differ by one constant.** -/
theorem phase_ratio {x x₀ : Fin l} (h : f.a x = f.a x₀) : f.ρ x * g.ρ x₀ = f.ρ x₀ * g.ρ x := by
  obtain ⟨y, -⟩ := f.b_surj (f.a x₀)
  have e₁ := f.prop_of_class h y
  have e₂ := g.prop_of_class ((f.class_iff g x x₀).1 h) y
  have hM := f.entry_ne x₀ y
  apply mul_left_cancel₀ hM
  linear_combination (-(g.ρ x₀)) * e₁ + (f.ρ x₀) * e₂

/-- **The class moments of two factorizations agree up to a power of one constant.** -/
theorem moment_eq (x₀ : Fin l) (n : ℕ) :
    (∑ x, if g.a x = g.a x₀ then g.ρ x ^ n else 0) =
      (g.ρ x₀ / f.ρ x₀) ^ n * ∑ x, if f.a x = f.a x₀ then f.ρ x ^ n else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f.a x = f.a x₀
  · have h' : g.a x = g.a x₀ := (f.class_iff g x x₀).1 h
    simp only [h, h', ↓reduceIte]
    have e := f.phase_ratio g h
    rw [← mul_pow]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff (f.ρ_ne x₀)]
    linear_combination -e
  · have h' : ¬ g.a x = g.a x₀ := fun h'' => h ((f.class_iff g x x₀).2 h'')
    simp only [h, h', ↓reduceIte, mul_zero]

/-- **The odd class moments vanish for one factorization if they vanish for another.** -/
theorem odd_moments (hf : ∀ (u : Fin f.k) n, Odd n → (∑ x, if f.a x = u then f.ρ x ^ n else 0) = 0)
    (u : Fin g.k) (n : ℕ) (hn : Odd n) : (∑ x, if g.a x = u then g.ρ x ^ n else 0) = 0 := by
  by_cases hu : ∃ x₀, g.a x₀ = u
  · obtain ⟨x₀, rfl⟩ := hu
    rw [f.moment_eq g x₀ n, hf (f.a x₀) n hn, mul_zero]
  · simp only [not_exists] at hu
    exact Finset.sum_eq_zero fun x _ => by simp [hu x]

end RowFactor

end Factor

/-! ### The factorization of a lift -/

section Lift

variable {l r : ℕ} {M : Fin l → Fin r → ℂ}

/-- A root of unity is nonzero. -/
theorem ne_zero_of_root {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) : z ≠ 0 := by
  obtain ⟨n, hn, hz⟩ := h
  intro e
  rw [e, zero_pow hn.ne'] at hz
  exact zero_ne_one hz

/-- **The factorization of the rows of a lift** (its core is Hadamard: no two rows are proportional). -/
def liftFactor (Lf : PeriodicLift M) : RowFactor M where
  k := Lf.order
  a := Lf.rowClass
  b := Lf.colClass
  s := Lf.scale
  ρ := Lf.rowPhase
  σ := Lf.colPhase
  K := fun u v => Lf.core u v
  eq := Lf.entry
  s_ne := Lf.scale_ne_zero
  ρ_ne := fun x => ne_zero_of_root (Lf.rowPhase_torsion x)
  σ_ne := fun y => ne_zero_of_root (Lf.colPhase_torsion y)
  K_ne := fun u v => ne_zero_of_root (Lf.core_torsion u v)
  b_surj := fun u => by
    have h := Lf.col_card u
    have hpos : 0 < Fintype.card {y // Lf.colClass y = u} := h ▸ Lf.colSize_pos
    obtain ⟨⟨y, hy⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨y, hy⟩
  rows := fun u u' μ h => by
    by_contra hne
    have hd := congrFun (congrFun Lf.hadamard u) u'
    have hd' := congrFun (congrFun Lf.hadamard u') u'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, hne,
      ↓reduceIte, smul_eq_mul, mul_zero, mul_one] at hd hd'
    have e : ∑ v, Lf.core u v * star (Lf.core u' v) = μ * ∑ v, Lf.core u' v * star (Lf.core u' v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [h v]; ring
    rw [hd, hd'] at e
    have hμ : μ = 0 := by
      have hk : (Lf.order : ℂ) ≠ 0 := by exact_mod_cast Lf.order_pos.ne'
      have := e.symm
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd h0 hk
    exact ne_zero_of_root (Lf.core_torsion u u) (by rw [h u, hμ, zero_mul])

end Lift

/-! ### The factorization of the outcome of Theorem 11.1 -/

section Primary

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- The core of the outcome read in `ℂ`: a character value times an entry of `C`. -/
theorem core_read (P : PrimaryData F B) (u v : Fin P.q) :
    F.complexEmbedding (P.D.core u v) =
      (P.oddColumns (P.column v).1 (P.oddRows (P.row u).1) : ℂ) *
        F.complexEmbedding (P.C (P.row u).2 (P.column v).2) := by
  first | rw [P.tensor, map_mul, P.read] | (rw [P.tensor]; dsimp only; rw [map_mul, P.read])

/-- Every entry `C x w` of the primary data is nonzero. -/
theorem C_read_ne (P : PrimaryData F B) (x w : Fin P.n) : F.complexEmbedding (P.C x w) ≠ 0 := by
  rw [map_ne_zero]
  intro e
  have h := P.innerRoots x w
  rw [e, zero_pow (pow_pos (by norm_num : 0 < 2) P.t).ne'] at h
  exact zero_ne_one h

/-- No two rows of `C` are proportional (`C` is Hadamard). -/
theorem C_rows (P : PrimaryData F B) (x x' : Fin P.n) (μ : ℂ)
    (h : ∀ w, F.complexEmbedding (P.C x w) = μ * F.complexEmbedding (P.C x' w)) : x = x' := by
  by_contra hne
  have hd := congrFun (congrFun P.hadC.mul_conjTranspose x) x'
  have hd' := congrFun (congrFun P.hadC.mul_conjTranspose x') x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, hne, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, Fintype.card_fin] at hd hd'
  have e : ∑ w, F.complexEmbedding (P.C x w) * star (F.complexEmbedding (P.C x' w)) =
      μ * ∑ w, F.complexEmbedding (P.C x' w) * star (F.complexEmbedding (P.C x' w)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [h w]; ring
  rw [hd, hd'] at e
  have hn : (P.n : ℂ) ≠ 0 := by exact_mod_cast (P.row ⟨0, P.positive⟩).2.pos.ne'
  have hμ : μ = 0 := by
    rcases mul_eq_zero.mp e.symm with h0 | h0
    · exact h0
    · exact absurd h0 hn
  exact C_read_ne P x x (by rw [h x, hμ, zero_mul])

/-- No two columns of `C` are proportional (`C` is Hadamard). -/
theorem C_cols (P : PrimaryData F B) (w w' : Fin P.n) (μ : ℂ)
    (h : ∀ x, F.complexEmbedding (P.C x w) = μ * F.complexEmbedding (P.C x w')) : w = w' := by
  by_contra hne
  have hd := congrFun (congrFun P.hadC.conjTranspose_mul w') w
  have hd' := congrFun (congrFun P.hadC.conjTranspose_mul w') w'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, Ne.symm hne, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, Fintype.card_fin] at hd hd'
  have e : ∑ x, star (F.complexEmbedding (P.C x w')) * F.complexEmbedding (P.C x w) =
      μ * ∑ x, star (F.complexEmbedding (P.C x w')) * F.complexEmbedding (P.C x w') := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [h x]; ring
  rw [hd, hd'] at e
  have hn : (P.n : ℂ) ≠ 0 := by exact_mod_cast (P.row ⟨0, P.positive⟩).2.pos.ne'
  have hμ : μ = 0 := by
    rcases mul_eq_zero.mp e.symm with h0 | h0
    · exact h0
    · exact absurd h0 hn
  exact C_read_ne P (P.row ⟨0, P.positive⟩).2 w (by rw [h, hμ, zero_mul])

/-- No two rows of the character table are proportional: the characters separate the points. -/
theorem A_rows (P : PrimaryData F B) (g g' : Fin P.m) (μ : ℂ)
    (h : ∀ j, (P.oddColumns j (P.oddRows g) : ℂ) = μ * (P.oddColumns j (P.oddRows g') : ℂ)) : g = g' := by
  have h1 := h (P.oddColumns.symm 1)
  simp only [Equiv.apply_symm_apply, MonoidHom.one_apply, Units.val_one, mul_one] at h1
  have hall : ∀ χ : P.G →* ℂˣ, χ (P.oddRows g) = χ (P.oddRows g') := by
    intro χ
    have e := h (P.oddColumns.symm χ)
    rw [Equiv.apply_symm_apply, ← h1, one_mul] at e
    exact Units.ext e
  have : NeZero ((Monoid.exponent P.G : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  exact P.oddRows.injective ((CommGroup.forall_apply_eq_apply_iff (M := ℂ) P.G).mp hall)

/-- No two columns of the character table are proportional. -/
theorem A_cols (P : PrimaryData F B) (j j' : Fin P.m) (μ : ℂ)
    (h : ∀ g, (P.oddColumns j (P.oddRows g) : ℂ) = μ * (P.oddColumns j' (P.oddRows g) : ℂ)) : j = j' := by
  have h1 := h (P.oddRows.symm 1)
  simp only [Equiv.apply_symm_apply, map_one, Units.val_one, mul_one] at h1
  apply P.oddColumns.injective
  ext a
  have e := h (P.oddRows.symm a)
  rw [Equiv.apply_symm_apply, ← h1, one_mul] at e
  exact e

/-- **No two rows of the core of the outcome are proportional.** -/
theorem core_rows (P : PrimaryData F B) (u u' : Fin P.q) (μ : ℂ)
    (h : ∀ v, F.complexEmbedding (P.D.core u v) = μ * F.complexEmbedding (P.D.core u' v)) : u = u' := by
  have hAC : ∀ (j : Fin P.m) (w : Fin P.n),
      (P.oddColumns j (P.oddRows (P.row u).1) : ℂ) * F.complexEmbedding (P.C (P.row u).2 w) =
        μ * ((P.oddColumns j (P.oddRows (P.row u').1) : ℂ) * F.complexEmbedding (P.C (P.row u').2 w)) := by
    intro j w
    have e := h (P.column.symm (j, w))
    rw [core_read, core_read, Equiv.apply_symm_apply] at e
    exact e
  set w₀ := (P.row ⟨0, P.positive⟩).2
  have hg : (P.row u).1 = (P.row u').1 := by
    apply A_rows P _ _ (μ * F.complexEmbedding (P.C (P.row u').2 w₀) / F.complexEmbedding (P.C (P.row u).2 w₀))
    intro j
    have e := hAC j w₀
    rw [div_mul_eq_mul_div, eq_div_iff (C_read_ne P _ _)]
    linear_combination e
  have hx : (P.row u).2 = (P.row u').2 := by
    apply C_rows P _ _ μ
    intro w
    have e := hAC (P.oddColumns.symm 1) w
    simp only [Equiv.apply_symm_apply, MonoidHom.one_apply, Units.val_one, one_mul] at e
    exact e
  exact P.row.injective (Prod.ext hg hx)

/-- **No two columns of the core of the outcome are proportional.** -/
theorem core_cols (P : PrimaryData F B) (v v' : Fin P.q) (μ : ℂ)
    (h : ∀ u, F.complexEmbedding (P.D.core u v) = μ * F.complexEmbedding (P.D.core u v')) : v = v' := by
  have hAC : ∀ (g : Fin P.m) (x : Fin P.n),
      (P.oddColumns (P.column v).1 (P.oddRows g) : ℂ) * F.complexEmbedding (P.C x (P.column v).2) =
        μ * ((P.oddColumns (P.column v').1 (P.oddRows g) : ℂ) * F.complexEmbedding (P.C x (P.column v').2)) := by
    intro g x
    have e := h (P.row.symm (g, x))
    rw [core_read, core_read, Equiv.apply_symm_apply] at e
    exact e
  set x₀ := (P.row ⟨0, P.positive⟩).2
  have hj : (P.column v).1 = (P.column v').1 := by
    apply A_cols P _ _ (μ * F.complexEmbedding (P.C x₀ (P.column v').2) / F.complexEmbedding (P.C x₀ (P.column v).2))
    intro g
    have e := hAC g x₀
    rw [div_mul_eq_mul_div, eq_div_iff (C_read_ne P _ _)]
    linear_combination e
  have hw : (P.column v).2 = (P.column v').2 := by
    apply C_cols P _ _ μ
    intro x
    have e := hAC (P.oddRows.symm 1) x
    simp only [Equiv.apply_symm_apply, map_one, Units.val_one, one_mul] at e
    exact e
  exact P.column.injective (Prod.ext hj hw)

/-- Every left phase of the primary data is nonzero. -/
theorem leftPhase_read_ne (P : PrimaryData F B) (x : Fin l) : F.complexEmbedding (P.D.leftPhase x) ≠ 0 := by
  rw [map_ne_zero]
  intro e
  have h := P.D.leftPhase_pow x
  rw [e, zero_pow P.D.period_pos.ne'] at h
  exact zero_ne_one h

/-- Every right phase of the primary data is nonzero. -/
theorem rightPhase_read_ne (P : PrimaryData F B) (y : Fin r) : F.complexEmbedding (P.D.rightPhase y) ≠ 0 := by
  rw [map_ne_zero]
  intro e
  have h := P.D.rightPhase_pow y
  rw [e, zero_pow P.D.period_pos.ne'] at h
  exact zero_ne_one h

/-- Every core entry of the primary data is nonzero. -/
theorem core_read_ne (P : PrimaryData F B) (u v : Fin P.q) : F.complexEmbedding (P.D.core u v) ≠ 0 := by
  rw [core_read]
  exact mul_ne_zero (Units.ne_zero _) (C_read_ne P _ _)

/-- **The factorization of the rows of the sheet by the outcome of Theorem 11.1.** -/
def primaryFactor (P : PrimaryData F B) (hR : Function.Surjective P.D.rightClass) :
    RowFactor (fun x y => F.complexEmbedding (B x y)) where
  k := P.q
  a := P.D.leftClass
  b := P.D.rightClass
  s := F.complexEmbedding P.κ
  ρ := fun x => F.complexEmbedding (P.D.leftPhase x)
  σ := fun y => F.complexEmbedding (P.D.rightPhase y)
  K := fun u v => F.complexEmbedding (P.D.core u v)
  eq := fun x y => by rw [P.factor]; simp only [map_mul]; ring
  s_ne := (map_ne_zero _).mpr P.κ_ne
  ρ_ne := leftPhase_read_ne P
  σ_ne := rightPhase_read_ne P
  K_ne := core_read_ne P
  b_surj := hR
  rows := core_rows P

/-- **The factorization of the columns of the sheet by the outcome of Theorem 11.1.** -/
def primaryFactorT (P : PrimaryData F B) (hL : Function.Surjective P.D.leftClass) :
    RowFactor (fun y x => F.complexEmbedding (B x y)) where
  k := P.q
  a := P.D.rightClass
  b := P.D.leftClass
  s := F.complexEmbedding P.κ
  ρ := fun y => F.complexEmbedding (P.D.rightPhase y)
  σ := fun x => F.complexEmbedding (P.D.leftPhase x)
  K := fun u v => F.complexEmbedding (P.D.core v u)
  eq := fun y x => by rw [P.factor]; simp only [map_mul]; ring
  s_ne := (map_ne_zero _).mpr P.κ_ne
  ρ_ne := rightPhase_read_ne P
  σ_ne := leftPhase_read_ne P
  K_ne := fun u v => core_read_ne P v u
  b_surj := hL
  rows := fun u u' μ h => core_cols P u u' μ h

end Primary

/-! ### The odd moments at the even branch -/

section Moments

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- The complex embedding of a class moment is the class moment of the embedded amplitudes. -/
theorem classMoment_read {colours classes : ℕ} (classOf : Fin colours → Fin classes) (amp : Fin colours → F.K)
    (i : Fin classes) (n : ℕ) :
    F.complexEmbedding (SymPlGH.TwoSorted.classMoment classOf amp i n) =
      ∑ x, if classOf x = i then F.complexEmbedding (amp x) ^ n else 0 := by
  simp only [SymPlGH.TwoSorted.classMoment, map_sum, apply_ite F.complexEmbedding, map_pow, map_zero]

/-- **The classes of the outcome cover the core**, at a passing certificate, for the outcome of Theorem 11.1. -/
theorem leftClass_surj {c : SheetCode} {w : PrimCert} (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet) (hp : primaryCertFull c w = true) (P : PrimaryData F B)
    (hm : CertMatches w P) : Function.Surjective P.D.leftClass := by
  simp only [primaryCertFull, Bool.and_eq_true] at hp
  obtain ⟨hsh, -⟩ := primaryCert_data hd hS hp.1
  intro u
  have hq : P.q = w.q := hm.1
  have hu : u.val < w.q := hq ▸ u.isLt
  refine ⟨⟨w.leftRep.getD u.val 0, hsh.lrLt u.val hu⟩, Fin.ext ?_⟩
  rw [hm.2.2.2.2.2.2.2.1]
  exact hsh.lrCls u.val hu

/-- At a sorted edge whose certificate passes, every right class of the outcome of Theorem 11.1 is
    reached by a column. -/
theorem rightClass_surj {c : SheetCode} {w : PrimCert} (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet) (hp : primaryCertFull c w = true) (P : PrimaryData F B)
    (hm : CertMatches w P) : Function.Surjective P.D.rightClass := by
  simp only [primaryCertFull, Bool.and_eq_true] at hp
  obtain ⟨hsh, -⟩ := primaryCert_data hd hS hp.1
  intro u
  have hq : P.q = w.q := hm.1
  have hu : u.val < w.q := hq ▸ u.isLt
  refine ⟨⟨w.rightRep.getD u.val 0, hsh.rrLt u.val hu⟩, Fin.ext ?_⟩
  rw [hm.2.2.2.2.2.2.2.2.1]
  exact hsh.rrCls u.val hu

/-- **The odd class moments of the outcome of Theorem 11.1 vanish at the even branch** (Section 42:
all nonzero tags are even; `branchOf_sorted`): every lift of the sheet has vanishing odd class moments on
both shores, and the outcome has the classes of the lift and its phases up to one constant per class. -/
theorem vanishingOddMoments {c : SheetCode} (hb : branchOf c = .sortedEven) (hd : Denotes c (.sorted F B))
    (hS : (EdgeProblem.sorted F B).IsSheet) (P : PrimaryData F B)
    (hL : Function.Surjective P.D.leftClass) (hR : Function.Surjective P.D.rightClass) :
    P.D.HasVanishingOddMoments := by
  let Lf : PeriodicLift fun x y => F.complexEmbedding (B x y) := Classical.choice hS
  obtain ⟨-, hrow, hcol⟩ := (branchOf_sorted hd Lf).2.1.1 hb
  have inj := F.complexEmbedding.injective
  refine ⟨fun n hn i => inj ?_, fun n hn j => inj ?_⟩
  · rw [map_zero, classMoment_read]
    exact RowFactor.odd_moments (liftFactor Lf) (primaryFactor P hR) (fun u n hn => hrow u n hn) i n hn
  · rw [map_zero, classMoment_read]
    exact RowFactor.odd_moments (liftFactor Lf.transpose) (primaryFactorT P hL) (fun u n hn => hcol u n hn) j n hn

end Moments

/-! ### Labels and degrees of the cyclic datum -/

section Labels

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}

/-- **The moment pattern of the certificate at an odd degree is the zero pattern**, when the odd class
moments of the outcome vanish. -/
theorem momentPat_odd (hvan : P.D.HasVanishingOddMoments) (hm : CertMatches w P) (side : Bool) {j : ℕ}
    (hj : Odd j) (hlt : j < P.D.period) : momentPat w side j = [] := by
  have hmom := hm.2.2.2.2.2.2.2.2.2.2.2.2 side j (hm.2.2.2.2.2.1 ▸ hlt)
  simp only at hmom
  have hzero : ∀ i, classMom P.D side j i = 0 := by
    intro i
    cases side
    · simp only [classMom, Bool.false_eq_true, ↓reduceIte]
      exact hvan.1 j hj i
    · simp only [classMom, ↓reduceIte]
      exact hvan.2 j hj i
  unfold momentPat
  rw [hmom.1.mpr hzero]
  rfl

/-- A word of induced marks of the left shore with a mark of odd degree has the zero product. -/
theorem indLeftProd_odd (hvan : P.D.HasVanishingOddMoments) (hm : CertMatches w P)
    (ms : List (Fin P.lift.inducedPalette.leftFields.length)) (hodd : ∃ m ∈ ms, Odd m.val) (x : Fin P.n) :
    indLeftProd P ms x = 0 := by
  obtain ⟨C, -, hC⟩ := indLeftProd_scale hm ms
  obtain ⟨m, hmem, hmo⟩ := hodd
  have hlt : m.val < P.D.period := (inducedLeft_length P) ▸ m.isLt
  have hz : (ms.map fun m => patVal (zetaTwo P.t) (momentPat w false m.val) x.val).prod = 0 :=
    List.prod_eq_zero (List.mem_map.2 ⟨m, hmem, by rw [momentPat_odd hvan hm false hmo hlt, patVal_nil]⟩)
  have h := hC x
  rw [hz, mul_zero] at h
  exact F.complexEmbedding.injective (h.trans (map_zero _).symm)

/-- A word of induced marks of the right shore with a mark of odd degree has the zero product. -/
theorem indRightProd_odd (hvan : P.D.HasVanishingOddMoments) (hm : CertMatches w P)
    (ms : List (Fin P.lift.inducedPalette.rightFields.length)) (hodd : ∃ m ∈ ms, Odd m.val) (x : Fin P.n) :
    indRightProd P ms x = 0 := by
  obtain ⟨C, -, hC⟩ := indRightProd_scale hm ms
  obtain ⟨m, hmem, hmo⟩ := hodd
  have hlt : m.val < P.D.period := (inducedRight_length P) ▸ m.isLt
  have hz : (ms.map fun m => patVal (zetaTwo P.t) (momentPat w true m.val) x.val).prod = 0 :=
    List.prod_eq_zero (List.mem_map.2 ⟨m, hmem, by rw [momentPat_odd hvan hm true hmo hlt, patVal_nil]⟩)
  have h := hC x
  rw [hz, mul_zero] at h
  exact F.complexEmbedding.injective (h.trans (map_zero _).symm)

/-- A sum of even values is even. -/
theorem two_dvd_sum_of_even {α : Type*} (f : α → ℕ) (ms : List α) (h : ∀ m ∈ ms, Even (f m)) :
    2 ∣ (ms.map f).sum := by
  apply List.dvd_sum
  intro a ha
  obtain ⟨m, hmem, rfl⟩ := List.mem_map.1 ha
  exact even_iff_two_dvd.mp (h m hmem)

/-- **A left label of the cyclic datum whose field is not identically zero has an even grade**, when the
modulus of the grades is even. -/
theorem cycLeft_grade_even (hvan : P.D.HasVanishingOddMoments) (hm : CertMatches w P)
    (hG : 2 ∣ Nat.gcd P.D.gradeOrder (2 ^ P.t)) (μ : Fin P.cycPres.leftFields.length)
    (hnz : ∃ x, P.cycPres.leftFields.get μ x ≠ 0) : 2 ∣ P.cycPal.left_grade μ := by
  obtain ⟨ms, hv, hg⟩ := cycLeft_word P μ
  have heven : ∀ m ∈ ms, Even m.val := by
    intro m hmem
    by_contra hne
    obtain ⟨x, hx⟩ := hnz
    apply hx
    rw [hv x]
    exact (map_eq_zero_iff P.cyclic.embed P.cyclic.embed.toRingHom.injective).mpr
      (indLeftProd_odd hvan hm ms ⟨m, hmem, Nat.not_even_iff_odd.mp hne⟩ x)
  rw [hg]
  exact (Nat.dvd_mod_iff hG).2 (two_dvd_sum_of_even _ ms heven)

/-- **A right label of the cyclic datum whose field is not identically zero has an even grade.** -/
theorem cycRight_grade_even (hvan : P.D.HasVanishingOddMoments) (hm : CertMatches w P)
    (hG : 2 ∣ Nat.gcd P.D.gradeOrder (2 ^ P.t)) (μ : Fin P.cycPres.rightFields.length)
    (hnz : ∃ x, P.cycPres.rightFields.get μ x ≠ 0) : 2 ∣ P.cycPal.right_grade μ := by
  obtain ⟨ms, hv, hg⟩ := cycRight_word P μ
  have heven : ∀ m ∈ ms, Even m.val := by
    intro m hmem
    by_contra hne
    obtain ⟨x, hx⟩ := hnz
    apply hx
    rw [hv x]
    exact (map_eq_zero_iff P.cyclic.embed P.cyclic.embed.toRingHom.injective).mpr
      (indRightProd_odd hvan hm ms ⟨m, hmem, Nat.not_even_iff_odd.mp hne⟩ x)
  rw [hg]
  exact (Nat.dvd_mod_iff hG).2 (two_dvd_sum_of_even _ ms heven)

/-- Tags congruent to even grades modulo an even order are even, and so is their sum. -/
theorem two_dvd_tagSum {A : Type*} {period order : ℕ} (grade : A → ℕ) (ho : 2 ∣ order)
    (tags : List (A × Fin period)) (hlift : ∀ e ∈ tags, e.2.val ≡ grade e.1 [MOD order])
    (hgrade : ∀ e ∈ tags, 2 ∣ grade e.1) : 2 ∣ (tags.map fun e => e.2.val).sum := by
  apply List.dvd_sum
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  have h2 : e.2.val % 2 = grade e.1 % 2 := (hlift e he).of_dvd ho
  exact Nat.dvd_of_mod_eq_zero (h2.trans (Nat.mod_eq_zero_of_dvd (hgrade e he)))

end Labels

/-! ### Even degrees -/

section Degrees

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {P : PrimaryData F B} {w : PrimCert}

/-- The tag period of the cyclic datum is even. -/
theorem two_dvd_tagPeriod (P : PrimaryData F B) : 2 ∣ P.cyclic.tagPeriod := even_iff_two_dvd.mp P.cyclic.even

/-- **Even degrees on the left shore** (Section 42: all degrees are even): an inner left vertex of a gadget of
the cyclic datum whose marks all have fields not identically zero has even degree, when the modulus of the
grades is even. -/
theorem leftDegree_even (hvan : P.D.HasVanishingOddMoments) (hm : CertMatches w P)
    (hG : 2 ∣ Nat.gcd P.D.gradeOrder (2 ^ P.t)) {k : ℕ} {word : Fin k → Bool}
    (G : CyclicBoundaryGadget P.cycPal P.cyclic.tagPeriod word) (v : Fin G.graph.val.leftVertices)
    (hv : Sum.inl v ∉ Set.range G.ports) (hnz : ∀ e ∈ G.left v, ∃ x, P.cycPres.leftFields.get e.1 x ≠ 0) :
    Even (G.graph.val.leftDegree v) := by
  have ho : 2 ∣ P.cycPal.leftOrder := by rw [cycLeft_order]; exact hG
  have hsum := two_dvd_tagSum P.cycPal.left_grade ho (G.left v) (fun e he => G.leftLift v e he)
    (fun e he => cycLeft_grade_even hvan hm hG e.1 (hnz e he))
  have h2 : ((G.left v).map fun e => e.2.val).sum % 2 = G.graph.val.leftDegree v % 2 :=
    (G.leftClosed v hv).of_dvd (two_dvd_tagPeriod P)
  rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, ← h2]
  exact Nat.mod_eq_zero_of_dvd hsum

/-- **Even degrees on the right shore.** -/
theorem rightDegree_even (hvan : P.D.HasVanishingOddMoments) (hm : CertMatches w P)
    (hG : 2 ∣ Nat.gcd P.D.gradeOrder (2 ^ P.t)) {k : ℕ} {word : Fin k → Bool}
    (G : CyclicBoundaryGadget P.cycPal P.cyclic.tagPeriod word) (v : Fin G.graph.val.rightVertices)
    (hv : Sum.inr v ∉ Set.range G.ports) (hnz : ∀ e ∈ G.right v, ∃ x, P.cycPres.rightFields.get e.1 x ≠ 0) :
    Even (G.graph.val.rightDegree v) := by
  have ho : 2 ∣ P.cycPal.rightOrder := by rw [cycRight_order]; exact hG
  have hsum := two_dvd_tagSum P.cycPal.right_grade ho (G.right v) (fun e he => G.rightLift v e he)
    (fun e he => cycRight_grade_even hvan hm hG e.1 (hnz e he))
  have h2 : ((G.right v).map fun e => e.2.val).sum % 2 = G.graph.val.rightDegree v % 2 :=
    (G.rightClosed v hv).of_dvd (two_dvd_tagPeriod P)
  rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, ← h2]
  exact Nat.mod_eq_zero_of_dvd hsum

/-- **A bare port of terminal tag zero has even degree**: its degree is `0` modulo the tag period. -/
theorem portDegree_even {k : ℕ} {word : Fin k → Bool} (G : CyclicBoundaryGadget P.cycPal P.cyclic.tagPeriod word)
    (i : Fin k) {v : Fin G.graph.val.leftVertices} (hp : G.ports i = Sum.inl v) (hbare : G.left v = [])
    (hterm : G.terminalTag P.cyclic.tag_period_positive i = ⟨0, P.cyclic.tag_period_positive⟩) :
    Even (G.graph.val.leftDegree v) := by
  have h := congrArg Fin.val hterm
  simp only [CyclicBoundaryGadget.terminalTag, hp, Sum.elim_inl, hbare, List.map_nil, List.sum_nil,
    Nat.zero_mod, Nat.sub_zero, TwinPhaseCompletionData.boundaryVertexDegree] at h
  have hdvd : P.cyclic.tagPeriod ∣ G.graph.val.leftDegree v := by
    rw [Nat.add_mod_right] at h
    exact Nat.dvd_of_mod_eq_zero h
  exact even_iff_two_dvd.mpr ((two_dvd_tagPeriod P).trans hdvd)

end Degrees

end SymPlGH.Decision.Even.Open

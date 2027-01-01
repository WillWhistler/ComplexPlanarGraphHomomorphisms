module

public import SymPlGH.Algebra.Super.Split

/-!
# The conditional expectation onto the graded commutant of a graded-simple subalgebra

Lemma 15.21 (the averaging onto the graded commutant, and the separability tensor acting by the scalar
trace projection).

For a graded-simple graded `*`-subalgebra `A ⊆ End(ℂ^n)` with a homogeneous trace-orthonormal
basis `v` (`HomBasis`, which exists: `exists_homBasis`), the rescaled averaging
`E_A(x) = (n / dim A) ∑_i v_i θ_i(x) v_iᴴ` (`HomBasis.cexp`) is the trace-preserving conditional
expectation onto the graded commutant `A'`:
* it lands in `A'` and fixes `A'` (`cexp_mem`, `cexp_fix`), and is `A'`-bimodular
  (`cexp_mul_left`, `cexp_mul_right`);
* on `A` it is the normalised trace, `E_A(y) = (Tr y / n) 1` (`cexp_of_mem`);
* it preserves the trace, the adjoint and the parity, and is self-adjoint for the trace form
  (`trace_cexp`, `cexp_conjTranspose`, `cexp_isHom`, `trace_cexp_mul`);
* it is positive on even positive elements (`cexp_posSemidef`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- **A homogeneous trace-orthonormal basis** of a graded `*`-subalgebra. -/
structure HomBasis (A : GradedStarSub par) where
  k : ℕ
  v : Fin k → Matrix n n ℂ
  pv : Fin k → ZMod 2
  mem : ∀ i, v i ∈ A.carrier
  hom : ∀ i, IsHom par (pv i) (v i)
  orth : ∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0
  span : Submodule.span ℂ (Set.range v) = Subalgebra.toSubmodule A.carrier

/-- Every graded `*`-subalgebra has a homogeneous trace-orthonormal basis. -/
theorem exists_homBasis (A : GradedStarSub par) : Nonempty (HomBasis A) := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule A.carrier)
  have memSpan : ∀ x ∈ A.carrier, x ∈ Submodule.span ℂ (S : Set (Matrix n n ℂ)) := fun x hx => by
    rw [hS]; exact hx
  have sA : ∀ y ∈ (S : Set (Matrix n n ℂ)), y ∈ A.carrier := fun y hy => by
    have := Submodule.subset_span (R := ℂ) hy
    rw [hS] at this; exact this
  obtain ⟨k0, B0, B0orth, B0span, -⟩ := exists_orthonormal_matrices GoodField.top
    (evenPart par '' (S : Set (Matrix n n ℂ))) (S.finite_toSet.image _)
    (fun _ _ _ _ => Subfield.mem_top _)
  obtain ⟨k1, B1, B1orth, B1span, -⟩ := exists_orthonormal_matrices GoodField.top
    (oddPart par '' (S : Set (Matrix n n ℂ))) (S.finite_toSet.image _)
    (fun _ _ _ _ => Subfield.mem_top _)
  have spanP : ∀ (e : ZMod 2) (P : Matrix n n ℂ → Matrix n n ℂ),
      (∀ y ∈ (S : Set (Matrix n n ℂ)), P y ∈ A.carrier) →
      (∀ y, IsHom par e (P y)) →
      ∀ x ∈ Submodule.span ℂ (P '' (S : Set (Matrix n n ℂ))), x ∈ A.carrier ∧ IsHom par e x := by
    intro e P hPA hPe x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact ⟨hPA y hy, hPe y⟩
    | zero => exact ⟨A.carrier.zero_mem, isHom_zero e⟩
    | add x y _ _ hx hy => exact ⟨A.carrier.add_mem hx.1 hy.1, hx.2.add hy.2⟩
    | smul c x _ hx => exact ⟨A.carrier.smul_mem hx.1 c, hx.2.smul c⟩
  have B0p : ∀ i, B0 i ∈ A.carrier ∧ IsHom par 0 (B0 i) := fun i =>
    spanP 0 (evenPart par) (fun y hy => evenPart_mem (sA y hy)) (fun y => isHom_evenPart y) _
      (B0span ▸ Submodule.subset_span ⟨i, rfl⟩)
  have B1p : ∀ i, B1 i ∈ A.carrier ∧ IsHom par 1 (B1 i) := fun i =>
    spanP 1 (oddPart par) (fun y hy => oddPart_mem (sA y hy)) (fun y => isHom_oddPart y) _
      (B1span ▸ Submodule.subset_span ⟨i, rfl⟩)
  let v : Fin k0 ⊕ Fin k1 → Matrix n n ℂ := Sum.elim B0 B1
  let pv : Fin k0 ⊕ Fin k1 → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have hv : ∀ i, v i ∈ A.carrier := by
    rintro (i | i)
    exacts [(B0p i).1, (B1p i).1]
  have hpv : ∀ i, IsHom par (pv i) (v i) := by
    rintro (i | i)
    exacts [(B0p i).2, (B1p i).2]
  have orth : ∀ i j, ((v i)ᴴ * v j).trace = if i = j then 1 else 0 := by
    rintro (i | i) (j | j)
    · simp only [v, Sum.elim_inl, B0orth, Sum.inl.injEq]
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact trace_eq_zero_of_odd (by simpa using (B0p i).2.conjTranspose.mul (B1p j).2)
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact trace_eq_zero_of_odd (by simpa using (B1p i).2.conjTranspose.mul (B0p j).2)
    · simp only [v, Sum.elim_inr, B1orth, Sum.inr.injEq]
  have span : Submodule.span ℂ (Set.range v) = Subalgebra.toSubmodule A.carrier := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hv i
    · intro x hx
      have hxs := memSpan x hx
      have e0 : evenPart par x ∈ Submodule.span ℂ (Set.range v) := by
        have : evenPart par x ∈ Submodule.span ℂ (evenPart par '' (S : Set (Matrix n n ℂ))) := by
          clear hx
          induction hxs using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
          | zero => rw [evenPart_zero']; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [evenPart_add]; exact Submodule.add_mem _ hx hy
          | smul c x _ hx => rw [evenPart_smul]; exact Submodule.smul_mem _ c hx
        rw [← B0span] at this
        exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) this
      have e1 : oddPart par x ∈ Submodule.span ℂ (Set.range v) := by
        have : oddPart par x ∈ Submodule.span ℂ (oddPart par '' (S : Set (Matrix n n ℂ))) := by
          clear hx e0
          induction hxs using Submodule.span_induction with
          | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
          | zero => rw [oddPart_zero']; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [oddPart_add]; exact Submodule.add_mem _ hx hy
          | smul c x _ hx => rw [oddPart_smul]; exact Submodule.smul_mem _ c hx
        rw [← B1span] at this
        exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩) this
      rw [← evenPart_add_oddPart (par := par) x]
      exact Submodule.add_mem _ e0 e1
  let e := finSumFinEquiv (m := k0) (n := k1)
  refine ⟨⟨k0 + k1, fun i => v (e.symm i), fun i => pv (e.symm i), fun i => hv _, fun i => hpv _,
    fun i j => ?_, ?_⟩⟩
  · rw [orth]
    exact if_congr e.symm.apply_eq_iff_eq rfl rfl
  · rw [← span]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨e i, by simp only [Equiv.symm_apply_apply]⟩

/-! ### Twists -/

/-- The parity twist commutes with the conjugate transpose. -/
theorem twist_conjTranspose (p : ZMod 2) (x : Matrix n n ℂ) :
    (twist par p x)ᴴ = twist par p xᴴ := by
  unfold twist; split_ifs
  · rfl
  · rw [conjTranspose_mul, conjTranspose_mul, gradingOp_herm, Matrix.mul_assoc]

/-- The parity twist can be moved across a trace pairing. -/
theorem trace_mul_twist (p : ZMod 2) (a x : Matrix n n ℂ) :
    (a * twist par p x).trace = (twist par p a * x).trace := by
  unfold twist; split_ifs
  · rfl
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, trace_mul_comm]

namespace HomBasis

variable {A : GradedStarSub par} (b : HomBasis A)

/-- `v_i θ_i(w) = w v_i` for `w` in the graded commutant. -/
theorem mul_twist_comm {w : Matrix n n ℂ} (hw : w ∈ gradedCommutant par A.carrier) (i : Fin b.k) :
    b.v i * twist par (b.pv i) w = w * b.v i := by
  have h := twist_comm A b.v b.pv b.hom b.mem (gC_star hw) i
  have := congrArg conjTranspose h
  simpa [conjTranspose_mul, twist_conjTranspose] using this

/-- The rescaled averaging: the conditional expectation onto the graded commutant. -/
def cexp : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ((Fintype.card n : ℂ) / b.k) • avgL par b.v b.pv

/-- The conditional expectation onto the graded commutant is `card n / k` times the sum over the
    basis of `v i * twist (pv i) x * (v i)ᴴ`. -/
theorem cexp_apply (x : Matrix n n ℂ) :
    b.cexp x = ((Fintype.card n : ℂ) / b.k) • ∑ i, b.v i * twist par (b.pv i) x * (b.v i)ᴴ := rfl

/-- The conditional expectation lands in the graded commutant. -/
theorem cexp_mem (x : Matrix n n ℂ) : b.cexp x ∈ gradedCommutant par A.carrier :=
  gC_smul (avgL_mem A b.v b.pv b.mem b.hom b.orth b.span x) _

/-- The conditional expectation onto the graded commutant is right linear over the graded
    commutant: `E(y w) = E(y) w` for `w` in the graded commutant. -/
theorem cexp_mul_right (y : Matrix n n ℂ) {w : Matrix n n ℂ}
    (hw : w ∈ gradedCommutant par A.carrier) : b.cexp (y * w) = b.cexp y * w := by
  change ((Fintype.card n : ℂ) / b.k) • avgL par b.v b.pv (y * w) =
    (((Fintype.card n : ℂ) / b.k) • avgL par b.v b.pv y) * w
  rw [avgL_mul_right A b.v b.pv b.mem b.hom y hw, Matrix.smul_mul]

/-- The conditional expectation is a left module map over the graded commutant. -/
theorem cexp_mul_left (y : Matrix n n ℂ) {w : Matrix n n ℂ}
    (hw : w ∈ gradedCommutant par A.carrier) : b.cexp (w * y) = w * b.cexp y := by
  rw [cexp_apply, cexp_apply, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twist_mul, ← Matrix.mul_assoc, b.mul_twist_comm hw i]
  simp only [Matrix.mul_assoc]

/-- The conditional expectation commutes with the conjugate transpose. -/
theorem cexp_conjTranspose (x : Matrix n n ℂ) : (b.cexp x)ᴴ = b.cexp xᴴ := by
  rw [cexp_apply, cexp_apply, conjTranspose_smul, conjTranspose_sum]
  have hc : star ((Fintype.card n : ℂ) / b.k) = (Fintype.card n : ℂ) / b.k := by
    simp [div_eq_mul_inv]
  rw [hc]
  refine congrArg (fun s : Matrix n n ℂ => ((Fintype.card n : ℂ) / b.k) • s) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, twist_conjTranspose,
    Matrix.mul_assoc]

/-- The conditional expectation onto the graded commutant preserves homogeneity and degree. -/
theorem cexp_isHom {q : ZMod 2} {x : Matrix n n ℂ} (hx : IsHom par q x) : IsHom par q (b.cexp x) :=
  (avgL_isHom b.v b.pv b.hom hx).smul _

variable {b}

omit [DecidableEq n] in
/-- The cardinality of a nonempty index type is nonzero as a complex number. -/
theorem card_ne_zero' (a0 : n) : (Fintype.card n : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos_iff.2 ⟨a0⟩).ne'

/-- The size of a homogeneous basis is nonzero as a complex number. -/
theorem k_ne_zero (b : HomBasis A) (a0 : n) : (b.k : ℂ) ≠ 0 := by
  intro hk
  have hk' : b.k = 0 := by exact_mod_cast hk
  have := sum_trace_smul_star A b.v b.mem b.orth b.span
  have one_ne : (1 : Matrix n n ℂ) ≠ 0 := fun h => by
    have := congrFun (congrFun h a0) a0; simp at this
  apply one_ne
  rw [← this]
  have : IsEmpty (Fin b.k) := by rw [hk']; infer_instance
  exact Finset.sum_of_isEmpty _

section Simple

variable (hA : GradedSimple A) (a0 : n)
include hA a0

/-- On `A` the expectation is the normalised trace. -/
theorem cexp_of_mem {y : Matrix n n ℂ} (hy : y ∈ A.carrier) :
    b.cexp y = (y.trace / Fintype.card n) • 1 := by
  change ((Fintype.card n : ℂ) / b.k) • avgL par b.v b.pv y = _
  rw [avg_of_mem A b.v b.pv b.mem b.hom b.orth b.span hA a0 hy, smul_smul]
  congr 1
  have hn := card_ne_zero' a0
  have hk := k_ne_zero b a0
  rw [Fintype.card_fin]
  field_simp

/-- The commutant expectation fixes the identity. -/
theorem cexp_one : b.cexp 1 = 1 := by
  rw [cexp_of_mem hA a0 A.carrier.one_mem, trace_one, div_self (card_ne_zero' a0),
    one_smul]

/-- The conditional expectation fixes the graded commutant. -/
theorem cexp_fix {w : Matrix n n ℂ} (hw : w ∈ gradedCommutant par A.carrier) : b.cexp w = w := by
  have := b.cexp_mul_right 1 hw
  rwa [Matrix.one_mul, cexp_one hA a0, Matrix.one_mul] at this

/-- The conditional expectation preserves the trace. -/
theorem trace_cexp (x : Matrix n n ℂ) : (b.cexp x).trace = x.trace := by
  rw [cexp_apply, trace_smul, trace_sum]
  have e : ∀ i, (b.v i * twist par (b.pv i) x * (b.v i)ᴴ).trace = ((b.v i)ᴴ * b.v i * x).trace := by
    intro i
    rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_twist]
    have hev : IsHom par 0 ((b.v i)ᴴ * b.v i) := by
      have := (b.hom i).conjTranspose.mul (b.hom i)
      rwa [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul] at this
    rw [twist_of_isHom hev, zero_mul, sgn_zero, one_smul]
  simp only [e]
  rw [← trace_sum, ← Finset.sum_mul,
    sum_star_mul_self A b.v b.pv b.mem b.hom b.orth b.span hA (card_ne_zero' a0),
    Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, smul_eq_mul, Fintype.card_fin,
    ← mul_assoc]
  have hn := card_ne_zero' a0
  have hk := k_ne_zero b a0
  field_simp

/-- The expectation is self-adjoint for the trace form. -/
theorem trace_cexp_mul (x y : Matrix n n ℂ) : ((b.cexp x)ᴴ * y).trace = (xᴴ * b.cexp y).trace := by
  rw [b.cexp_conjTranspose, ← trace_cexp hA a0 (b.cexp xᴴ * y), b.cexp_mul_left y (b.cexp_mem _),
    ← trace_cexp hA a0 (xᴴ * b.cexp y), b.cexp_mul_right _ (b.cexp_mem _)]

end Simple

/-- The conditional expectation of an even positive semidefinite matrix is positive semidefinite. -/
theorem cexp_posSemidef {x : Matrix n n ℂ} (hx : x.PosSemidef) (he : IsHom par 0 x) :
    (b.cexp x).PosSemidef := by
  rw [cexp_apply]
  have hs : ∀ i, b.v i * twist par (b.pv i) x * (b.v i)ᴴ = b.v i * x * (b.v i)ᴴ := fun i => by
    rw [twist_of_isHom he, zero_mul, sgn_zero, one_smul]
  simp only [hs]
  have hsum : (∑ i, b.v i * x * (b.v i)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => hx.mul_mul_conjTranspose_same (b.v i)
  have hnn : (0 : ℂ) ≤ (Fintype.card n : ℂ) / b.k := by
    apply div_nonneg <;> exact_mod_cast Nat.zero_le _
  exact hsum.smul hnn

end HomBasis

end SymPlGH.Algebra.Super

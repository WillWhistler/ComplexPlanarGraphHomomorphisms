module

public import Mathlib

@[expose] public section

attribute [local simp] Function.swap

/-!
# The representation step (Section 14.6, Step 4, `A conjugation')

A star-algebra map `Φ : S → M_ι(ℂ)` from a star subalgebra `S` of the matrices which preserves the trace is
a unitary conjugation, `Φ(X) = W X W^*` (`unitary_implementation`).

The proof builds the conjugating unitary from intertwiners `Φ(a) X = X a`:

* `exists_frame`: a trace-orthonormal frame `β_k` of `S`, `x = ∑_k tr(β_k^* x) β_k`;
* `casimir`: for such a frame, `∑_k Φ(a β_k) Y β_k^* = ∑_k Φ(β_k) Y β_k^* a`, so every
  `T(Y) = ∑_k Φ(β_k) Y β_k^*` is an intertwiner;
* `exists_inter_complement`: for a partial isometry intertwiner `V` with `V^*V ≠ 1`, the traces of `S` on
  the complements of `V^*V` and `VV^*` agree, and some compression `(1 - VV^*) T(Y) (1 - V^*V)` is nonzero;
* `exists_eigenprojection`, `exists_larger`: an eigenprojection of `X^*X` turns that intertwiner into a
  partial isometry, which enlarges `V`;
* `exists_unitary_inter`: iterating, a unitary intertwiner.

The same frame gives the trace-orthogonal projection `expect` onto `S`, which commutes with left
multiplication by `S`; its blocks lie in the commutant of `S`, and this gives the double commutant
(`mem_of_commute_commutant`): a matrix commuting with the commutant of `S` lies in `S`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsRepresentation

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The entries of a matrix as a vector of the Euclidean space on `ι × ι`. -/
def matrixFlat : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun x := WithLp.toLp 2 fun p => x p.1 p.2
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp

theorem matrixFlat_injective : Function.Injective (matrixFlat (ι := ι)) := by
  intro x y h
  ext i j
  have := congrArg (fun v : EuclideanSpace ℂ (ι × ι) => v (i, j)) h
  simpa [matrixFlat] using this

theorem inner_matrixFlat (x y : Matrix ι ι ℂ) : inner ℂ (matrixFlat x) (matrixFlat y) = trace (xᴴ * y) := by
  rw [matrixFlat, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Fintype.sum_prod_type, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [conjTranspose_apply, mul_comm]

/-- **A trace-orthonormal frame of a subalgebra**: a finite family `β_k` in `S` with
`x = ∑_k tr(β_k^* x) β_k` for every `x ∈ S`. -/
theorem exists_frame (S : StarSubalgebra ℂ (Matrix ι ι ℂ)) :
    ∃ (K : Type) (_ : Fintype K) (β : K → S),
      ∀ x : S, ∑ k, trace ((β k : Matrix ι ι ℂ)ᴴ * (x : Matrix ι ι ℂ)) • β k = x := by
  let S' : Submodule ℂ (Matrix ι ι ℂ) := Subalgebra.toSubmodule S.toSubalgebra
  let V : Submodule ℂ (EuclideanSpace ℂ (ι × ι)) := S'.map matrixFlat
  let b := stdOrthonormalBasis ℂ V
  have hmem : ∀ k, ∃ m : Matrix ι ι ℂ, m ∈ S ∧ matrixFlat m = (b k : EuclideanSpace ℂ (ι × ι)) := by
    intro k
    obtain ⟨m, hm, e⟩ := Submodule.mem_map.mp (b k).2
    exact ⟨m, hm, e⟩
  choose m hmS hm using hmem
  refine ⟨Fin (Module.finrank ℂ V), inferInstance, fun k => ⟨m k, hmS k⟩, fun x => ?_⟩
  apply Subtype.ext
  apply matrixFlat_injective
  have hx : matrixFlat (x : Matrix ι ι ℂ) ∈ V := Submodule.mem_map_of_mem (p := S') x.2
  have key := congrArg (fun v : V => (v : EuclideanSpace ℂ (ι × ι))) (b.sum_repr' ⟨_, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at key
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  simp only [SetLike.val_smul, map_smul, hm, ← inner_matrixFlat]
  exact key


section Intertwiners

variable (S : StarSubalgebra ℂ (Matrix ι ι ℂ)) (Φ : S →⋆ₐ[ℂ] Matrix ι ι ℂ)

/-- `X` intertwines the inclusion of `S` with `Φ`: `Φ(a) X = X a`. -/
def Inter (X : Matrix ι ι ℂ) : Prop := ∀ a : S, Φ a * X = X * (a : Matrix ι ι ℂ)

variable {S Φ}

theorem Inter.adj {X : Matrix ι ι ℂ} (h : Inter S Φ X) (a : S) : Xᴴ * Φ a = (a : Matrix ι ι ℂ) * Xᴴ := by
  have := congrArg conjTranspose (h (star a))
  simp only [conjTranspose_mul, map_star, StarMemClass.coe_star, star_eq_conjTranspose,
    conjTranspose_conjTranspose] at this
  exact this

theorem Inter.commute {X : Matrix ι ι ℂ} (h : Inter S Φ X) (a : S) :
    Xᴴ * X * (a : Matrix ι ι ℂ) = (a : Matrix ι ι ℂ) * (Xᴴ * X) := by
  rw [Matrix.mul_assoc, ← h a, ← Matrix.mul_assoc, h.adj a, Matrix.mul_assoc]

/-- **The Casimir identity** for a trace-orthonormal frame of `S`. -/
theorem casimir {K : Type} [Fintype K] (β : K → S)
    (hβ : ∀ x : S, ∑ k, trace ((β k : Matrix ι ι ℂ)ᴴ * (x : Matrix ι ι ℂ)) • β k = x)
    (a : S) (Y : Matrix ι ι ℂ) :
    ∑ k, Φ (a * β k) * Y * (β k : Matrix ι ι ℂ)ᴴ = ∑ k, Φ (β k) * Y * ((β k : Matrix ι ι ℂ)ᴴ * (a : Matrix ι ι ℂ)) := by
  have h1 : ∀ k, Φ (a * β k) = ∑ j, trace ((β j : Matrix ι ι ℂ)ᴴ * ((a * β k : S) : Matrix ι ι ℂ)) • Φ (β j) := by
    intro k
    conv_lhs => rw [← hβ (a * β k)]
    simp only [map_sum, map_smul]
  have h2 : ∀ k, (β k : Matrix ι ι ℂ)ᴴ * (a : Matrix ι ι ℂ) =
      ∑ j, trace ((β k : Matrix ι ι ℂ)ᴴ * ((a * β j : S) : Matrix ι ι ℂ)) • (β j : Matrix ι ι ℂ)ᴴ := by
    intro k
    have e := congrArg (fun z : S => (z : Matrix ι ι ℂ)ᴴ) (hβ (star a * β k))
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, conjTranspose_sum, conjTranspose_smul,
      MulMemClass.coe_mul, StarMemClass.coe_star, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose] at e
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← trace_conjTranspose]
    simp only [MulMemClass.coe_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [h1, h2, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  exact Finset.sum_comm

end Intertwiners


/-- **An eigenprojection of a positive matrix**: a nonzero positive semidefinite `H` has a nonzero
orthogonal projection `E` with `H E = E H = λ E` for some `λ > 0`, commuting with every matrix that
commutes with `H`. -/
theorem exists_eigenprojection {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (h0 : H ≠ 0) :
    ∃ (E : Matrix ι ι ℂ) (l : ℝ), 0 < l ∧ Eᴴ = E ∧ E * E = E ∧ E ≠ 0 ∧ H * E = (l : ℂ) • E ∧
      E * H = (l : ℂ) • E ∧ ∀ a : Matrix ι ι ℂ, a * H = H * a → a * E = E * a := by
  have hA := hH.isHermitian
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  set d := hA.eigenvalues
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hUU' : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hspec : H = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  obtain ⟨i0, hi0⟩ : ∃ i0, d i0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h0
    rw [hspec]
    have : diagonal (fun i => (d i : ℂ)) = 0 := by
      ext i j; simp [diagonal_apply, hc]
    rw [this]; simp
  set l := d i0
  have hl : 0 < l := lt_of_le_of_ne (hH.eigenvalues_nonneg i0) (Ne.symm hi0)
  let D' : Matrix ι ι ℂ := diagonal fun i => if d i = l then 1 else 0
  refine ⟨U * D' * Uᴴ, l, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [D', conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j; simp [diagonal_apply]
  · calc U * D' * Uᴴ * (U * D' * Uᴴ) = U * D' * (Uᴴ * U) * D' * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D' * D') * Uᴴ := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * D' * Uᴴ := by
        congr 2; simp only [D', diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  · intro hE
    have : Uᴴ * (U * D' * Uᴴ) * U = D' := by
      calc Uᴴ * (U * D' * Uᴴ) * U = (Uᴴ * U) * D' * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = D' := by rw [hUU]; simp
    rw [hE] at this
    have h1 := congrFun (congrFun this i0) i0
    simp [D', l] at h1
  · rw [hspec]
    calc U * diagonal (fun i => (d i : ℂ)) * Uᴴ * (U * D' * Uᴴ)
        = U * (diagonal (fun i => (d i : ℂ)) * (Uᴴ * U) * D') * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * ((l : ℂ) • D') * Uᴴ := by
        rw [hUU, Matrix.mul_one]; congr 2
        ext i j; simp only [D', diagonal_mul_diagonal, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; by_cases hd : d i = l <;> simp [hd]
        · simp [hij]
      _ = (l : ℂ) • (U * D' * Uᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
  · rw [hspec]
    calc U * D' * Uᴴ * (U * diagonal (fun i => (d i : ℂ)) * Uᴴ)
        = U * (D' * (Uᴴ * U) * diagonal (fun i => (d i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * ((l : ℂ) • D') * Uᴴ := by
        rw [hUU, Matrix.mul_one]; congr 2
        ext i j; simp only [D', diagonal_mul_diagonal, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; by_cases hd : d i = l <;> simp [hd]
        · simp [hij]
      _ = (l : ℂ) • (U * D' * Uᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
  · intro a ha
    set a' := Uᴴ * a * U
    have ha' : a = U * a' * Uᴴ := by
      simp only [a', ← Matrix.mul_assoc, hUU', Matrix.one_mul]; rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
    have hc : a' * diagonal (fun i => (d i : ℂ)) = diagonal (fun i => (d i : ℂ)) * a' := by
      have := congrArg (fun z => Uᴴ * z * U) ha
      rw [hspec] at this
      calc a' * diagonal (fun i => (d i : ℂ)) = Uᴴ * (a * (U * diagonal (fun i => (d i : ℂ)) * Uᴴ)) * U := by
            simp only [a', Matrix.mul_assoc, hUU, Matrix.mul_one]
        _ = Uᴴ * (U * diagonal (fun i => (d i : ℂ)) * Uᴴ * a) * U := this
        _ = diagonal (fun i => (d i : ℂ)) * a' := by
            simp only [a', ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have hc' : a' * D' = D' * a' := by
      ext i j
      have := congrFun (congrFun hc i) j
      simp only [mul_diagonal, diagonal_mul] at this
      simp only [D', mul_diagonal, diagonal_mul]
      by_cases hz : a' i j = 0
      · simp [hz]
      · have hdij : d i = d j := by
          have : a' i j * ((d j : ℂ) - d i) = 0 := by rw [mul_sub]; rw [this]; ring
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h hz
          · exact_mod_cast (sub_eq_zero.mp h).symm
        simp [hdij]
    rw [ha']
    calc U * a' * Uᴴ * (U * D' * Uᴴ) = U * (a' * D') * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      _ = U * (D' * a') * Uᴴ := by rw [hc']
      _ = U * D' * Uᴴ * (U * a' * Uᴴ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]


theorem sum_single_entry (A B : Matrix ι ι ℂ) :
    ∑ p, ∑ q, (A * single p q (1 : ℂ) * B : Matrix ι ι ℂ) p q = trace A * trace B := by
  have : ∀ p q, (A * single p q (1 : ℂ) * B : Matrix ι ι ℂ) p q = A p p * B q q := by
    intro p q
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  simp only [this, trace, diag_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

section Step

variable {S : StarSubalgebra ℂ (Matrix ι ι ℂ)} {Φ : S →⋆ₐ[ℂ] Matrix ι ι ℂ}

/-- A partial isometry intertwining the inclusion of `S` with `Φ`. -/
structure InterIso (S : StarSubalgebra ℂ (Matrix ι ι ℂ)) (Φ : S →⋆ₐ[ℂ] Matrix ι ι ℂ) (V : Matrix ι ι ℂ) :
    Prop where
  pi : V * Vᴴ * V = V
  inter : Inter S Φ V

theorem InterIso.pi' {V : Matrix ι ι ℂ} (h : InterIso S Φ V) : Vᴴ * V * Vᴴ = Vᴴ := by
  have := congrArg conjTranspose h.pi
  simpa [conjTranspose_mul, Matrix.mul_assoc] using this

theorem InterIso.idemP {V : Matrix ι ι ℂ} (h : InterIso S Φ V) : Vᴴ * V * (Vᴴ * V) = Vᴴ * V := by
  rw [← Matrix.mul_assoc, h.pi']

theorem InterIso.idemQ {V : Matrix ι ι ℂ} (h : InterIso S Φ V) : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
  rw [← Matrix.mul_assoc, h.pi]

theorem InterIso.trace_eq {V : Matrix ι ι ℂ} (h : InterIso S Φ V) (x : S) :
    trace (V * Vᴴ * Φ x) = trace (Vᴴ * V * (x : Matrix ι ι ℂ)) := by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h.inter x, ← Matrix.mul_assoc]

theorem InterIso.commQ {V : Matrix ι ι ℂ} (h : InterIso S Φ V) (a : S) :
    V * Vᴴ * Φ a = Φ a * (V * Vᴴ) := by
  rw [Matrix.mul_assoc, h.inter.adj a, ← Matrix.mul_assoc, ← h.inter a, Matrix.mul_assoc]

theorem exists_inter_complement (htr : ∀ X : S, trace (Φ X) = trace (X : Matrix ι ι ℂ))
    {V : Matrix ι ι ℂ} (hV : InterIso S Φ V) (hP : Vᴴ * V ≠ 1) :
    ∃ X : Matrix ι ι ℂ, Inter S Φ X ∧ X ≠ 0 ∧ (1 - V * Vᴴ) * X = X ∧ X * (1 - Vᴴ * V) = X := by
  obtain ⟨K, _, β, hβ⟩ := exists_frame S
  set P' : Matrix ι ι ℂ := 1 - Vᴴ * V with hP'
  set Q' : Matrix ι ι ℂ := 1 - V * Vᴴ with hQ'
  have P'P' : P' * P' = P' := by
    simp only [P', Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hV.idemP, sub_self, sub_zero]
  have Q'Q' : Q' * Q' = Q' := by
    simp only [Q', Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hV.idemQ, sub_self, sub_zero]
  have P'h : P'ᴴ = P' := by simp [P']
  have P'c : ∀ a : S, P' * (a : Matrix ι ι ℂ) = (a : Matrix ι ι ℂ) * P' := by
    intro a; simp only [P', Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hV.inter.commute a]
  have Q'c : ∀ a : S, Q' * Φ a = Φ a * Q' := by
    intro a; simp only [Q', Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hV.commQ a]
  let T : Matrix ι ι ℂ → Matrix ι ι ℂ := fun Y => ∑ k, Φ (β k) * Y * (β k : Matrix ι ι ℂ)ᴴ
  have Tint : ∀ Y, Inter S Φ (T Y) := by
    intro Y a
    have := casimir (Φ := Φ) β hβ a Y
    simp only [map_mul] at this
    simp only [T, Matrix.mul_sum, Matrix.sum_mul, ← Matrix.mul_assoc] at this ⊢
    simpa only [Matrix.mul_assoc] using this
  have key : ∃ Y, Q' * T Y * P' ≠ 0 := by
    by_contra hc
    push Not at hc
    have hsum := sum_single_entry (ι := ι)
    have e : ∑ k, trace (Q' * Φ (β k)) * trace ((β k : Matrix ι ι ℂ)ᴴ * P') = 0 := by
      have : ∀ p q, Q' * T (single p q 1) * P' =
          ∑ k, Q' * Φ (β k) * single p q (1 : ℂ) * ((β k : Matrix ι ι ℂ)ᴴ * P') := by
        intro p q
        simp only [T, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      have h0 : ∑ p, ∑ q, (Q' * T (single p q 1) * P' : Matrix ι ι ℂ) p q = 0 := by simp [hc]
      rw [← h0]
      simp only [this, Matrix.sum_apply]
      rw [← Finset.sum_congr rfl fun k _ => sum_single_entry (Q' * Φ (β k)) ((β k : Matrix ι ι ℂ)ᴴ * P')]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    have tQ : ∀ x : S, trace (Q' * Φ x) = trace (P' * (x : Matrix ι ι ℂ)) := by
      intro x
      simp only [Q', P', Matrix.sub_mul, Matrix.one_mul, trace_sub, htr, hV.trace_eq]
    have tP : ∀ k, trace ((β k : Matrix ι ι ℂ)ᴴ * P') = star (trace (P' * (β k : Matrix ι ι ℂ))) := by
      intro k
      rw [← trace_conjTranspose, conjTranspose_mul, P'h]
    simp only [tQ, tP] at e
    have e2 : ∀ k, trace (P' * (β k : Matrix ι ι ℂ)) = 0 := by
      have e' : ((∑ k, Complex.normSq (trace (P' * (β k : Matrix ι ι ℂ))) : ℝ) : ℂ) = 0 := by
        rw [← e, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.mul_conj]; rfl
      rw [Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)] at e'
      intro k
      exact Complex.normSq_eq_zero.mp (e' k (Finset.mem_univ _))
    have h1 : trace P' = 0 := by
      have := congrArg (fun z : S => trace (P' * (z : Matrix ι ι ℂ))) (hβ 1)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.mul_sum, Matrix.mul_smul,
        trace_sum, trace_smul, e2, smul_zero, Finset.sum_const_zero, OneMemClass.coe_one,
        Matrix.mul_one] at this
      exact this.symm
    have h2 : P' = 0 := by
      rw [← P'P'] at h1
      conv at h1 => lhs; arg 1; arg 1; rw [← P'h]
      exact trace_conjTranspose_mul_self_eq_zero_iff.mp h1
    apply hP
    have : Vᴴ * V = 1 - P' := by simp [P']
    rw [this, h2, sub_zero]
  obtain ⟨Y, hY⟩ := key
  refine ⟨Q' * T Y * P', ?_, hY, ?_, ?_⟩
  · intro a
    calc Φ a * (Q' * T Y * P') = Q' * (Φ a * T Y) * P' := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Q'c a, Matrix.mul_assoc Q']
      _ = Q' * T Y * P' * (a : Matrix ι ι ℂ) := by
          rw [Tint Y a, Matrix.mul_assoc, Matrix.mul_assoc, ← P'c a]; simp only [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Q'Q']
  · rw [Matrix.mul_assoc, P'P']


/-- The range of a matrix acting on column vectors. -/
abbrev rng (M : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) := LinearMap.range (Matrix.toLin' M)

theorem exists_larger (htr : ∀ X : S, trace (Φ X) = trace (X : Matrix ι ι ℂ))
    {V : Matrix ι ι ℂ} (hV : InterIso S Φ V) (hP : Vᴴ * V ≠ 1) :
    ∃ V' : Matrix ι ι ℂ, InterIso S Φ V' ∧ rng (Vᴴ * V) < rng (V'ᴴ * V') := by
  obtain ⟨X, hX, hX0, hQX, hXP⟩ := exists_inter_complement htr hV hP
  set H := Xᴴ * X with hHdef
  have hH0 : H ≠ 0 := by
    intro h; apply hX0
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [← hHdef, h, trace_zero])
  obtain ⟨E, l, hl, Eh, EE, E0, HE, EH, Ec⟩ := exists_eigenprojection (posSemidef_conjTranspose_mul_self X) hH0
  set P := Vᴴ * V with hPdef
  have PP : P * P = P := hV.idemP
  have Ph : Pᴴ = P := by simp [P]
  have XP : X * P = 0 := by
    rw [← hXP, Matrix.mul_assoc, Matrix.sub_mul, PP, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have EP : E * P = 0 := by
    have : (l : ℂ) • (E * P) = 0 := by
      rw [← Matrix.smul_mul, ← EH, Matrix.mul_assoc, Matrix.mul_assoc, XP, Matrix.mul_zero,
        Matrix.mul_zero]
    rcases smul_eq_zero.mp this with h | h
    · exact absurd (Complex.ofReal_eq_zero.mp h) hl.ne'
    · exact h
  have PE : P * E = 0 := by
    have := congrArg conjTranspose EP
    rwa [conjTranspose_mul, Ph, Eh, conjTranspose_zero] at this
  set c : ℂ := (((Real.sqrt l)⁻¹ : ℝ) : ℂ) with hc
  have cc : c * c * (l : ℂ) = 1 := by
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    have h1 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl.le
    have h2 : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hl).ne'
    field_simp
    linarith
  have cstar : star c = c := by rw [hc]; exact Complex.conj_ofReal _
  set U := c • (X * E) with hU
  have UU : Uᴴ * U = E := by
    rw [hU, conjTranspose_smul, conjTranspose_mul, Eh, cstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show E * Xᴴ * (X * E) = E * (H * E) by simp only [H, Matrix.mul_assoc], HE, Matrix.mul_smul, EE,
      smul_smul, cc, one_smul]
  have Q'U : (1 - V * Vᴴ) * U = U := by
    rw [hU, Matrix.mul_smul, ← Matrix.mul_assoc, hQX]
  have VU : Vᴴ * U = 0 := by
    rw [← Q'U, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV.pi', sub_self,
      Matrix.zero_mul]
  have UV : Uᴴ * V = 0 := by
    have := congrArg conjTranspose VU
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have VV' : (V + U)ᴴ * (V + U) = P + E := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, VU, UV, UU]
    simp [P]
  have VE : V * E = 0 := by
    rw [← hV.pi, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V E, ← hPdef, PE,
      Matrix.mul_zero]
  have UP : U * P = 0 := by
    rw [hU, Matrix.smul_mul, Matrix.mul_assoc, EP, Matrix.mul_zero, smul_zero]
  have UE : U * E = U := by
    rw [hU, Matrix.smul_mul, Matrix.mul_assoc, EE]
  have VP : V * P = V := by rw [hPdef, ← Matrix.mul_assoc, hV.pi]
  refine ⟨V + U, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, VV', Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, VP, VE, UP, UE]
    simp
  · intro a
    have hEa : (a : Matrix ι ι ℂ) * E = E * (a : Matrix ι ι ℂ) := Ec _ (hX.commute a).symm
    rw [Matrix.mul_add, Matrix.add_mul, hV.inter a, hU, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, hX a, Matrix.mul_assoc, hEa, Matrix.mul_assoc]
  · rw [VV']
    obtain ⟨v, hv⟩ : ∃ v : ι → ℂ, E *ᵥ v ≠ 0 := by
      by_contra h
      push Not at h
      apply E0
      ext i j
      have := congrFun (h (Pi.single j 1)) i
      simpa [mulVec_single_one] using this
    refine lt_of_le_of_ne ?_ ?_
    · rintro w ⟨u, rfl⟩
      refine ⟨P *ᵥ u, ?_⟩
      simp only [toLin'_apply, mulVec_mulVec, Matrix.add_mul, PP, EP, add_zero]
    · intro heq
      have hw : E *ᵥ v ∈ rng (P + E) := ⟨E *ᵥ v, by
        simp only [toLin'_apply, mulVec_mulVec, Matrix.add_mul, PE, EE, zero_add]⟩
      rw [← heq] at hw
      obtain ⟨u, hu⟩ := hw
      simp only [toLin'_apply] at hu
      apply hv
      have : E *ᵥ (E *ᵥ v) = E *ᵥ v := by rw [mulVec_mulVec, EE]
      rw [← this, ← hu, mulVec_mulVec, EP, zero_mulVec]

theorem exists_unitary_inter (htr : ∀ X : S, trace (Φ X) = trace (X : Matrix ι ι ℂ)) :
    ∃ W : Matrix ι ι ℂ, Wᴴ * W = 1 ∧ Inter S Φ W := by
  have main : ∀ k : ℕ, ∀ V : Matrix ι ι ℂ, InterIso S Φ V →
      Fintype.card ι ≤ Module.finrank ℂ (rng (Vᴴ * V)) + k →
      ∃ W : Matrix ι ι ℂ, Wᴴ * W = 1 ∧ Inter S Φ W := by
    intro k
    induction k with
    | zero =>
      intro V hV hk
      by_cases hP : Vᴴ * V = 1
      · exact ⟨V, hP, hV.inter⟩
      · obtain ⟨V', _, hlt⟩ := exists_larger htr hV hP
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_le (rng (V'ᴴ * V'))
        simp only [Module.finrank_fintype_fun_eq_card] at h2
        omega
    | succ k ih =>
      intro V hV hk
      by_cases hP : Vᴴ * V = 1
      · exact ⟨V, hP, hV.inter⟩
      · obtain ⟨V', hV', hlt⟩ := exists_larger htr hV hP
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        exact ih V' hV' (by omega)
  refine main (Fintype.card ι) 0 ⟨by simp, fun a => by simp⟩ (by omega)

end Step

/-- **The representation step** (Section 14.6, Step 4, `A conjugation'): a trace-preserving injective
star-algebra map from a star subalgebra `S` of the matrices into the matrices is a unitary conjugation,
`Φ(X) = W X W^*`. -/
theorem unitary_implementation (S : StarSubalgebra ℂ (Matrix ι ι ℂ))
    (Φ : S →⋆ₐ[ℂ] Matrix ι ι ℂ) (_inj : Function.Injective Φ)
    (tr : ∀ X : S, trace (Φ X) = trace (X : Matrix ι ι ℂ)) :
    ∃ W : Matrix ι ι ℂ, W * Wᴴ = 1 ∧ ∀ X : S, Φ X = W * X * Wᴴ := by
  obtain ⟨W, hW, hint⟩ := exists_unitary_inter tr
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  refine ⟨W, hW', fun X => ?_⟩
  rw [← hint X, Matrix.mul_assoc, hW', Matrix.mul_one]


/-! ## The double commutant -/

section DoubleCommutant

variable {S : StarSubalgebra ℂ (Matrix ι ι ℂ)} {K : Type} [Fintype K] (β : K → S)

/-- The trace-orthogonal projection onto `S` given by a frame. -/
def expect : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Z := ∑ k, trace ((β k : Matrix ι ι ℂ)ᴴ * Z) • (β k : Matrix ι ι ℂ)
  map_add' Y Z := by simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c Z := by simp only [Matrix.mul_smul, trace_smul, smul_smul, smul_eq_mul, Finset.smul_sum,
    RingHom.id_apply]

theorem expect_apply (Z : Matrix ι ι ℂ) :
    expect β Z = ∑ k, trace ((β k : Matrix ι ι ℂ)ᴴ * Z) • (β k : Matrix ι ι ℂ) := rfl

theorem expect_eq_zero {W : Matrix ι ι ℂ} (h : ∀ k, trace ((β k : Matrix ι ι ℂ)ᴴ * W) = 0) :
    expect β W = 0 := by
  rw [expect_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_smul]

theorem expect_mem (Z : Matrix ι ι ℂ) : expect β Z ∈ S := by
  rw [expect_apply]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (β k).2 _

variable {β}
variable (hβ : ∀ x : S, ∑ k, trace ((β k : Matrix ι ι ℂ)ᴴ * (x : Matrix ι ι ℂ)) • β k = x)
include hβ

theorem expect_of_mem (s : S) : expect β s = s := by
  have := congrArg (fun z : S => (z : Matrix ι ι ℂ)) (hβ s)
  rw [expect_apply]
  simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this

theorem expect_orth (s : S) (Z : Matrix ι ι ℂ) :
    trace ((s : Matrix ι ι ℂ)ᴴ * (Z - expect β Z)) = 0 := by
  have hs : (s : Matrix ι ι ℂ)ᴴ =
      ∑ k, trace ((s : Matrix ι ι ℂ)ᴴ * (β k : Matrix ι ι ℂ)) • (β k : Matrix ι ι ℂ)ᴴ := by
    conv_lhs => rw [← expect_of_mem hβ s]
    simp only [expect_apply, conjTranspose_sum, conjTranspose_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero]
  simp only [expect_apply, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  conv_lhs => rw [hs]
  simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem expect_left (a : S) (Z : Matrix ι ι ℂ) :
    expect β ((a : Matrix ι ι ℂ) * Z) = a * expect β Z := by
  have hW : expect β ((a : Matrix ι ι ℂ) * (Z - expect β Z)) = 0 := by
    refine expect_eq_zero β fun k => ?_
    have := expect_orth hβ (star a * β k) Z
    simp only [MulMemClass.coe_mul, StarMemClass.coe_star, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc] at this
    exact this
  have hmem : (a : Matrix ι ι ℂ) * expect β Z = ((a * ⟨_, expect_mem β Z⟩ : S) : Matrix ι ι ℂ) := rfl
  have hlin : (a : Matrix ι ι ℂ) * Z = (a : Matrix ι ι ℂ) * (Z - expect β Z) + a * expect β Z := by
    rw [← Matrix.mul_add, sub_add_cancel]
  rw [hlin, map_add, hW, zero_add, hmem, expect_of_mem hβ]

end DoubleCommutant

/-- **The double commutant** of a star subalgebra of the matrices: a matrix commuting with every matrix
that commutes with all of `S` lies in `S`. -/
theorem mem_of_commute_commutant (S : StarSubalgebra ℂ (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ)
    (h : ∀ Y : Matrix ι ι ℂ, (∀ a ∈ S, Y * a = a * Y) → X * Y = Y * X) : X ∈ S := by
  obtain ⟨K, _, β, hβ⟩ := exists_frame S
  -- the blocks of `expect`
  let T : ι → ι → Matrix ι ι ℂ := fun j k => Matrix.of fun i p => expect β (single p k 1) i j
  have hsum : ∀ Z : Matrix ι ι ℂ, expect β Z = ∑ p, ∑ k, Z p k • expect β (single p k 1) := by
    intro Z
    conv_lhs => rw [Z.matrix_eq_sum_single]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hE : ∀ Z : Matrix ι ι ℂ, ∀ i j, expect β Z i j = ∑ k, (T j k *ᵥ fun p => Z p k) i := by
    intro Z i j
    rw [hsum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct, T, of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hT : ∀ j k, ∀ a ∈ S, T j k * a = a * T j k := by
    intro j k a ha
    ext i p
    simp only [T, Matrix.mul_apply, of_apply]
    have e := congrFun (congrFun (expect_left hβ ⟨a, ha⟩ (single p k 1)) i) j
    simp only [Matrix.mul_apply] at e
    rw [← e, hsum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have : ∀ m l, (a * single p k (1 : ℂ)) m l = if l = k then a m p else 0 := by
      intro m l
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, eq_comm]
    simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hXE : expect β X = X * expect β 1 := by
    ext i j
    rw [hE, Matrix.mul_apply]
    simp only [hE]
    have : ∀ k, (T j k *ᵥ fun p => X p k) = X *ᵥ (T j k *ᵥ fun p => (1 : Matrix ι ι ℂ) p k) := by
      intro k
      rw [mulVec_mulVec, h _ (hT j k), ← mulVec_mulVec]
      congr 1
      funext p
      simp [Matrix.one_apply, mulVec, dotProduct]
    simp only [this]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h1 : expect β 1 = 1 := by
    have := expect_of_mem hβ (1 : S)
    simpa using this
  rw [h1, Matrix.mul_one] at hXE
  rw [← hXE]
  exact expect_mem β X

end SymPlGH.Paper.StepsRepresentation

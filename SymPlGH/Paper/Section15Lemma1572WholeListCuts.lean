module

public import Mathlib

/-!
# Lemma 15.72(iii): the cuts under a projection of a commutative algebra of matrices closed under adjoints

For a commutative unital algebra `𝒜` of complex matrices closed under adjoints (`StarCommAlg`), as the algebra `𝒞`
of Lemma 15.72(iii) read through the left multiplications of `𝒩`:

* `StarCommAlg.scalar_of_minimal`: **every element of `𝒜` is a scalar on each minimal projection of `𝒜`** (the
  spectral projections of a self-adjoint element are polynomials in it, `aeval_conj`, `aeval_diagonal'`);
* `StarCommAlg.cut_orthogonal`: two distinct minimal projections below `k` are orthogonal;
* `StarCommAlg.exists_cut_below`: below a nonzero projection of `𝒜` lies a minimal one (one of least rank);
* `StarCommAlg.cuts_under`: **the cuts under a projection `k` of `𝒜`, the minimal projections of `𝒜` below `k`,
  are finitely many orthogonal projections with the sum `k`, and every element of `𝒜` is a scalar on each of them.**

Paper: Lemma 15.72(iii) (the cuts under a minimal realisable central projection; step 15.p.9.cuts).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace SymPlGH.Paper.Section15Steps

open Matrix Polynomial
open scoped Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A projection: a self-adjoint idempotent. -/
def IsProjM (e : Matrix n n ℂ) : Prop := eᴴ = e ∧ e * e = e

/-- A commutative unital algebra of matrices closed under adjoints. -/
structure StarCommAlg (𝒜 : Set (Matrix n n ℂ)) : Prop where
  one_mem : (1 : Matrix n n ℂ) ∈ 𝒜
  add_mem : ∀ a b, a ∈ 𝒜 → b ∈ 𝒜 → a + b ∈ 𝒜
  smul_mem : ∀ (c : ℂ) a, a ∈ 𝒜 → c • a ∈ 𝒜
  mul_mem : ∀ a b, a ∈ 𝒜 → b ∈ 𝒜 → a * b ∈ 𝒜
  star_mem : ∀ a, a ∈ 𝒜 → aᴴ ∈ 𝒜
  comm : ∀ a b, a ∈ 𝒜 → b ∈ 𝒜 → a * b = b * a

variable {𝒜 : Set (Matrix n n ℂ)} (h𝒜 : StarCommAlg 𝒜)
include h𝒜

theorem StarCommAlg.zero_mem : (0 : Matrix n n ℂ) ∈ 𝒜 := by
  simpa using h𝒜.smul_mem 0 1 h𝒜.one_mem

theorem StarCommAlg.sub_mem {a b : Matrix n n ℂ} (ha : a ∈ 𝒜) (hb : b ∈ 𝒜) : a - b ∈ 𝒜 := by
  simpa [sub_eq_add_neg] using h𝒜.add_mem a ((-1 : ℂ) • b) ha (h𝒜.smul_mem (-1) b hb)

theorem StarCommAlg.sum_mem {ι : Type} (s : Finset ι) (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, f i ∈ 𝒜) :
    ∑ i ∈ s, f i ∈ 𝒜 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h𝒜.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h𝒜.add_mem _ _ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem StarCommAlg.pow_mem {a : Matrix n n ℂ} (ha : a ∈ 𝒜) : ∀ m : ℕ, a ^ m ∈ 𝒜
  | 0 => by simpa using h𝒜.one_mem
  | m + 1 => by rw [pow_succ]; exact h𝒜.mul_mem _ _ (StarCommAlg.pow_mem ha m) ha

theorem StarCommAlg.aeval_mem {a : Matrix n n ℂ} (ha : a ∈ 𝒜) (p : ℂ[X]) : aeval a p ∈ 𝒜 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact h𝒜.add_mem _ _ hp hq
  | monomial m c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact h𝒜.smul_mem c _ (h𝒜.pow_mem ha m)

omit h𝒜 in
theorem aeval_diagonal' (d : n → ℂ) (p : ℂ[X]) : aeval (diagonal d) p = diagonal (fun i => eval (d i) p) := by
  have h := aeval_algHom_apply (Matrix.diagonalAlgHom ℂ (n := n) (α := ℂ)) d p
  simp only [diagonalAlgHom_apply] at h
  rw [h, aeval_pi_apply]
  simp [aeval_def, eval₂_eq_eval_map]

omit h𝒜 in
theorem conj_pow (U D : Matrix n n ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) :
    ∀ m : ℕ, (U * D * star U) ^ m = U * D ^ m * star U
  | 0 => by rw [pow_zero, pow_zero, Matrix.mul_one, hU']
  | m + 1 => by
    rw [pow_succ, conj_pow U D hU hU' m, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]

omit h𝒜 in
theorem aeval_conj (U D : Matrix n n ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (p : ℂ[X]) :
    aeval (U * D * star U) p = U * aeval D p * star U := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial m c =>
    rw [aeval_monomial, aeval_monomial, conj_pow U D hU hU' m]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **An element of a commutative algebra of matrices closed under adjoints is a scalar on a minimal projection of
the algebra**, for a self-adjoint element first. -/
theorem StarCommAlg.scalar_of_minimal_herm {e : Matrix n n ℂ} (he : e ∈ 𝒜) (hep : IsProjM e) (hne : e ≠ 0)
    (hmin : ∀ f ∈ 𝒜, IsProjM f → f * e = f → f = 0 ∨ f = e) {h : Matrix n n ℂ} (hh : h ∈ 𝒜) (hherm : hᴴ = h) :
    ∃ c : ℂ, e * h = c • e := by
  set g := e * h with hgdef
  have hg𝒜 : g ∈ 𝒜 := h𝒜.mul_mem _ _ he hh
  have hgH : g.IsHermitian := by
    show gᴴ = g
    rw [hgdef, Matrix.conjTranspose_mul, hherm, hep.1, h𝒜.comm _ _ hh he]
  set U : Matrix n n ℂ := (hgH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam : n → ℂ := fun i => (hgH.eigenvalues i : ℂ)
  have hspec : g = U * diagonal lam * star U := by
    have := hgH.spectral_theorem
    simpa [lam, Function.comp_def, U] using this
  set S : Finset ℂ := Finset.univ.image lam
  have hinj : Set.InjOn id (S : Set ℂ) := fun _ _ _ _ h => h
  let δ : ℂ → n → ℂ := fun μ i => if lam i = μ then 1 else 0
  let P : ℂ → Matrix n n ℂ := fun μ => aeval g (Lagrange.basis S id μ)
  have hP : ∀ μ ∈ S, P μ = U * diagonal (δ μ) * star U := by
    intro μ hμ
    show aeval g _ = _
    rw [hspec, aeval_conj U _ hU hU', aeval_diagonal']
    have e : (fun i => eval (lam i) (Lagrange.basis S id μ)) = δ μ := by
      funext i
      have hi : lam i ∈ S := Finset.mem_image_of_mem lam (Finset.mem_univ i)
      by_cases hμi : lam i = μ
      · simp only [δ, hμi, ite_true]
        simpa using Lagrange.eval_basis_self (v := id) hinj hμ
      · simp only [δ, hμi, ite_false]
        simpa using Lagrange.eval_basis_of_ne (s := S) (v := id) (Ne.symm hμi) hi
    rw [e]
  have hP𝒜 : ∀ μ, P μ ∈ 𝒜 := fun μ => h𝒜.aeval_mem hg𝒜 _
  have hδδ : ∀ μ ν, diagonal (δ μ) * diagonal (δ ν) = if μ = ν then diagonal (δ μ) else 0 := by
    intro μ ν
    rw [diagonal_mul_diagonal]
    split_ifs with hμν
    · subst hμν; congr 1; funext i; simp only [δ]; split_ifs <;> simp
    · rw [← diagonal_zero]; congr 1; funext i; simp only [δ]; split_ifs with h1 h2 <;> simp_all
  have hconj : ∀ A B : Matrix n n ℂ, U * A * star U * (U * B * star U) = U * (A * B) * star U := by
    intro A B; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]
  have hPH : ∀ μ ∈ S, (P μ)ᴴ = P μ := by
    intro μ hμ
    rw [hP μ hμ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose (star U),
      star_star, ← Matrix.star_eq_conjTranspose U, diagonal_conjTranspose, Matrix.mul_assoc]
    congr 3
    funext i; simp only [δ, Pi.star_apply]; split_ifs <;> simp
  have hPP : ∀ μ ∈ S, ∀ ν ∈ S, P μ * P ν = if μ = ν then P μ else 0 := by
    intro μ hμ ν hν
    rw [hP μ hμ, hP ν hν, hconj, hδδ]; split_ifs <;> simp
  have hdsum : ∑ μ ∈ S, diagonal (δ μ) = 1 := by
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [diagonal_apply]
    split_ifs with hij
    · simp only [δ]
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_image_of_mem lam (Finset.mem_univ i))]
    · simp
  have hdsumg : ∑ μ ∈ S, μ • diagonal (δ μ) = diagonal lam := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs with hij
    · simp only [δ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem lam (Finset.mem_univ i))]
    · simp
  have hsum1 : ∑ μ ∈ S, P μ = 1 := by
    rw [Finset.sum_congr rfl hP, ← Finset.sum_mul, ← Finset.mul_sum, hdsum, Matrix.mul_one, hU']
  have hsumg : ∑ μ ∈ S, μ • P μ = g := by
    rw [Finset.sum_congr rfl fun μ hμ => by rw [hP μ hμ], hspec, ← hdsumg, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  -- the cuts of `e` by the spectral projections
  have hf : ∀ μ ∈ S, e * P μ = 0 ∨ e * P μ = e := by
    intro μ hμ
    refine hmin _ (h𝒜.mul_mem _ _ he (hP𝒜 μ)) ⟨?_, ?_⟩ ?_
    · rw [Matrix.conjTranspose_mul, hPH μ hμ, hep.1, h𝒜.comm _ _ (hP𝒜 μ) he]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P μ), h𝒜.comm _ _ (hP𝒜 μ) he, Matrix.mul_assoc, hPP μ hμ μ hμ,
        if_pos rfl, ← Matrix.mul_assoc, hep.2]
    · rw [Matrix.mul_assoc, h𝒜.comm _ _ (hP𝒜 μ) he, ← Matrix.mul_assoc, hep.2]
  have he1 : e = ∑ μ ∈ S, e * P μ := by rw [← Finset.mul_sum, hsum1, Matrix.mul_one]
  obtain ⟨μ0, hμ0, he0⟩ : ∃ μ0 ∈ S, e * P μ0 = e := by
    by_contra hc
    push_neg at hc
    apply hne
    rw [he1]
    exact Finset.sum_eq_zero fun μ hμ => (hf μ hμ).resolve_right (hc μ hμ)
  have hother : ∀ ν ∈ S, ν ≠ μ0 → e * P ν = 0 := by
    intro ν hν hne'
    refine (hf ν hν).resolve_right fun hν' => hne ?_
    calc e = e * e := hep.2.symm
      _ = (e * P ν) * (e * P μ0) := by rw [hν', he0]
      _ = e * e * (P ν * P μ0) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P ν), h𝒜.comm _ _ (hP𝒜 ν) he]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPP ν hν μ0 hμ0, if_neg hne', Matrix.mul_zero]
  refine ⟨μ0, ?_⟩
  calc e * h = e * g := by rw [hgdef, ← Matrix.mul_assoc, hep.2]
    _ = ∑ μ ∈ S, μ • (e * P μ) := by
        rw [← hsumg, Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by rw [Matrix.mul_smul]
    _ = μ0 • e := by
        rw [Finset.sum_eq_single μ0 (fun ν hν hne' => by rw [hother ν hν hne', smul_zero])
          (fun h => absurd hμ0 h), he0]


/-- **Every element of a commutative algebra of matrices closed under adjoints is a scalar on each minimal projection
of the algebra.** -/
theorem StarCommAlg.scalar_of_minimal {e : Matrix n n ℂ} (he : e ∈ 𝒜) (hep : IsProjM e) (hne : e ≠ 0)
    (hmin : ∀ f ∈ 𝒜, IsProjM f → f * e = f → f = 0 ∨ f = e) {a : Matrix n n ℂ} (ha : a ∈ 𝒜) :
    ∃ c : ℂ, e * a = c • e := by
  set h1 := (1 / 2 : ℂ) • (a + aᴴ)
  set h2 := (-Complex.I / 2) • (a - aᴴ)
  have h1𝒜 : h1 ∈ 𝒜 := h𝒜.smul_mem _ _ (h𝒜.add_mem _ _ ha (h𝒜.star_mem _ ha))
  have h2𝒜 : h2 ∈ 𝒜 := h𝒜.smul_mem _ _ (h𝒜.sub_mem ha (h𝒜.star_mem _ ha))
  have h1H : h1ᴴ = h1 := by
    simp only [h1, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    rw [add_comm]; congr 1; simp
  have h2H : h2ᴴ = h2 := by
    simp only [h2, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    rw [← neg_sub, smul_neg, ← neg_smul]
    congr 1
    simp [Complex.ext_iff]
    norm_num
  have hsplit : a = h1 + Complex.I • h2 := by
    simp only [h1, h2, smul_smul, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]; ring
  obtain ⟨c1, hc1⟩ := h𝒜.scalar_of_minimal_herm he hep hne hmin h1𝒜 h1H
  obtain ⟨c2, hc2⟩ := h𝒜.scalar_of_minimal_herm he hep hne hmin h2𝒜 h2H
  have key : e * a = e * h1 + Complex.I • (e * h2) := by
    conv_lhs => rw [hsplit]
    rw [Matrix.mul_add, Matrix.mul_smul e Complex.I h2]
  refine ⟨c1 + Complex.I * c2, ?_⟩
  rw [key, hc1, hc2, smul_smul, add_smul]

/-- **A cut under a projection `k`**: a minimal nonzero projection of the algebra below `k`. -/
def IsCutUnderM (𝒜 : Set (Matrix n n ℂ)) (k e : Matrix n n ℂ) : Prop :=
  e ∈ 𝒜 ∧ IsProjM e ∧ e * k = e ∧ e ≠ 0 ∧ ∀ f ∈ 𝒜, IsProjM f → f * e = f → f = 0 ∨ f = e

/-- Two distinct cuts are orthogonal. -/
theorem StarCommAlg.cut_orthogonal {k e e' : Matrix n n ℂ} (he : IsCutUnderM 𝒜 k e) (he' : IsCutUnderM 𝒜 k e')
    (hne : e ≠ e') : e * e' = 0 := by
  have hp : IsProjM (e * e') := ⟨by rw [Matrix.conjTranspose_mul, he.2.1.1, he'.2.1.1, h𝒜.comm _ _ he'.1 he.1],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc e', h𝒜.comm _ _ he'.1 he.1, Matrix.mul_assoc, he'.2.1.2,
      ← Matrix.mul_assoc, he.2.1.2]⟩
  have h𝒜ee : e * e' ∈ 𝒜 := h𝒜.mul_mem _ _ he.1 he'.1
  rcases he.2.2.2.2 _ h𝒜ee hp (by rw [Matrix.mul_assoc, h𝒜.comm _ _ he'.1 he.1, ← Matrix.mul_assoc, he.2.1.2])
    with h | h
  · exact h
  rcases he'.2.2.2.2 _ h𝒜ee hp (by rw [Matrix.mul_assoc, he'.2.1.2]) with h' | h'
  · exact h'
  exact absurd (h.symm.trans h') hne

omit h𝒜 in
/-- The rank of a matrix as the dimension of its range. -/
theorem rank_lt_of_proj {f f' : Matrix n n ℂ} (hf : IsProjM f) (hf' : IsProjM f') (hcomm : f' * f = f * f')
    (hle : f' * f = f') (hne : f' ≠ f) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' f')) < Module.finrank ℂ (LinearMap.range (Matrix.toLin' f)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨f' *ᵥ x, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← hcomm, hle]
  · intro heq
    apply hne
    have : ∀ x, f' *ᵥ (f *ᵥ x) = f *ᵥ x := by
      intro x
      have hx : f *ᵥ x ∈ LinearMap.range (Matrix.toLin' f') := by rw [heq]; exact ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hx
      simp only [Matrix.toLin'_apply] at hy
      rw [← hy, Matrix.mulVec_mulVec, hf'.2]
    have h2 : f' * f = f := Matrix.toLin'.injective (LinearMap.ext fun x => by
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]; exact this x)
    rw [← hle, h2]

/-- **Below a nonzero projection of the algebra lies a cut** (a projection of minimal rank). -/
theorem StarCommAlg.exists_cut_below {r : Matrix n n ℂ} (hr : r ∈ 𝒜) (hrp : IsProjM r) (hr0 : r ≠ 0) :
    ∃ f, IsCutUnderM 𝒜 r f := by
  classical
  have hex : ∃ m, ∃ f, f ∈ 𝒜 ∧ IsProjM f ∧ f * r = f ∧ f ≠ 0 ∧
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' f)) = m := ⟨_, r, hr, hrp, hrp.2, hr0, rfl⟩
  obtain ⟨f, hf, hfp, hfr, hf0, hfm⟩ := Nat.find_spec hex
  refine ⟨f, hf, hfp, hfr, hf0, fun f' hf' hf'p hle => ?_⟩
  by_contra hc
  push_neg at hc
  have hlt := rank_lt_of_proj hfp hf'p (h𝒜.comm _ _ hf' hf) hle hc.2
  rw [hfm] at hlt
  exact Nat.find_min hex hlt ⟨f', hf', hf'p, by rw [← hle, Matrix.mul_assoc, hfr], hc.1, rfl⟩

/-- **The cuts under a projection `k` of the algebra** (Lemma 15.72(iii)): finitely many orthogonal projections with
the sum `k`, on each of which every element of the algebra is a scalar. -/
theorem StarCommAlg.cuts_under {k : Matrix n n ℂ} (hk : k ∈ 𝒜) (hkp : IsProjM k) :
    ∃ S : Finset (Matrix n n ℂ), (∀ e, e ∈ S ↔ IsCutUnderM 𝒜 k e) ∧ k = ∑ e ∈ S, e ∧
      (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → e * e' = 0) ∧ (∀ e ∈ S, ∀ a ∈ 𝒜, ∃ c : ℂ, e * a = c • e) := by
  classical
  set C : Set (Matrix n n ℂ) := {e | IsCutUnderM 𝒜 k e}
  have hli : LinearIndependent ℂ (fun x : C => (x : Matrix n n ℂ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := congrArg (· * (i : Matrix n n ℂ)) hg
    simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.zero_mul] at h
    rw [Finset.sum_eq_single i (fun j _ hji => by
      rw [h𝒜.comm _ _ j.2.1 i.2.1, h𝒜.cut_orthogonal i.2 j.2 (fun h => hji (Subtype.ext h.symm)), smul_zero])
      (fun h => absurd hi h), i.2.2.1.2] at h
    by_contra hg0
    exact i.2.2.2.2.1 (by simpa [hg0] using (smul_eq_zero.mp h).resolve_left hg0)
  have hfin : C.Finite := LinearIndependent.setFinite hli
  set S := hfin.toFinset
  have hmem : ∀ e, e ∈ S ↔ IsCutUnderM 𝒜 k e := fun e => by simp [S, C]
  set s := ∑ e ∈ S, e
  have hse : ∀ e ∈ S, s * e = e := by
    intro e he
    rw [Finset.sum_mul, Finset.sum_eq_single e (fun e' he' hne => h𝒜.cut_orthogonal ((hmem e').1 he')
      ((hmem e).1 he) hne) (fun h => absurd he h), ((hmem e).1 he).2.1.2]
  have hs𝒜 : s ∈ 𝒜 := h𝒜.sum_mem _ _ fun e he => ((hmem e).1 he).1
  have hsk : s * k = s := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e he => ((hmem e).1 he).2.2.1
  have hss : s * s = s := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl hse
  have hsH : sᴴ = s := by
    rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun e he => ((hmem e).1 he).2.1.1
  refine ⟨S, hmem, ?_, fun e he e' he' hne => h𝒜.cut_orthogonal ((hmem e).1 he) ((hmem e').1 he') hne,
    fun e he a ha => h𝒜.scalar_of_minimal ((hmem e).1 he).1 ((hmem e).1 he).2.1 ((hmem e).1 he).2.2.2.1
      ((hmem e).1 he).2.2.2.2 ha⟩
  by_contra hks
  set r := k - s
  have hks' : k * s = s := by rw [h𝒜.comm _ _ hk hs𝒜, hsk]
  have hr𝒜 : r ∈ 𝒜 := h𝒜.sub_mem hk hs𝒜
  have hrp : IsProjM r := ⟨by rw [Matrix.conjTranspose_sub, hkp.1, hsH],
    by show (k - s) * (k - s) = k - s
       rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hkp.2, hks', hsk, hss]; abel⟩
  have hr0 : r ≠ 0 := fun h => hks (sub_eq_zero.mp h)
  obtain ⟨f, hf, hfp, hfr, hf0, hfmin⟩ := h𝒜.exists_cut_below hr𝒜 hrp hr0
  have hrk : r * k = r := by rw [Matrix.sub_mul, hkp.2, hsk]
  have hfC : IsCutUnderM 𝒜 k f := ⟨hf, hfp, by rw [← hfr, Matrix.mul_assoc, hrk], hf0, hfmin⟩
  have hfs : f * s = f := by rw [h𝒜.comm _ _ hf hs𝒜]; exact hse f ((hmem f).2 hfC)
  apply hf0
  rw [← hfr, Matrix.mul_sub, hfs, show f * k = f from hfC.2.2.1, sub_self]

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Evaluation.Odd.Record.ComplexMinimalIdempotent
public import SymPlGH.Evaluation.Odd.Record.ComplexExpectIdem
public import SymPlGH.Problem.ComplexMatrixCharpolyAlgebraicity

/-!
# An algebraic minimal central idempotent (Theorem 15.1, the root `h`)

Theorem 15.1, Theorem 15.20 (the datum is read in a number
field). When the product and the unit of a reference have algebraic entries, a minimal central
idempotent can be chosen with algebraic entries.

Take `E` of least rank among the nonzero self-adjoint idempotents of the central subalgebra with
algebraic entries (the identity is one). A self-adjoint `H` of the subalgebra with algebraic entries
and `H E = H` is a multiple of `E`: its eigenvalues are roots of its characteristic polynomial, so
algebraic (`complexCharpolyRoot_isAlgebraic`); its spectral projections are polynomials in `H` with
algebraic coefficients, so they have algebraic entries, and the argument of `eq_smul_of_minimal`
applies (`eq_smul_of_minimal_algebraic`). The centre is spanned by the central expectations of the
basis vectors (`centralExpect_central`, `centralExpect_of_central`), which have algebraic entries;
splitting each into self-adjoint parts gives `z e ∈ ℂ e` for every central `z`
(`exists_minimal_central_idem_algebraic`). Started from the left multiplication by a given nonzero
algebraic central idempotent `h` in place of `1`, the same argument gives such an `e` under `h`,
`h e = e` (`exists_minimal_central_idem_algebraic_under`): the root of Theorem 15.1 may be an available
projection `h`, with the reading at a simple block under it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix Polynomial

variable {C : ComplexRecordData}

private theorem alg_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun i hi =>
    mem_algebraicClosure_iff.mpr (h i hi))

private theorem alg_star {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ (starRingEnd ℂ z) :=
  h.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

private theorem alg_matMul {n : Type} [Fintype n] {M N : Matrix n n ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (hN : ∀ i j, IsAlgebraic ℚ (N i j)) :
    ∀ i j, IsAlgebraic ℚ ((M * N) i j) := fun i j => by
  rw [Matrix.mul_apply]
  exact alg_sum _ _ fun s _ => (hM i s).mul (hN s j)

private theorem alg_one {n : Type} [DecidableEq n] :
    ∀ i j, IsAlgebraic ℚ ((1 : Matrix n n ℂ) i j) := fun i j => by
  rw [Matrix.one_apply]
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

private theorem alg_pow {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (k : ℕ) : ∀ i j, IsAlgebraic ℚ ((M ^ k) i j) := by
  induction k with
  | zero => simpa using alg_one
  | succ k ih => rw [pow_succ]; exact alg_matMul ih hM

/-- A polynomial with algebraic coefficients takes a matrix with algebraic entries to a matrix with
algebraic entries. -/
private theorem alg_aeval {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) (p : ℂ[X]) (hp : ∀ k, IsAlgebraic ℚ (p.coeff k)) :
    ∀ i j, IsAlgebraic ℚ ((aeval M p) i j) := fun i j => by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact alg_sum _ _ fun k _ => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (hp k).mul (alg_pow hM k i j)

private theorem alg_coeff_mul {p q : ℂ[X]} (hp : ∀ k, IsAlgebraic ℚ (p.coeff k))
    (hq : ∀ k, IsAlgebraic ℚ (q.coeff k)) : ∀ k, IsAlgebraic ℚ ((p * q).coeff k) := fun k => by
  rw [coeff_mul]
  exact alg_sum _ _ fun x _ => (hp x.1).mul (hq x.2)

private theorem alg_coeff_C {c : ℂ} (hc : IsAlgebraic ℚ c) : ∀ k, IsAlgebraic ℚ ((Polynomial.C c).coeff k) :=
  fun k => by
    rw [coeff_C]
    split
    · exact hc
    · exact isAlgebraic_zero

private theorem alg_coeff_X_sub_C {c : ℂ} (hc : IsAlgebraic ℚ c) :
    ∀ k, IsAlgebraic ℚ ((X - Polynomial.C c).coeff k) := fun k => by
  rw [coeff_sub, coeff_X, coeff_C]
  refine IsAlgebraic.sub ?_ ?_
  · split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · split
    · exact hc
    · exact isAlgebraic_zero

/-- **A self-adjoint algebraic element of the central subalgebra under a projection minimal among
the algebraic ones is a multiple of it.** -/
theorem eq_smul_of_minimal_algebraic (laws : C.ReferenceLaws) {E H : Matrix (Fin C.rdim) (Fin C.rdim) ℂ}
    (hE : E ∈ centralAlg laws) (hE0 : E ≠ 0) (hEa : ∀ i j, IsAlgebraic ℚ (E i j))
    (hmin : ∀ F ∈ centralAlg laws, F * F = F → Fᴴ = F → F ≠ 0 → (∀ i j, IsAlgebraic ℚ (F i j)) →
      F * E = F → F = E)
    (hEE : E * E = E) (hEh : Eᴴ = E) (hH : H ∈ centralAlg laws) (hHh : Hᴴ = H)
    (hHa : ∀ i j, IsAlgebraic ℚ (H i j)) (hHE : H * E = H) :
    ∃ μ : ℂ, H = μ • E := by
  have herm : H.IsHermitian := hHh
  set d : Fin C.rdim → ℂ := RCLike.ofReal ∘ herm.eigenvalues with hd
  set φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin C.rdim) (Fin C.rdim) ℂ) herm.eigenvectorUnitary with hφ
  have spec : H = φ (diagonal d) := herm.spectral_theorem
  have dalg : ∀ i, IsAlgebraic ℚ (d i) := by
    intro i
    refine SymPlGH.Problem.complexCharpolyRoot_isAlgebraic H hHa (d i) ?_
    rw [herm.charpoly_eq, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hd])
  set ind : ℂ → Fin C.rdim → ℂ := fun μ i => if d i = μ then 1 else 0 with hind
  set P : ℂ → Matrix (Fin C.rdim) (Fin C.rdim) ℂ := fun μ => φ (diagonal (ind μ)) with hP
  set s : Finset ℂ := Finset.univ.image d with hs
  have salg : ∀ ν ∈ s, IsAlgebraic ℚ ν := by
    intro ν hν
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hν
    exact dalg i
  have hsum : ∑ μ ∈ s, P μ = 1 := by
    have h : ∑ μ ∈ s, diagonal (ind μ) = 1 := by
      ext i j
      rw [Matrix.sum_apply, Matrix.one_apply]
      simp only [diagonal_apply, hind]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [Finset.sum_ite_eq]
        simp [hs]
      · simp [hij]
    simp only [hP]
    rw [← map_sum, h, map_one]
  have hHP : ∀ μ, H * P μ = μ • P μ := by
    intro μ
    rw [spec, hP]
    dsimp only
    rw [← map_mul, ← map_smul, diagonal_mul_diagonal]
    congr 1
    ext i j
    simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul, hind]
    by_cases hij : i = j
    · subst hij
      by_cases hμ : d i = μ <;> simp [hμ]
    · simp [hij]
  have hPP : ∀ μ, P μ * P μ = P μ := by
    intro μ
    simp only [hP]
    rw [← map_mul, diagonal_mul_diagonal]
    congr 2
    funext i
    simp only [hind]
    split_ifs <;> simp
  have hPh : ∀ μ, (P μ)ᴴ = P μ := by
    intro μ
    simp only [hP]
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    congr 2
    funext i
    simp only [hind, Pi.star_apply]
    split_ifs <;> simp
  have hPpoly : ∀ μ ∈ s, ∃ p : ℂ[X], (∀ k, IsAlgebraic ℚ (p.coeff k)) ∧ P μ = aeval H p := by
    intro μ hμs
    let p : ℂ[X] := ∏ ν ∈ s.erase μ, (Polynomial.C (μ - ν)⁻¹ * (X - Polynomial.C ν))
    have hpa : ∀ k, IsAlgebraic ℚ (p.coeff k) := by
      refine Finset.prod_induction _ (fun q : ℂ[X] => ∀ k, IsAlgebraic ℚ (q.coeff k))
        (fun a b ha hb => alg_coeff_mul ha hb) (alg_coeff_C isAlgebraic_one) ?_
      intro ν hν
      have hνs := salg ν (Finset.mem_of_mem_erase hν)
      exact alg_coeff_mul (alg_coeff_C ((salg μ hμs).sub hνs).inv) (alg_coeff_X_sub_C hνs)
    have hpe : (fun i => p.eval (d i)) = ind μ := by
      funext i
      simp only [p, eval_prod, eval_mul, eval_C, eval_sub, eval_X, hind]
      by_cases hμ : d i = μ
      · simp only [hμ, ↓reduceIte]
        exact Finset.prod_eq_one fun ν hν => inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm)
      · simp only [hμ, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hμ, by simp [hs]⟩) (by simp)
    have hdiag : aeval (diagonal d) p = diagonal (ind μ) := by
      change aeval (diagonalAlgHom ℂ d) p = _
      rw [aeval_algHom_apply, aeval_pi_apply]
      simp only [coe_aeval_eq_eval]
      rw [hpe]
      rfl
    exact ⟨p, hpa, by rw [spec, aeval_algHom_apply, hdiag]⟩
  have hPmem : ∀ μ ∈ s, P μ ∈ centralAlg laws := by
    intro μ hμ
    obtain ⟨p, _, hval⟩ := hPpoly μ hμ
    rw [hval, ← aeval_subalgebra_coe p (centralAlg laws) ⟨H, hH⟩]
    exact (aeval (⟨H, hH⟩ : centralAlg laws) p).2
  have hPalg : ∀ μ ∈ s, ∀ i j, IsAlgebraic ℚ (P μ i j) := by
    intro μ hμ
    obtain ⟨p, hpa, hval⟩ := hPpoly μ hμ
    rw [hval]
    exact alg_aeval hHa p hpa
  have hEsum : ∑ μ ∈ s, P μ * E = E := by rw [← Finset.sum_mul, hsum, Matrix.one_mul]
  obtain ⟨μ, hμs, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hEsum.symm ▸ hE0 : ∑ μ ∈ s, P μ * E ≠ 0)
  have hcomm : P μ * E = E * P μ := centralAlg_comm laws (hPmem μ hμs) hE
  have hFmem : P μ * E ∈ centralAlg laws := Subalgebra.mul_mem _ (hPmem μ hμs) hE
  have hFF : P μ * E * (P μ * E) = P μ * E := by
    calc P μ * E * (P μ * E) = P μ * (E * P μ) * E := by simp only [Matrix.mul_assoc]
      _ = P μ * (P μ * E) * E := by rw [hcomm]
      _ = (P μ * P μ) * (E * E) := by simp only [Matrix.mul_assoc]
      _ = P μ * E := by rw [hPP, hEE]
  have hFh : (P μ * E)ᴴ = P μ * E := by rw [conjTranspose_mul, hEh, hPh, ← hcomm]
  have hFE : P μ * E * E = P μ * E := by rw [Matrix.mul_assoc, hEE]
  have hFeq := hmin _ hFmem hFF hFh hμ (alg_matMul (hPalg μ hμs) hEa) hFE
  refine ⟨μ, ?_⟩
  calc H = H * E := hHE.symm
    _ = H * (P μ * E) := by rw [hFeq]
    _ = (H * P μ) * E := by rw [Matrix.mul_assoc]
    _ = μ • (P μ * E) := by rw [hHP, Matrix.smul_mul]
    _ = μ • E := by rw [hFeq]

/-- Left multiplication is additive over finite sums. -/
theorem leftMul_sum {ι : Type*} (s : Finset ι) (a : ι → Fin C.rdim → ℂ) :
    C.leftMul (∑ i ∈ s, a i) = ∑ i ∈ s, C.leftMul (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    simp [leftMul]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, leftMul_add, ih]

/-- The central expectation is additive. -/
theorem centralExpect_add (x y : Fin C.rdim → ℂ) :
    C.centralExpect (x + y) = C.centralExpect x + C.centralExpect y := by
  funext k
  simp only [centralExpect, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The central expectation is homogeneous. -/
theorem centralExpect_smul (r : ℂ) (x : Fin C.rdim → ℂ) :
    C.centralExpect (r • x) = r • C.centralExpect x := by
  funext k
  simp only [centralExpect, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

/-- The central expectation is linear. -/
theorem centralExpect_sum_single (x : Fin C.rdim → ℂ) :
    C.centralExpect x = ∑ j, x j • C.centralExpect (Pi.single j 1) := by
  classical
  have zero : C.centralExpect 0 = 0 := by
    have h := centralExpect_smul (C := C) 0 0
    rwa [zero_smul, zero_smul] at h
  have sum : ∀ s : Finset (Fin C.rdim), C.centralExpect (∑ j ∈ s, x j • Pi.single j 1) =
      ∑ j ∈ s, x j • C.centralExpect (Pi.single j 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, centralExpect_add, centralExpect_smul, ih]
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin C.rdim → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  exact sum _

/-- **An algebraic minimal central idempotent exists** (Section 15): when the product and the unit
have algebraic entries, a nonzero central idempotent `e` with algebraic entries and `z e ∈ ℂ e` for
every central `z`. -/
theorem exists_minimal_central_idem_algebraic_under (laws : C.ReferenceLaws)
    (hmul : ∀ i ab, IsAlgebraic ℚ (C.mul i ab)) (hunit : ∀ i, IsAlgebraic ℚ (C.unit i))
    {h : Fin C.rdim → ℂ} (hhc : C.IsCentral h) (hhi : C.prod h h = h) (hh0 : h ≠ 0)
    (hha : ∀ i, IsAlgebraic ℚ (h i)) :
    ∃ e : Fin C.rdim → ℂ, C.IsCentral e ∧ C.prod e e = e ∧ e ≠ 0 ∧
      (∀ z, C.IsCentral z → ∃ c : ℂ, C.prod z e = c • e) ∧ (∀ i, IsAlgebraic ℚ (e i)) ∧
      C.prod h e = e := by
  classical
  have sdf := laws.specialDaggerFrobenius
  let S := centralAlg laws
  have algL : ∀ z : Fin C.rdim → ℂ, (∀ i, IsAlgebraic ℚ (z i)) →
      ∀ i j, IsAlgebraic ℚ (C.leftMul z i j) := fun z hz i j => by
    change IsAlgebraic ℚ (∑ a, C.mul i (a, j) * z a)
    exact alg_sum _ _ fun a _ => (hmul i (a, j)).mul (hz a)
  have algStar : ∀ z : Fin C.rdim → ℂ, (∀ i, IsAlgebraic ℚ (z i)) → ∀ i, IsAlgebraic ℚ (C.star z i) :=
    fun z hz i => alg_sum _ _ fun j _ =>
      (alg_star (algL z hz j i)).mul (hunit j)
  set H := C.leftMul h with hH
  let Q : Matrix (Fin C.rdim) (Fin C.rdim) ℂ → Prop := fun M =>
    M ∈ S ∧ M * M = M ∧ Mᴴ = M ∧ M ≠ 0 ∧ (∀ i j, IsAlgebraic ℚ (M i j)) ∧ M * H = M
  have HH : H * H = H := by rw [hH, ← leftMul_prod laws, hhi]
  have H_ne : H ≠ 0 := by
    intro hz
    apply hh0
    rw [← leftMul_unit laws h, ← hH, hz, zero_mulVec]
  have Hh : Hᴴ = H := by rw [hH, ← leftMul_star sdf, star_of_central_idem sdf laws hhc hhi]
  have hex : ∃ n, ∃ M, Q M ∧ M.rank = n :=
    ⟨_, H, ⟨⟨h, hhc, rfl⟩, HH, Hh, H_ne, algL h hha, HH⟩, rfl⟩
  obtain ⟨E, ⟨hES, hEE, hEh, hE0, hEa, hEH⟩, hrank⟩ := Nat.find_spec hex
  have hmin : ∀ F ∈ S, F * F = F → Fᴴ = F → F ≠ 0 → (∀ i j, IsAlgebraic ℚ (F i j)) →
      F * E = F → F = E := by
    intro F hF hFF hFh hF0 hFa hFE
    by_contra hne
    have hEF : E * F = F := by rw [← centralAlg_comm laws hF hES, hFE]
    have hlt := rank_lt_of_lt hEE hEF hFF hFE hne
    have hFH : F * H = F := by rw [← hFE, Matrix.mul_assoc, hEH]
    have hle := Nat.find_min' hex ⟨F, ⟨hF, hFF, hFh, hF0, hFa, hFH⟩, rfl⟩
    rw [hrank] at hlt
    omega
  obtain ⟨e, he, hLe⟩ := hES
  have hea : ∀ i, IsAlgebraic ℚ (e i) := by
    intro i
    rw [← leftMul_unit laws e, hLe, mulVec, dotProduct]
    exact alg_sum _ _ fun j _ => (hEa i j).mul (hunit j)
  have he2 : C.prod e e = e :=
    eq_of_leftMul laws (by rw [leftMul_prod laws, hLe, hEE])
  have he0 : e ≠ 0 := by
    rintro rfl
    apply hE0
    rw [← hLe, ← zero_smul ℂ (0 : Fin C.rdim → ℂ), leftMul_smul, zero_smul]
  -- an algebraic central element acts on `E` by a scalar
  have partAlg : ∀ b, C.IsCentral b → (∀ i, IsAlgebraic ℚ (b i)) → ∃ c : ℂ, C.leftMul b * E = c • E := by
    intro b hb hba
    set h₁ : Fin C.rdim → ℂ := (1 / 2 : ℂ) • b + (1 / 2 : ℂ) • C.star b with hh₁
    set h₂ : Fin C.rdim → ℂ := (-(Complex.I / 2)) • b + (Complex.I / 2) • C.star b with hh₂
    have hb' := star_central sdf laws hb
    have hsa := algStar b hba
    have c₁ : C.IsCentral h₁ := add_central (smul_central _ hb) (smul_central _ hb')
    have c₂ : C.IsCentral h₂ := add_central (smul_central _ hb) (smul_central _ hb')
    have half : IsAlgebraic ℚ (1 / 2 : ℂ) := by
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 / 2 : ℚ)
    have ihalf : IsAlgebraic ℚ (Complex.I / 2) := by
      rw [div_eq_mul_one_div]
      exact (Complex.isIntegral_I ℚ).isAlgebraic.mul half
    have a₁ : ∀ i, IsAlgebraic ℚ (h₁ i) := fun i => by
      simp only [hh₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (half.mul (hba i)).add (half.mul (hsa i))
    have a₂ : ∀ i, IsAlgebraic ℚ (h₂ i) := fun i => by
      simp only [hh₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (ihalf.neg.mul (hba i)).add (ihalf.mul (hsa i))
    have s₁ : C.star h₁ = h₁ := by
      rw [hh₁, star_add, star_smul, star_smul, star_star sdf laws]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_div₀, map_one, map_ofNat]
      ring
    have s₂ : C.star h₂ = h₂ := by
      rw [hh₂, star_add, star_smul, star_smul, star_star sdf laws]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_neg, map_div₀, Complex.conj_I, map_ofNat]
      ring
    have split : b = h₁ + Complex.I • h₂ := by
      rw [hh₁, hh₂]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    have part : ∀ h, C.IsCentral h → C.star h = h → (∀ i, IsAlgebraic ℚ (h i)) →
        ∃ μ : ℂ, C.leftMul h * E = μ • E := by
      intro h hc hs ha
      have hmem : C.leftMul h * E ∈ S := Subalgebra.mul_mem _ ⟨h, hc, rfl⟩ ⟨e, he, hLe⟩
      have hherm : (C.leftMul h * E)ᴴ = C.leftMul h * E := by
        rw [conjTranspose_mul, hEh, ← leftMul_star sdf, hs]
        exact (centralAlg_comm laws ⟨e, he, hLe⟩ ⟨h, hc, rfl⟩)
      exact eq_smul_of_minimal_algebraic laws ⟨e, he, hLe⟩ hE0 hEa hmin hEE hEh hmem hherm
        (alg_matMul (algL h ha) hEa) (by rw [Matrix.mul_assoc, hEE])
    obtain ⟨μ₁, hμ₁⟩ := part h₁ c₁ s₁ a₁
    obtain ⟨μ₂, hμ₂⟩ := part h₂ c₂ s₂ a₂
    refine ⟨μ₁ + Complex.I * μ₂, ?_⟩
    rw [split, leftMul_add, leftMul_smul, Matrix.add_mul, Matrix.smul_mul, hμ₁, hμ₂, smul_smul,
      add_smul]
  -- the centre is spanned by algebraic central elements
  have basisAlg : ∀ j, ∀ i, IsAlgebraic ℚ (C.centralExpect (Pi.single j 1) i) := by
    intro j k
    refine alg_sum _ _ fun a _ => alg_sum _ _ fun b _ => ?_
    refine IsAlgebraic.mul ?_ (alg_sum _ _ fun t _ => (hmul k (t, b)).mul
      (alg_sum _ _ fun c _ => (hmul t (a, c)).mul ?_))
    · rw [mulVec, dotProduct]
      exact alg_sum _ _ fun l _ =>
        (alg_star (hmul l (a, b))).mul (hunit l)
    · rw [Pi.single_apply]
      split
      · exact isAlgebraic_one
      · exact isAlgebraic_zero
  choose c hc using fun j => partAlg _ (centralExpect_central laws (Pi.single j 1)) (basisAlg j)
  have heh : C.prod h e = e := by
    rw [(isCentral_iff_prod h).mp hhc e]
    exact eq_of_leftMul laws (by rw [leftMul_prod laws, hLe, ← hH, hEH])
  refine ⟨e, he, he2, he0, fun z hz => ⟨∑ j, z j * c j, ?_⟩, hea, heh⟩
  have hLz : C.leftMul z * E = (∑ j, z j * c j) • E := by
    have hsplit : C.leftMul z * E = ∑ j, z j • (C.leftMul (C.centralExpect (Pi.single j 1)) * E) := by
      conv_lhs => rw [← centralExpect_of_central laws z hz, centralExpect_sum_single, leftMul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [leftMul_smul, Matrix.smul_mul]
    rw [hsplit, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [hc j, smul_smul]
  rw [prod_eq_leftMul, ← leftMul_unit laws e, hLe, mulVec_mulVec, hLz, smul_mulVec]

/-- **An algebraic minimal central idempotent exists** (Section 15): when the product and the unit
have algebraic entries, a nonzero central idempotent `e` with algebraic entries and `z e ∈ ℂ e` for
every central `z`. -/
theorem exists_minimal_central_idem_algebraic (laws : C.ReferenceLaws) (hu : C.unit ≠ 0)
    (hmul : ∀ i ab, IsAlgebraic ℚ (C.mul i ab)) (hunit : ∀ i, IsAlgebraic ℚ (C.unit i)) :
    ∃ e : Fin C.rdim → ℂ, C.IsCentral e ∧ C.prod e e = e ∧ e ≠ 0 ∧
      (∀ z, C.IsCentral z → ∃ c : ℂ, C.prod z e = c • e) ∧ ∀ i, IsAlgebraic ℚ (e i) := by
  have uu : C.prod C.unit C.unit = C.unit := by
    rw [prod_eq_leftMul, leftMul_unit_eq_one laws, one_mulVec]
  obtain ⟨e, hc, hi, h0, hmin, ha, -⟩ :=
    exists_minimal_central_idem_algebraic_under laws hmul hunit (unit_central laws) uu hu hunit
  exact ⟨e, hc, hi, h0, hmin, ha⟩

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData

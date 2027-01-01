module

public import SymPlGH.Paper.Section46MatchgateCyclesStep34Clifford

/-!
# Step 4 of Lemma 46.7: the Fock basis

Let `u_i`, `d_i` (`i ≤ l`) be operators on a space of dimension `2^l` and `A` an invertible
operator with `A u_i = t_i u_i A`, `A d_i = t_i⁻¹ d_i A`. An index `i` is *exceptional* if
`t_i = -1`; at an ordinary index `u_i² = d_i² = 0` and `d_i u_i + u_i d_i = a_i ≠ 0`, at an
exceptional one `u_i² = κ_i ≠ 0`; all other pairs anticommute, and the `t_i` are distinct and
nonzero. Then the eigenvalues of `A`, with multiplicities, are `c ∏_{i ∈ S} t_i`,
`S ⊆ {1, …, l}`, for some `c ≠ 0` (`fock_charpoly`).

The eigenvectors are `w_S = (∏_{i ∈ S} u_i) Ω` for a vector `Ω` killed by the ordinary `d_i`;
two of them are separated by `u_j d_j` at an ordinary index, or by `A` at the exceptional one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Clifford

open Matrix Finset Polynomial

/-! ## Linear independence and the characteristic polynomial -/

/-- Nonzero vectors, any two of which are separated by an operator having all of them as
eigenvectors, are linearly independent. -/
theorem linearIndependent_of_separating {V K : Type*} [AddCommGroup V] [Module ℂ V]
    (v : K → V) (hv : ∀ i, v i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∃ (T : Module.End ℂ V) (d : K → ℂ),
      (∀ k, T (v k) = d k • v k) ∧ d i ≠ d j) :
    LinearIndependent ℂ v := by
  classical
  apply linearIndependent_iff'.2
  intro s
  induction s using Finset.strongInductionOn with | _ s ih
  intro a ha i hi
  by_cases h : ∃ j ∈ s, i ≠ j
  · obtain ⟨j, hj, hij⟩ := h
    obtain ⟨T, d, hT, hd⟩ := sep i j hij
    let U : Module.End ℂ V := T - d j • LinearMap.id
    have hU : ∀ k, U (v k) = (d k - d j) • v k := by
      intro k
      simp [U, hT, sub_smul]
    let b := fun k => a k * (d k - d j)
    have h0 : ∑ k ∈ s, b k • v k = 0 := by
      have := congrArg U ha
      simpa only [map_sum, map_smul, hU, smul_smul, map_zero, b] using this
    have hb : ∑ k ∈ s.erase j, b k • v k = 0 :=
      (Finset.sum_erase s (f := fun k => b k • v k) (a := j) (by simp [b])).trans h0
    have hbi := ih _ (Finset.erase_ssubset hj) b hb i (Finset.mem_erase.mpr ⟨hij, hi⟩)
    exact (mul_eq_zero.mp hbi).resolve_right (sub_ne_zero.mpr hd)
  · rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => (h ⟨j, hj, hji.symm⟩).elim)] at ha
    exact (smul_eq_zero.mp ha).resolve_right (hv i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A basis of eigenvectors gives the characteristic polynomial. -/
theorem charpoly_of_eigenvectors {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix ι ι ℂ) (x : K → ι → ℂ) (lam : K → ℂ) (hli : LinearIndependent ℂ x)
    (hA : ∀ k, A *ᵥ x k = lam k • x k) (hcard : Fintype.card K = Fintype.card ι) :
    A.charpoly = ∏ k, (X - C (lam k)) := by
  let b : Module.Basis K ℂ (ι → ℂ) := basisOfLinearIndependentOfCardEqFinrank' x hli
    (by rw [Module.finrank_fintype_fun_eq_card, hcard])
  have hb : ∀ k, b k = x k := fun k => by
    simp [b]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix (Matrix.toLin' A) b]
  have : LinearMap.toMatrix b b (Matrix.toLin' A) = Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, Matrix.toLin'_apply, hA, ← hb, map_smul, b.repr_self]
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, Finsupp.single_apply, h, Ne.symm h]
  rw [this, Matrix.charpoly_diagonal]

/-! ## Vectors -/

omit [DecidableEq ι] in
theorem kill_of_anticomm {M N : Matrix ι ι ℂ} {v : ι → ℂ} (h : M * N + N * M = 0)
    (hv : M *ᵥ v = 0) : M *ᵥ (N *ᵥ v) = 0 := by
  rw [mulVec_mulVec, eq_neg_of_add_eq_zero_left h, neg_mulVec, ← mulVec_mulVec, hv,
    mulVec_zero, neg_zero]

omit [DecidableEq ι] in
theorem intertwine_mulVec {A U : Matrix ι ι ℂ} {s c : ℂ} {v : ι → ℂ}
    (h : A * U = s • (U * A)) (hv : A *ᵥ v = c • v) :
    A *ᵥ (U *ᵥ v) = (s * c) • (U *ᵥ v) := by
  rw [mulVec_mulVec, h, smul_mulVec, ← mulVec_mulVec, hv, mulVec_smul, smul_smul]

theorem anticomm_self_mulVec {D U : Matrix ι ι ℂ} {a : ℂ} {v : ι → ℂ}
    (h : D * U + U * D = a • 1) (hv : D *ᵥ v = 0) : D *ᵥ (U *ᵥ v) = a • v := by
  rw [mulVec_mulVec, eq_sub_of_add_eq h, sub_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, hv, mulVec_zero, sub_zero]

omit [DecidableEq ι] in
theorem sq_eq_zero_of_anticomm {U : Matrix ι ι ℂ} (h : U * U + U * U = 0) : U * U = 0 := by
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-! ## The Fock basis -/

/-- **Step 4, the Fock basis.** -/
theorem fock_charpoly [Nonempty ι] {l : ℕ} (hcard : Fintype.card ι = 2 ^ l)
    (A : Matrix ι ι ℂ) (hU : IsUnit A) (u d : Fin l → Matrix ι ι ℂ) (t a κ : Fin l → ℂ)
    (ht0 : ∀ i, t i ≠ 0) (htinj : Function.Injective t)
    (hAu : ∀ i, A * u i = t i • (u i * A))
    (hAd : ∀ i, t i ≠ -1 → A * d i = (t i)⁻¹ • (d i * A))
    (huu : ∀ i j, (i ≠ j ∨ t i ≠ -1) → u i * u j + u j * u i = 0)
    (hdd : ∀ i j, t i ≠ -1 → t j ≠ -1 → d i * d j + d j * d i = 0)
    (hdu : ∀ i j, i ≠ j → t i ≠ -1 → d i * u j + u j * d i = 0)
    (hdu' : ∀ i, t i ≠ -1 → d i * u i + u i * d i = a i • 1)
    (ha : ∀ i, t i ≠ -1 → a i ≠ 0)
    (hκ : ∀ i, t i = -1 → u i * u i = κ i • 1) (hκ0 : ∀ i, t i = -1 → κ i ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ A.charpoly = ∏ S : Finset (Fin l), (X - C (c * ∏ i ∈ S, t i)) := by
  classical
  -- an eigenvector of `A` with eigenvalue `0` is impossible
  have hAinj : ∀ w : ι → ℂ, A *ᵥ w = 0 → w = 0 := by
    intro w hw
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
    have := congrArg (fun z => A⁻¹ *ᵥ z) hw
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul A hdet] using this
  -- the vacuum
  have hvac : ∀ F : Finset (Fin l), ∃ w : ι → ℂ, w ≠ 0 ∧ (∃ c : ℂ, A *ᵥ w = c • w) ∧
      ∀ j ∈ F, t j ≠ -1 → d j *ᵥ w = 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
      obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
      refine ⟨w, hw.2, ⟨μ, ?_⟩, by simp⟩
      have := Module.End.mem_eigenspace_iff.mp hw.1
      simpa [Matrix.toLin'_apply] using this
    | insert i F hiF ih =>
      obtain ⟨w, hw0, ⟨c, hc⟩, hk⟩ := ih
      by_cases h : t i ≠ -1 ∧ d i *ᵥ w ≠ 0
      · refine ⟨d i *ᵥ w, h.2, ⟨(t i)⁻¹ * c, intertwine_mulVec (hAd i h.1) hc⟩, ?_⟩
        intro j hj htj
        rcases Finset.mem_insert.mp hj with rfl | hjF
        · rw [mulVec_mulVec, sq_eq_zero_of_anticomm (hdd j j htj htj), zero_mulVec]
        · exact kill_of_anticomm (hdd j i htj h.1) (hk j hjF htj)
      · refine ⟨w, hw0, ⟨c, hc⟩, ?_⟩
        intro j hj htj
        rcases Finset.mem_insert.mp hj with rfl | hjF
        · by_contra hne
          exact h ⟨htj, hne⟩
        · exact hk j hjF htj
  obtain ⟨Ω, hΩ0, ⟨c, hc⟩, hΩ⟩ := hvac Finset.univ
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hΩ0 (hAinj Ω (by simpa using hc))
  -- the Fock vectors
  have hfock : ∀ S : Finset (Fin l), ∃ w : ι → ℂ, w ≠ 0 ∧
      A *ᵥ w = (c * ∏ i ∈ S, t i) • w ∧ (∀ j, j ∉ S → t j ≠ -1 → d j *ᵥ w = 0) ∧
      (∀ j ∈ S, t j ≠ -1 → u j *ᵥ w = 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨Ω, hΩ0, by simpa using hc, fun j _ htj => hΩ j (Finset.mem_univ j) htj,
        by simp⟩
    | insert i S hiS ih =>
      obtain ⟨w, hw0, hAw, hd, hu⟩ := ih
      refine ⟨u i *ᵥ w, ?_, ?_, ?_, ?_⟩
      · intro h0
        by_cases hti : t i = -1
        · have h1 : u i *ᵥ (u i *ᵥ w) = κ i • w := by
            rw [mulVec_mulVec, hκ i hti, smul_mulVec, one_mulVec]
          rw [h0, mulVec_zero] at h1
          exact hw0 ((smul_eq_zero.mp h1.symm).resolve_left (hκ0 i hti))
        · have h1 := anticomm_self_mulVec (hdu' i hti) (hd i hiS hti)
          rw [h0, mulVec_zero] at h1
          exact hw0 ((smul_eq_zero.mp h1.symm).resolve_left (ha i hti))
      · rw [intertwine_mulVec (hAu i) hAw, Finset.prod_insert hiS]
        congr 1
        ring
      · intro j hj htj
        have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
        have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
        exact kill_of_anticomm (hdu j i hji htj) (hd j hjS htj)
      · intro j hj htj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · rw [mulVec_mulVec, sq_eq_zero_of_anticomm (huu j j (Or.inr htj)), zero_mulVec]
        · have hji : j ≠ i := fun h => hiS (h ▸ hjS)
          exact kill_of_anticomm (huu j i (Or.inl hji)) (hu j hjS htj)
  choose w hw0 hAw hdw huw using hfock
  -- the eigenvalues
  set lam : Finset (Fin l) → ℂ := fun S => c * ∏ i ∈ S, t i with hlam
  have hlam0 : ∀ S, lam S ≠ 0 := fun S =>
    mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun i _ => ht0 i)
  -- the separating operators
  have hsep : ∀ S T : Finset (Fin l), S ≠ T → ∃ (O : Module.End ℂ (ι → ℂ))
      (μ : Finset (Fin l) → ℂ), (∀ R, O (w R) = μ R • w R) ∧ μ S ≠ μ T := by
    intro S T hST
    by_cases hord : ∃ j, t j ≠ -1 ∧ (j ∈ S ↔ j ∉ T)
    · obtain ⟨j, htj, hjST⟩ := hord
      refine ⟨Matrix.toLin' (u j * d j), fun R => if j ∈ R then a j else 0, ?_, ?_⟩
      · intro R
        show (u j * d j) *ᵥ w R = (if j ∈ R then a j else 0) • w R
        by_cases hjR : j ∈ R
        · rw [if_pos hjR, show u j * d j = a j • 1 - d j * u j by
            rw [← hdu' j htj]; abel, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
            huw R j hjR htj, mulVec_zero, sub_zero]
        · rw [if_neg hjR, ← mulVec_mulVec, hdw R j hjR htj, mulVec_zero, zero_smul]
      · show (if j ∈ S then a j else 0) ≠ (if j ∈ T then a j else 0)
        by_cases hjS : j ∈ S
        · rw [if_pos hjS, if_neg (hjST.mp hjS)]
          exact ha j htj
        · rw [if_neg hjS, if_pos (by tauto)]
          exact (ha j htj).symm
    · push_neg at hord
      refine ⟨Matrix.toLin' A, lam, fun R => by rw [Matrix.toLin'_apply, hAw], ?_⟩
      -- `S` and `T` differ only at an exceptional index
      have key : ∀ S T : Finset (Fin l), (∀ j, t j ≠ -1 → (j ∈ S ↔ j ∈ T)) →
          ∀ j0, j0 ∈ S → j0 ∉ T → lam S = -lam T := by
        intro S T hagree j0 hj0S hj0T
        have ht0' : t j0 = -1 := by
          by_contra h
          exact hj0T ((hagree j0 h).mp hj0S)
        have hS : S = insert j0 T := by
          ext x
          by_cases hx : t x = -1
          · have : x = j0 := htinj (hx.trans ht0'.symm)
            subst this
            simp [hj0S]
          · have hx0 : x ≠ j0 := fun h => hx (h ▸ ht0')
            simp [hx0, hagree x hx]
        simp only [hlam]
        rw [hS, Finset.prod_insert hj0T, ht0']
        ring
      have hagree : ∀ j, t j ≠ -1 → (j ∈ S ↔ j ∈ T) := by
        intro j hj
        have := hord j hj
        tauto
      obtain ⟨j0, hj0⟩ : ∃ j0, ¬ (j0 ∈ S ↔ j0 ∈ T) := by
        by_contra h
        push_neg at h
        exact hST (Finset.ext h)
      by_cases hj0S : j0 ∈ S
      · have hj0T : j0 ∉ T := by tauto
        rw [key S T hagree j0 hj0S hj0T]
        intro h
        exact hlam0 T (by linear_combination -h / 2)
      · have hj0T : j0 ∈ T := by tauto
        rw [key T S (fun j hj => (hagree j hj).symm) j0 hj0T hj0S]
        intro h
        exact hlam0 S (by linear_combination h / 2)
  have hli : LinearIndependent ℂ w :=
    linearIndependent_of_separating w hw0 hsep
  refine ⟨c, hc0, ?_⟩
  exact charpoly_of_eigenvectors A w lam hli hAw (by rw [hcard]; simp [Fintype.card_finset])

end SymPlGH.Paper.MatchgateCycles.Clifford

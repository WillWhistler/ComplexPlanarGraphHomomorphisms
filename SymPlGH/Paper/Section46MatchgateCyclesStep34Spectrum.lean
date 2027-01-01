module

public import SymPlGH.Paper.Section46MatchgateCyclesStep34Fock

/-!
# Step 4 of Lemma 46.7: the spectrum when `Q` has `2l` distinct eigenvalues

Let `γ_1, …, γ_{2l}` satisfy the Clifford relations on a space of dimension `2^l`, let `A` be
invertible with `A γ(v) = γ(Qv) A`, `Qᵀ Q = 1`, and let `Q` have `2l` distinct eigenvalues.
Eigenvectors `v_x`, `v_y` of `Q` satisfy `(1 - xy)(v_x, v_y) = 0`; the form being nondegenerate,
the eigenvalues are nonzero, closed under inversion, and `(v_x, v_{x⁻¹}) ≠ 0`. Choose `l`
eigenvalues `t_i ≠ 1`, no two inverse to each other; at most one of them is `-1`. Then
`u_i = γ(v_{t_i})` and `d_i = γ(v_{t_i⁻¹})` satisfy the hypotheses of `fock_charpoly`, and the
eigenvalues of `A` are `c ∏_{i ∈ S} t_i` (`spectrum_of_orthogonal`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Clifford

open Matrix Finset Polynomial

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ : κ → Matrix ι ι ℂ}

theorem dotProduct_mulVec_orth {Q : Matrix κ κ ℂ} (hQ : Qᵀ * Q = 1) (v w : κ → ℂ) :
    (Q *ᵥ v) ⬝ᵥ (Q *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hQ, vecMul_one]

/-- **Step 4.** If `Q` has `2l` distinct eigenvalues, the eigenvalues of `A` with multiplicities
are `c ∏_{i ∈ S} t_i`, `S ⊆ {1, …, l}`, with `c` and the `t_i` nonzero. -/
theorem spectrum_of_orthogonal [Nonempty ι] {l : ℕ} (hγ : IsClifford γ)
    (hκ : Fintype.card κ = 2 * l) (hι : Fintype.card ι = 2 ^ l)
    (A : Matrix ι ι ℂ) (hU : IsUnit A) (Q : Matrix κ κ ℂ) (hQ : Qᵀ * Q = 1)
    (hAQ : ∀ v, A * cliffordSum γ v = cliffordSum γ (Q *ᵥ v) * A) (hd : Q.charpoly.roots.Nodup) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ t : Fin l → ℂ, (∀ i, t i ≠ 0) ∧
      A.charpoly = ∏ S : Finset (Fin l), (X - C (c * ∏ i ∈ S, t i)) := by
  classical
  set E := Q.charpoly.roots.toFinset with hE
  have hEcard : E.card = 2 * l := by
    rw [hE, Multiset.toFinset_card_of_nodup hd, IsAlgClosed.card_roots_eq_natDegree,
      charpoly_natDegree_eq_dim, hκ]
  -- eigenvectors
  have hev : ∀ x ∈ E, ∃ v : κ → ℂ, v ≠ 0 ∧ Q *ᵥ v = x • v := by
    intro x hx
    have hroot : Q.charpoly.IsRoot x := by
      have := Multiset.mem_toFinset.mp hx
      exact (Polynomial.mem_roots (Polynomial.Monic.ne_zero (charpoly_monic Q))).mp this
    have hdet : (Matrix.scalar κ x - Q).det = 0 := by
      rw [← eval_charpoly]
      exact hroot
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv0, ?_⟩
    rw [sub_mulVec] at hv
    have h2 : Matrix.scalar κ x *ᵥ v = x • v := by
      ext i
      simp [Matrix.scalar_apply, mulVec_diagonal]
    rw [h2] at hv
    exact (sub_eq_zero.mp hv).symm
  let vf : ℂ → κ → ℂ := fun x => if h : x ∈ E then Classical.choose (hev x h) else 0
  have hvf0 : ∀ x ∈ E, vf x ≠ 0 := fun x hx => by
    simp only [vf, dif_pos hx]
    exact (Classical.choose_spec (hev x hx)).1
  have hvfQ : ∀ x ∈ E, Q *ᵥ vf x = x • vf x := fun x hx => by
    simp only [vf, dif_pos hx]
    exact (Classical.choose_spec (hev x hx)).2
  -- a basis of eigenvectors
  have hli : LinearIndependent ℂ (fun x : E => vf x) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' Q) (fun x : E => (x : ℂ))
      Subtype.val_injective (fun x : E => vf x) fun x => ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact ⟨hvfQ x x.2, hvf0 x x.2⟩
  let b : Module.Basis E ℂ (κ → ℂ) := basisOfLinearIndependentOfCardEqFinrank' _ hli
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hEcard, hκ])
  have hb : ∀ x : E, b x = vf x := fun x => by simp [b]
  -- orthogonality
  have horth : ∀ x ∈ E, ∀ y ∈ E, x * y ≠ 1 → vf x ⬝ᵥ vf y = 0 := by
    intro x hx y hy hxy
    have h1 := dotProduct_mulVec_orth hQ (vf x) (vf y)
    rw [hvfQ x hx, hvfQ y hy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc] at h1
    have : (x * y - 1) * (vf x ⬝ᵥ vf y) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hxy)
  -- nondegeneracy
  have hnd : ∀ x ∈ E, ∃ y ∈ E, vf x ⬝ᵥ vf y ≠ 0 := by
    intro x hx
    by_contra h
    push_neg at h
    apply hvf0 x hx
    have hall : ∀ z : κ → ℂ, vf x ⬝ᵥ z = 0 := by
      intro z
      rw [← b.sum_repr z, dotProduct_sum]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [dotProduct_smul, hb, h y y.2, smul_zero]
    ext k
    have := hall (Pi.single k 1)
    simpa [dotProduct, Pi.single_apply] using this
  have hpair : ∀ x ∈ E, x ≠ 0 ∧ x⁻¹ ∈ E ∧ vf x ⬝ᵥ vf x⁻¹ ≠ 0 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnd x hx
    have h1 : x * y = 1 := by
      by_contra h
      exact hxy (horth x hx y hy h)
    have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one h1
    have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right h1
    subst hyx
    exact ⟨hx0, hy, hxy⟩
  -- an enumeration of `E`
  let idx : ℂ → ℕ := fun x => if h : x ∈ E then (E.equivFin ⟨x, h⟩ : ℕ) else 0
  have hidx : ∀ x ∈ E, ∀ y ∈ E, idx x = idx y → x = y := by
    intro x hx y hy h
    simp only [idx, dif_pos hx, dif_pos hy] at h
    have := E.equivFin.injective (Fin.ext h)
    simpa using this
  let I := E.filter fun x => x ≠ 1 ∧ idx x ≤ idx x⁻¹
  have hEsub : E ⊆ {1} ∪ I ∪ I.image (fun x => x⁻¹) := by
    intro x hx
    by_cases h1 : x = 1
    · simp [h1]
    by_cases h2 : idx x ≤ idx x⁻¹
    · simp [I, hx, h1, h2]
    · have hxi := (hpair x hx).2.1
      have hne : x⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x⁻¹, ?_, inv_inv x⟩)
      simp only [I, Finset.mem_filter, inv_inv]
      exact ⟨hxi, hne, by omega⟩
  have hIcard : l ≤ I.card := by
    have h1 := Finset.card_le_card hEsub
    have h2 := Finset.card_union_le ({1} ∪ I) (I.image fun x => x⁻¹)
    have h3 := Finset.card_union_le {1} I
    have h4 := Finset.card_image_le (s := I) (f := fun x => x⁻¹)
    rw [Finset.card_singleton] at h3
    omega
  obtain ⟨emb⟩ : Nonempty (Fin l ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hIcard)
  let t : Fin l → ℂ := fun i => (emb i : ℂ)
  have htI : ∀ i, t i ∈ I := fun i => (emb i).2
  have htE : ∀ i, t i ∈ E := fun i => (Finset.mem_filter.mp (htI i)).1
  have ht1 : ∀ i, t i ≠ 1 := fun i => (Finset.mem_filter.mp (htI i)).2.1
  have htidx : ∀ i, idx (t i) ≤ idx (t i)⁻¹ := fun i => (Finset.mem_filter.mp (htI i)).2.2
  have htinj : Function.Injective t := fun i j h => emb.injective (Subtype.ext h)
  have ht0 : ∀ i, t i ≠ 0 := fun i => (hpair _ (htE i)).1
  have htinv : ∀ i, (t i)⁻¹ ∈ E := fun i => (hpair _ (htE i)).2.1
  -- no two of the `t_i` are inverse to each other
  have hnotinv : ∀ i j, i ≠ j → t i * t j ≠ 1 := by
    intro i j hij h
    have hji : t j = (t i)⁻¹ := eq_inv_of_mul_eq_one_right h
    have h1 := htidx i
    have h2 := htidx j
    rw [hji, inv_inv] at h2
    exact hij (htinj ((hidx _ (htE i) _ (htinv i) (by omega)).trans hji.symm))
  have hsq : ∀ i, t i ≠ -1 → t i * t i ≠ 1 := by
    intro i hti h
    have : (t i - 1) * (t i + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact ht1 i (sub_eq_zero.mp h')
    · exact hti (eq_neg_of_add_eq_zero_left h')
  -- the operators
  let u : Fin l → Matrix ι ι ℂ := fun i => cliffordSum γ (vf (t i))
  let d : Fin l → Matrix ι ι ℂ := fun i => cliffordSum γ (vf (t i)⁻¹)
  have hanti : ∀ x y : ℂ, cliffordSum γ (vf x) * cliffordSum γ (vf y) + cliffordSum γ (vf y) * cliffordSum γ (vf x) =
      (2 * (vf x ⬝ᵥ vf y)) • (1 : Matrix ι ι ℂ) := fun x y => cliffordSum_anticomm hγ _ _
  have hzero : ∀ x ∈ E, ∀ y ∈ E, x * y ≠ 1 →
      cliffordSum γ (vf x) * cliffordSum γ (vf y) + cliffordSum γ (vf y) * cliffordSum γ (vf x) = 0 := by
    intro x hx y hy hxy
    rw [hanti, horth x hx y hy hxy, mul_zero, zero_smul]
  have hinter : ∀ x ∈ E, A * cliffordSum γ (vf x) = x • (cliffordSum γ (vf x) * A) := by
    intro x hx
    rw [hAQ, hvfQ x hx, cliffordSum_smul, smul_mul_assoc]
  obtain ⟨c, hc0, hchar⟩ := fock_charpoly hι A hU u d t
    (fun i => 2 * (vf (t i)⁻¹ ⬝ᵥ vf (t i))) (fun i => vf (t i) ⬝ᵥ vf (t i))
    ht0 htinj (fun i => hinter _ (htE i)) (fun i _ => hinter _ (htinv i))
    (fun i j hij => hzero _ (htE i) _ (htE j) (by
      rcases hij with hij | hti
      · exact hnotinv i j hij
      · rcases eq_or_ne i j with rfl | hij
        · exact hsq i hti
        · exact hnotinv i j hij))
    (fun i j hti htj => hzero _ (htinv i) _ (htinv j) (by
      rw [← mul_inv]
      intro h
      have h' : t i * t j = 1 := inv_eq_one.mp h
      rcases eq_or_ne i j with rfl | hij
      · exact hsq i hti h'
      · exact hnotinv i j hij h'))
    (fun i j hij _ => hzero _ (htinv i) _ (htE j) (by
      intro h
      have : t j = t i := by
        have := eq_inv_of_mul_eq_one_right h
        rwa [inv_inv] at this
      exact hij (htinj this.symm)))
    (fun i _ => hanti _ _)
    (fun i _ => by
      have := (hpair _ (htE i)).2.2
      rw [dotProduct_comm] at this
      exact mul_ne_zero two_ne_zero this)
    (fun i _ => cliffordSum_sq hγ _)
    (fun i hti => by
      have := (hpair _ (htE i)).2.2
      rw [hti, inv_neg, inv_one] at this
      rwa [hti])
  exact ⟨c, hc0, t, ht0, hchar⟩

end SymPlGH.Paper.MatchgateCycles.Clifford

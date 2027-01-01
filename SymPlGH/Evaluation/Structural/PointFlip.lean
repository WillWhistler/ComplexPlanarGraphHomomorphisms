module

public import SymPlGH.Evaluation.Structural.Involutive
public import SymPlGH.Evaluation.Structural.CodeOpening

/-!
# The vacuum passes the strand

Lemma 17.6: the reader square
`R(ρ ⊗ I) = (I ⊗ ρ)(c_(K,V) ⊗ I)(I_K ⊗ R)` and `√d ρ(k ⊗ η) = (e₀* k) η` give
`(I_V ⊗ e₀*) c_(K,V) = e₀* ⊗ I_V`, hence `c_(K,V)(e₀ ⊗ y) = y ⊗ e₀` by unitarity.
The reader square is the naturality of the passage for the generated reader (`codeReader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- The vacuum vector `e₀ = vec P₀ / √d`. -/
def vacVec : Fin n × Fin n → ℂ := fun p => codeIso C p C.vac

/-- The closed reader: `∑_w ρ(x', (c, w)) = conj(e₀(c)) / √d` (Lemma 17.6: `√d ρ(k ⊗ η) =
(e₀* k) η`). -/
theorem codeReader_eta (x' : Fin n) (c : Fin n × Fin n) :
    ∑ w, codeReader C x' (c, w) = star (vacVec C c) / Real.sqrt C.d := by
  have hd := sqrt_d_ne_zero C
  have rd : ∀ w, codeReader C x' (c, w) = codePK C (x', w) c := by
    intro w
    simp [codeReader, readerFull, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp_rw [rd]
  have row : ∀ a, ∑ w, C.P a x' w = if a = C.vac then 1 else 0 := by
    intro a
    have h : C.P a *ᵥ (fun _ => (1 : ℂ)) = if a = C.vac then (fun _ => 1) else (0 : Fin n → ℂ) := by
      rw [← C.unit, mulVec_mulVec, C.atom_mul]
      split_ifs with h
      · rw [h]
      · rw [zero_mulVec]
    have := congrFun h x'
    simp only [mulVec, dotProduct, mul_one] at this
    rw [this]; split_ifs <;> rfl
  simp only [codePK, Matrix.mul_apply, conjTranspose_apply, codeIso, vacVec]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Finset.sum_div, row]
  rw [Finset.sum_eq_single C.vac (fun b _ hb => by simp [hb]) (by simp)]
  simp [div_eq_mul_inv, mul_comm]

variable {D C}

/-- Lemma 17.6, first identity: `(I_V ⊗ e₀*) c_(K,V) = e₀* ⊗ I_V`, in coordinates, from the
naturality of the passage for the reader. -/
theorem vac_costate_pass
    (hρ : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand)
    (z z₀ : Fin n) (c₀ : Fin n × Fin n) :
    ∑ c, star (vacVec C c) * pairCross D (codePK C) (z, c) (c₀, z₀) =
      star (vacVec C c₀) * if z = z₀ then 1 else 0 := by
  have hd := sqrt_d_ne_zero C
  obtain ⟨x'⟩ : Nonempty (Fin n) := ⟨(Fin.mk 0 (by
    by_contra h; push Not at h
    have := codeCard_ne_zero C; simp_all))⟩
  have hρ' : ∀ w₀ : Fin n,
      ∑ x : Fin n, fourCycle D (z, x') (x, z₀) * codeReader C x (c₀, w₀) =
        ∑ c : Fin n × Fin n, ∑ w : Fin n, codeReader C x' (c, w) *
          ∑ y'' : Fin n, pairCross D (codePK C) (z, c) (c₀, y'') * fourCycle D (y'', w) (w₀, z₀) := by
    intro w₀
    have := hρ z x' (c₀, w₀) z₀
    rw [Fintype.sum_prod_type] at this
    exact this
  have lhs : ∑ w₀ : Fin n, ∑ x : Fin n, fourCycle D (z, x') (x, z₀) * codeReader C x (c₀, w₀) =
      star (vacVec C c₀) / Real.sqrt C.d * if z = z₀ then 1 else 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, codeReader_eta, ← Finset.sum_mul, fourCycle_unit_left D z x' z₀]
    rw [mul_comm]
  have rhs : ∑ w₀ : Fin n, ∑ c : Fin n × Fin n, ∑ w : Fin n, codeReader C x' (c, w) *
        ∑ y'' : Fin n, pairCross D (codePK C) (z, c) (c₀, y'') * fourCycle D (y'', w) (w₀, z₀) =
      ∑ c, star (vacVec C c) / Real.sqrt C.d * pairCross D (codePK C) (z, c) (c₀, z₀) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, ← codeReader_eta C x' c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fourCycle_unit_left D]
    rw [Finset.sum_eq_single z₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have total := (Finset.sum_congr rfl fun w₀ _ => hρ' w₀).symm.trans (lhs)
  rw [rhs] at total
  have : ∑ c, star (vacVec C c) * pairCross D (codePK C) (z, c) (c₀, z₀) =
      Real.sqrt C.d * ∑ c, star (vacVec C c) / Real.sqrt C.d * pairCross D (codePK C) (z, c) (c₀, z₀) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by field_simp
  rw [this, total]
  field_simp

/-- See Lemma 17.6: **the vacuum passes**, `c_(K,V)(e₀ ⊗ y) = y ⊗ e₀`, in coordinates. -/
theorem vac_pass
    (hρ : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand)
    (z z₀ : Fin n) (c : Fin n × Fin n) :
    ∑ c₀, pairCross D (codePK C) (z, c) (c₀, z₀) * vacVec C c₀ =
      (if z = z₀ then 1 else 0) * vacVec C c := by
  have co : pairCross D (codePK C) * (pairCross D (codePK C))ᴴ = 1 :=
    crossing_coisometry (codeAlphabet D (codePK C)) (codeCross D (codePK C))
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair strand
  have A : ∀ (q : (Fin n × Fin n) × Fin n),
      ∑ c', vacVec C c' * star (pairCross D (codePK C) (z₀, c') q) =
        vacVec C q.1 * if z₀ = q.2 then 1 else 0 := by
    intro q
    have := congrArg star (vac_costate_pass hρ z₀ q.2 q.1)
    simp only [star_sum, star_mul', star_star, apply_ite star, star_one, star_zero] at this
    rw [← this]
  calc ∑ c₀, pairCross D (codePK C) (z, c) (c₀, z₀) * vacVec C c₀
      = ∑ q : (Fin n × Fin n) × Fin n, pairCross D (codePK C) (z, c) q *
          (vacVec C q.1 * if z₀ = q.2 then 1 else 0) := by
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c₀ _ => ?_
        rw [Finset.sum_eq_single z₀ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp
    _ = ∑ c', vacVec C c' * ∑ q, pairCross D (codePK C) (z, c) q *
          star (pairCross D (codePK C) (z₀, c') q) := by
        simp_rw [← A, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c', vacVec C c' * (1 : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ)
          (z, c) (z₀, c') := by
        rw [← co]
        simp only [Matrix.mul_apply, conjTranspose_apply]
    _ = _ := by
        simp only [Matrix.one_apply, Prod.mk.injEq]
        by_cases h : z = z₀
        · subst h
          rw [Finset.sum_eq_single c (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
          simp
        · simp [h]

/-- `c_(K,V)(e₀ ⊗ y) = y ⊗ e₀` as vectors. -/
theorem vac_pass_vec
    (hρ : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand) (y : Fin n → ℂ) :
    pairCross D (codePK C) *ᵥ tensorVec (vacVec C) y = tensorVec y (vacVec C) := by
  funext ⟨z, c⟩
  simp only [mulVec, dotProduct, tensorVec]
  rw [Fintype.sum_prod_type]
  have h : ∀ z₀, ∑ c₀, pairCross D (codePK C) (z, c) (c₀, z₀) * (vacVec C c₀ * y z₀) =
      (if z = z₀ then 1 else 0) * vacVec C c * y z₀ := by
    intro z₀
    rw [← vac_pass hρ z z₀ c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [mul_comm]

/-- The code projection fixes the vacuum vector. -/
theorem codePK_vac : codePK C *ᵥ vacVec C = vacVec C := by
  have : vacVec C = codeIso C *ᵥ Pi.single C.vac 1 := by
    funext p; simp [vacVec, mulVec, dotProduct, Pi.single_apply]
  rw [this, codePK, ← mulVec_mulVec, mulVec_mulVec (M := (codeIso C)ᴴ) (N := codeIso C),
    codeIso_isometry, one_mulVec]

/-- The mirror (Lemma 17.6): `c_(V,C)(y ⊗ e₀) = e₀ ⊗ y`. -/
theorem vac_pass_mirror_vec
    (hρ : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand)
    (transp : (pairCross D (codePK C) * strandCross D (codePK C)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C)
    (y : Fin n → ℂ) :
    strandCross D (codePK C) *ᵥ tensorVec y (vacVec C) = tensorVec (vacVec C) y := by
  have iso : (pairCross D (codePK C))ᴴ * pairCross D (codePK C) = 1 :=
    crossing_isometry (codeAlphabet D (codePK C)) (codeCross D (codePK C))
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair strand
  have fix : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) *ᵥ tensorVec y (vacVec C) =
      tensorVec y (vacVec C) := by
    rw [kronecker_mulVec_tensorVec, one_mulVec, codePK_vac]
  have t : (pairCross D (codePK C) * strandCross D (codePK C)) *ᵥ tensorVec y (vacVec C) =
      tensorVec y (vacVec C) := by
    rw [← fix, mulVec_mulVec, transp, fix]
  calc strandCross D (codePK C) *ᵥ tensorVec y (vacVec C)
      = ((pairCross D (codePK C))ᴴ * pairCross D (codePK C)) *ᵥ
          (strandCross D (codePK C) *ᵥ tensorVec y (vacVec C)) := by rw [iso, one_mulVec]
    _ = (pairCross D (codePK C))ᴴ *ᵥ tensorVec y (vacVec C) := by
        rw [← mulVec_mulVec, mulVec_mulVec (M := pairCross D (codePK C)), t]
    _ = (pairCross D (codePK C))ᴴ *ᵥ (pairCross D (codePK C) *ᵥ tensorVec (vacVec C) y) := by
        rw [vac_pass_vec hρ]
    _ = _ := by rw [mulVec_mulVec, iso, one_mulVec]

/-- A Kronecker product applied to a tensor of vectors is the tensor of the images. -/
theorem kron_mulVec_tensorVec' {α α' β β' : Type} [Fintype α'] [Fintype β']
    (A : Matrix α α' ℂ) (B : Matrix β β' ℂ) (u : α' → ℂ) (v : β' → ℂ) :
    (A ⊗ₖ B) *ᵥ tensorVec u v = tensorVec (A *ᵥ u) (B *ᵥ v) := by
  funext ij
  simp only [mulVec, dotProduct, tensorVec, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The matrix of an equivalence reindexes vectors. -/
theorem ofEquiv_mulVec' {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (v : α → ℂ) : ofEquiv e *ᵥ v = v ∘ e.symm := by
  funext b
  simp only [mulVec, dotProduct, ofEquiv_apply, Function.comp_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha; rw [ite_eq_right_iff.mpr]; intro h; exact absurd (by rw [h, Equiv.symm_apply_apply]) ha
  · simp

local notation "Iv" => (1 : Matrix (Fin n) (Fin n) ℂ)

/-- The vacuum passes the pair from the left (Lemma 17.6 cabled): `c_(C,C)(e₀ ⊗ y₁ ⊗ y₂) =
y₁ ⊗ y₂ ⊗ e₀`. -/
theorem selfCross_vac_left
    (hρ : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand) (y₁ y₂ : Fin n → ℂ) :
    selfCross D (codePK C) *ᵥ tensorVec (vacVec C) (tensorVec y₁ y₂) =
      tensorVec (tensorVec y₁ y₂) (vacVec C) := by
  rw [selfCross_right]
  simp only [← mulVec_mulVec, ofEquiv_mulVec']
  have e1 : tensorVec (vacVec C) (tensorVec y₁ y₂) ∘ ⇑(Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)).symm.symm =
      tensorVec (tensorVec (vacVec C) y₁) y₂ := by
    funext p; simp [tensorVec, mul_assoc]
  rw [e1, kron_mulVec_tensorVec', one_mulVec, vac_pass_vec hρ]
  have e2 : tensorVec (tensorVec y₁ (vacVec C)) y₂ ∘ ⇑(Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm =
      tensorVec y₁ (tensorVec (vacVec C) y₂) := by
    funext p; simp [tensorVec, mul_assoc]
  rw [e2, kron_mulVec_tensorVec', one_mulVec, vac_pass_vec hρ]
  funext p; simp [tensorVec, mul_assoc]

/-- The vacuum passes the pair from the right: `c_(C,C)(y₁ ⊗ y₂ ⊗ e₀) = e₀ ⊗ y₁ ⊗ y₂`. -/
theorem selfCross_vac_right
    (hρ : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand)
    (transp : (pairCross D (codePK C) * strandCross D (codePK C)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C)
    (y₁ y₂ : Fin n → ℂ) :
    selfCross D (codePK C) *ᵥ tensorVec (tensorVec y₁ y₂) (vacVec C) =
      tensorVec (vacVec C) (tensorVec y₁ y₂) := by
  rw [selfCross_left]
  simp only [← mulVec_mulVec, ofEquiv_mulVec']
  have e1 : tensorVec (tensorVec y₁ y₂) (vacVec C) ∘ ⇑(Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)).symm =
      tensorVec y₁ (tensorVec y₂ (vacVec C)) := by
    funext p; simp [tensorVec, mul_assoc]
  rw [e1, kron_mulVec_tensorVec', one_mulVec, vac_pass_mirror_vec hρ transp]
  have e2 : tensorVec y₁ (tensorVec (vacVec C) y₂) ∘ ⇑(Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm.symm =
      tensorVec (tensorVec y₁ (vacVec C)) y₂ := by
    funext p; simp [tensorVec, mul_assoc]
  rw [e2, kron_mulVec_tensorVec', one_mulVec, vac_pass_mirror_vec hρ transp]
  funext p; simp [tensorVec, mul_assoc]

/-- A tensor of vectors expands in the basis of the right factor. -/
theorem tensorVec_expand_right {α β : Type} [Fintype β] [DecidableEq β] (u : α → ℂ) (k : β → ℂ) :
    tensorVec u k = ∑ b, k b • tensorVec u (Pi.single b 1) := by
  funext p
  simp only [tensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- A tensor of vectors expands in the basis of the left factor. -/
theorem tensorVec_expand_left {α β : Type} [Fintype α] [DecidableEq α] (k : α → ℂ) (u : β → ℂ) :
    tensorVec k u = ∑ a, k a • tensorVec (Pi.single a 1) u := by
  funext p
  simp only [tensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The basis vector at a pair is the tensor of the basis vectors. -/
theorem single_pair (b : Fin n × Fin n) :
    (Pi.single b (1 : ℂ) : Fin n × Fin n → ℂ) = tensorVec (Pi.single b.1 1) (Pi.single b.2 1) :=
  (tensorVec_single b.1 b.2).symm

/-- `c_(C,C)(e₀ ⊗ k) = k ⊗ e₀` for every `k`. -/
theorem selfCross_vac_left_all
    (hρ : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand) (k : Fin n × Fin n → ℂ) :
    selfCross D (codePK C) *ᵥ tensorVec (vacVec C) k = tensorVec k (vacVec C) := by
  rw [tensorVec_expand_right, mulVec_sum, tensorVec_expand_left k]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mulVec_smul, single_pair, selfCross_vac_left hρ, ← single_pair]

/-- `c_(C,C)(k ⊗ e₀) = e₀ ⊗ k` for every `k`. -/
theorem selfCross_vac_right_all
    (hρ : NaturalLeft (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := .tensor pair strand)
      (X' := strand) (codeReader C) strand)
    (transp : (pairCross D (codePK C) * strandCross D (codePK C)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) = (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C)
    (k : Fin n × Fin n → ℂ) :
    selfCross D (codePK C) *ᵥ tensorVec k (vacVec C) = tensorVec (vacVec C) k := by
  rw [tensorVec_expand_left, mulVec_sum, tensorVec_expand_right _ k]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mulVec_smul, single_pair, selfCross_vac_right hρ transp, ← single_pair]

end SymPlGH.Evaluation.Structural

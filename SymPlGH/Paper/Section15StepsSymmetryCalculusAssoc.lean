module

public import SymPlGH.Paper.Section15StepsSymmetryCalculusWords

/-!
# Section 15.11, Lemma 15.44(iii): associativity of the balanced tensor

Carrying past `A` and then past `B` is carrying past `A ⊗ B` with the carried right action (`carry_carry`); carrying
past `𝒩` itself changes nothing (`carry_base`). So the right action of `𝒩` on a joined word is the right action on the
second part carried past the first (`wordR_append`), the balanced tensor of maps of bimodules is a map of bimodules
(`Bimod.bTens`), and the balanced tensor is associative and unital up to the identifications of equal words
(`bTens_assoc`, `tens_nil_left`, `tens_nil_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.NumberedCalculus

open Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

section Generic

theorem nSum4_swap {α : Type} [Fintype α] {M : Type} [AddCommMonoid M] (f : α → α → α → α → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

variable {G : Type} [Fintype G] [DecidableEq G] {m : Matrix G (G × G) ℂ} {one : G → ℂ}
  {A B C C' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype C'] [DecidableEq C']

/-- **Carrying past `A` and then past `B` is carrying past `A ⊗ B`.** -/
theorem carry_carry (Rf : G → Matrix (G × A) (G × A) ℂ) (Rg : G → Matrix (G × B) (G × B) ℂ)
    (h : Matrix (G × C') (G × C) ℂ) :
    nCarry one Rf (nCarry one Rg h) =
      (nCarry one (fun k => nCarry one Rf (Rg k)) h).submatrix
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodAssoc A B C').symm)
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodAssoc A B C).symm) := by
  ext ⟨g, a, b, c'⟩ ⟨g', a', b', c⟩
  simp only [nCarry, asc, nCoeff, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  refine (nSum4_swap _).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring


/-- Carrying commutes with renaming the coordinates of the carried map. -/
theorem carry_reindex {B₁ B₂ C₁ C₂ : Type} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂] [Fintype C₁]
    [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂] (Rf : G → Matrix (G × A) (G × A) ℂ)
    (eV : C₁ ≃ C₂) (eU : B₁ ≃ B₂) (M : Matrix (G × C₂) (G × B₂) ℂ) :
    nCarry one Rf (M.submatrix (Equiv.prodCongr (Equiv.refl G) eV) (Equiv.prodCongr (Equiv.refl G) eU)) =
      (nCarry one Rf M).submatrix (Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr (Equiv.refl A) eV))
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr (Equiv.refl A) eU)) := by
  ext ⟨g, a, c⟩ ⟨g', a', b⟩
  simp only [nCarry, asc, nCoeff, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply]

/-- Carrying with a renamed right action. -/
theorem carry_family_reindex {A₁ : Type} [Fintype A₁] [DecidableEq A₁] (Rg : G → Matrix (G × A) (G × A) ℂ)
    (e : A₁ ≃ A) (h : Matrix (G × C') (G × C) ℂ) :
    nCarry one (fun k => (Rg k).submatrix (Equiv.prodCongr (Equiv.refl G) e) (Equiv.prodCongr (Equiv.refl G) e)) h =
      (nCarry one Rg h).submatrix (Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr e (Equiv.refl C')))
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr e (Equiv.refl C))) := by
  ext ⟨g, a, c⟩ ⟨g', a', b⟩
  simp only [nCarry, asc, nCoeff, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply]

/-- Carrying a map beside an identity. -/
theorem carry_kron_one {D' : Type} [Fintype D'] [DecidableEq D'] (Rf : G → Matrix (G × A) (G × A) ℂ)
    (g : Matrix (G × C') (G × C) ℂ) :
    nCarry one Rf (asc (g ⊗ₖ (1 : Matrix D' D' ℂ))) =
      (asc (nCarry one Rf g ⊗ₖ (1 : Matrix D' D' ℂ))).submatrix
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodAssoc A C' D').symm)
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodAssoc A C D').symm) := by
  ext ⟨g₀, a, c, d⟩ ⟨g₁, a', c'', d'⟩
  simp only [nCarry, asc, nCoeff, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply,
    Matrix.one_apply]
  split_ifs <;> simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]

end Generic


section Reindex

variable {G : Type} [Fintype G] [DecidableEq G] {A A' B C W W' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]

theorem asc_asc_kron (f : Matrix (G × A') (G × A) ℂ) :
    asc (asc (f ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix C C ℂ)) =
      (asc (f ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ))).submatrix
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodAssoc A' B C))
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodAssoc A B C)) := by
  ext ⟨g, ⟨a, b⟩, c⟩ ⟨g', ⟨a', b'⟩, c'⟩
  simp only [asc, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Prod.mk.injEq]
  by_cases h1 : b = b' <;> by_cases h2 : c = c' <;> simp [h1, h2]

theorem asc_submatrix_kron {B₁ B₂ C₁ C₂ : Type} (Ψ : Matrix (G × C₂) (G × B₂) ℂ) (e₁ : C₁ ≃ C₂)
    (e₂ : B₁ ≃ B₂) :
    asc ((Ψ.submatrix (Equiv.prodCongr (Equiv.refl G) e₁) (Equiv.prodCongr (Equiv.refl G) e₂)) ⊗ₖ
        (1 : Matrix C C ℂ)) =
      (asc ((Ψ.submatrix (Equiv.prodCongr (Equiv.refl G) (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl G)
        (Equiv.refl _))) ⊗ₖ (1 : Matrix C C ℂ))).submatrix
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr e₁ (Equiv.refl C)))
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr e₂ (Equiv.refl C))) := by
  ext ⟨g, x, c⟩ ⟨g', y, c'⟩
  simp only [asc, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply]

theorem asc_kron_reindex (f : Matrix (G × A') (G × A) ℂ) (e : W ≃ B × C) :
    asc (f ⊗ₖ (1 : Matrix W W ℂ)) =
      (asc (f ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ))).submatrix
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr (Equiv.refl A') e))
        (Equiv.prodCongr (Equiv.refl G) (Equiv.prodCongr (Equiv.refl A) e)) := by
  ext ⟨g, a, w⟩ ⟨g', a', w'⟩
  simp only [asc, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply, EmbeddingLike.apply_eq_iff_eq]

theorem submatrix_prodCongr_refl {P Q : Type} (M : Matrix (G × P) (G × Q) ℂ) :
    M.submatrix (Equiv.prodCongr (Equiv.refl G) (Equiv.refl P)) (Equiv.prodCongr (Equiv.refl G) (Equiv.refl Q)) = M := by
  ext a b; rfl

end Reindex


section Words

variable {D : Data}

instance wordOf_nil_unique : Unique (wordOf D.X []) := inferInstanceAs (Unique Unit)

/-- **Carrying past `𝒩` itself changes nothing**, on maps commuting with the left action. -/
theorem join_carry_base {U' V' : List D.ι} {g : Matrix (wordSpace D V') (wordSpace D U') ℂ} (hg : LeftLin D.m g) :
    wordJoin D (U := []) (V := []) (nCarry D.one (baseR D) g) = g := by
  ext ⟨g₀, v⟩ ⟨g₁, u⟩
  conv_rhs => rw [nDecomp D.alg hg]
  simp only [wordJoin, splitEq, nCarry, asc, baseR, nCoeff, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodAssoc_symm_apply, wordAppend, Equiv.symm_symm, Equiv.uniqueProd_apply, Matrix.one_apply_eq,
    mul_one, Equiv.uniqueProd_symm_apply, Matrix.one_apply]
  rw [if_pos (Subsingleton.elim _ _)]
  simp only [mul_one]
  rfl

/-- **The right action on a joined word** is the right action on the second part carried past the first. -/
theorem wordR_append : ∀ (U U' : List D.ι) (n : D.G),
    wordR D (U ++ U') n = wordJoin D (nCarry D.one (wordR D U) (wordR D U' n))
  | [], U', n => (join_carry_base ((wordR_isRAct D U').left · n)).symm
  | a :: U, U', n => by
      show nCarry D.one (D.rAct a) (wordR D (U ++ U') n) = _
      rw [wordR_append U U' n]
      unfold wordJoin splitEq
      rw [carry_reindex, carry_carry]
      ext ⟨g₀, x, w⟩ ⟨g₁, x', w'⟩
      simp only [Matrix.submatrix_apply, splitEq, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
        Equiv.prodAssoc_symm_apply, wordAppend, Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
      rfl

/-- **The balanced tensor of maps of bimodules is a map of bimodules.** -/
theorem Bimod.bTens {U U' V V' : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ}
    {g : Matrix (wordSpace D V') (wordSpace D U') ℂ} (hf : Bimod D f) (hg : Bimod D g) :
    Bimod D (NumberedCalculus.bTens D f g) := by
  refine ⟨leftLin_tens hf.1, fun n => ?_⟩
  have hU := wordR_isRAct D U
  have hV := wordR_isRAct D V
  rw [wordR_append, wordR_append]
  simp only [NumberedCalculus.bTens, join_mul]
  congr 1
  rw [Matrix.mul_assoc, nCarry_mul D.alg hU ((wordR_isRAct D U').left · n) hg.1, hg.2 n,
    ← nCarry_mul D.alg hU hg.1 ((wordR_isRAct D V').left · n), ← Matrix.mul_assoc, carry_comm f hf.2,
    Matrix.mul_assoc]

/-- The balanced tensor `f ⊗ (g ⊗ h)` on split coordinates. -/
theorem tens_tens_right {U U' U'' V V' V'' : List D.ι} (f : Matrix (wordSpace D V) (wordSpace D U) ℂ)
    (g : Matrix (wordSpace D V') (wordSpace D U') ℂ) (h : Matrix (wordSpace D V'') (wordSpace D U'') ℂ) :
    NumberedCalculus.bTens D f (NumberedCalculus.bTens D g h) =
      (asc (f ⊗ₖ (1 : Matrix (wordOf D.X V' × wordOf D.X V'') (wordOf D.X V' × wordOf D.X V'') ℂ)) *
        nCarry D.one (wordR D U) (asc (g ⊗ₖ (1 : Matrix (wordOf D.X V'') (wordOf D.X V'') ℂ)) *
          nCarry D.one (wordR D U') h)).submatrix
        (Equiv.prodCongr (Equiv.refl D.G) ((wordAppend D.X V (V' ++ V'')).trans
          (Equiv.prodCongr (Equiv.refl _) (wordAppend D.X V' V''))))
        (Equiv.prodCongr (Equiv.refl D.G) ((wordAppend D.X U (U' ++ U'')).trans
          (Equiv.prodCongr (Equiv.refl _) (wordAppend D.X U' U'')))) := by
  unfold NumberedCalculus.bTens wordJoin splitEq
  rw [carry_reindex, asc_kron_reindex f (wordAppend D.X V' V''), Matrix.submatrix_mul_equiv,
    Matrix.submatrix_submatrix]
  rfl


/-- The balanced tensor `(f ⊗ g) ⊗ h` on split coordinates. -/
theorem tens_tens_left {U U' U'' V V' V'' : List D.ι} (f : Matrix (wordSpace D V) (wordSpace D U) ℂ)
    {g : Matrix (wordSpace D V') (wordSpace D U') ℂ} {h : Matrix (wordSpace D V'') (wordSpace D U'') ℂ}
    (hg : LeftLin D.m g) (hh : LeftLin D.m h) :
    NumberedCalculus.bTens D (NumberedCalculus.bTens D f g) h =
      (asc (f ⊗ₖ (1 : Matrix (wordOf D.X V' × wordOf D.X V'') (wordOf D.X V' × wordOf D.X V'') ℂ)) *
        nCarry D.one (wordR D U) (asc (g ⊗ₖ (1 : Matrix (wordOf D.X V'') (wordOf D.X V'') ℂ)) *
          nCarry D.one (wordR D U') h)).submatrix
        (Equiv.prodCongr (Equiv.refl D.G) ((wordAppend D.X (V ++ V') V'').trans
          ((Equiv.prodCongr (wordAppend D.X V V') (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))))
        (Equiv.prodCongr (Equiv.refl D.G) ((wordAppend D.X (U ++ U') U'').trans
          ((Equiv.prodCongr (wordAppend D.X U U') (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))) := by
  have hR : wordR D (U ++ U') = fun k => wordJoin D (nCarry D.one (wordR D U) (wordR D U' k)) :=
    funext (wordR_append U U')
  have hcc := carry_carry (one := D.one) (wordR D U) (wordR D U') h
  have hX : nCarry D.one (fun k => nCarry D.one (wordR D U) (wordR D U' k)) h =
      (nCarry D.one (wordR D U) (nCarry D.one (wordR D U') h)).submatrix
        (Equiv.prodCongr (Equiv.refl D.G) (Equiv.prodAssoc _ _ _))
        (Equiv.prodCongr (Equiv.refl D.G) (Equiv.prodAssoc _ _ _)) := by
    rw [hcc, Matrix.submatrix_submatrix]
    ext a b
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
      id, Equiv.symm_apply_apply]
  have hk := carry_kron_one (one := D.one) (D' := wordOf D.X V'') (wordR D U) g
  have hk' : asc (nCarry D.one (wordR D U) g ⊗ₖ (1 : Matrix (wordOf D.X V'') (wordOf D.X V'') ℂ)) =
      (nCarry D.one (wordR D U) (asc (g ⊗ₖ (1 : Matrix (wordOf D.X V'') (wordOf D.X V'') ℂ)))).submatrix
        (Equiv.prodCongr (Equiv.refl D.G) (Equiv.prodAssoc _ _ _))
        (Equiv.prodCongr (Equiv.refl D.G) (Equiv.prodAssoc _ _ _)) := by
    rw [hk, Matrix.submatrix_submatrix]
    ext a b
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
      id, Equiv.symm_apply_apply]
  have hM : asc ((asc (f ⊗ₖ (1 : Matrix (wordOf D.X V') (wordOf D.X V') ℂ)) * nCarry D.one (wordR D U) g) ⊗ₖ
      (1 : Matrix (wordOf D.X V'') (wordOf D.X V'') ℂ)) =
      asc (asc (f ⊗ₖ (1 : Matrix (wordOf D.X V') (wordOf D.X V') ℂ)) ⊗ₖ
        (1 : Matrix (wordOf D.X V'') (wordOf D.X V'') ℂ)) *
      asc (nCarry D.one (wordR D U) g ⊗ₖ (1 : Matrix (wordOf D.X V'') (wordOf D.X V'') ℂ)) := by
    rw [asc_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold NumberedCalculus.bTens wordJoin splitEq
  rw [asc_submatrix_kron, hR]
  unfold wordJoin splitEq
  rw [carry_family_reindex, hX]
  rw [submatrix_prodCongr_refl]
  rw [hM, asc_asc_kron, hk', ← nCarry_mul D.alg (wordR_isRAct D U) (carry_left D.alg (wordR_isRAct D U') h)
    (leftLin_asc_kron hg)]
  simp only [Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix, ← Matrix.mul_assoc]
  simp only [← Equiv.coe_trans, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix]
  rfl


theorem split3_assoc (U U' U'' : List D.ι) (x : wordOf D.X (U ++ U' ++ U'')) :
    ((wordAppend D.X (U ++ U') U'').trans ((Equiv.prodCongr (wordAppend D.X U U') (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _))) x =
      ((wordAppend D.X U (U' ++ U'')).trans (Equiv.prodCongr (Equiv.refl _) (wordAppend D.X U' U'')))
        (wordAssoc D.X U U' U'' x) := by
  obtain ⟨h1, h2, h3⟩ := wordAppend_assoc D.X U U' U'' x
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_apply]
  rw [h1, h2, h3]

/-- **The balanced tensor is associative**, up to the identification of equal words. -/
theorem bTens_assoc {U U' U'' V V' V'' : List D.ι} (f : Matrix (wordSpace D V) (wordSpace D U) ℂ)
    {g : Matrix (wordSpace D V') (wordSpace D U') ℂ} {h : Matrix (wordSpace D V'') (wordSpace D U'') ℂ}
    (hg : LeftLin D.m g) (hh : LeftLin D.m h) :
    NumberedCalculus.bTens D (NumberedCalculus.bTens D f g) h =
      (NumberedCalculus.bTens D f (NumberedCalculus.bTens D g h)).submatrix
        (Equiv.prodCongr (Equiv.refl D.G) (wordAssoc D.X V V' V''))
        (Equiv.prodCongr (Equiv.refl D.G) (wordAssoc D.X U U' U'')) := by
  rw [tens_tens_left f hg hh, tens_tens_right, Matrix.submatrix_submatrix]
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
  rw [split3_assoc, split3_assoc]


end Words

end SymPlGH.Paper.Section15Steps.NumberedCalculus

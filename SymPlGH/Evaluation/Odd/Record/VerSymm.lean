module

public import SymPlGH.Evaluation.Odd.Record.VerSiteCoords

/-!
# The symmetry of two letters in the fibre

Theorem 13.32 and Lemma 15.16 (the symmetry by cabling).

The lift of the letter symmetry `symm a c` is the symmetry of the ranges of the two letters
(`VWord.lift_sym`), so the letter symmetry is the crossing of the two one-letter lists of the realization of the
lists of letters (`VWord.cross_sym`), and the fibre reads it as the super flip (`VWord.psi_sym`,
`VWord.Phi_sym_aux`, from `Pair.ListRealization.psi_cross`, `Pair.ListRealization.Phi_cross`), the graded exchange
of the sites (`VWord.Phi_sym`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx WordSiteIdx SiteMatrix siteSwap siteParity sgn)
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} (H : CrossingLaws D)

/-- A morphism sandwiched by transports equals the morphism sandwiched by the composite transports.
-/
theorem cast_sandwich {C : Type*} [Category C] {A A₁ A' B' B₁ B : C} (h3 : A = A₁) (h4 : A₁ = A')
    (f : A' ⟶ B') (h5 : B' = B₁) (h6 : B₁ = B) :
    eqToHom h3 ≫ (eqToHom h4 ≫ f ≫ eqToHom h5) ≫ eqToHom h6 = eqToHom (h3.trans h4) ≫ f ≫ eqToHom (h5.trans h6) := by
  subst h3 h4 h5 h6; simp

/-- **The lift of the letter symmetry is the symmetry of the ranges.** -/
theorem lift_sym (a c : Fin D.G.pieces) :
    lift H (U := [a, c]) (V := [c, a]) (sym a c) = cTinv H [a] [c] ≫ (β_ (X H [a]) (X H [c])).hom ≫ cT H [c] [a] := by
  apply ext_undR
  rw [undR_comp, undR_comp, undR_lift, undR_cT, undR_cTinv]
  change _ = _ ≫ (((𝟙 _ ⊗ₘ 𝟙 _) ≫
      ((α_ _ _ _).hom ≫ letter a ◁ ((λ_ (letter c ⊗ 𝟙_ (VWord laws D))).hom ≫ (ρ_ _).inv) ≫ (α_ _ _ _).inv ≫
        hb a (letter c ⊗ 𝟙_ (VWord laws D)) ▷ 𝟙_ (VWord laws D) ≫ (α_ _ _ _).hom))) ≫ _
  rw [hb_cons, hb_nil]
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, MonoidalCategory.whiskerRight_id, associator_hom', associator_inv', leftUnitor_hom',
    rightUnitor_hom', rightUnitor_inv', whiskerLeft_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  exact Eq.trans rfl (cast_sandwich _ _ (sym a c) _ _).symm

/-- **The crossing of two one-letter lists is the letter symmetry.** -/
theorem cross_sym (a c : Fin D.G.pieces) : (listRealization D).cross (centralLetters H) [a] [c] = sym a c :=
  lift_injective H (((listRealization D).lift_cross (centralLetters H) [a] [c]).trans (lift_sym H a c).symm)

omit H in
/-- The averaged sign identity `(1 + sgn e + sgn f - sgn e sgn f)/2 = sgn (e f)`. -/
theorem sgn_half (e f : ZMod 2) :
    (1 / 2 : ℂ) * (1 + sgn ℂ e + sgn ℂ f - sgn ℂ e * sgn ℂ f) = sgn ℂ (e * f) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h e with rfl | rfl <;> rcases h f with rfl | rfl <;> norm_num [sgn]

variable {H} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))
  {Wa : ∀ a : Fin D.G.pieces, Matrix (SiteIdx (sites D) a) (Fin (nn ω [a])) ℂ}

/-- The concatenation map of a one-piece word with the empty word is the right unitor. -/
theorem cT_single_nil (a : Fin D.G.pieces) : cT H [a] [] = (ρ_ (X H [a])).hom :=
  (listRealization D).cT_single_nil (centralLetters H) rightUnitor_eqToHom a

/-- The concatenation coordinates of a one-piece word with the empty word are a reindexing. -/
theorem Kmat_single_nil (a : Fin D.G.pieces) :
    Kmat ω [a] [] = ofEquiv ((Equiv.prodCongr (Equiv.refl _) (finCongr (nn_nil ω))).trans
      (Equiv.prodUnique (Fin (nn ω [a])) (Fin 1))) :=
  (listRealization D).Kmat_single_nil ω rightUnitor_eqToHom a

/-- The word chart of a one-piece word is its letter chart, reindexed. -/
theorem Wword_single (a : Fin D.G.pieces) :
    Wword ω Wa [a] = ofEquiv (Equiv.prodUnique (SiteIdx (sites D) a) Unit).symm * Wa a := by
  rw [ofEquiv_mul]
  exact (Wword_eq ω Wa [a]).trans ((listRealization D).Wword_single ω (siteCoords D) (Wa := Wa) rightUnitor_eqToHom a)

/-- The sign of a site of a piece. -/
abbrev siteSign (a : Fin D.G.pieces) : Matrix (SiteIdx (sites D) a) (SiteIdx (sites D) a) ℂ :=
  diagonal fun x => sgn ℂ (siteParity (sites D) x)

/-- The site coordinates of the symmetry of two pieces. -/
theorem Phi_sym_aux (a c : Fin D.G.pieces) :
    Phi ω Wa (U := [a] ++ [c]) (V := [c] ++ [a]) (sym a c) =
      (Wa c ⊗ₖ Wword ω Wa [a]) * superFlipFin (ω.γ (X H [a])) (ω.γ (X H [c])) * (Wa a ⊗ₖ Wword ω Wa [c])ᴴ := by
  rw [Phi_eq, Wword_eq, Wword_eq]
  exact (congrArg ((listRealization D).Phi ω (siteCoords D) Wa (U := [a] ++ [c]) (V := [c] ++ [a]))
    (cross_sym H a c).symm).trans ((listRealization D).Phi_cross ω (siteCoords D) a c)

omit H in
/-- Expansion of a conjugated difference of Kronecker products. -/
theorem conj_expand {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
    [DecidableEq n] [DecidableEq m'] [DecidableEq n']
    (A : Matrix m' m ℂ) (C : Matrix n' n ℂ) (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1) (P : Matrix m' m' ℂ)
    (Q : Matrix n' n' ℂ) :
    (1 + (Aᴴ * P * A) ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ (Cᴴ * Q * C) - (Aᴴ * P * A) ⊗ₖ (Cᴴ * Q * C)) =
      (A ⊗ₖ C)ᴴ * (1 + P ⊗ₖ (1 : Matrix n' n' ℂ) + (1 : Matrix m' m' ℂ) ⊗ₖ Q - P ⊗ₖ Q) * (A ⊗ₖ C) := by
  rw [conjTranspose_kronecker]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    ← mul_kronecker_mul, hA, hC, one_kronecker_one]

omit H in
/-- The averaged sign of a pair of sites is the sign of the product of their parities. -/
theorem sign_diag (a c : Fin D.G.pieces) :
    (1 / 2 : ℂ) • (1 + siteSign a ⊗ₖ (1 : Matrix (SiteIdx (sites D) c) (SiteIdx (sites D) c) ℂ) +
      (1 : Matrix (SiteIdx (sites D) a) (SiteIdx (sites D) a) ℂ) ⊗ₖ siteSign c - siteSign a ⊗ₖ siteSign c) =
      diagonal fun p : SiteIdx (sites D) a × SiteIdx (sites D) c =>
        sgn ℂ (siteParity (sites D) p.1 * siteParity (sites D) p.2) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  by_cases h1 : x = x' <;> by_cases h2 : y = y'
  · subst h1 h2
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, kroneckerMap_apply,
      diagonal_apply_eq, mul_one, one_mul, smul_eq_mul]
    rw [← sgn_half]
  · simp [h2, Matrix.one_apply, diagonal_apply]
  · simp [h1, Matrix.one_apply, diagonal_apply]
  · simp [h1, h2]

variable {ω} (hWa : ∀ a, (Wa a)ᴴ * Wa a = 1 ∧ Wa a * (Wa a)ᴴ = 1)
  (hpar : ∀ a, Wa a * ω.γ (X H [a]) * (Wa a)ᴴ = siteSign a)
include hWa hpar

/-- **The fibre reads the letter symmetry as the graded exchange of the sites.** -/
theorem Phi_sym (a c : Fin D.G.pieces) :
    Phi ω Wa (U := [a] ++ [c]) (V := [c] ++ [a]) (sym a c) = siteSwap (S := sites D) a c := by
  have hγ : ∀ b, ω.γ (X H [b]) = (Wa b)ᴴ * siteSign b * Wa b := fun b => by
    rw [← hpar b, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hWa b).1, Matrix.one_mul, Matrix.mul_assoc,
      (hWa b).1, Matrix.mul_one]
  rw [Phi_sym_aux, Wword_single, Wword_single, superFlipFin, hγ a, hγ c,
    conj_expand _ _ (hWa a).1 (hWa c).1]
  set A := Wa a
  set C := Wa c
  set Ea := ofEquiv (Equiv.prodUnique (SiteIdx (sites D) a) Unit).symm
  set Ec := ofEquiv (Equiv.prodUnique (SiteIdx (sites D) c) Unit).symm
  set M := (1 + siteSign a ⊗ₖ (1 : Matrix (SiteIdx (sites D) c) (SiteIdx (sites D) c) ℂ) +
      (1 : Matrix (SiteIdx (sites D) a) (SiteIdx (sites D) a) ℂ) ⊗ₖ siteSign c - siteSign a ⊗ₖ siteSign c)
  have h1 := kron_comm_ofEquiv C (Ea * A)
  have h2 : ((Ea * A) ⊗ₖ C) * (A ⊗ₖ C)ᴴ = Ea ⊗ₖ (1 : Matrix (SiteIdx (sites D) c) (SiteIdx (sites D) c) ℂ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_assoc, (hWa a).2, Matrix.mul_one, (hWa c).2]
  have h3 : (A ⊗ₖ C) * (A ⊗ₖ (Ec * C))ᴴ = (1 : Matrix (SiteIdx (sites D) a) (SiteIdx (sites D) a) ℂ) ⊗ₖ Ecᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_mul, ← mul_kronecker_mul, (hWa a).2, ← Matrix.mul_assoc,
      (hWa c).2, Matrix.one_mul]
  calc (C ⊗ₖ (Ea * A)) * (ofEquiv (Equiv.prodComm (Fin (ω.n (X H [a]))) (Fin (ω.n (X H [c])))) *
        (1 / 2 : ℂ) • ((A ⊗ₖ C)ᴴ * M * (A ⊗ₖ C))) * (A ⊗ₖ (Ec * C))ᴴ
      = ((C ⊗ₖ (Ea * A)) * ofEquiv (Equiv.prodComm (Fin (ω.n (X H [a]))) (Fin (ω.n (X H [c]))))) *
          (A ⊗ₖ C)ᴴ * ((1 / 2 : ℂ) • M) * ((A ⊗ₖ C) * (A ⊗ₖ (Ec * C))ᴴ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ofEquiv (Equiv.prodComm (SiteIdx (sites D) a × Unit) (SiteIdx (sites D) c)) *
          (Ea ⊗ₖ (1 : Matrix (SiteIdx (sites D) c) (SiteIdx (sites D) c) ℂ)) *
          ((1 / 2 : ℂ) • M) * ((1 : Matrix (SiteIdx (sites D) a) (SiteIdx (sites D) a) ℂ) ⊗ₖ Ecᴴ) := by
        rw [h1, h3, Matrix.mul_assoc (ofEquiv _), h2]
    _ = siteSwap (S := sites D) a c := by
        rw [sign_diag, ← ofEquiv_refl, ← ofEquiv_refl, ofEquiv_adj, ofEquiv_prod, ofEquiv_prod, ofEquiv_trans,
          ofEquiv_mul, mul_ofEquiv]
        ext ⟨y1, y2, u⟩ ⟨x1, x2, v⟩
        simp only [Matrix.submatrix_apply, diagonal_apply, siteSwap, Matrix.of_apply, id, Equiv.symm_trans_apply,
          Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
          Equiv.symm_symm, Equiv.prodUnique_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.swap, Prod.mk.injEq]
        by_cases h1 : y2 = x1 <;> by_cases h2 : y1 = x2 <;> simp [h1, h2]

end VWord

end SymPlGH.Evaluation.Odd.Record

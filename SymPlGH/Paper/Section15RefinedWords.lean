module

public import SymPlGH.Evaluation.Odd.Fine.RefinedWordBridge
public import SymPlGH.Evaluation.Odd.Fine.OldOpeningReindex

/-!
# The word carriers of the refined letters on the coordinates of the old word carriers

Let carriers `P a` of a family `F` be passed by new codes `G` (`Q a`, braided by the mixed crossings), so that
`P' a := P a ⊕ Q a` are carriers of the family of both. The word carrier of a word `w` in the letters `P' a`
has the coordinates of the word carrier in the letters `P a` (`wordPassed_Y_eq`). Read on those coordinates
(`refinedWordCar`), it restricts to the old word carrier on the old codes (`refinedWordCar_restrict`), is passed by
the refined component (`refinedWordCar_pass`), and its opening is isomorphic to the opening of the refined word
carrier by the permutation of the coordinates (`refinedWordIso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {F : CodeFamily σ} {G : CodeFamily τ} {C : MixedCrossing F G}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {n' : ℕ} {sort' : Fin (n' + 2) → σ ⊕ τ} {k' : ℕ} (R' : (F.sum G C).SlotResolution sort' k') {r' : ℕ}
  {V' : Matrix (Fin k') (Fin r') ℂ} (hV' : CornerData R'.refAlg V') (hp' : V' * V'ᴴ ∈ R'.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (P : ∀ a, F.Carrier (Y a)) (Q : ∀ a, G.Carrier (Y a))
  (bon : ∀ a s t, ProbeHalfBraid (C.mix s t) ((P a).pass s) ((Q a).pass t))
  (bno : ∀ a s t, ProbeHalfBraid (C.mix s t)ᴴ ((Q a).pass t) ((P a).pass s))
  (pass : ∀ a, CPass R V (P a)) (pass' : ∀ a, CPass R' V' (Carrier.sum C (P a) (Q a) (bon a) (bno a)))

set_option hygiene false in
local notation "wP" => wordPassed R hV hp P pass

set_option hygiene false in
local notation "wP'" => wordPassed R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass'

/-- The coordinates of the old word carrier as those of the refined one. -/
def wordEquiv (w : Word L) : (wP w).Y ≃ (wP' w).Y :=
  Equiv.cast (wordPassed_Y_eq R hV hp R' hV' hp' P Q bon bno pass pass' w).symm

/-- **The refined word carrier on the coordinates of the old word carrier.** -/
def refinedWordCar (w : Word L) : (F.sum G C).Carrier (wP w).Y :=
  (wP' w).car.ofEquiv (wordEquiv R hV hp R' hV' hp' P Q bon bno pass pass' w)

/-- **The refined word carrier restricts to the old word carrier on the old codes.** -/
theorem refinedWordCar_pass_inl (w : Word L) (s : σ) :
    (refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass' w).pass (Sum.inl s) = (wP w).car.pass s := by
  ext ⟨y, a⟩ ⟨b, y'⟩
  rw [refinedWordCar, Carrier.ofEquiv_pass]
  change (wP' w).car.pass (Sum.inl s) (wordEquiv R hV hp R' hV' hp' P Q bon bno pass pass' w y, a)
      (b, wordEquiv R hV hp R' hV' hp' P Q bon bno pass pass' w y') = _
  exact (wordPassed_pass_cast R hV hp R' hV' hp' P Q bon bno pass pass' w s y a b y').symm

/-- **The refined component passes the refined word carrier on the old coordinates.** -/
theorem refinedWordCar_cpass (w : Word L) :
    CPass R' V' (refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass' w) := by
  have h := (wP' w).pass
  unfold CPass PassesCarrier at h ⊢
  rw [refinedWordCar, compPass_ofEquiv, openedRight_reindex, h]
  ext ⟨i, y⟩ ⟨j, y'⟩
  simp [Matrix.one_apply, (wordEquiv R hV hp R' hV' hp' P Q bon bno pass pass' w).injective.eq_iff]

section Perm

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {E : CodeFamily ρ} {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- The matrix of a bijection of coordinates, `M y y' = [y = e y']`. -/
def coordPerm (e : Y₁ ≃ Y₂) : Matrix Y₂ Y₁ ℂ := (1 : Matrix Y₂ Y₂ ℂ).submatrix id e

theorem coordPerm_symm_eq (e : Y₁ ≃ Y₂) : coordPerm e.symm = (1 : Matrix Y₂ Y₂ ℂ).submatrix e id := by
  ext y b
  simp only [coordPerm, Matrix.submatrix_apply, id, Matrix.one_apply, Equiv.eq_symm_apply]

theorem coordPerm_mul_symm (e : Y₁ ≃ Y₂) : coordPerm e * coordPerm e.symm = 1 := by
  rw [coordPerm_symm_eq, coordPerm]
  ext a b
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ← Equiv.symm_apply_eq, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Equiv.apply_symm_apply]

theorem coordPerm_symm_mul (e : Y₁ ≃ Y₂) : coordPerm e.symm * coordPerm e = 1 := by
  have h := coordPerm_mul_symm e.symm
  rwa [Equiv.symm_symm] at h

/-- **The bijection of coordinates is a map from a carrier read on new coordinates.** -/
theorem hom_coordPerm (e : Y₁ ≃ Y₂) (P : E.Carrier Y₂) : Carrier.Hom (P.ofEquiv e) P (coordPerm e) := by
  intro s a b
  have hb : passageBlock ((P.ofEquiv e).pass s) a b = (passageBlock (P.pass s) a b).submatrix e e := by
    ext; rfl
  rw [hb]
  ext i j
  simp only [Matrix.mul_apply, coordPerm, Matrix.submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, ← Equiv.symm_apply_eq, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Equiv.apply_symm_apply]
  simp only [Equiv.symm_apply_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem hom_coordPerm_symm (e : Y₁ ≃ Y₂) (P : E.Carrier Y₂) :
    Carrier.Hom P (P.ofEquiv e) (coordPerm e.symm) := by
  intro s a b
  have h := hom_coordPerm e P s a b
  have := congrArg (fun M => coordPerm e.symm * M * coordPerm e.symm) h
  simp only [Matrix.mul_assoc, coordPerm_mul_symm, Matrix.mul_one] at this
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, coordPerm_symm_mul, Matrix.one_mul] at this
  exact this.symm

end Perm

/-- **The opening of the refined word carrier on the old coordinates is the opening of the refined word carrier.** -/
def refinedWordIso (w : Word L) :
    FO R' hV' hp' (refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass' w)
        (refinedWordCar_cpass R hV hp R' hV' hp' P Q bon bno pass pass' w) ≅
      (carrierOpening R' hV' hp').obj (wP' w) where
  hom := carrierHom R' hV' hp' (hom_coordPerm _ _) _ _
  inv := carrierHom R' hV' hp' (hom_coordPerm_symm _ _) _ _
  hom_inv_id := by
    apply BimCat.mat_injective
    erw [BimCat.mat_comp, mat_carrierHom, mat_carrierHom, ← mul_kronecker_mul, Matrix.one_mul, coordPerm_symm_mul,
      one_kronecker_one]
    rfl
  inv_hom_id := by
    apply BimCat.mat_injective
    erw [BimCat.mat_comp, mat_carrierHom, mat_carrierHom, ← mul_kronecker_mul, Matrix.one_mul, coordPerm_mul_symm,
      one_kronecker_one]
    rfl

end SymPlGH.Paper.Section15

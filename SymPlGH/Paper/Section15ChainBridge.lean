module

public import SymPlGH.Paper.Section15OpenHom
public import SymPlGH.Paper.Section15RefinedWordsTensor
public import SymPlGH.Paper.Section15RefineTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization of words along the chain into a refined reference

Let carriers `P a` of a family `F` be passed by new codes `G` (`Q a`), and let `R'` be a slot resolution of the family
of both with a column chain `Cn` from the reference of `R` (Lemma 15.17, step 15.p.4: the numbering of the centre is
adjoined). For a corner `V'` of the refined reference under the image of the corner `V`:

* `chainNat f`: a map of words of the opened letters at `V` is **realizable along the chain** when the realization of
  its reading on the openings of the word carriers, cut by `V'`, commutes with the opened right actions of the refined
  reference through the refined word carriers (`CutNatural`);
* `chainMap f`: its realization, the refined map of its reading (`refineBim`), read back on the words of the refined
  letters through the comparisons of the refined word carriers on the old coordinates (`refinedWordIso`);
* `chainMap_id`, `chainMap_comp`, `chainMap_add`, `chainMap_smul`: the realization is a linear functor.
-/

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
  (Cn : RefChain R ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol)

set_option hygiene false in
local notation "A₀" => carrierLetters R hV hp P pass

set_option hygiene false in
local notation "A₁" => carrierLetters R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass'

set_option hygiene false in
local notation "rC" => refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass'

set_option hygiene false in
local notation "rCp" => refinedWordCar_cpass R hV hp R' hV' hp' P Q bon bno pass pass'

set_option hygiene false in
local notation "rIso" => refinedWordIso R hV hp R' hV' hp' P Q bon bno pass pass'

set_option hygiene false in
local notation "eW'" => wordOpenIso R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass'

/-- **A map of words realizable along the chain**: the realization of its reading on the openings of the word
carriers, cut by the refined corner, commutes with the opened right actions of the refined reference. -/
def chainNat {X Z : BalObj A₀} (f : X ⟶ Z) : Prop :=
  CutNatural Cn V' (rC X.word) (rC Z.word) (cornerExtend V (fmat (openHom f)))

/-- **The realization of a map of words along the chain.** -/
def chainMap {X Z : BalObj A₀} (f : X ⟶ Z) (h : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f) :
    wcast A₁ X ⟶ wcast A₁ Z :=
  ((eW' X.word).hom ≫ (rIso X.word).inv ≫
    refineBim Cn hV hp hV' hp' (passP' := rCp X.word) (passQ' := rCp Z.word) (openHom f) h ≫
      (rIso Z.word).hom ≫ (eW' Z.word).inv : (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo)

/-- Equal maps of openings have equal refined maps. -/
theorem refineBim_congr {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    {P₁ : F.Carrier Y₁} {P₂ : F.Carrier Y₂} {P₁' : (F.sum G C).Carrier Y₁} {P₂' : (F.sum G C).Carrier Y₂}
    {p₁ : CPass R V P₁} {p₂ : CPass R V P₂} {p₁' : CPass R' V' P₁'} {p₂' : CPass R' V' P₂'}
    {φ ψ : FO R hV hp P₁ p₁ ⟶ FO R hV hp P₂ p₂} (e : φ = ψ) (hφ hψ) :
    refineBim Cn hV hp hV' hp' (passP' := p₁') (passQ' := p₂') φ hφ =
      refineBim Cn hV hp hV' hp' (passP' := p₁') (passQ' := p₂') ψ hψ := by
  subst e; rfl

variable {R hV hp R' hV' hp' P Q bon bno pass pass' Cn}
variable {X Z W : BalObj A₀}

/-- Realizability is kept by composites. -/
theorem chainNat_comp {f : X ⟶ Z} {g : Z ⟶ W} (hf : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f)
    (hg : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn g) :
    chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn (f ≫ g) := by
  unfold chainNat
  rw [openHom_comp]
  exact cutNatural_comp Cn hV hp hV' hp' _ _ hf hg

/-- **The realization of a composite is the composite of the realizations.** -/
theorem chainMap_comp {f : X ⟶ Z} {g : Z ⟶ W} (hf : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f)
    (hg : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn g)
    (h : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn (f ≫ g)) :
    chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn (f ≫ g) h =
      chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn f hf ≫
        chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn g hg := by
  unfold chainMap
  rw [refineBim_congr R hV hp R' hV' hp' Cn (openHom_comp f g) h (by
    unfold chainNat at hf hg; exact cutNatural_comp Cn hV hp hV' hp' _ _ hf hg)]
  erw [refineBim_comp Cn hV hp hV' hp' (passQ' := rCp Z.word) _ _ hf hg]
  change _ = ((_ ≫ _ ≫ _ ≫ _ ≫ (eW' Z.word).inv) ≫ (eW' Z.word).hom ≫ _ ≫ _ ≫ _ ≫ _ :
    (wcast A₁ X).bo ⟶ (wcast A₁ W).bo)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- Realizability is kept by sums. -/
theorem chainNat_add {f g : X ⟶ Z} (hf : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f)
    (hg : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn g) :
    chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn (f + g) := by
  unfold chainNat
  rw [openHom_add]
  exact cutNatural_add Cn hV hp _ _ hf hg

theorem chainMap_add {f g : X ⟶ Z} (hf : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f)
    (hg : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn g)
    (h : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn (f + g)) :
    chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn (f + g) h =
      chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn f hf +
        chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn g hg := by
  have key : refineBim Cn hV hp hV' hp' (passP' := rCp X.word) (passQ' := rCp Z.word) (openHom (f + g)) h =
      refineBim Cn hV hp hV' hp' (passP' := rCp X.word) (passQ' := rCp Z.word) (openHom f) hf +
        refineBim Cn hV hp hV' hp' (passP' := rCp X.word) (passQ' := rCp Z.word) (openHom g) hg := by
    apply BimCat.mat_injective
    change refineMat Cn V V' (fmat (openHom (f + g))) =
      refineMat Cn V V' (fmat (openHom f)) + refineMat Cn V V' (fmat (openHom g))
    rw [openHom_add, ← refineMat_add]
    rfl
  unfold chainMap
  rw [key]
  change ((eW' X.word).hom ≫ (rIso X.word).inv ≫ (_ + _) ≫ (rIso Z.word).hom ≫ (eW' Z.word).inv :
    (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo) = (_ + _ : (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo)
  simp only [Preadditive.add_comp, Preadditive.comp_add]

/-- Realizability is kept by scalar multiples. -/
theorem chainNat_smul (c : ℂ) {f : X ⟶ Z} (hf : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f) :
    chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn (c • f) := by
  unfold chainNat
  rw [openHom_smul]
  exact cutNatural_smul Cn hV hp c _ hf

theorem chainMap_smul (c : ℂ) {f : X ⟶ Z} (hf : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f)
    (h : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn (c • f)) :
    chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn (c • f) h =
      c • chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn f hf := by
  have key : refineBim Cn hV hp hV' hp' (passP' := rCp X.word) (passQ' := rCp Z.word) (openHom (c • f)) h =
      c • refineBim Cn hV hp hV' hp' (passP' := rCp X.word) (passQ' := rCp Z.word) (openHom f) hf := by
    apply BimCat.mat_injective
    change refineMat Cn V V' (fmat (openHom (c • f))) = c • refineMat Cn V V' (fmat (openHom f))
    rw [openHom_smul, ← refineMat_smul]
    rfl
  unfold chainMap
  rw [key]
  change ((eW' X.word).hom ≫ (rIso X.word).inv ≫ (c • _) ≫ (rIso Z.word).hom ≫ (eW' Z.word).inv :
    (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo) = (c • _ : (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo)
  simp only [Linear.smul_comp, Linear.comp_smul]

theorem coordPerm_conjTranspose {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (e : Y₁ ≃ Y₂) : (coordPerm e)ᴴ = coordPerm e.symm := by
  ext a b
  simp only [coordPerm, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply, Equiv.eq_symm_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **The comparison of the refined word carriers is unitary.** -/
theorem adj_refinedWordIso (w : Word L) : BimCat.adj (rIso w).hom = (rIso w).inv := by
  apply BimCat.mat_injective
  rw [BimCat.mat_adj]
  change ((1 : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ coordPerm _)ᴴ = (1 : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ coordPerm _
  rw [conjTranspose_kronecker, conjTranspose_one]
  erw [coordPerm_conjTranspose]
  rfl

theorem adj_refinedWordIso_inv (w : Word L) : BimCat.adj (rIso w).inv = (rIso w).hom := by
  rw [← adj_refinedWordIso]
  exact BimHom.ext (conjTranspose_conjTranspose _)

theorem adj_wordOpenIso_inv' (w : Word L) : BimCat.adj (eW' w).inv = (eW' w).hom := by
  rw [← adj_wordOpenIso]
  exact BimHom.ext (conjTranspose_conjTranspose _)

/-- Realizability is kept by adjoints. -/
theorem chainNat_adjoint {f : X ⟶ Z} (hf : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f) :
    chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn ((BalObj.monoidalDagger A₀).adjoint f) := by
  unfold chainNat
  rw [openHom_adjoint]
  exact cutNatural_adj Cn hV hp hV' hp' _ hf

/-- **The realization of the adjoint is the adjoint of the realization.** -/
theorem chainMap_adjoint {f : X ⟶ Z} (hf : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn f)
    (h : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn ((BalObj.monoidalDagger A₀).adjoint f)) :
    chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn ((BalObj.monoidalDagger A₀).adjoint f) h =
      (BalObj.monoidalDagger A₁).adjoint (chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn f hf) := by
  unfold chainMap
  rw [refineBim_congr R hV hp R' hV' hp' Cn (openHom_adjoint f) h (by
    unfold chainNat at hf; exact cutNatural_adj Cn hV hp hV' hp' _ hf)]
  change _ = BimCat.adj _
  rw [BimWordRealization.adj_comp, BimWordRealization.adj_comp, BimWordRealization.adj_comp,
    BimWordRealization.adj_comp, adj_wordOpenIso_inv', adj_refinedWordIso, adj_refinedWordIso_inv,
    adj_wordOpenIso]
  change _ ≫ _ ≫ refineBim Cn hV hp hV' hp' (BimCat.adj (openHom f)) _ ≫ _ ≫ _ = _
  rw [refineBim_adj Cn hV hp hV' hp' _ hf]
  simp only [Category.assoc]

variable (hU : Under Cn V V')
include hU

/-- The identity is realizable, under the image of the corner. -/
theorem chainNat_id (X : BalObj A₀) : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn (𝟙 X) := by
  unfold chainNat
  rw [openHom_id]
  exact cutNatural_id Cn hV hp hV' hp' hU

/-- **The realization of the identity is the identity.** -/
theorem chainMap_id (X : BalObj A₀) (h : chainNat R hV hp R' hV' hp' P Q bon bno pass pass' Cn (𝟙 X)) :
    chainMap R hV hp R' hV' hp' P Q bon bno pass pass' Cn (𝟙 X) h = 𝟙 _ := by
  unfold chainMap
  rw [refineBim_congr R hV hp R' hV' hp' Cn (openHom_id X) h (cutNatural_id Cn hV hp hV' hp' hU)]
  erw [refineBim_id Cn hV hp hV' hp' hU]
  change ((eW' X.word).hom ≫ (rIso X.word).inv ≫ 𝟙 _ ≫ (rIso X.word).hom ≫ (eW' X.word).inv :
    (wcast A₁ X).bo ⟶ (wcast A₁ X).bo) = 𝟙 (wcast A₁ X).bo
  simp only [Category.id_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

end SymPlGH.Paper.Section15

module

public import SymPlGH.Paper.Section15ExtensionBridgeTensor
public import SymPlGH.Paper.Section15OpenHom
public import SymPlGH.Evaluation.Odd.Fine.WordBridge
public import SymPlGH.Evaluation.Odd.Fine.BalRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization of words along a chain into an arbitrary reference (Lemma 15.17(b))

Let carriers `P a` of a family `F` be opened at a corner `V` of a slot resolution `R`, and let `Cn` be a column chain
from the reference of `R` into a reference `m'`, with opened letters `Dl a` at a corner `V'` of `m'` on the
coordinates of the old carriers. Words of the old letters are read on the openings of their carriers (`openHom`) and
words of the new letters on their openings (`extWordData`, `extWordIso`).

* `extNat f`: a map of words of the old letters is **realizable along the chain** when the realization of its reading,
  cut by `V'`, commutes with the opened right actions of the new reference through the passages of the two words;
* `extMap f`: its realization, the refined map of its reading, read back on the words of the new letters;
* the realization is a linear functor, compatible with adjoints (`extMap_comp`, `extMap_id`, `extMap_add`,
  `extMap_smul`, `extMap_adjoint`) and with tensor products and whiskers (`extMap_tensorHom`, `extMap_whiskerLeft`,
  `extMap_whiskerRight`), when `V'` lies under the image of `V` and the new letter passages are tied to the old ones
  along the chain.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces
open scoped Kronecker

section Tensor

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ a, CPass R V (P a)}

/-- **A tensor product of maps of words reads as the tensor product of the readings**, through the comparisons. -/
theorem openHom_tensorHom {X X' Z Z' : BalObj (carrierLetters R hV hp P pass)} (f : X ⟶ X') (g : Z ⟶ Z') :
    openHom (f ⊗ₘ g) = (wMu R hV hp P pass X.word Z.word).inv ≫ (openHom f ⊗ₘ openHom g) ≫
      (wMu R hV hp P pass X'.word Z'.word).hom := by
  unfold openHom
  change ((MonoidalCategory.tensorIso (wordOpenIso R hV hp P pass X.word) (wordOpenIso R hV hp P pass Z.word)) ≪≫
      wMu R hV hp P pass X.word Z.word).inv ≫ (BalObj.hom f ⊗ₘ BalObj.hom g) ≫
    ((MonoidalCategory.tensorIso (wordOpenIso R hV hp P pass X'.word) (wordOpenIso R hV hp P pass Z'.word)) ≪≫
      wMu R hV hp P pass X'.word Z'.word).hom = _
  simp only [Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom, Category.assoc,
    tensorHom_comp_tensorHom_assoc]

/-- The associator reads as the opening of the associator of the carriers, on the coordinates. -/
theorem openHom_assoc_eq (X Z W : BalObj (carrierLetters R hV hp P pass)) :
    openHom (α_ X Z W).hom = carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc (wordPassed R hV hp P pass X.word).car
      (wordPassed R hV hp P pass Z.word).car (wordPassed R hV hp P pass W.word).car).adjoint
      (wordPassed R hV hp P pass ((X ⊗ Z) ⊗ W).word).pass (wordPassed R hV hp P pass (X ⊗ (Z ⊗ W)).word).pass := by
  rw [openHom_associator, carrierOpening_map]
  exact carrierHom_congr R hV hp _ _ (by rw [PassedCarrier.mat_associator_hom, permMatrix_prodAssoc]) _ _

/-- The left unitor reads as the opening of the left unitor of the carriers. -/
theorem openHom_leftUnitor_eq (X : BalObj (carrierLetters R hV hp P pass)) :
    openHom (λ_ X).hom = carrierHom R hV hp (CodeFamily.Carrier.hom_unitor (wordPassed R hV hp P pass X.word).car)
      (wordPassed R hV hp P pass (𝟙_ (BalObj (carrierLetters R hV hp P pass)) ⊗ X).word).pass
      (wordPassed R hV hp P pass X.word).pass := by
  rw [openHom_leftUnitor, carrierOpening_map]
  exact carrierHom_congr R hV hp _ _ (by rw [PassedCarrier.mat_leftUnitor_hom, permMatrix_punitProd]) _ _

/-- The right unitor reads as the opening of the right unitor of the carriers. -/
theorem openHom_rightUnitor_eq (X : BalObj (carrierLetters R hV hp P pass)) :
    openHom (ρ_ X).hom = carrierHom R hV hp (CodeFamily.Carrier.hom_rightUnitor (wordPassed R hV hp P pass X.word).car)
      (wordPassed R hV hp P pass (X ⊗ 𝟙_ (BalObj (carrierLetters R hV hp P pass))).word).pass
      (wordPassed R hV hp P pass X.word).pass := by
  rw [openHom_rightUnitor, carrierOpening_map]
  exact carrierHom_congr R hV hp _ _ (by rw [PassedCarrier.mat_rightUnitor_hom, permMatrix_prodPUnit]) _ _

end Tensor

section Classes

variable {𝕂 : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] {Fr : RefFrobenius 𝕂} {L : Type}

/-- **A class of maps of words with scalar closed arrows**: closed under the operations of the monoidal dagger
category, its closed arrows are scalar multiples of the identity. -/
structure ScalarClass (A : L → BimCat Fr) where
  N : ∀ {X Y : BalObj A}, (X ⟶ Y) → Prop
  id : ∀ X : BalObj A, N (𝟙 X)
  comp : ∀ {X Y Z : BalObj A} {f : X ⟶ Y} {g : Y ⟶ Z}, N f → N g → N (f ≫ g)
  zero : ∀ X Y : BalObj A, N (0 : X ⟶ Y)
  add : ∀ {X Y : BalObj A} {f g : X ⟶ Y}, N f → N g → N (f + g)
  smul : ∀ {X Y : BalObj A} (c : ℂ) {f : X ⟶ Y}, N f → N (c • f)
  whiskerLeft : ∀ (X : BalObj A) {Y Y' : BalObj A} {f : Y ⟶ Y'}, N f → N (X ◁ f)
  whiskerRight : ∀ {X X' : BalObj A} {f : X ⟶ X'} (Y : BalObj A), N f → N (f ▷ Y)
  assoc : ∀ X Y Z : BalObj A, N (α_ X Y Z).hom
  assoc_inv : ∀ X Y Z : BalObj A, N (α_ X Y Z).inv
  leftUnitor : ∀ X : BalObj A, N (λ_ X).hom
  leftUnitor_inv : ∀ X : BalObj A, N (λ_ X).inv
  rightUnitor : ∀ X : BalObj A, N (ρ_ X).hom
  rightUnitor_inv : ∀ X : BalObj A, N (ρ_ X).inv
  adjoint : ∀ {X Y : BalObj A} {f : X ⟶ Y}, N f → N ((BalObj.monoidalDagger A).adjoint f)
  scalar : ∀ z : 𝟙_ (BalObj A) ⟶ 𝟙_ (BalObj A), N z → ∃ a : ℂ, z = a • 𝟙 _

end Classes

section Coherence

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

open OpenedCarrierData

/-- **The associator of the coordinates is natural for the successive passages.** -/
theorem passNatural_succTensor_assoc (D₁ D₂ D₃ : OpenedCarrierData laws std hV hp) :
    PassNatural ((succTensor D₁ ((succTensor D₂ D₃)))) ((succTensor ((succTensor D₁ D₂)) D₃))
      (CodeFamily.Carrier.assocMat D₁.Y D₂.Y D₃.Y) := by
  unfold PassNatural
  rw [matrixCarrierNaturality_iff_block]
  intro a b
  change CopyPartition.passageBlock (successiveCarrierPassage (successiveCarrierPassage D₁.c D₂.c) D₃.c) a b * _ =
    _ * CopyPartition.passageBlock (successiveCarrierPassage D₁.c (successiveCarrierPassage D₂.c D₃.c)) a b
  ext ⟨⟨x, y⟩, z⟩ ⟨x', ⟨y', z'⟩⟩
  rw [CodeFamily.Carrier.mul_assocMat_apply, CodeFamily.Carrier.assocMat_mul_apply]
  simp only [passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **The comparisons of opened carriers through the successive passages are coherent with the associator.** -/
theorem succTensorIso_assoc (D₁ D₂ D₃ : OpenedCarrierData laws std hV hp) :
    (((succTensorIso D₁ D₂)).hom ▷ D₃.letter) ≫ ((succTensorIso ((succTensor D₁ D₂)) D₃)).hom ≫
        openedHom _ (passNatural_succTensor_assoc D₁ D₂ D₃).adjoint =
      (α_ D₁.letter D₂.letter D₃.letter).hom ≫ (D₁.letter ◁ ((succTensorIso D₂ D₃)).hom) ≫
        ((succTensorIso D₁ ((succTensor D₂ D₃)))).hom :=
  OpenedCarrierData.tensorIso_assoc D₁ D₂ D₃ _ rfl _ _ _ rfl _ _ _ rfl _ _ _ rfl _ _ _

/-- The unit passage has the trivial blocks. -/
theorem passageBlock_of_extUnitPass {X' : Type} [Fintype X'] [DecidableEq X'] (a b : X') :
    CopyPartition.passageBlock (extUnitPass X') a b = if a = b then 1 else 0 := by
  ext ⟨⟩ ⟨⟩
  by_cases h : a = b <;> simp [CopyPartition.passageBlock, extUnitPass_apply, h]

/-- **The unit carrier opened at a corner**: one coordinate, the trivial passage. -/
abbrev extUnitData : OpenedCarrierData laws std hV hp where
  Y := Unit
  c := extUnitPass X
  cu := extUnitPass_unitary.1
  cu' := extUnitPass_unitary.2
  passMul := extUnitPass_passMul
  pass := (passesCarrier_iff_corner laws hV extUnitPass_unitary.1 extUnitPass_unitary.2).2
    (extUnitPass_corner (hV' := hV))

theorem extUnitData_lit : (extUnitData (hV := hV) (hp := hp) (std := std)).PassesLiterally (1 : Matrix Unit Unit ℂ) := by
  intro kv
  ext ⟨u, x⟩ ⟨y, u'⟩
  change ∑ p : X × Unit, extUnitPass X (u, x) p * (kv ⊗ₖ (1 : Matrix Unit Unit ℂ)) p (y, u') =
    (1 : Matrix Unit Unit ℂ) u y * kv x u'
  rw [Fintype.sum_prod_type]
  simp only [extUnitPass, Matrix.of_apply, kroneckerMap_apply, Fintype.univ_punit, Finset.sum_singleton]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨⟩ := u
  obtain ⟨⟩ := y
  obtain ⟨⟩ := u'
  change kv x () * (1 : Matrix Unit Unit ℂ) () () = (1 : Matrix Unit Unit ℂ) () () * kv x ()
  exact mul_comm _ _

/-- The opened unit carrier is the unit object. -/
def extUnitIso : 𝟙_ (BimCat (cornerRefFrobenius hV)) ≅ (extUnitData (hV := hV) (hp := hp) (std := std)).letter :=
  OpenedCarrierData.unitIso _ Fintype.card_unit extUnitData_lit
    (by change (((1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ)) : Matrix Unit Unit ℂ) () () = 1
        simp)

/-- **The left unitor of the coordinates is natural** for the unit passage beside a passage. -/
theorem passNatural_leftUnit (D : OpenedCarrierData laws std hV hp) :
    PassNatural (succTensor extUnitData D) D (CodeFamily.Carrier.leftUnitorMat D.Y) := by
  unfold PassNatural
  change D.c * ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat D.Y) =
    (CodeFamily.Carrier.leftUnitorMat D.Y ⊗ₖ (1 : Matrix X X ℂ)) * successiveCarrierPassage (extUnitPass X) D.c
  rw [matrixCarrierNaturality_iff_block]
  intro a b
  rw [passageBlock_successiveCarrierPassage, Finset.sum_eq_single b]
  · ext y ⟨u, y'⟩
    rw [passageBlock_of_extUnitPass, ite_eq_left rfl]
    simp only [Matrix.mul_apply, CodeFamily.Carrier.leftUnitorMat, Matrix.of_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    simp
  · intro h _ hh
    rw [passageBlock_of_extUnitPass, ite_eq_right hh, zero_kronecker]
  · simp

/-- **The right unitor of the coordinates is natural** for a passage beside the unit passage. -/
theorem passNatural_rightUnit (D : OpenedCarrierData laws std hV hp) :
    PassNatural (succTensor D extUnitData) D (CodeFamily.Carrier.rightUnitorMat D.Y) := by
  unfold PassNatural
  change D.c * ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat D.Y) =
    (CodeFamily.Carrier.rightUnitorMat D.Y ⊗ₖ (1 : Matrix X X ℂ)) * successiveCarrierPassage D.c (extUnitPass X)
  rw [matrixCarrierNaturality_iff_block]
  intro a b
  rw [passageBlock_successiveCarrierPassage, Finset.sum_eq_single a]
  · ext y ⟨y', u⟩
    rw [passageBlock_of_extUnitPass, ite_eq_left rfl]
    simp only [Matrix.mul_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    simp
  · intro h _ hh
    rw [passageBlock_of_extUnitPass, ite_eq_right (Ne.symm hh), kronecker_zero]
  · simp

theorem tensorMap_unit_seed_left (D : OpenedCarrierData laws std hV hp) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat D.Y) *
        tensorMap (extUnitData (hV := hV) (hp := hp) (std := std)) D *
        ((extUnitData (hV := hV) (hp := hp) (std := std)).seedCol (1 : Matrix Unit Unit ℂ) ⊗ₖ
          (1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ)) =
      CodeFamily.Carrier.leftUnitorMat (Fin r × D.Y) := by
  have h := tensorMap_seedCol_left extUnitData D extUnitData_lit
  rw [Matrix.mul_assoc, h]
  ext ⟨j, y⟩ ⟨⟨⟩, ⟨j', y'⟩⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.leftUnitorMat, eq_comm]
  by_cases h1 : j = j' <;> by_cases h2 : y = y' <;> simp [h1, h2, ite_and]

theorem tensorMap_unit_seed_right (D : OpenedCarrierData laws std hV hp) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat D.Y) *
        tensorMap D (extUnitData (hV := hV) (hp := hp) (std := std)) *
        ((1 : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ) ⊗ₖ
          (extUnitData (hV := hV) (hp := hp) (std := std)).seedCol (1 : Matrix Unit Unit ℂ)) =
      CodeFamily.Carrier.rightUnitorMat (Fin r × D.Y) := by
  have h := tensorMap_seedCol_right D extUnitData (1 : Matrix Unit Unit ℂ)
  rw [Matrix.mul_assoc, h]
  ext ⟨j, y⟩ ⟨⟨j', y'⟩, ⟨⟩⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.rightUnitorMat, eq_comm]
  by_cases h1 : j = j' <;> by_cases h2 : y = y' <;> simp [h1, h2, ite_and]

/-- **The comparison with the opened unit carrier is left unital.** -/
theorem extUnitIso_leftUnit (D : OpenedCarrierData laws std hV hp) :
    ((extUnitIso (hV := hV) (hp := hp) (std := std)).hom ▷ D.letter) ≫ (succTensorIso extUnitData D).hom ≫
        openedHom _ (passNatural_leftUnit D) = (λ_ D.letter).hom := by
  refine leftUnitor_homOfBalanced' _
    (tensorMapB (extUnitData (hV := hV) (hp := hp) (std := std)) D _ rfl _ _)
    (tensorMap_hbal _ _ _ _ _ _) (tensorMap_hl _ _ _ _ _ _) (tensorMap_hr _ _ _ _ _ _) _ ?_
  refine mul_unitColumns_left _ (comp_left_linear _ (tensorMap_hl _ _ _ _ _ _) _)
    ((extUnitData (hV := hV) (hp := hp) (std := std)).seedVec (1 : Matrix Unit Unit ℂ)) ?_
  exact tensorMap_unit_seed_left D

/-- **The comparison with the opened unit carrier is right unital.** -/
theorem extUnitIso_rightUnit (D : OpenedCarrierData laws std hV hp) :
    (D.letter ◁ (extUnitIso (hV := hV) (hp := hp) (std := std)).hom) ≫ (succTensorIso D extUnitData).hom ≫
        openedHom _ (passNatural_rightUnit D) = (ρ_ D.letter).hom := by
  refine BimCat.rightUnitor_homOfBalanced _
    (tensorMapB D (extUnitData (hV := hV) (hp := hp) (std := std)) _ rfl _ _)
    (tensorMap_hbal _ _ _ _ _ _) (tensorMap_hl _ _ _ _ _ _) (tensorMap_hr _ _ _ _ _ _) _ ?_
  exact mul_unitColumns_right _ (comp_balanced _ (tensorMap_hbal _ _ _ _ _ _) _)
    ((extUnitData (hV := hV) (hp := hp) (std := std)).seedVec (1 : Matrix Unit Unit ℂ)) (tensorMap_unit_seed_right D)

end Coherence

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (Cn : RefChain R m' η') {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (hV' : CornerData (regularAlg m' Cn.laws) V')
  (hp' : V' * V'ᴴ ∈ regularAlg m' Cn.laws)
  {std' : ∀ a : Matrix (Fin k') Unit ℂ, (η'ᴴ * a) () () = (frobeniusLeftAction m' a).trace}
  {L : Type} (Dl : L → OpenedCarrierData Cn.laws std' hV' hp') (P : ∀ a, F.Carrier (Dl a).Y)
  (pass : ∀ a, CPass R V (P a))

set_option hygiene false in
local notation "A₀" => carrierLetters R hV hp P pass

set_option hygiene false in
local notation "A₁" => extLetters Dl

set_option hygiene false in
local notation "wD" => extWordData R hV hp Dl P pass

set_option hygiene false in
local notation "eT" => extWordIso R hV hp Dl P pass

/-- **A map of words realizable along the chain**: the realization of its reading on the openings of the word
carriers, cut by the corner `V'`, commutes with the opened right actions of the new reference through the passages of
the two words. -/
def extNat {X Z : BalObj A₀} (f : X ⟶ Z) : Prop :=
  ExtCutNatural Cn V' (wD X.word).c (wD Z.word).c (cornerExtend V (fmat (openHom f)))

/-- **The realization of a map of words along the chain**: the refined map of its reading, read on the words of the
new letters. -/
def extMap {X Z : BalObj A₀} (f : X ⟶ Z) (h : extNat Cn hV hp hV' hp' Dl P pass f) : wcast A₁ X ⟶ wcast A₁ Z :=
  ((eT X.word).hom ≫ extRefineBim Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom f) h ≫
      (eT Z.word).inv : (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo)

set_option hygiene false in
local notation "eN" => extNat Cn hV hp hV' hp' Dl P pass

set_option hygiene false in
local notation "eM" => extMap Cn hV hp hV' hp' Dl P pass

variable {Cn hV hp hV' hp' Dl P pass}
variable {X Z W : BalObj A₀}

/-- Equal maps of words have equal realizations. -/
theorem extMap_eq {f g : X ⟶ Z} (hf : eN f) (hg : eN g) (e : f = g) : eM f hf = eM g hg := by
  subst e; rfl

/-- Realizability is kept by composites. -/
theorem extNat_comp {f : X ⟶ Z} {g : Z ⟶ W} (hf : eN f) (hg : eN g) : eN (f ≫ g) := by
  unfold extNat
  rw [openHom_comp]
  exact extCutNatural_comp Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (D₃ := wD W.word)
    (openHom f) (openHom g) hf hg

/-- **The realization of a composite is the composite of the realizations.** -/
theorem extMap_comp {f : X ⟶ Z} {g : Z ⟶ W} (hf : eN f) (hg : eN g) (h : eN (f ≫ g)) :
    eM (f ≫ g) h = eM f hf ≫ eM g hg := by
  unfold extMap
  rw [extRefineBim_congr Cn hV hp hV' hp' (openHom_comp f g) h (extCutNatural_comp Cn hV hp hV' hp' (D₁ := wD X.word)
    (D₂ := wD Z.word) (D₃ := wD W.word) (openHom f) (openHom g) hf hg)]
  rw [extRefineBim_comp Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (D₃ := wD W.word)
    (openHom f) (openHom g) hf hg]
  change _ = ((_ ≫ _ ≫ (eT Z.word).inv) ≫ (eT Z.word).hom ≫ _ ≫ _ : (wcast A₁ X).bo ⟶ (wcast A₁ W).bo)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Realizability is kept by sums. -/
theorem extNat_add {f g : X ⟶ Z} (hf : eN f) (hg : eN g) : eN (f + g) := by
  unfold extNat
  rw [openHom_add]
  exact extCutNatural_add' Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom f) (openHom g) hf hg

theorem extMap_add {f g : X ⟶ Z} (hf : eN f) (hg : eN g) (h : eN (f + g)) : eM (f + g) h = eM f hf + eM g hg := by
  have key : extRefineBim Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom (f + g)) h =
      extRefineBim Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom f) hf +
        extRefineBim Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom g) hg := by
    apply BimCat.mat_injective
    change refineMat Cn V V' (fmat (openHom (f + g))) =
      refineMat Cn V V' (fmat (openHom f)) + refineMat Cn V V' (fmat (openHom g))
    rw [openHom_add]
    exact extRefineMat_add Cn _ _
  unfold extMap
  rw [key]
  change ((eT X.word).hom ≫ (_ + _) ≫ (eT Z.word).inv : (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo) =
    (_ + _ : (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo)
  simp only [Preadditive.add_comp, Preadditive.comp_add]

/-- Realizability is kept by scalar multiples. -/
theorem extNat_smul (a : ℂ) {f : X ⟶ Z} (hf : eN f) : eN (a • f) := by
  unfold extNat
  rw [openHom_smul]
  exact extCutNatural_smul' Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) a (openHom f) hf

theorem extMap_smul (a : ℂ) {f : X ⟶ Z} (hf : eN f) (h : eN (a • f)) : eM (a • f) h = a • eM f hf := by
  have key : extRefineBim Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom (a • f)) h =
      a • extRefineBim Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom f) hf := by
    apply BimCat.mat_injective
    change refineMat Cn V V' (fmat (openHom (a • f))) = a • refineMat Cn V V' (fmat (openHom f))
    rw [openHom_smul]
    exact extRefineMat_smul Cn a _
  unfold extMap
  rw [key]
  change ((eT X.word).hom ≫ (a • _) ≫ (eT Z.word).inv : (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo) =
    (a • _ : (wcast A₁ X).bo ⟶ (wcast A₁ Z).bo)
  simp only [Linear.smul_comp, Linear.comp_smul]

/-- The zero map is realizable. -/
theorem extNat_zero (X Z : BalObj A₀) : eN (0 : X ⟶ Z) := by
  unfold extNat
  rw [openHom_zero]
  exact extCutNatural_zero' Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word)

theorem adj_extWordIso_inv (w : Word L) : BimCat.adj (eT w).inv = (eT w).hom := by
  rw [← adj_extWordIso]
  exact BimHom.ext (conjTranspose_conjTranspose _)

/-- Realizability is kept by adjoints. -/
theorem extNat_adjoint {f : X ⟶ Z} (hf : eN f) : eN ((BalObj.monoidalDagger A₀).adjoint f) := by
  unfold extNat
  rw [openHom_adjoint]
  exact extCutNatural_adj Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom f) hf

/-- **The realization of the adjoint is the adjoint of the realization.** -/
theorem extMap_adjoint {f : X ⟶ Z} (hf : eN f) (h : eN ((BalObj.monoidalDagger A₀).adjoint f)) :
    eM ((BalObj.monoidalDagger A₀).adjoint f) h = (BalObj.monoidalDagger A₁).adjoint (eM f hf) := by
  unfold extMap
  rw [extRefineBim_congr Cn hV hp hV' hp' (openHom_adjoint f) h (extCutNatural_adj Cn hV hp hV' hp' (D₁ := wD X.word)
    (D₂ := wD Z.word) (openHom f) hf)]
  change _ = BimCat.adj _
  rw [BimWordRealization.adj_comp, BimWordRealization.adj_comp, adj_extWordIso_inv (Cn := Cn), adj_extWordIso]
  erw [extRefineBim_adj Cn hV hp hV' hp' (D₁ := wD X.word) (D₂ := wD Z.word) (openHom f) hf]
  simp only [Category.assoc]

section Under

variable (hU : ExtUnder Cn V V')
include hU

/-- The identity is realizable, under the image of the corner. -/
theorem extNat_id (X : BalObj A₀) : eN (𝟙 X) := by
  unfold extNat
  rw [openHom_id]
  exact extCutNatural_id Cn hV hp hV' hp' (D₁ := wD X.word) hU

/-- **The realization of the identity is the identity.** -/
theorem extMap_id (X : BalObj A₀) (h : eN (𝟙 X)) : eM (𝟙 X) h = 𝟙 _ := by
  unfold extMap
  rw [extRefineBim_congr Cn hV hp hV' hp' (openHom_id X) h (extCutNatural_id Cn hV hp hV' hp' (D₁ := wD X.word) hU)]
  erw [extRefineBim_id Cn hV hp hV' hp' (D₁ := wD X.word) hU]
  change ((eT X.word).hom ≫ 𝟙 _ ≫ (eT X.word).inv : (wcast A₁ X).bo ⟶ (wcast A₁ X).bo) = 𝟙 (wcast A₁ X).bo
  simp only [Category.id_comp, Iso.hom_inv_id]

variable (htie : ∀ a, (Dl a).c * (Cn.K ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) =
  ((1 : Matrix (Dl a).Y (Dl a).Y ℂ) ⊗ₖ Cn.K) * F.compPass (P a) sort R.ι)
include htie

/-- Realizability is kept by tensor products. -/
theorem extNat_tensorHom {X X' Z Z' : BalObj A₀} {f : X ⟶ X'} {g : Z ⟶ Z'} (hf : eN f) (hg : eN g) :
    eN (f ⊗ₘ g) := by
  unfold extNat
  rw [openHom_tensorHom]
  exact extCutNatural_tensor Cn hV hp hV' hp' (D₁ := wD X.word) (D₁' := wD X'.word) (D₂ := wD Z.word)
    (D₂' := wD Z'.word) (wordPassed R hV hp P pass (.tensor X.word Z.word)).pass
    (passesCarrier_tensor R hV hp _ _ (wordPassed R hV hp P pass X'.word).pass
      (wordPassed R hV hp P pass Z.word).pass) (wordPassed R hV hp P pass (.tensor X'.word Z'.word)).pass
    (extWordPass_tie R hV hp Dl P pass Cn.K htie X'.word) (openHom f) (openHom g) hf hg

/-- **The realization of a tensor product is the tensor product of the realizations.** -/
theorem extMap_tensorHom {X X' Z Z' : BalObj A₀} {f : X ⟶ X'} {g : Z ⟶ Z'} (hf : eN f) (hg : eN g)
    (h : eN (f ⊗ₘ g)) : eM (f ⊗ₘ g) h = eM f hf ⊗ₘ eM g hg := by
  have hT := extCutNatural_tensor Cn hV hp hV' hp' (D₁ := wD X.word) (D₁' := wD X'.word) (D₂ := wD Z.word)
    (D₂' := wD Z'.word) (wordPassed R hV hp P pass (.tensor X.word Z.word)).pass
    (passesCarrier_tensor R hV hp _ _ (wordPassed R hV hp P pass X'.word).pass
      (wordPassed R hV hp P pass Z.word).pass) (wordPassed R hV hp P pass (.tensor X'.word Z'.word)).pass
    (extWordPass_tie R hV hp Dl P pass Cn.K htie X'.word) (openHom f) (openHom g) hf hg
  unfold extMap
  rw [extRefineBim_congr Cn hV hp hV' hp' (openHom_tensorHom f g) h hT]
  erw [extRefineBim_tensor Cn hV hp hV' hp' (D₁ := wD X.word) (D₁' := wD X'.word) (D₂ := wD Z.word)
    (D₂' := wD Z'.word) (wordPassed R hV hp P pass (.tensor X.word Z.word)).pass
    (passesCarrier_tensor R hV hp _ _ (wordPassed R hV hp P pass X'.word).pass
      (wordPassed R hV hp P pass Z.word).pass) (wordPassed R hV hp P pass (.tensor X'.word Z'.word)).pass
    (extWordPass_tie R hV hp Dl P pass Cn.K htie X'.word) (openHom f) (openHom g) hf hg hT]
  change (((eT X.word).hom ⊗ₘ (eT Z.word).hom) ≫ ((succTensorIso (wD X.word) (wD Z.word))).hom) ≫
      (((succTensorIso (wD X.word) (wD Z.word))).inv ≫ (_ ⊗ₘ _) ≫ ((succTensorIso (wD X'.word) (wD Z'.word))).hom) ≫
      (((succTensorIso (wD X'.word) (wD Z'.word))).inv ≫ ((eT X'.word).inv ⊗ₘ (eT Z'.word).inv)) =
    (((eT X.word).hom ≫ _ ≫ (eT X'.word).inv) ⊗ₘ ((eT Z.word).hom ≫ _ ≫ (eT Z'.word).inv) :
      (wcast A₁ X).bo ⊗ (wcast A₁ Z).bo ⟶ (wcast A₁ X').bo ⊗ (wcast A₁ Z').bo)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]

/-- Realizability is kept by left whiskers. -/
theorem extNat_whiskerLeft (X : BalObj A₀) {Z W : BalObj A₀} {f : Z ⟶ W} (hf : eN f) : eN (X ◁ f) := by
  have h := extNat_tensorHom hU htie (extNat_id hU X) hf
  rwa [id_tensorHom] at h

/-- **The realization of a left whisker is the left whisker of the realization.** -/
theorem extMap_whiskerLeft (X : BalObj A₀) {Z W : BalObj A₀} {f : Z ⟶ W} (hf : eN f) (h : eN (X ◁ f)) :
    eM (X ◁ f) h = wcast A₁ X ◁ eM f hf := by
  rw [extMap_eq h (extNat_tensorHom hU htie (extNat_id hU X) hf) (id_tensorHom X f).symm,
    extMap_tensorHom hU htie (extNat_id hU X) hf, extMap_id hU, id_tensorHom]

/-- Realizability is kept by right whiskers. -/
theorem extNat_whiskerRight {X X' : BalObj A₀} {f : X ⟶ X'} (Z : BalObj A₀) (hf : eN f) : eN (f ▷ Z) := by
  have h := extNat_tensorHom hU htie hf (extNat_id hU Z)
  rwa [tensorHom_id] at h

/-- **The realization of a right whisker is the right whisker of the realization.** -/
theorem extMap_whiskerRight {X X' : BalObj A₀} {f : X ⟶ X'} (Z : BalObj A₀) (hf : eN f) (h : eN (f ▷ Z)) :
    eM (f ▷ Z) h = eM f hf ▷ wcast A₁ Z := by
  rw [extMap_eq h (extNat_tensorHom hU htie hf (extNat_id hU Z)) (tensorHom_id f Z).symm,
    extMap_tensorHom hU htie hf (extNat_id hU Z), extMap_id hU, tensorHom_id]

/-! ### Associators and unitors -/

omit hU htie in
/-- The associator of the old word carriers is natural for the passages of the words. -/
theorem passNatural_wordAssoc (X Z W : BalObj A₀) :
    OpenedCarrierData.PassNatural (wD ((X ⊗ Z) ⊗ W).word) (wD (X ⊗ (Z ⊗ W)).word)
      (CodeFamily.Carrier.assocMat (wordPassed R hV hp P pass X.word).Y (wordPassed R hV hp P pass Z.word).Y
        (wordPassed R hV hp P pass W.word).Y)ᴴ :=
  (passNatural_succTensor_assoc (wD X.word) (wD Z.word) (wD W.word)).adjoint

omit htie in
theorem extCutNatural_assoc (X Z W : BalObj A₀) :
    ExtCutNatural Cn V' (wD ((X ⊗ Z) ⊗ W).word).c (wD (X ⊗ (Z ⊗ W)).word).c
      (cornerExtend V (fmat (carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc (wordPassed R hV hp P pass X.word).car
        (wordPassed R hV hp P pass Z.word).car (wordPassed R hV hp P pass W.word).car).adjoint
        (wordPassed R hV hp P pass ((X ⊗ Z) ⊗ W).word).pass (wordPassed R hV hp P pass (X ⊗ (Z ⊗ W)).word).pass))) :=
  extCutNatural_carrierHom Cn hV hp hV' hp' (D₁ := wD ((X ⊗ Z) ⊗ W).word) (D₂ := wD (X ⊗ (Z ⊗ W)).word) hU
    (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint (passNatural_wordAssoc (Cn := Cn) X Z W)

omit htie in
/-- The associator is realizable. -/
theorem extNat_assoc (X Z W : BalObj A₀) : eN (α_ X Z W).hom := by
  unfold extNat
  rw [openHom_assoc_eq]
  exact extCutNatural_assoc hU X Z W

omit htie in
/-- **The realization of the associator is the associator.** -/
theorem extMap_assoc (X Z W : BalObj A₀) (h : eN (α_ X Z W).hom) :
    eM (α_ X Z W).hom h = (α_ (wcast A₁ X) (wcast A₁ Z) (wcast A₁ W)).hom := by
  unfold extMap
  rw [extRefineBim_congr Cn hV hp hV' hp' (openHom_assoc_eq X Z W) h (extCutNatural_assoc hU X Z W)]
  erw [extRefineBim_carrierHom Cn hV hp hV' hp' hU (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint
      (passNatural_wordAssoc (Cn := Cn) X Z W)]
  set DX := wD X.word
  set DZ := wD Z.word
  set DW := wD W.word
  have coh := succTensorIso_assoc DX DZ DW
  have coh' : ((succTensorIso DX DZ).hom ▷ DW.letter) ≫ (succTensorIso (succTensor DX DZ) DW).hom ≫
      OpenedCarrierData.openedHom _ (passNatural_succTensor_assoc DX DZ DW).adjoint ≫
      (succTensorIso DX (succTensor DZ DW)).inv ≫ (DX.letter ◁ (succTensorIso DZ DW).inv) =
      (α_ DX.letter DZ.letter DW.letter).hom := by
    calc _ = (((succTensorIso DX DZ).hom ▷ DW.letter) ≫ (succTensorIso (succTensor DX DZ) DW).hom ≫
          OpenedCarrierData.openedHom _ (passNatural_succTensor_assoc DX DZ DW).adjoint) ≫
          (succTensorIso DX (succTensor DZ DW)).inv ≫ (DX.letter ◁ (succTensorIso DZ DW).inv) := by
          simp only [Category.assoc]
      _ = _ := by rw [coh]; simp
  change (((((eT X.word).hom ⊗ₘ (eT Z.word).hom) ≫ (succTensorIso DX DZ).hom) ⊗ₘ (eT W.word).hom) ≫
      (succTensorIso (succTensor DX DZ) DW).hom) ≫
      OpenedCarrierData.openedHom _ (passNatural_succTensor_assoc DX DZ DW).adjoint ≫
      ((succTensorIso DX (succTensor DZ DW)).inv ≫ ((eT X.word).inv ⊗ₘ ((succTensorIso DZ DW).inv ≫
        ((eT Z.word).inv ⊗ₘ (eT W.word).inv)))) = (α_ (wcast A₁ X).bo (wcast A₁ Z).bo (wcast A₁ W).bo).hom
  have s1 : ((((eT X.word).hom ⊗ₘ (eT Z.word).hom) ≫ (succTensorIso DX DZ).hom) ⊗ₘ (eT W.word).hom) =
      (((eT X.word).hom ⊗ₘ (eT Z.word).hom) ⊗ₘ (eT W.word).hom) ≫ ((succTensorIso DX DZ).hom ▷ DW.letter) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have s2 : ((eT X.word).inv ⊗ₘ ((succTensorIso DZ DW).inv ≫ ((eT Z.word).inv ⊗ₘ (eT W.word).inv))) =
      (DX.letter ◁ (succTensorIso DZ DW).inv) ≫ ((eT X.word).inv ⊗ₘ ((eT Z.word).inv ⊗ₘ (eT W.word).inv)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [s1, s2]
  simp only [Category.assoc]
  rw [reassoc_of% coh', associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

omit htie in
/-- The inverse associator is realizable. -/
theorem extNat_assoc_inv (X Z W : BalObj A₀) : eN (α_ X Z W).inv := by
  have h := extNat_adjoint (extNat_assoc hU X Z W)
  rwa [(BalObj.monoidalDagger A₀).adjoint_associator] at h

omit htie in
/-- **The realization of the inverse associator is the inverse associator.** -/
theorem extMap_assoc_inv (X Z W : BalObj A₀) (h : eN (α_ X Z W).inv) :
    eM (α_ X Z W).inv h = (α_ (wcast A₁ X) (wcast A₁ Z) (wcast A₁ W)).inv := by
  rw [extMap_eq h (extNat_adjoint (extNat_assoc hU X Z W))
      ((BalObj.monoidalDagger A₀).adjoint_associator X Z W).symm,
    extMap_adjoint (extNat_assoc hU X Z W), extMap_assoc hU]
  exact (BalObj.monoidalDagger A₁).adjoint_associator (wcast A₁ X) (wcast A₁ Z) (wcast A₁ W)

omit hU htie in
theorem passNatural_wordLeftUnit (X : BalObj A₀) :
    OpenedCarrierData.PassNatural (wD (𝟙_ (BalObj A₀) ⊗ X).word) (wD X.word)
      (CodeFamily.Carrier.leftUnitorMat (wordPassed R hV hp P pass X.word).Y) :=
  passNatural_leftUnit (wD X.word)

omit hU htie in
theorem passNatural_wordRightUnit (X : BalObj A₀) :
    OpenedCarrierData.PassNatural (wD (X ⊗ 𝟙_ (BalObj A₀)).word) (wD X.word)
      (CodeFamily.Carrier.rightUnitorMat (wordPassed R hV hp P pass X.word).Y) :=
  passNatural_rightUnit (wD X.word)

omit htie in
theorem extCutNatural_leftUnit (X : BalObj A₀) :
    ExtCutNatural Cn V' (wD (𝟙_ (BalObj A₀) ⊗ X).word).c (wD X.word).c
      (cornerExtend V (fmat (carrierHom R hV hp (CodeFamily.Carrier.hom_unitor (wordPassed R hV hp P pass X.word).car)
        (wordPassed R hV hp P pass (𝟙_ (BalObj A₀) ⊗ X).word).pass (wordPassed R hV hp P pass X.word).pass))) :=
  extCutNatural_carrierHom Cn hV hp hV' hp' (D₁ := wD (𝟙_ (BalObj A₀) ⊗ X).word) (D₂ := wD X.word) hU
    (CodeFamily.Carrier.hom_unitor _) (passNatural_wordLeftUnit (Cn := Cn) X)

omit htie in
theorem extCutNatural_rightUnit (X : BalObj A₀) :
    ExtCutNatural Cn V' (wD (X ⊗ 𝟙_ (BalObj A₀)).word).c (wD X.word).c
      (cornerExtend V (fmat (carrierHom R hV hp
        (CodeFamily.Carrier.hom_rightUnitor (wordPassed R hV hp P pass X.word).car)
        (wordPassed R hV hp P pass (X ⊗ 𝟙_ (BalObj A₀)).word).pass (wordPassed R hV hp P pass X.word).pass))) :=
  extCutNatural_carrierHom Cn hV hp hV' hp' (D₁ := wD (X ⊗ 𝟙_ (BalObj A₀)).word) (D₂ := wD X.word) hU
    (CodeFamily.Carrier.hom_rightUnitor _) (passNatural_wordRightUnit (Cn := Cn) X)

omit htie in
/-- The left unitor is realizable. -/
theorem extNat_leftUnitor (X : BalObj A₀) : eN (λ_ X).hom := by
  unfold extNat
  rw [openHom_leftUnitor_eq]
  exact extCutNatural_leftUnit hU X

omit htie in
/-- The right unitor is realizable. -/
theorem extNat_rightUnitor (X : BalObj A₀) : eN (ρ_ X).hom := by
  unfold extNat
  rw [openHom_rightUnitor_eq]
  exact extCutNatural_rightUnit hU X

omit htie in
/-- **The realization of the left unitor is the left unitor.** -/
theorem extMap_leftUnitor (X : BalObj A₀) (h : eN (λ_ X).hom) : eM (λ_ X).hom h = (λ_ (wcast A₁ X)).hom := by
  unfold extMap
  rw [extRefineBim_congr Cn hV hp hV' hp' (openHom_leftUnitor_eq X) h (extCutNatural_leftUnit hU X)]
  erw [extRefineBim_carrierHom Cn hV hp hV' hp' hU (CodeFamily.Carrier.hom_unitor _)
      (passNatural_wordLeftUnit (Cn := Cn) X)]
  have coh := extUnitIso_leftUnit (hp := hp') (wD X.word)
  change (((extUnitIso (hV := hV') (hp := hp') (std := std')).hom ⊗ₘ (eT X.word).hom) ≫ (succTensorIso (extUnitData (hV := hV') (hp := hp') (std := std')) (wD X.word)).hom) ≫
      OpenedCarrierData.openedHom _ (passNatural_leftUnit (wD X.word)) ≫ (eT X.word).inv =
    (λ_ (wcast A₁ X).bo).hom
  have s1 : ((extUnitIso (hV := hV') (hp := hp') (std := std')).hom ⊗ₘ (eT X.word).hom) =
      ((𝟙 _) ⊗ₘ (eT X.word).hom) ≫ ((extUnitIso (hV := hV') (hp := hp') (std := std')).hom ▷ (wD X.word).letter) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [s1]
  simp only [Category.assoc]
  rw [reassoc_of% coh, id_tensorHom, leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

omit htie in
/-- **The realization of the right unitor is the right unitor.** -/
theorem extMap_rightUnitor (X : BalObj A₀) (h : eN (ρ_ X).hom) : eM (ρ_ X).hom h = (ρ_ (wcast A₁ X)).hom := by
  unfold extMap
  rw [extRefineBim_congr Cn hV hp hV' hp' (openHom_rightUnitor_eq X) h (extCutNatural_rightUnit hU X)]
  erw [extRefineBim_carrierHom Cn hV hp hV' hp' hU (CodeFamily.Carrier.hom_rightUnitor _)
      (passNatural_wordRightUnit (Cn := Cn) X)]
  have coh := extUnitIso_rightUnit (hp := hp') (wD X.word)
  change (((eT X.word).hom ⊗ₘ (extUnitIso (hV := hV') (hp := hp') (std := std')).hom) ≫ (succTensorIso (wD X.word) (extUnitData (hV := hV') (hp := hp') (std := std'))).hom) ≫
      OpenedCarrierData.openedHom _ (passNatural_rightUnit (wD X.word)) ≫ (eT X.word).inv =
    (ρ_ (wcast A₁ X).bo).hom
  have s1 : ((eT X.word).hom ⊗ₘ (extUnitIso (hV := hV') (hp := hp') (std := std')).hom) =
      ((eT X.word).hom ⊗ₘ (𝟙 _)) ≫ ((wD X.word).letter ◁ (extUnitIso (hV := hV') (hp := hp') (std := std')).hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [s1]
  simp only [Category.assoc]
  rw [reassoc_of% coh, tensorHom_id, rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

omit htie in
theorem extNat_leftUnitor_inv (X : BalObj A₀) : eN (λ_ X).inv := by
  have h := extNat_adjoint (extNat_leftUnitor hU X)
  rwa [(BalObj.monoidalDagger A₀).adjoint_leftUnitor] at h

omit htie in
theorem extNat_rightUnitor_inv (X : BalObj A₀) : eN (ρ_ X).inv := by
  have h := extNat_adjoint (extNat_rightUnitor hU X)
  rwa [(BalObj.monoidalDagger A₀).adjoint_rightUnitor] at h

omit htie in
theorem extMap_leftUnitor_inv (X : BalObj A₀) (h : eN (λ_ X).inv) : eM (λ_ X).inv h = (λ_ (wcast A₁ X)).inv := by
  rw [extMap_eq h (extNat_adjoint (extNat_leftUnitor hU X))
      ((BalObj.monoidalDagger A₀).adjoint_leftUnitor X).symm,
    extMap_adjoint (extNat_leftUnitor hU X), extMap_leftUnitor hU]
  exact (BalObj.monoidalDagger A₁).adjoint_leftUnitor (wcast A₁ X)

omit htie in
theorem extMap_rightUnitor_inv (X : BalObj A₀) (h : eN (ρ_ X).inv) :
    eM (ρ_ X).inv h = (ρ_ (wcast A₁ X)).inv := by
  rw [extMap_eq h (extNat_adjoint (extNat_rightUnitor hU X))
      ((BalObj.monoidalDagger A₀).adjoint_rightUnitor X).symm,
    extMap_adjoint (extNat_rightUnitor hU X), extMap_rightUnitor hU]
  exact (BalObj.monoidalDagger A₁).adjoint_rightUnitor (wcast A₁ X)

end Under

/-- **The word bridge along the chain** (Lemma 15.17(b)): the maps of a class with scalar closed arrows that are
realizable along the chain, and their realizations; functorial, linear, monoidal on the nose, compatible with the
adjoints, with scale `1` on the reads of the closed arrows. -/
def extensionBridge (hU : ExtUnder Cn V V')
    (htie : ∀ a, (Dl a).c * (Cn.K ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) =
      ((1 : Matrix (Dl a).Y (Dl a).Y ℂ) ⊗ₖ Cn.K) * F.compPass (P a) sort R.ι)
    (N : ScalarClass A₀) (hk : 0 < (cornerRefFrobenius hV).k) (hk' : 0 < (cornerRefFrobenius hV').k) :
    WordBridge A₀ A₁ (balPositiveRead A₀ hk) (balPositiveRead A₁ hk') where
  Nat f := N.N f ∧ eN f
  map f h := eM f h.2
  nat_id X := ⟨N.id X, extNat_id hU X⟩
  nat_comp hf hg := ⟨N.comp hf.1 hg.1, extNat_comp hf.2 hg.2⟩
  nat_zero X Y := ⟨N.zero X Y, extNat_zero X Y⟩
  nat_add hf hg := ⟨N.add hf.1 hg.1, extNat_add hf.2 hg.2⟩
  nat_smul c _ hf := ⟨N.smul c hf.1, extNat_smul c hf.2⟩
  nat_whiskerLeft X _ _ _ hf := ⟨N.whiskerLeft X hf.1, extNat_whiskerLeft hU htie X hf.2⟩
  nat_whiskerRight Y hf := ⟨N.whiskerRight Y hf.1, extNat_whiskerRight hU htie Y hf.2⟩
  nat_assoc X Y Z := ⟨N.assoc X Y Z, extNat_assoc hU X Y Z⟩
  nat_assoc_inv X Y Z := ⟨N.assoc_inv X Y Z, extNat_assoc_inv hU X Y Z⟩
  nat_leftUnitor X := ⟨N.leftUnitor X, extNat_leftUnitor hU X⟩
  nat_leftUnitor_inv X := ⟨N.leftUnitor_inv X, extNat_leftUnitor_inv hU X⟩
  nat_rightUnitor X := ⟨N.rightUnitor X, extNat_rightUnitor hU X⟩
  nat_rightUnitor_inv X := ⟨N.rightUnitor_inv X, extNat_rightUnitor_inv hU X⟩
  nat_adjoint hf := ⟨N.adjoint hf.1, extNat_adjoint hf.2⟩
  map_id X h := extMap_id hU X h.2
  map_comp hf hg h := extMap_comp hf.2 hg.2 h.2
  map_add hf hg h := extMap_add hf.2 hg.2 h.2
  map_smul c _ hf h := extMap_smul c hf.2 h.2
  map_whiskerLeft X _ _ _ hf h := extMap_whiskerLeft hU htie X hf.2 h.2
  map_whiskerRight Y hf h := extMap_whiskerRight hU htie Y hf.2 h.2
  map_assoc X Y Z h := extMap_assoc hU X Y Z h.2
  map_assoc_inv X Y Z h := extMap_assoc_inv hU X Y Z h.2
  map_leftUnitor X h := extMap_leftUnitor hU X h.2
  map_leftUnitor_inv X h := extMap_leftUnitor_inv hU X h.2
  map_rightUnitor X h := extMap_rightUnitor hU X h.2
  map_rightUnitor_inv X h := extMap_rightUnitor_inv hU X h.2
  map_adjoint hf h := extMap_adjoint hf.2 h.2
  scale := 1
  scale_pos := one_pos
  read_map z h := by
    obtain ⟨a, ha⟩ := N.scalar z h.1
    have h1 : eN (a • 𝟙 (𝟙_ (BalObj A₀))) := extNat_smul a (extNat_id hU _)
    have e : eM z h.2 = a • 𝟙 (𝟙_ (BalObj A₁)) := by
      rw [extMap_eq h.2 h1 ha, extMap_smul a (extNat_id hU _) h1, extMap_id hU]
      rfl
    change (balPositiveRead A₁ hk').read (eM z h.2) = ((1 : ℝ) : ℂ) * (balPositiveRead A₀ hk).read z
    rw [e, ha, map_smul, map_smul, (balPositiveRead A₁ hk').read_id, (balPositiveRead A₀ hk).read_id]
    simp

end SymPlGH.Paper.Section15

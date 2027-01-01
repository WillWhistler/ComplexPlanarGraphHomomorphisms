module

public import SymPlGH.Paper.Section15ExtensionBridge
public import SymPlGH.Evaluation.Odd.Fine.WordOpening
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# Words and tensor products of maps of openings carried into any reference (Lemma 15.17(b))

Let carriers `P a` of a family of codes be opened at a corner `V` of a slot resolution `R`, and let opened carriers
`Dl a` at a corner `V'` of a second reference `(m', η')` be given on the same coordinates, `P a : F.Carrier (Dl a).Y`.

* The passage of the second reference through a word is the successive passage of its letters, and the trivial passage
  on the empty word (`extWordPass`). It is unitary, natural for the product and passed by the corner, so every word is
  an opened carrier on the coordinates of the word carrier of the old letters (`extWordData`, with the opened tensor
  carrier `succTensor` on tensor words), and the balanced product of the letters of a word is its opening
  (`extWordIso`, unitary by `adj_extWordIso`). A tie of the letter passages to the old ones along a column map lifts
  to every word (`extWordPass_tie`).
* For a column chain `Cn` into the second reference, a map of openings tensored with an identity, read through the
  comparisons of the openings, refines to the refined map tensored with the identity (`extRefineMat_conj_whiskerRight`;
  on the left, under the tie of the left carrier, `extRefineMat_conj_whiskerLeft`). Hence the refined map of a tensor
  product of maps of openings is the tensor product of the refined maps (`extRefineMat_tensor`,
  `extRefineBim_tensor`), and the tensor product is cut natural (`extCutNatural_tensor`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces
open scoped Kronecker

section Successive

variable {U U' A B : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- **Two passages tied along a map of the passing objects tie their successive passages.** -/
theorem successive_tie (l : Matrix (A × U) (U × A) ℂ) (r : Matrix (B × U) (U × B) ℂ)
    (l' : Matrix (A × U') (U' × A) ℂ) (r' : Matrix (B × U') (U' × B) ℂ) (K : Matrix U' U ℂ)
    (hl : l' * (K ⊗ₖ (1 : Matrix A A ℂ)) = ((1 : Matrix A A ℂ) ⊗ₖ K) * l)
    (hr : r' * (K ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ K) * r) :
    successiveCarrierPassage l' r' * (K ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) =
      ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ K) * successiveCarrierPassage l r := by
  have el : ∀ a h u₀ a₀, ∑ u', l' (a, h) (u', a₀) * K u' u₀ = ∑ h', K h h' * l (a, h') (u₀, a₀) := by
    intro a h u₀ a₀
    have e := congrFun (congrFun hl (a, h)) (u₀, a₀)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] using e
  have er : ∀ b u h b₀, ∑ h', r' (b, u) (h', b₀) * K h' h = ∑ u₀, K u u₀ * r (b, u₀) (h, b₀) := by
    intro b u h b₀
    have e := congrFun (congrFun hr (b, u)) (h, b₀)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] using e
  ext ⟨⟨a, b⟩, u⟩ ⟨u₀, a₀, b₀⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, successiveCarrierPassage_apply]
  simp only [Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  calc ∑ u', (∑ h, l' (a, h) (u', a₀) * r' (b, u) (h, b₀)) * K u' u₀
      = ∑ h, (∑ u', l' (a, h) (u', a₀) * K u' u₀) * r' (b, u) (h, b₀) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ h', l (a, h') (u₀, a₀) * ∑ h, r' (b, u) (h, b₀) * K h h' := by
        simp only [el, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u₁, K u u₁ * ∑ h, l (a, h) (u₀, a₀) * r (b, u₁) (h, b₀) := by
        simp only [er, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Successive

section NatMul

theorem sum_rotate_five {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (F : α → β → γ → δ → ε → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e = ∑ c, ∑ d, ∑ e, ∑ a, ∑ b, F a b c d e := by
  have h := Fintype.sum_equiv (Equiv.prodComm (α × β) (γ × δ × ε))
    (fun p => F p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) (fun q => F q.2.1 q.2.2 q.1.1 q.1.2.1 q.1.2.2) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

variable {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {m : Matrix X (X × X) ℂ}

/-- **The successive passage of two passages natural for a product is natural for it.** -/
theorem successive_passMul {c₁ : Matrix (A × X) (X × A) ℂ} {c₂ : Matrix (B × X) (X × B) ℂ}
    (h₁ : ∀ y' v x y'' y, ∑ t, c₁ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₁ (y₁, s) (y'', y) * c₁ (y', t) (x, y₁) * m v (t, s))
    (h₂ : ∀ y' v x y'' y, ∑ t, c₂ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₂ (y₁, s) (y'', y) * c₂ (y', t) (x, y₁) * m v (t, s)) :
    ∀ y' v x y'' y, ∑ t, successiveCarrierPassage c₁ c₂ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, successiveCarrierPassage c₁ c₂ (y₁, s) (y'', y) *
        successiveCarrierPassage c₁ c₂ (y', t) (x, y₁) * m v (t, s) := by
  rintro ⟨a', b'⟩ v x y'' ⟨a, b⟩
  simp only [successiveCarrierPassage_apply, Fintype.sum_prod_type]
  calc ∑ t, (∑ h, c₁ (a', h) (t, a) * c₂ (b', v) (h, b)) * m t (x, y'')
      = ∑ h, c₂ (b', v) (h, b) * ∑ t, c₁ (a', h) (t, a) * m t (x, y'') := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, ∑ s, ∑ t, c₁ (a₁, s) (y'', a) * c₁ (a', t) (x, a₁) * ∑ h, c₂ (b', v) (h, b) * m h (t, s) := by
        simp only [h₁, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [h₂, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [sum_rotate_five]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end NatMul

section Passes

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) {r : ℕ} {V : Matrix X (Fin r) ℂ}
  (hV : CornerData (regularAlg m laws) V) {A : Type} [Fintype A] [DecidableEq A]

include laws hV in
/-- **A component passes a carrier exactly when the passage carries the component across.** -/
theorem passesCarrier_iff_corner {c : Matrix (A × X) (X × A) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1) :
    PassesCarrier m η c (V * Vᴴ) ↔
      c * ((V * Vᴴ) ⊗ₖ (1 : Matrix A A ℂ)) = ((1 : Matrix A A ℂ) ⊗ₖ (V * Vᴴ)) * c := by
  have hcomm : ∀ a, V * Vᴴ * frobeniusLeftAction m a = frobeniusLeftAction m a * (V * Vᴴ) := fun a =>
    hV.central _ (frobeniusLeftAction_intertwines _ _ laws.assoc)
  have hR : frobRight m (V * Vᴴ * η) = V * Vᴴ := (eq_frobRight_of_comm laws _ hcomm).symm
  unfold PassesCarrier openedRight
  rw [hR]
  constructor
  · intro h
    calc c * ((V * Vᴴ) ⊗ₖ (1 : Matrix A A ℂ))
        = c * (cᴴ * ((1 : Matrix A A ℂ) ⊗ₖ (V * Vᴴ)) * c) := by rw [h]
      _ = ((1 : Matrix A A ℂ) ⊗ₖ (V * Vᴴ)) * c := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cu', Matrix.one_mul]
  · intro h
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, cu, Matrix.one_mul]

end Passes

section TensorData

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

/-- The component passes the successive passage of two opened carriers. -/
theorem successive_pass (D₁ D₂ : OpenedCarrierData laws std hV hp) :
    PassesCarrier m η (successiveCarrierPassage D₁.c D₂.c) (V * Vᴴ) :=
  (passesCarrier_iff_corner laws hV (successiveCarrierPassage_unitary _ _ D₁.cu D₁.cu' D₂.cu D₂.cu').1
    (successiveCarrierPassage_unitary _ _ D₁.cu D₁.cu' D₂.cu D₂.cu').2).2
    (successive_tie _ _ _ _ _ (OpenedCarrierData.c_corner D₁) (OpenedCarrierData.c_corner D₂))

/-- **The opened tensor carrier of two opened carriers**, through the successive passage. -/
abbrev succTensor (D₁ D₂ : OpenedCarrierData laws std hV hp) : OpenedCarrierData laws std hV hp where
  Y := D₁.Y × D₂.Y
  c := successiveCarrierPassage D₁.c D₂.c
  cu := (successiveCarrierPassage_unitary _ _ D₁.cu D₁.cu' D₂.cu D₂.cu').1
  cu' := (successiveCarrierPassage_unitary _ _ D₁.cu D₁.cu' D₂.cu D₂.cu').2
  passMul := successive_passMul D₁.passMul D₂.passMul
  pass := successive_pass D₁ D₂

theorem succTensor_eq (D₁ D₂ : OpenedCarrierData laws std hV hp) :
    succTensor D₁ D₂ = D₁.tensor D₂ (successiveCarrierPassage D₁.c D₂.c) rfl
      (successive_passMul D₁.passMul D₂.passMul) (successive_pass D₁ D₂) :=
  rfl

/-- **The comparison `F(Y) ⊗_K F(Z) ≅ F(Y ⊗ Z)`** of two opened carriers. -/
abbrev succTensorIso (D₁ D₂ : OpenedCarrierData laws std hV hp) :
    BimCat.tensorObj D₁.letter D₂.letter ≅ (succTensor D₁ D₂).letter :=
  D₁.tensorIso D₂ (successiveCarrierPassage D₁.c D₂.c) rfl (successive_passMul D₁.passMul D₂.passMul)
    (successive_pass D₁ D₂)

end TensorData

section WordData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V)
  (hp : V * Vᴴ ∈ R.refAlg)
  {X' : Type} [Fintype X'] [DecidableEq X'] {m' : Matrix X' (X' × X') ℂ} {η' : Matrix X' Unit ℂ}
  {laws' : SpecialDaggerFrobeniusMatrix m' η' 1} {std' : ∀ a, (η'ᴴ * a) () () = (frobeniusLeftAction m' a).trace}
  {r' : ℕ} {V' : Matrix X' (Fin r') ℂ} {hV' : CornerData (regularAlg m' laws') V'}
  {hp' : V' * V'ᴴ ∈ regularAlg m' laws'}
  {L : Type} (Dl : L → OpenedCarrierData laws' std' hV' hp') (P : ∀ a, F.Carrier (Dl a).Y)
  (pass : ∀ a, CPass R V (P a))

variable (X') in
/-- The passage of a reference through the unit carrier. -/
def extUnitPass : Matrix (Unit × X') (X' × Unit) ℂ := Matrix.of fun p q => if p.2 = q.1 then 1 else 0

theorem extUnitPass_apply (u : Unit) (x y : X') (u' : Unit) : extUnitPass X' (u, x) (y, u') = if x = y then 1 else 0 :=
  rfl

theorem extUnitPass_unitary : (extUnitPass X')ᴴ * extUnitPass X' = 1 ∧ extUnitPass X' * (extUnitPass X')ᴴ = 1 := by
  constructor <;>
  · ext ⟨a, x⟩ ⟨b, y⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, extUnitPass_apply, Matrix.one_apply, eq_comm]

theorem extUnitPass_passMul : ∀ y' v x y'' y, ∑ t, extUnitPass X' (y', v) (t, y) * m' t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, extUnitPass X' (y₁, s) (y'', y) * extUnitPass X' (y', t) (x, y₁) * m' v (t, s) := by
  classical
  intro y' v x y'' y
  simp [extUnitPass_apply]

include hV' in
theorem extUnitPass_corner :
    extUnitPass X' * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ (V' * V'ᴴ)) * extUnitPass X' := by
  ext ⟨a, x⟩ ⟨y, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, extUnitPass_apply, kroneckerMap_apply]

set_option hygiene false in
local notation "wP" => wordPassed R hV hp P pass

/-- **The passage of the new reference through a word**: the successive passage of its letters, the trivial
passage on the empty word, on the coordinates of the word carrier of the old letters. -/
def extWordPass : ∀ w : Word L, Matrix ((wP w).Y × X') (X' × (wP w).Y) ℂ
  | .empty => extUnitPass X'
  | .letter a => (Dl a).c
  | .tensor u v => successiveCarrierPassage (extWordPass u) (extWordPass v)

theorem extWordPass_unitary : ∀ w : Word L,
    (extWordPass R hV hp Dl P pass w)ᴴ * extWordPass R hV hp Dl P pass w = 1 ∧
      extWordPass R hV hp Dl P pass w * (extWordPass R hV hp Dl P pass w)ᴴ = 1
  | .empty => extUnitPass_unitary
  | .letter a => ⟨(Dl a).cu, (Dl a).cu'⟩
  | .tensor u v => successiveCarrierPassage_unitary _ _ (extWordPass_unitary u).1 (extWordPass_unitary u).2
      (extWordPass_unitary v).1 (extWordPass_unitary v).2

theorem extWordPass_passMul : ∀ (w : Word L), ∀ y' v x y'' y,
    ∑ t, extWordPass R hV hp Dl P pass w (y', v) (t, y) * m' t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, extWordPass R hV hp Dl P pass w (y₁, s) (y'', y) *
        extWordPass R hV hp Dl P pass w (y', t) (x, y₁) * m' v (t, s)
  | .empty => extUnitPass_passMul
  | .letter a => (Dl a).passMul
  | .tensor u v => successive_passMul (extWordPass_passMul u) (extWordPass_passMul v)

theorem extWordPass_corner : ∀ w : Word L,
    extWordPass R hV hp Dl P pass w * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix (wP w).Y (wP w).Y ℂ)) =
      ((1 : Matrix (wP w).Y (wP w).Y ℂ) ⊗ₖ (V' * V'ᴴ)) * extWordPass R hV hp Dl P pass w
  | .empty => extUnitPass_corner (hV' := hV')
  | .letter a => OpenedCarrierData.c_corner (Dl a)
  | .tensor u v => successive_tie _ _ _ _ _ (extWordPass_corner u) (extWordPass_corner v)

theorem extWordPass_pass (w : Word L) : PassesCarrier m' η' (extWordPass R hV hp Dl P pass w) (V' * V'ᴴ) :=
  (passesCarrier_iff_corner laws' hV' (extWordPass_unitary R hV hp Dl P pass w).1
    (extWordPass_unitary R hV hp Dl P pass w).2).2 (extWordPass_corner R hV hp Dl P pass w)

/-- **A word of the new letters as an opened carrier** on the coordinates of the word carrier of the old letters. -/
def extWordData (w : Word L) : OpenedCarrierData laws' std' hV' hp' where
  Y := (wP w).Y
  c := extWordPass R hV hp Dl P pass w
  cu := (extWordPass_unitary R hV hp Dl P pass w).1
  cu' := (extWordPass_unitary R hV hp Dl P pass w).2
  passMul := extWordPass_passMul R hV hp Dl P pass w
  pass := extWordPass_pass R hV hp Dl P pass w

/-- The opened carrier of a tensor word is the opened tensor carrier of the opened carriers of the two words. -/
theorem extWordData_tensor (u v : Word L) :
    extWordData R hV hp Dl P pass (.tensor u v) =
      succTensor (extWordData R hV hp Dl P pass u) (extWordData R hV hp Dl P pass v) :=
  rfl

/-- The opened carrier of a letter is the letter. -/
theorem extWordData_letter (a : L) : extWordData R hV hp Dl P pass (.letter a) = Dl a := rfl

/-- The opened letters. -/
abbrev extLetters : L → BimCat (cornerRefFrobenius hV') := fun a => (Dl a).letter

theorem extUnitPass_lit : (extWordData R hV hp Dl P pass .empty).PassesLiterally (1 : Matrix Unit Unit ℂ) := by
  intro kv
  ext ⟨u, x⟩ ⟨y, u'⟩
  change ∑ p : X' × Unit, extUnitPass X' (u, x) p * (kv ⊗ₖ (1 : Matrix Unit Unit ℂ)) p (y, u') =
    (1 : Matrix Unit Unit ℂ) u y * kv x u'
  rw [Fintype.sum_prod_type]
  simp only [extUnitPass, Matrix.of_apply, kroneckerMap_apply, Fintype.univ_punit, Finset.sum_singleton]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨⟩ := u
  obtain ⟨⟩ := y
  obtain ⟨⟩ := u'
  change kv x () * (1 : Matrix Unit Unit ℂ) () () = (1 : Matrix Unit Unit ℂ) () () * kv x ()
  exact mul_comm _ _

/-- **The balanced product of the new letters of a word is the opening of the word** -/
def extWordIso : ∀ w : Word L, (⟨w⟩ : BalObj (extLetters Dl)).bo ≅ (extWordData R hV hp Dl P pass w).letter
  | .empty => (extWordData R hV hp Dl P pass .empty).unitIso Fintype.card_unit (extUnitPass_lit R hV hp Dl P pass)
      (by change (((1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ)) : Matrix Unit Unit ℂ) () () = 1
          simp)
  | .letter _ => Iso.refl _
  | .tensor u v => MonoidalCategory.tensorIso (extWordIso u) (extWordIso v) ≪≫
      succTensorIso (extWordData R hV hp Dl P pass u) (extWordData R hV hp Dl P pass v)

theorem extWordIso_letter_hom (a : L) : (extWordIso R hV hp Dl P pass (.letter a)).hom = 𝟙 _ := rfl

theorem extWordIso_tensor_hom (u v : Word L) :
    (extWordIso R hV hp Dl P pass (.tensor u v)).hom =
      ((extWordIso R hV hp Dl P pass u).hom ⊗ₘ (extWordIso R hV hp Dl P pass v).hom) ≫
        (succTensorIso (extWordData R hV hp Dl P pass u) (extWordData R hV hp Dl P pass v)).hom :=
  rfl

/-- **The isomorphism of a word with its opening is unitary.** -/
theorem adj_extWordIso : ∀ w : Word L,
    BimCat.adj (extWordIso R hV hp Dl P pass w).hom = (extWordIso R hV hp Dl P pass w).inv
  | .empty => rfl
  | .letter _ => BimHom.ext Matrix.conjTranspose_one
  | .tensor u v => adj_core (adj_extWordIso u) (adj_extWordIso v) rfl

include hV' in
/-- **A tie of the new letter passages to the old ones along a column map lifts to words.** -/
theorem extWordPass_tie (K : Matrix X' (Fin k) ℂ)
    (htie : ∀ a, (Dl a).c * (K ⊗ₖ (1 : Matrix (Dl a).Y (Dl a).Y ℂ)) =
      ((1 : Matrix (Dl a).Y (Dl a).Y ℂ) ⊗ₖ K) * F.compPass (P a) sort R.ι) :
    ∀ w : Word L, extWordPass R hV hp Dl P pass w * (K ⊗ₖ (1 : Matrix (wP w).Y (wP w).Y ℂ)) =
      ((1 : Matrix (wP w).Y (wP w).Y ℂ) ⊗ₖ K) * F.compPass (wP w).car sort R.ι
  | .empty => by
      have hb : ∀ l' l : Fin k, passageBlock (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) l' l =
          if l' = l then 1 else 0 := by
        intro l' l
        have h := compPass_block_unit R (CodeFamily.Carrier.unitC F) (CodeFamily.Carrier.Hom.id _) l' l
        rw [Matrix.mul_one] at h
        exact h
      have e : ∀ (t x : Fin k), F.compPass (CodeFamily.Carrier.unitC F) sort R.ι ((), t) (x, ()) =
          if t = x then 1 else 0 := by
        intro t x
        have := congrFun (congrFun (hb t x) ()) ()
        simp only [passageBlock] at this
        rw [this]
        split_ifs <;> rfl
      ext ⟨⟨⟩, u⟩ ⟨x, ⟨⟩⟩
      change (extUnitPass X' * (K ⊗ₖ (1 : Matrix Unit Unit ℂ))) ((), u) (x, ()) =
        (((1 : Matrix Unit Unit ℂ) ⊗ₖ K) * F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) ((), u) (x, ())
      simp [Matrix.mul_apply, Fintype.sum_prod_type, extUnitPass_apply, kroneckerMap_apply, e]
  | .letter a => htie a
  | .tensor u v => by
      change successiveCarrierPassage (extWordPass R hV hp Dl P pass u) (extWordPass R hV hp Dl P pass v) *
          (K ⊗ₖ (1 : Matrix ((wP u).Y × (wP v).Y) ((wP u).Y × (wP v).Y) ℂ)) =
        ((1 : Matrix ((wP u).Y × (wP v).Y) ((wP u).Y × (wP v).Y) ℂ) ⊗ₖ K) *
          F.compPass ((wP u).car.tensor (wP v).car) sort R.ι
      rw [CodeFamily.compPass_tensor R]
      exact successive_tie _ _ _ _ _ (extWordPass_tie K htie u) (extWordPass_tie K htie v)

end WordData

section Cut

variable {k' : ℕ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ} (hiso : V'ᴴ * V' = 1)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

include hiso in
/-- The cut of a corner map by its corner. -/
theorem extConj_cornerExtend (M : Matrix (Fin r' × Z) (Fin r' × Y) ℂ) :
    (V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * cornerExtend V' M * (V' ⊗ₖ (1 : Matrix Y Y ℂ)) = M := by
  unfold cornerExtend
  simp only [← Matrix.mul_assoc]
  rw [cornerKron_mul, hiso, one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, cornerKron_mul, hiso,
    one_kronecker_one, Matrix.mul_one]

include hiso in
theorem extCorner_proj_left :
    (V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [cornerKron_mul, ← Matrix.mul_assoc, hiso, Matrix.one_mul]

include hiso in
theorem extCorner_proj_right :
    ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (V' ⊗ₖ (1 : Matrix Y Y ℂ)) = V' ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [cornerKron_mul, Matrix.mul_assoc, hiso, Matrix.mul_one]

include hiso in
/-- **The corner cut of a map tensored on the right with an identity ignores the corner projections.** -/
theorem extSandwich_openWhiskerRight {T : Type} [Fintype T] [DecidableEq T] (Gm : Matrix (Fin k' × Z) (Fin k' × Y) ℂ) :
    (V'ᴴ ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) *
        openWhiskerRight T (((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Gm * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (V' ⊗ₖ (1 : Matrix (Y × T) (Y × T) ℂ)) =
      (V'ᴴ ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) * openWhiskerRight T Gm * (V' ⊗ₖ (1 : Matrix (Y × T) (Y × T) ℂ)) := by
  rw [← openWhiskerRight_mul_openWhiskerRight, ← openWhiskerRight_mul_openWhiskerRight, openWhiskerRight_kron_one,
    openWhiskerRight_kron_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, extCorner_proj_left hiso, Matrix.mul_assoc,
    extCorner_proj_right hiso]

include hiso in
/-- **The corner cut of a map tensored on the left with an identity ignores the corner projections**, through a
unitary passage carrying the corner projection. -/
theorem extSandwich_openWhiskerLeft {T : Type} [Fintype T] [DecidableEq T] {c : Matrix (T × Fin k') (Fin k' × T) ℂ}
    (hc : cᴴ * c = 1) (hc' : c * cᴴ = 1)
    (hS : c * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ (V' * V'ᴴ)) * c)
    (Gm : Matrix (Fin k' × Z) (Fin k' × Y) ℂ) :
    (V'ᴴ ⊗ₖ (1 : Matrix (T × Z) (T × Z) ℂ)) *
        openWhiskerLeft c (((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Gm * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (V' ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ)) =
      (V'ᴴ ⊗ₖ (1 : Matrix (T × Z) (T × Z) ℂ)) * openWhiskerLeft c Gm * (V' ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ)) := by
  rw [openWhiskerLeft_mul hc', openWhiskerLeft_mul hc', openWhiskerLeft_kron_one hc hS,
    openWhiskerLeft_kron_one hc hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, extCorner_proj_left hiso,
    Matrix.mul_assoc, extCorner_proj_right hiso]

end Cut

section Tensor

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (Cn : RefChain R m' η') {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (hV' : CornerData (regularAlg m' Cn.laws) V')
  (hp' : V' * V'ᴴ ∈ regularAlg m' Cn.laws)
  {std' : ∀ a : Matrix (Fin k') Unit ℂ, (η'ᴴ * a) () () = (frobeniusLeftAction m' a).trace}
  {D₁ D₁' D₂ D₂' : OpenedCarrierData Cn.laws std' hV' hp'}
  {P : F.Carrier D₁.Y} {P₂ : F.Carrier D₁'.Y} {Q : F.Carrier D₂.Y} {Q₂ : F.Carrier D₂'.Y}
  {passP : CPass R V P} {passP₂ : CPass R V P₂} {passQ : CPass R V Q} {passQ₂ : CPass R V Q₂}

/-- The extension of a refined map is the realization cut by the corner projections. -/
theorem extCornerExtend_refineMat {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) :
    cornerExtend V' (refineMat Cn V V' g) =
      ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Cn.realizeMat (cornerExtend V g) * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [cornerExtend, refineMat, ← cornerKron_mul V' V'ᴴ, ← cornerKron_mul V' V'ᴴ]
  simp only [Matrix.mul_assoc]

/-- **A map of openings tensored on the right with an identity, through the comparisons, refines to the refined map
tensored on the right with the identity.** -/
theorem extRefineMat_conj_whiskerRight (passPQ : CPass R V (P.tensor Q)) (passP₂Q : CPass R V (P₂.tensor Q))
    (φ : FO R hV hp P passP ⟶ FO R hV hp P₂ passP₂) (hφ : ExtCutNatural Cn V' D₁.c D₁'.c (cornerExtend V (fmat φ))) :
    refineMat Cn V V' (fmat ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫ (φ ▷ FO R hV hp Q passQ) ≫
        (carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q).hom)) =
      BimCat.mat ((succTensorIso D₁ D₂).inv ≫
        (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁') φ hφ ▷ D₂.letter) ≫ (succTensorIso D₁' D₂).hom) := by
  have e1 : cornerExtend V (fmat ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫
      (φ ▷ FO R hV hp Q passQ) ≫ (carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q).hom)) =
      openWhiskerRight D₂.Y (cornerExtend V (fmat φ)) :=
    cornerExtend_conj_whiskerRight (carrierData R P hV hp passP) (carrierData R P₂ hV hp passP₂)
      (carrierData R Q hV hp passQ) (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q)
      (R.compPass_mul' _) passPQ (F.compPass (P₂.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P₂ Q)
      (R.compPass_mul' _) passP₂Q φ
  have e2 : cornerExtend V' (BimCat.mat ((succTensorIso D₁ D₂).inv ≫
        (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁') φ hφ ▷ D₂.letter) ≫ (succTensorIso D₁' D₂).hom)) =
      openWhiskerRight D₂.Y (cornerExtend V' (BimCat.mat (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁') φ hφ))) :=
    cornerExtend_conj_whiskerRight D₁ D₁' D₂ _ rfl _ _ _ rfl _ _ _
  rw [← extConj_cornerExtend hV'.iso (BimCat.mat ((succTensorIso D₁ D₂).inv ≫
        (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁') φ hφ ▷ D₂.letter) ≫ (succTensorIso D₁' D₂).hom)), e2,
    mat_extRefineBim, extCornerExtend_refineMat, extSandwich_openWhiskerRight hV'.iso]
  unfold refineMat
  rw [e1, Cn.realizeMat_whiskerRight]

/-- **A map of openings tensored on the left with an identity, through the comparisons, refines to the identity
tensored on the left with the refined map**, when the passage of the new left carrier is tied to the old one by the
column map. -/
theorem extRefineMat_conj_whiskerLeft (passP₂Q : CPass R V (P₂.tensor Q)) (passP₂Q₂ : CPass R V (P₂.tensor Q₂))
    (htie : D₁'.c * (Cn.K ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) =
      ((1 : Matrix D₁'.Y D₁'.Y ℂ) ⊗ₖ Cn.K) * F.compPass P₂ sort R.ι)
    (ψ : FO R hV hp Q passQ ⟶ FO R hV hp Q₂ passQ₂) (hψ : ExtCutNatural Cn V' D₂.c D₂'.c (cornerExtend V (fmat ψ))) :
    refineMat Cn V V' (fmat ((carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q).inv ≫
        (FO R hV hp P₂ passP₂ ◁ ψ) ≫ (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom)) =
      BimCat.mat ((succTensorIso D₁' D₂).inv ≫
        (D₁'.letter ◁ extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₂') ψ hψ) ≫ (succTensorIso D₁' D₂').hom) := by
  have e1 : cornerExtend V (fmat ((carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q).inv ≫
      (FO R hV hp P₂ passP₂ ◁ ψ) ≫ (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom)) =
      openWhiskerLeft (F.compPass P₂ sort R.ι) (cornerExtend V (fmat ψ)) :=
    cornerExtend_conj_whiskerLeft (carrierData R P₂ hV hp passP₂) (carrierData R Q hV hp passQ)
      (carrierData R Q₂ hV hp passQ₂) (F.compPass (P₂.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P₂ Q)
      (R.compPass_mul' _) passP₂Q (F.compPass (P₂.tensor Q₂) sort R.ι) (CodeFamily.compPass_tensor R P₂ Q₂)
      (R.compPass_mul' _) passP₂Q₂ ψ
  have e2 : cornerExtend V' (BimCat.mat ((succTensorIso D₁' D₂).inv ≫
        (D₁'.letter ◁ extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₂') ψ hψ) ≫ (succTensorIso D₁' D₂').hom)) =
      openWhiskerLeft D₁'.c (cornerExtend V' (BimCat.mat (extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₂') ψ hψ))) :=
    cornerExtend_conj_whiskerLeft D₁' D₂ D₂' _ rfl _ _ _ rfl _ _ _
  have hg := leftLin_cornerExtend_bimHom hV hp ψ
  have hG := leftLin_openWhiskerLeft R.specialDaggerFrobenius (R.compPass_unitary' P₂).1 (R.compPass_unitary' P₂).2
    (R.compPass_mul' P₂) hg
  have hN := leftLin_openWhiskerLeft Cn.laws D₁'.cu D₁'.cu' D₁'.passMul (Cn.leftLin_realizeMat (cornerExtend V (fmat ψ)))
  have hreal := Cn.realizeMat_whiskerLeft htie (R.compPass_unitary' P₂).2 D₁'.cu hg hG hN
  rw [← extConj_cornerExtend hV'.iso (BimCat.mat ((succTensorIso D₁' D₂).inv ≫
        (D₁'.letter ◁ extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₂') ψ hψ) ≫ (succTensorIso D₁' D₂').hom)), e2,
    mat_extRefineBim, extCornerExtend_refineMat,
    extSandwich_openWhiskerLeft hV'.iso D₁'.cu D₁'.cu' (OpenedCarrierData.c_corner D₁')]
  unfold refineMat
  rw [e1, hreal]

variable (passPQ : CPass R V (P.tensor Q)) (passP₂Q : CPass R V (P₂.tensor Q))
  (passP₂Q₂ : CPass R V (P₂.tensor Q₂))
  (htie : D₁'.c * (Cn.K ⊗ₖ (1 : Matrix D₁'.Y D₁'.Y ℂ)) =
    ((1 : Matrix D₁'.Y D₁'.Y ℂ) ⊗ₖ Cn.K) * F.compPass P₂ sort R.ι)
  (φ : FO R hV hp P passP ⟶ FO R hV hp P₂ passP₂) (ψ : FO R hV hp Q passQ ⟶ FO R hV hp Q₂ passQ₂)
  (hφ : ExtCutNatural Cn V' D₁.c D₁'.c (cornerExtend V (fmat φ)))
  (hψ : ExtCutNatural Cn V' D₂.c D₂'.c (cornerExtend V (fmat ψ)))

include passP₂Q htie in
/-- **The tensor product of maps of openings, through the comparisons, refines to the tensor product of the refined
maps** (Lemma 15.17(b)). -/
theorem extRefineMat_tensor :
    refineMat Cn V V' (fmat ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫ (φ ⊗ₘ ψ) ≫
        (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom)) =
      BimCat.mat ((succTensorIso D₁ D₂).inv ≫
        (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁') φ hφ ⊗ₘ
          extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₂') ψ hψ) ≫ (succTensorIso D₁' D₂').hom) := by
  rw [conj_tensorHom _ (carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q), fmat_comp,
    conj_tensorHom _ (succTensorIso D₁' D₂), BimCat.mat_comp,
    refineMat_mul Cn hV hV' hp' (cornerLeftComm_of_bimHom hV hp _) (cornerLeftComm_of_bimHom hV hp _),
    extRefineMat_conj_whiskerRight Cn hV hp hV' hp' passPQ passP₂Q φ hφ,
    extRefineMat_conj_whiskerLeft Cn hV hp hV' hp' passP₂Q passP₂Q₂ htie ψ hψ]
  rfl

include hV' hp' passP₂Q htie hφ hψ in
/-- **The tensor product of maps of openings through the comparisons is cut natural.** -/
theorem extCutNatural_tensor :
    ExtCutNatural Cn V' (succTensor D₁ D₂).c (succTensor D₁' D₂').c
      (cornerExtend V (fmat ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫ (φ ⊗ₘ ψ) ≫
        (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom))) :=
  extCutNatural_of_refineMat_eq Cn hV' hp' _ ((succTensorIso D₁ D₂).inv ≫
      (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁') φ hφ ⊗ₘ
        extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₂') ψ hψ) ≫ (succTensorIso D₁' D₂').hom)
    (extRefineMat_tensor Cn hV hp hV' hp' passPQ passP₂Q passP₂Q₂ htie φ ψ hφ hψ)

include passP₂Q htie in
/-- **The refined map of a tensor product of maps of openings, through the comparisons, is the tensor product of the
refined maps through the comparisons of the new openings.** -/
theorem extRefineBim_tensor (hn) :
    extRefineBim Cn hV hp hV' hp' (D₁ := succTensor D₁ D₂) (D₂ := succTensor D₁' D₂')
        ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫ (φ ⊗ₘ ψ) ≫
          (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom) hn =
      (succTensorIso D₁ D₂).inv ≫
        (extRefineBim Cn hV hp hV' hp' (D₁ := D₁) (D₂ := D₁') φ hφ ⊗ₘ
          extRefineBim Cn hV hp hV' hp' (D₁ := D₂) (D₂ := D₂') ψ hψ) ≫ (succTensorIso D₁' D₂').hom := by
  apply BimCat.mat_injective
  rw [mat_extRefineBim]
  exact extRefineMat_tensor Cn hV hp hV' hp' passPQ passP₂Q passP₂Q₂ htie φ ψ hφ hψ

end Tensor

end SymPlGH.Paper.Section15

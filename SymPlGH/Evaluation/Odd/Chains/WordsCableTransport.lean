module

public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Evaluation.Odd.Chains.ReadWords
public import SymPlGH.Evaluation.Odd.Chains.HomTransport
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

@[expose] public section

attribute [local simp] Function.swap

/-!
# Cables of passages of two chain data with the same letters, read as bimodules (Section 15)

Section 15 (the words of the letters `W`, `Wᵛ`, read as bimodules over the reference).

Two chain data in two categories of words over one reading category, whose letters `W`, `Wᵛ` have equal readings, have
words with equal readings (`wordReal_eq`). Passages of two objects with equal readings through the letters whose maps
agree along these equalities have cabled passages through every word whose maps agree along them
(`cablePassage_hom_eq`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

section Steps

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The passage through the unit, carried along an equality of the passing objects. -/
theorem unitPass_eqToHom {A A' : C} (hA : A = A') :
    (ρ_ A).hom ≫ (λ_ A).inv =
      eqToHom (congrArg₂ (· ⊗ ·) hA rfl) ≫ ((ρ_ A').hom ≫ (λ_ A').inv) ≫
        eqToHom (congrArg₂ (· ⊗ ·) (rfl : 𝟙_ C = 𝟙_ C) hA).symm := by
  subst hA
  simp

/-- The cable of two passages, carried along equalities of the passing object and of the two carriers. -/
theorem cableStep_eqToHom {A A' L L' W W' : C} (hA : A = A') (hL : L = L') (hW : W = W')
    {p : A ⊗ L ⟶ L ⊗ A} {p' : A' ⊗ L' ⟶ L' ⊗ A'} {q : A ⊗ W ⟶ W ⊗ A} {q' : A' ⊗ W' ⟶ W' ⊗ A'}
    (hp : p = eqToHom (congrArg₂ (· ⊗ ·) hA hL) ≫ p' ≫ eqToHom (congrArg₂ (· ⊗ ·) hL hA).symm)
    (hq : q = eqToHom (congrArg₂ (· ⊗ ·) hA hW) ≫ q' ≫ eqToHom (congrArg₂ (· ⊗ ·) hW hA).symm) :
    (α_ A L W).inv ≫ (p ▷ W) ≫ (α_ L A W).hom ≫ (L ◁ q) ≫ (α_ L W A).inv =
      eqToHom (congrArg₂ (· ⊗ ·) hA (congrArg₂ (· ⊗ ·) hL hW)) ≫
        ((α_ A' L' W').inv ≫ (p' ▷ W') ≫ (α_ L' A' W').hom ≫ (L' ◁ q') ≫ (α_ L' W' A').inv) ≫
          eqToHom (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) hL hW) hA).symm := by
  subst hA hL hW
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hp hq ⊢
  rw [hp, hq]

/-- The passage of the unit through a carrier, carried along an equality of the carriers. -/
theorem ofUnitPass_eqToHom {L L' : C} (hL : L = L') :
    (λ_ L).hom ≫ (ρ_ L).inv =
      eqToHom (congrArg₂ (· ⊗ ·) (rfl : 𝟙_ C = 𝟙_ C) hL) ≫ ((λ_ L').hom ≫ (ρ_ L').inv) ≫
        eqToHom (congrArg₂ (· ⊗ ·) hL (rfl : 𝟙_ C = 𝟙_ C)).symm := by
  subst hL
  simp

/-- The passage of a product of two objects through a carrier, carried along equalities of the objects and the
carrier. -/
theorem tensorLeftStep_eqToHom {A A' B B' Z Z' : C} (hA : A = A') (hB : B = B') (hZ : Z = Z')
    {p : A ⊗ Z ⟶ Z ⊗ A} {p' : A' ⊗ Z' ⟶ Z' ⊗ A'} {q : B ⊗ Z ⟶ Z ⊗ B} {q' : B' ⊗ Z' ⟶ Z' ⊗ B'}
    (hp : p = eqToHom (congrArg₂ (· ⊗ ·) hA hZ) ≫ p' ≫ eqToHom (congrArg₂ (· ⊗ ·) hZ hA).symm)
    (hq : q = eqToHom (congrArg₂ (· ⊗ ·) hB hZ) ≫ q' ≫ eqToHom (congrArg₂ (· ⊗ ·) hZ hB).symm) :
    (α_ A B Z).hom ≫ (A ◁ q) ≫ (α_ A Z B).inv ≫ (p ▷ B) ≫ (α_ Z A B).hom =
      eqToHom (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) hA hB) hZ) ≫
        ((α_ A' B' Z').hom ≫ (A' ◁ q') ≫ (α_ A' Z' B').inv ≫ (p' ▷ B') ≫ (α_ Z' A' B').hom) ≫
          eqToHom (congrArg₂ (· ⊗ ·) hZ (congrArg₂ (· ⊗ ·) hA hB)).symm := by
  subst hA hB hZ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hp hq ⊢
  rw [hp, hq]

end Steps

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₁ L₂ : Type} {read₁ : L₁ → BimCat F} {read₂ : L₂ → BimCat F}
  {act₁ : ActualClass (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F)))}
  {act₂ : ActualClass (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F)))}
  (D₁ : ChainData (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F))) act₁)
  (D₂ : ChainData (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))) act₂)
  (hL : ∀ b, SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b) =
    SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b))


include hL in
/-- **The words of two chain data with letters of equal readings have equal readings.** -/
theorem wordReal_eq : ∀ T : List Bool,
    SymPlGH.Decision.Spaces.Words.real read₁ (D₁.wordObj T) = SymPlGH.Decision.Spaces.Words.real read₂ (D₂.wordObj T)
  | [] => rfl
  | b :: T => congrArg₂ (· ⊗ ·) (hL b) (wordReal_eq T)

/-- **Cabled passages of two chain data with letters of equal readings agree along the equal readings** when the
passages through the letters do. -/
theorem cablePassage_hom_eq {A₁ : ReadWords.Words read₁} {A₂ : ReadWords.Words read₂}
    (hA : SymPlGH.Decision.Spaces.Words.real read₁ A₁ = SymPlGH.Decision.Spaces.Words.real read₂ A₂)
    (p₁ : ∀ b, Passage (ReadWords.dagger read₁ (BimCat.bimMonoidalDagger (F := F))) A₁ (D₁.letter b))
    (p₂ : ∀ b, Passage (ReadWords.dagger read₂ (BimCat.bimMonoidalDagger (F := F))) A₂ (D₂.letter b))
    (hp : ∀ b, (p₁ b).map.hom = eqToHom (congrArg₂ (· ⊗ ·) hA (hL b)) ≫ (p₂ b).map.hom ≫
      eqToHom (congrArg₂ (· ⊗ ·) (hL b) hA).symm) :
    ∀ T, (D₁.cablePassage p₁ T).map.hom = eqToHom (congrArg₂ (· ⊗ ·) hA (wordReal_eq D₁ D₂ hL T)) ≫
      (D₂.cablePassage p₂ T).map.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL T) hA).symm
  | [] => unitPass_eqToHom hA
  | b :: T => cableStep_eqToHom hA (hL b) (wordReal_eq D₁ D₂ hL T) (hp b) (cablePassage_hom_eq hA p₁ p₂ hp T)

/-- **The comparisons of the words of two chain data with letters of equal readings agree along the equal
readings.** -/
theorem appendInv_hom_tr : ∀ T T' : List Bool,
    HomTr (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL T) (wordReal_eq D₁ D₂ hL T')) (wordReal_eq D₁ D₂ hL (T ++ T'))
      (D₁.appendIso T T').inv.hom (D₂.appendIso T T').inv.hom
  | [], T' => HomTr.leftUnitor_hom (wordReal_eq D₁ D₂ hL T')
  | b :: T, T' => (HomTr.associator_hom (hL b) (wordReal_eq D₁ D₂ hL T) (wordReal_eq D₁ D₂ hL T')).comp
      (HomTr.whiskerLeft (hL b) (appendInv_hom_tr T T'))

/-- The inverse comparisons agree along the equal readings. -/
theorem appendHom_hom_tr (T T' : List Bool) :
    HomTr (wordReal_eq D₁ D₂ hL (T ++ T')) (congrArg₂ (· ⊗ ·) (wordReal_eq D₁ D₂ hL T) (wordReal_eq D₁ D₂ hL T'))
      (D₁.appendIso T T').hom.hom (D₂.appendIso T T').hom.hom := by
  have h := (appendInv_hom_tr D₁ D₂ hL T T').adj
  have e₁ := congrArg InducedCategory.Hom.hom (D₁.appendIso_adjoint_inv T T')
  have e₂ := congrArg InducedCategory.Hom.hom (D₂.appendIso_adjoint_inv T T')
  rw [ReadWords.dagger_adjoint_hom] at e₁ e₂
  rw [← e₁, ← e₂]
  exact h

section Powers

variable (s₁ : D₁.ProbeSide) (s₂ : D₂.ProbeSide)
  (hP : SymPlGH.Decision.Spaces.Words.real read₁ s₁.probe.obj = SymPlGH.Decision.Spaces.Words.real read₂ s₂.probe.obj)

include hP in
/-- The powers of two probes with equal readings have equal readings. -/
theorem powerReal_eq : ∀ n : ℕ,
    SymPlGH.Decision.Spaces.Words.real read₁ (s₁.power n) = SymPlGH.Decision.Spaces.Words.real read₂ (s₂.power n)
  | 0 => rfl
  | n + 1 => congrArg₂ (· ⊗ ·) hP (powerReal_eq n)

/-- **The passages of the powers of two probes agree along the equal readings** when those of the probes do. -/
theorem powerPassage_hom_eq
    (hl : ∀ b, (s₁.letterPassage b).map.hom = eqToHom (congrArg₂ (· ⊗ ·) hP (hL b)) ≫
      (s₂.letterPassage b).map.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) (hL b) hP).symm) (b : Bool) :
    ∀ n, (s₁.powerPassage b n).map.hom = eqToHom (congrArg₂ (· ⊗ ·) (powerReal_eq D₁ D₂ s₁ s₂ hP n) (hL b)) ≫
      (s₂.powerPassage b n).map.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) (hL b) (powerReal_eq D₁ D₂ s₁ s₂ hP n)).symm
  | 0 => ofUnitPass_eqToHom (hL b)
  | n + 1 => tensorLeftStep_eqToHom hP (powerReal_eq D₁ D₂ s₁ s₂ hP n) (hL b) (hl b) (powerPassage_hom_eq hl b n)

end Powers

end SymPlGH.Evaluation.Odd.Chains

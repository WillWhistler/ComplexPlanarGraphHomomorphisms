module

public import SymPlGH.Decision.Spaces.Rigid

/-!
# Flips and cups of words as diagrams

Theorem 13.32 needs the flips and cups of words as diagrams, read in the same
way by every ordinary reading. The flip of two words is the composite of letter flips and
associators along the hexagons (`flipD`); it reads as the coordinate flip (`read_flipD`). The cup of
a word is nested from the letter cups as in `Rigid` (`coevD`); it reads as the ordinary cup
(`read_coevD`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Word
open scoped Matrix Kronecker

variable {n : ℕ} {G : Word Bool → Word Bool → Type}
  (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)

local notation "I[" X "]" => Index (fun _ : Bool => n) X

/-- The flip of a letter with a word. -/
def flipLetterD (a : Bool) : (Y : Word Bool) →
    Diagram (Std G) (.tensor (.letter a) Y) (.tensor Y (.letter a))
  | .empty => .comp (.unitR (.letter a)) (.adjoint (.unitL (.letter a)))
  | .letter b => .gen (.flip a b)
  | .tensor Y₁ Y₂ =>
    .comp (.adjoint (.assoc (.letter a) Y₁ Y₂))
      (.comp (.tensor (flipLetterD a Y₁) (.id Y₂))
        (.comp (.assoc Y₁ (.letter a) Y₂)
          (.comp (.tensor (.id Y₁) (flipLetterD a Y₂)) (.adjoint (.assoc Y₁ Y₂ (.letter a))))))

/-- The flip of two words. -/
def flipD : (X Y : Word Bool) → Diagram (Std G) (.tensor X Y) (.tensor Y X)
  | .empty, Y => .comp (.unitL Y) (.adjoint (.unitR Y))
  | .letter a, Y => flipLetterD a Y
  | .tensor X₁ X₂, Y =>
    .comp (.assoc X₁ X₂ Y)
      (.comp (.tensor (.id X₁) (flipD X₂ Y))
        (.comp (.adjoint (.assoc X₁ Y X₂))
          (.comp (.tensor (flipD X₁ Y) (.id X₂)) (.assoc Y X₁ X₂))))

private theorem flip_right_eq {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    (ofEquiv (Equiv.prodAssoc β γ α))ᴴ * ((1 : Matrix β β ℂ) ⊗ₖ ofEquiv (Equiv.prodComm α γ)) *
        ofEquiv (Equiv.prodAssoc β α γ) * (ofEquiv (Equiv.prodComm α β) ⊗ₖ (1 : Matrix γ γ ℂ)) *
        (ofEquiv (Equiv.prodAssoc α β γ))ᴴ = ofEquiv (Equiv.prodComm α (β × γ)) := by
  rw [← ofEquiv_refl (X := β), ← ofEquiv_refl (X := γ), ofEquiv_prod, ofEquiv_prod,
    ofEquiv_adj, ofEquiv_adj, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

private theorem flip_left_eq {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    ofEquiv (Equiv.prodAssoc γ α β) * (ofEquiv (Equiv.prodComm α γ) ⊗ₖ (1 : Matrix β β ℂ)) *
        (ofEquiv (Equiv.prodAssoc α γ β))ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ ofEquiv (Equiv.prodComm β γ)) *
        ofEquiv (Equiv.prodAssoc α β γ) = ofEquiv (Equiv.prodComm (α × β) γ) := by
  rw [← ofEquiv_refl (X := α), ← ofEquiv_refl (X := β), ofEquiv_prod, ofEquiv_prod,
    ofEquiv_adj, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- The letter flip diagram reads the factor swap. -/
theorem read_flipLetterD (a : Bool) : ∀ Y : Word Bool,
    (ordinary n G t).read' (flipLetterD a Y) = ofEquiv (Equiv.prodComm I[.letter a] I[Y])
  | .empty => by
    simp only [flipLetterD, Alphabet.read']
    rw [ofEquiv_adj, ofEquiv_trans]
    exact congrArg ofEquiv (Equiv.ext fun _ => rfl)
  | .letter b => rfl
  | .tensor Y₁ Y₂ => by
    simp only [flipLetterD, Alphabet.read', read_flipLetterD a Y₁, read_flipLetterD a Y₂]
    exact flip_right_eq

/-- The flip diagram reads as the permutation matrix exchanging the two index sets. -/
theorem read_flipD : ∀ X Y : Word Bool,
    (ordinary n G t).read' (flipD X Y) = ofEquiv (Equiv.prodComm I[X] I[Y])
  | .empty, Y => by
    simp only [flipD, Alphabet.read']
    rw [ofEquiv_adj, ofEquiv_trans]
    exact congrArg ofEquiv (Equiv.ext fun _ => rfl)
  | .letter a, Y => read_flipLetterD t a Y
  | .tensor X₁ X₂, Y => by
    simp only [flipD, Alphabet.read', read_flipD X₁ Y, read_flipD X₂ Y]
    exact flip_left_eq

local notation "σ" => Word.dualEquiv n

/-- The rearrangement of two nested cups into the cup of a tensor. -/
def coevPermD (X Y : Word Bool) :
    Diagram (Std G) (.tensor (.tensor X (dual X)) (.tensor Y (dual Y)))
      (.tensor (.tensor X Y) (.tensor (dual Y) (dual X))) :=
  .comp (.assoc X (dual X) (.tensor Y (dual Y)))
    (.comp (.tensor (.id X) (flipD (dual X) (.tensor Y (dual Y))))
      (.comp (.tensor (.id X) (.assoc Y (dual Y) (dual X)))
        (.adjoint (.assoc X Y (.tensor (dual Y) (dual X))))))

/-- The cup of a word, nested from the letter cups. -/
def coevD : (W : Word Bool) → Diagram (Std G) .empty (.tensor W (dual W))
  | .empty => .adjoint (.unitR .empty)
  | .letter b => .gen (Std.coev b)
  | .tensor X Y =>
    .comp (.adjoint (.unitR .empty)) (.comp (.tensor (coevD X) (coevD Y)) (coevPermD X Y))

private theorem coevPerm_eq {α α' β β' : Type} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β'] :
    (ofEquiv (Equiv.prodAssoc α β (β' × α')))ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc β β' α')) *
        ((1 : Matrix α α ℂ) ⊗ₖ ofEquiv (Equiv.prodComm α' (β × β'))) *
        ofEquiv (Equiv.prodAssoc α α' (β × β')) =
      ofEquiv ((((Equiv.prodAssoc _ _ _).trans
        ((Equiv.refl α).prodCongr (Equiv.prodComm α' (β × β')))).trans
        ((Equiv.refl α).prodCongr (Equiv.prodAssoc β β' α'))).trans
        (Equiv.prodAssoc α β (β' × α')).symm) := by
  rw [← ofEquiv_refl (X := α), ofEquiv_prod, ofEquiv_prod, ofEquiv_adj, ofEquiv_trans,
    ofEquiv_trans, ofEquiv_trans]
  exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- The coevaluation permutation diagram reads the corresponding factor permutation. -/
theorem read_coevPermD (X Y : Word Bool) :
    (ordinary n G t).read' (coevPermD X Y) =
      ofEquiv ((((Equiv.prodAssoc _ _ _).trans
        ((Equiv.refl I[X]).prodCongr (Equiv.prodComm I[dual X] (I[Y] × I[dual Y])))).trans
        ((Equiv.refl I[X]).prodCongr (Equiv.prodAssoc I[Y] I[dual Y] I[dual X]))).trans
        (Equiv.prodAssoc I[X] I[Y] (I[dual Y] × I[dual X])).symm) := by
  simp only [coevPermD, Alphabet.read', read_flipD]
  exact coevPerm_eq

private theorem coev_tensor_eq {α α' β β' : Type} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β'] (eX : α ≃ α') (eY : β ≃ β')
    (P : Matrix ((α × β) × (β' × α')) ((α × α') × (β × β')) ℂ)
    (hP : P = ofEquiv ((((Equiv.prodAssoc _ _ _).trans
        ((Equiv.refl α).prodCongr (Equiv.prodComm α' (β × β')))).trans
        ((Equiv.refl α).prodCongr (Equiv.prodAssoc β β' α'))).trans
        (Equiv.prodAssoc α β (β' × α')).symm)) :
    P * (coevM eX ⊗ₖ coevM eY) * (ofEquiv (Equiv.prodUnique Unit Unit))ᴴ =
      coevM ((Equiv.prodComm α β).trans (eY.prodCongr eX)) := by
  rw [hP, Matrix.mul_assoc, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  ext ⟨⟨x, y⟩, ⟨y', x'⟩⟩ ⟨⟩
  change (if eX x = x' then (1 : ℂ) else 0) * (if eY y = y' then 1 else 0) =
    (if (eY y, eX x) = (y', x') then (1 : ℂ) else 0)
  by_cases h₁ : eX x = x' <;> by_cases h₂ : eY y = y' <;> simp [h₁, h₂]

private theorem coev_empty_eq : (ofEquiv (Equiv.prodUnique Unit Unit))ᴴ = coevM (Equiv.refl Unit) := by
  rw [ofEquiv_adj]
  ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
  rfl

/-- The coevaluation diagram reads as the coevaluation matrix of the barred word. -/
theorem read_coevD : ∀ W : Word Bool, (ordinary n G t).read' (coevD W) = coevM (σ W)
  | .empty => coev_empty_eq
  | .letter b => rfl
  | .tensor X Y => by
    have h := read_coevPermD t X Y
    simp only [coevD, Alphabet.read', read_coevD X, read_coevD Y]
    exact coev_tensor_eq (σ X) (σ Y) _ h

end SymPlGH.Tensor.Symmetry

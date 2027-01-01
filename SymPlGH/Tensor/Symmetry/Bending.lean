module

public import SymPlGH.Tensor.Symmetry.MatchingMatrices

/-!
# Bending matching diagrams

Theorem 13.32: the squared norm of any bent linear combination agrees by the
closed calculation, so bending is injective.

The dual of a bracketed word is the reversed word of conjugate letters (`dualW`). The cups of a
word are a matching diagram (`cupD`), nested from the letter cups; in any category with
exchanged duals they are the coevaluation of the tensor product of the letter pairings
(`coev_wordPairing`). Bending a map `f` from a word is `cupD ≫ (f ▷ dual)` (`bend`); it is
injective (`bend_injective`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces (Word Diagram)

universe u v

variable {I : Type}

/-- The dual of a bracketed word: the reversed word of conjugate letters. -/
@[reducible] def dualW : Word (I × Bool) → Word (I × Bool)
  | .empty => .empty
  | .letter a => .letter (bar a)
  | .tensor X Y => .tensor (dualW Y) (dualW X)

/-- **The cups of a word**, as a matching diagram nested from the letter cups. -/
def cupD : (X : Word (I × Bool)) → Diagram (MatchGen I) .empty (.tensor X (dualW X))
  | .empty => .adjoint (.unitR .empty)
  | .letter a => .gen (.cup a)
  | .tensor X Y =>
    .comp (cupD X) (.comp (.tensor (.adjoint (.unitR X)) (.id (dualW X)))
      (.comp (.tensor (.tensor (.id X) (cupD Y)) (.id (dualW X)))
        (.comp (.tensor (.adjoint (.assoc X Y (dualW Y))) (.id (dualW X)))
          (.assoc (.tensor X Y) (dualW Y) (dualW X)))))

/-- A matching diagram bent by the cups of its source. -/
def bendD {X Y : Word (I × Bool)} (E : Diagram (MatchGen I) X Y) :
    Diagram (MatchGen I) .empty (.tensor Y (dualW X)) :=
  .comp (cupD X) (.tensor E (.id (dualW X)))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {V : I × Bool → C} (D : ExchangedDuals V) (d : MonoidalDagger C)

/-- The exact pairing of a letter with its conjugate. -/
@[instance_reducible]
def letterPairing (a : I × Bool) : ExactPairing (V a) (V (bar a)) where
  coevaluation' := D.cup a
  evaluation' := D.cap a
  coevaluation_evaluation' := D.zig a
  evaluation_coevaluation' := D.zag a

/-- The exact pairing of a word with its dual. -/
@[instance_reducible]
def wordPairing : (X : Word (I × Bool)) → ExactPairing (wordObj V X) (wordObj V (dualW X))
  | .empty => exactPairingUnit
  | .letter a => letterPairing D a
  | .tensor X Y => @ExactPairing.tensor C _ _ _ _ _ _ (wordPairing X) (wordPairing Y)

/-- The coevaluation of the pairing of a word is the value of its cups. -/
theorem coev_wordPairing : ∀ X : Word (I × Bool),
    @ExactPairing.coevaluation C _ _ _ _ (wordPairing D X) = evalD D d (cupD X)
  | .empty => by
    simp only [cupD, evalD, d.adjoint_rightUnitor]
    rfl
  | .letter a => rfl
  | .tensor X Y => by
    have hX := coev_wordPairing X
    have hY := coev_wordPairing Y
    simp only [cupD, evalD, d.adjoint_rightUnitor, d.adjoint_associator]
    rw [← hX, ← hY]
    change @ExactPairing.coevaluation C _ _ _ _ (wordPairing D X) ⊗≫
      (wordObj V X ◁ @ExactPairing.coevaluation C _ _ _ _ (wordPairing D Y)) ▷
        wordObj V (dualW X) ⊗≫ 𝟙 _ = _
    simp only [tensorHom_id, id_tensorHom]
    monoidal

/-- Bending a map out of a word by the cups of the word. -/
def bend {X : Word (I × Bool)} {Z : C} (f : wordObj V X ⟶ Z) :
    𝟙_ C ⟶ Z ⊗ wordObj V (dualW X) :=
  evalD D d (cupD X) ≫ (f ▷ wordObj V (dualW X))

/-- Evaluating a bent diagram bends the evaluation. -/
theorem evalD_bendD {X Y : Word (I × Bool)} (E : Diagram (MatchGen I) X Y) :
    evalD D d (bendD E) = bend D d (evalD D d E) := by
  simp [bendD, bend, evalD, tensorHom_id]

/-- Bending is additive. -/
theorem bend_add {X : Word (I × Bool)} {Z : C} (f g : wordObj V X ⟶ Z) :
    bend D d (f + g) = bend D d f + bend D d g := by
  simp [bend, MonoidalPreadditive.add_whiskerRight]

/-- **Bending is injective.** -/
theorem bend_injective {X : Word (I × Bool)} {Z : C} (f : wordObj V X ⟶ Z)
    (h : bend D d f = 0) : f = 0 := by
  let _ := wordPairing D X
  have e : (tensorRightHomEquiv (𝟙_ C) (wordObj V X) (wordObj V (dualW X)) Z)
      ((λ_ _).hom ≫ f) = bend D d f := by
    simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, bend, ← coev_wordPairing D d X,
      comp_whiskerRight]
    have c : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ (wordObj V X) (wordObj V (dualW X)) ≫
        (α_ _ _ _).inv ≫ (λ_ (wordObj V X)).hom ▷ wordObj V (dualW X) =
        η_ (wordObj V X) (wordObj V (dualW X)) := by monoidal
    rw [reassoc_of% c]
  have z : (tensorRightHomEquiv (𝟙_ C) (wordObj V X) (wordObj V (dualW X)) Z) 0 = 0 := by
    simp [tensorRightHomEquiv]
  rw [h, ← z] at e
  have := (tensorRightHomEquiv (𝟙_ C) (wordObj V X) (wordObj V (dualW X)) Z).injective e
  simpa using this

/-- Bending as a linear map. -/
def bendLin {X : Word (I × Bool)} {Z : C} :
    (wordObj V X ⟶ Z) →ₗ[ℂ] (𝟙_ C ⟶ Z ⊗ wordObj V (dualW X)) where
  toFun := bend D d
  map_add' f g := bend_add D d f g
  map_smul' c f := by simp [bend, MonoidalLinear.smul_whiskerRight]

/-- The value of a linear combination of matching diagrams. -/
def evalLin (X Y : Word (I × Bool)) :
    (Diagram (MatchGen I) X Y →₀ ℂ) →ₗ[ℂ] (wordObj V X ⟶ wordObj V Y) :=
  Finsupp.linearCombination ℂ (evalD D d)

variable (n : I → ℕ)

/-- The squared norm of a bent linear combination, computed in the ordinary model. -/
def gramNorm {X Y : Word (I × Bool)} (x : Diagram (MatchGen I) X Y →₀ ℂ) : ℂ :=
  x.sum fun E c => x.sum fun E' c' =>
    (starRingEnd ℂ c * c') * (matchAlphabet n).read' (.comp (bendD E') (.adjoint (bendD E))) () ()

/-- **The squared norm of a bent linear combination** is the same number in every symmetric
dagger category with exchanged duals of loop values `n i` (the closed calculation). -/
theorem bend_norm (hloop : ∀ i, D.loop i = n i)
    (hβ : ∀ a b : I × Bool, d.adjoint (β_ (V a) (V b)).hom = (β_ (V b) (V a)).hom)
    (hc : ∀ a : I × Bool, d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a)
    {X Y : Word (I × Bool)} (x : Diagram (MatchGen I) X Y →₀ ℂ) :
    bend D d (evalLin D d X Y x) ≫ d.adjoint (bend D d (evalLin D d X Y x)) =
      gramNorm n x • 𝟙 _ := by
  have hb : bend D d (evalLin D d X Y x) =
      ∑ E ∈ x.support, x E • evalD D d (bendD E) := by
    change bendLin D d (evalLin D d X Y x) = _
    simp only [evalLin, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [evalD_bendD]
    rfl
  rw [hb, map_sum, Preadditive.sum_comp]
  simp only [map_smulₛₗ, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, smul_smul]
  simp only [gramNorm, Finsupp.sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun E' _ => ?_
  have e : evalD D d (bendD E') ≫ d.adjoint (evalD D d (bendD E)) =
      evalD D d (.comp (bendD E') (.adjoint (bendD E))) := rfl
  rw [e, evalD_closed_matrix n D d hloop hβ hc, smul_smul]
  rfl

/-- **A linear combination of matching diagrams vanishes exactly when its bent squared norm
does**, in a category where a state of zero norm is zero and the unit is not zero. -/
theorem evalLin_eq_zero_iff (hloop : ∀ i, D.loop i = n i)
    (hβ : ∀ a b : I × Bool, d.adjoint (β_ (V a) (V b)).hom = (β_ (V b) (V a)).hom)
    (hc : ∀ a : I × Bool, d.adjoint (D.cup a) = (β_ (V a) (V (bar a))).hom ≫ D.cap a)
    (hpos : ∀ {Z : C} (t : 𝟙_ C ⟶ Z), t ≫ d.adjoint t = 0 → t = 0)
    (hone : 𝟙 (𝟙_ C) ≠ 0) {X Y : Word (I × Bool)} (x : Diagram (MatchGen I) X Y →₀ ℂ) :
    evalLin D d X Y x = 0 ↔ gramNorm n x = 0 := by
  have hn := bend_norm D d n hloop hβ hc x
  constructor
  · intro h
    rw [h] at hn
    have : bend D d (0 : wordObj V X ⟶ wordObj V Y) = 0 := by simp [bend]
    rw [this, Limits.zero_comp] at hn
    exact (smul_eq_zero.mp hn.symm).resolve_right hone
  · intro h
    rw [h, zero_smul] at hn
    exact bend_injective D d _ (hpos _ hn)

end SymPlGH.Tensor.Symmetry

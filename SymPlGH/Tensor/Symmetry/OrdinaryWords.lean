module

public import SymPlGH.Tensor.Symmetry.MatchWordFibre
public import SymPlGH.Tensor.Symmetry.OrdinaryCoefficients
public import SymPlGH.Decision.Spaces.Fibres.Statement

/-!
# The ordinary fibre on the words of a pair of conjugate cups

Theorem 13.32, evaluating the columns, for one letter `D = V true` with conjugate
`D̄ = V false` and exchanged cups: the matrices of the columns (`wordMat`) on the matching
coefficients of dimension `n = loop value` read the maps between words in `D, D̄` injectively as
matrices on `n` coordinates per letter, functorially, monoidally for the Kronecker product, with
adjoints to conjugate transposes, the coherence maps and the symmetry to the coordinate
permutations and both cups to the standard cup (`ordinaryWordFibre`).

The words in `D, D̄` (`Word Bool`) are read as the matching words with one generator
(`liftW`); their objects agree (`real_eq`) and so do their coordinates (`liftIndex`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction
open SymPlGH.Decision.Spaces.Words OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

/-! ## Values of matching diagrams -/

section Values

variable {I : Type} {n : I → ℕ}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {V : I × Bool → C} {D : ExchangedDuals V} {d : MonoidalDagger C} (h : MatchHyp n D d)
  (ψ : Hom (centralImage (realCentral (matchReal h))) (fibre (matchRange n)) (𝟙_ (OldRanges d))
    (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ)

/-- The image of a generated map is read as the generated matrix. -/
theorem wordMat_obj (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) {X Y : Word (I × Bool)}
    (g : (⟨X⟩ : Obj (matchRange n).F) ⟶ ⟨Y⟩) :
    wordMat h ψ ((matchFunctor n D d h).map g) = Obj.read g :=
  wordMat_map h ψ hone (ObjectProperty.homMk ⟨g, (Category.id_comp _).trans (Category.comp_id _)⟩)

/-- **The value of a matching diagram is read as its matrix.** -/
theorem wordMat_evalD (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) {X Y : Word (I × Bool)}
    (E : Diagram (MatchGen I) X Y) :
    wordMat h ψ (evalD D d E) = (matchAlphabet n).read' E :=
  (congrArg (wordMat h ψ (X := X) (Y := Y)) (matchFunctor_map_diagram h E)).symm.trans
    (wordMat_obj h ψ hone _)

end Values

/-! ## Words in one letter and its conjugate -/

/-- A word in `D, D̄` as a matching word in one generator. -/
@[reducible] def liftW : Word Bool → Word (Unit × Bool)
  | .empty => .empty
  | .letter b => .letter ((), b)
  | .tensor A B => .tensor (liftW A) (liftW B)

/-- The coordinates of a word in `D, D̄` are those of its matching word. -/
def liftIndex (N : Unit → ℕ) : (U : Word Bool) →
    Word.Index (fun _ => N ()) U ≃ Word.Index (matchRange N).F.dim (liftW U)
  | .empty => Equiv.refl _
  | .letter _ => Equiv.refl _
  | .tensor A B => (liftIndex N A).prodCongr (liftIndex N B)

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An equality of tensor products is the tensor of the equalities. -/
theorem eqToHom_tensor_conj {A B A' B' : C} (e : A ⊗ B = A' ⊗ B') (e1 : A = A') (e2 : B = B') :
    eqToHom e = eqToHom e1 ⊗ₘ eqToHom e2 := by
  subst e1 e2
  simp

/-- Conjugating an associator by equalities gives the associator. -/
theorem eqToHom_associator_conj {A B Z A' B' Z' : C} (e : (A ⊗ B) ⊗ Z = (A' ⊗ B') ⊗ Z')
    (e' : A ⊗ (B ⊗ Z) = A' ⊗ (B' ⊗ Z')) (e1 : A = A') (e2 : B = B') (e3 : Z = Z') :
    eqToHom e.symm ≫ (α_ A B Z).hom ≫ eqToHom e' = (α_ A' B' Z').hom := by
  subst e1 e2 e3
  simp

/-- Conjugating the left unitor by the morphisms of equalities of objects gives the left unitor of
    the target. -/
theorem eqToHom_leftUnitor_conj {A A' : C} (e : 𝟙_ C ⊗ A = 𝟙_ C ⊗ A') (e1 : A = A') :
    eqToHom e.symm ≫ (λ_ A).hom ≫ eqToHom e1 = (λ_ A').hom := by
  subst e1
  simp

/-- Conjugating the right unitor by the morphisms of equalities of objects gives the right unitor
    of the target. -/
theorem eqToHom_rightUnitor_conj {A A' : C} (e : A ⊗ 𝟙_ C = A' ⊗ 𝟙_ C) (e1 : A = A') :
    eqToHom e.symm ≫ (ρ_ A).hom ≫ eqToHom e1 = (ρ_ A').hom := by
  subst e1
  simp

/-- Conjugating a braiding by equalities gives the braiding. -/
theorem eqToHom_braiding_conj [BraidedCategory C] {A B A' B' : C} (e : A ⊗ B = A' ⊗ B')
    (e' : B ⊗ A = B' ⊗ A') (e1 : A = A') (e2 : B = B') :
    eqToHom e.symm ≫ (β_ A B).hom ≫ eqToHom e' = (β_ A' B').hom := by
  subst e1 e2
  simp

variable [Preadditive C] [Linear ℂ C]

/-- The adjoint of an equality is the inverse equality. -/
theorem complexAdjoint_eqToHom (d : ComplexDagger C) {A B : C} (e : A = B) :
    d.adjoint (eqToHom e) = eqToHom e.symm := by
  subst e
  exact d.adjoint_id _

end Generic

section Ordinary

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] [SymmetricCategory T]
  [Preadditive T] [Linear ℂ T] [MonoidalPreadditive T] [MonoidalLinear ℂ T]
  {d : MonoidalDagger T} {V : Bool → T} {r : 𝟙_ T ⟶ V false ⊗ V true}
  {s : 𝟙_ T ⟶ V true ⊗ V false}

/-- Conjugate cups as a conjugate pair of the letter `D`. -/
def cupsPair (cups : Decision.Spaces.Fibres.ConjugateCups T d V r s) : ConjugatePair d (V true) where
  dual := V false
  s := s
  r := r
  zig := by
    have z : r ▷ V false ≫ (α_ _ _ _).hom ≫ V false ◁ d.adjoint s =
        (λ_ (V false)).hom ≫ (ρ_ (V false)).inv := by
      have c := cups.2
      calc _ = (λ_ (V false)).hom ≫ ((λ_ (V false)).inv ≫ r ▷ V false ≫ (α_ _ _ _).hom ≫
            V false ◁ d.adjoint s ≫ (ρ_ (V false)).hom) ≫ (ρ_ (V false)).inv := by simp
        _ = _ := by rw [c, Category.id_comp]
    have a := congrArg d.adjoint z
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
      d.adjoint_associator, d.adjoint_leftUnitor] at a
    have hρ : d.adjoint (ρ_ (V false)).inv = (ρ_ (V false)).hom := by
      rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
    rw [hρ, Category.assoc] at a
    exact a
  zag := by
    have c := cups.1
    calc _ = (λ_ (V true)).hom ≫ ((λ_ (V true)).inv ≫ s ▷ V true ≫ (α_ _ _ _).hom ≫
          V true ◁ d.adjoint r ≫ (ρ_ (V true)).hom) ≫ (ρ_ (V true)).inv := by simp
      _ = _ := by rw [c, Category.id_comp]

variable (cups : Decision.Spaces.Fibres.ConjugateCups T d V r s)

/-- The conjugate pair of the single generator. -/
abbrev letterPair : Unit → ConjugatePair d (V true) := fun _ => cupsPair cups

/-- A letter pair has an exchanged cup. -/
theorem letterPair_exchange (hex : s ≫ (β_ (V true) (V false)).hom = r) (i : Unit) :
    (letterPair cups i).r ≫ (β_ (letterPair cups i).dual (V true)).hom = (letterPair cups i).s := by
  change r ≫ (β_ (V false) (V true)).hom = s
  rw [← hex, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]

/-- The letters `D, D̄` as the matching letters of one generator. -/
abbrev cupLetter : Unit × Bool → T := pairLetter (fun _ : Unit => V true) (letterPair cups)

/-- The objects of a word in `D, D̄` and of its matching word agree. -/
theorem real_eq : ∀ U : Word Bool, real V U = wordObj (cupLetter cups) (liftW U)
  | .empty => rfl
  | .letter true => rfl
  | .letter false => rfl
  | .tensor A B => congrArg₂ (· ⊗ ·) (real_eq A) (real_eq B)

/-- An arrow between words in `D, D̄`, between the objects of the matching words. -/
def wordCast {U U' : Word Bool} (f : real V U ⟶ real V U') :
    wordObj (cupLetter cups) (liftW U) ⟶ wordObj (cupLetter cups) (liftW U') :=
  eqToHom (real_eq cups U).symm ≫ f ≫ eqToHom (real_eq cups U')

/-- Word casts respect composition. -/
theorem wordCast_comp {U U' U'' : Word Bool} (f : real V U ⟶ real V U') (g : real V U' ⟶ real V U'') :
    wordCast cups (f ≫ g) = wordCast cups f ≫ wordCast cups g := by
  simp [wordCast]

/-- Word casts respect identities. -/
theorem wordCast_id (U : Word Bool) : wordCast cups (𝟙 (real V U)) = 𝟙 _ := by
  simp [wordCast]

/-- Word casts are additive. -/
theorem wordCast_add {U U' : Word Bool} (f g : real V U ⟶ real V U') :
    wordCast cups (f + g) = wordCast cups f + wordCast cups g := by
  simp [wordCast]

/-- Word casts are linear in scalars. -/
theorem wordCast_smul {U U' : Word Bool} (c : ℂ) (f : real V U ⟶ real V U') :
    wordCast cups (c • f) = c • wordCast cups f := by
  simp [wordCast]

/-- Word casts respect adjoints. -/
theorem wordCast_adjoint {U U' : Word Bool} (f : real V U ⟶ real V U') :
    wordCast cups (d.adjoint f) = d.adjoint (wordCast cups f) := by
  simp only [wordCast, d.adjoint_comp, complexAdjoint_eqToHom, Category.assoc]

/-- Word casts respect tensor products. -/
theorem wordCast_tensor {U U' W W' : Word Bool} (f : real V U ⟶ real V U')
    (g : real V W ⟶ real V W') :
    wordCast cups (U := .tensor U W) (U' := .tensor U' W') (f ⊗ₘ g) =
      wordCast cups f ⊗ₘ wordCast cups g := by
  simp only [wordCast]
  rw [eqToHom_tensor_conj _ (real_eq cups U).symm (real_eq cups W).symm,
    eqToHom_tensor_conj _ (real_eq cups U') (real_eq cups W'), tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom]

/-- Word casts are injective. -/
theorem wordCast_injective {U U' : Word Bool} (f : real V U ⟶ real V U')
    (hf : wordCast cups f = 0) : f = 0 := by
  have e : f = eqToHom (real_eq cups U) ≫ wordCast cups f ≫ eqToHom (real_eq cups U').symm := by
    simp [wordCast]
  rw [e, hf]
  simp

variable (hex : s ≫ (β_ (V true) (V false)).hom = r)
  (unitary : ∀ X Y : T, d.adjoint (β_ X Y).hom = (β_ X Y).inv) (unit : ScalarSimple (𝟙_ T))
  (row : d.toComplexDagger.RowState (𝟙_ T))

/-- The exchanged duals of the letter. -/
abbrev cupDuals : ExchangedDuals (cupLetter cups) :=
  pairDuals (fun _ : Unit => V true) (letterPair cups) unit (letterPair_exchange cups hex) unitary

/-- The dimension of the letter: its loop value. -/
abbrev cupDim : Unit → ℕ :=
  pairDim (fun _ : Unit => V true) (letterPair cups) unit (letterPair_exchange cups hex) unitary row

/-- The hypotheses of the matching calculation for the letter. -/
theorem cup_hyp : MatchHyp (cupDim cups hex unitary unit row) (cupDuals cups hex unitary unit) d :=
  pair_match_hyp _ _ unit _ unitary row

variable (ψ : Hom (centralImage (realCentral (matchReal (cup_hyp cups hex unitary unit row))))
    (fibre (matchRange (cupDim cups hex unitary unit row))) (𝟙_ (OldRanges d))
    (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ)

/-- **The matrix of a map between words in `D, D̄`.** -/
def readMat {U U' : Word Bool} (f : real V U ⟶ real V U') :
    Word.Mat (fun _ => cupDim cups hex unitary unit row ()) U U' :=
  (wordMat (cup_hyp cups hex unitary unit row) ψ (wordCast cups f)).submatrix
    (liftIndex (cupDim cups hex unitary unit row) U') (liftIndex (cupDim cups hex unitary unit row) U)

/-- The matrix read is additive. -/
theorem readMat_add {U U' : Word Bool} (f g : real V U ⟶ real V U') :
    readMat cups hex unitary unit row ψ (f + g) =
      readMat cups hex unitary unit row ψ f + readMat cups hex unitary unit row ψ g := by
  simp only [readMat, wordCast_add, wordMat_add]
  rfl

/-- The matrix read is linear in scalars. -/
theorem readMat_smul {U U' : Word Bool} (c : ℂ) (f : real V U ⟶ real V U') :
    readMat cups hex unitary unit row ψ (c • f) = c • readMat cups hex unitary unit row ψ f := by
  simp only [readMat, wordCast_smul, wordMat_smul]
  rfl

/-- The matrix read of the identity is the identity. -/
theorem readMat_id (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) (U : Word Bool) :
    readMat cups hex unitary unit row ψ (𝟙 (real V U)) = 1 := by
  rw [readMat, wordCast_id, wordMat_id _ ψ hone]
  exact Matrix.submatrix_one_equiv _

/-- For a multiplicative character, the matrix read of a composite is the product. -/
theorem readMat_comp (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b) {U U' U'' : Word Bool}
    (f : real V U ⟶ real V U') (g : real V U' ⟶ real V U'') :
    readMat cups hex unitary unit row ψ (f ≫ g) =
      readMat cups hex unitary unit row ψ g * readMat cups hex unitary unit row ψ f := by
  rw [readMat, readMat, readMat, wordCast_comp, wordMat_comp _ ψ hmul, Matrix.submatrix_mul_equiv]

/-- For a star character, the matrix read of an adjoint is the adjoint. -/
theorem readMat_adjoint
    (hstar : ∀ a, ψ ((realDaggerFibre (matchReal (cup_hyp cups hex unitary unit row))).daggerOpened.adjoint a) =
      star (ψ a)) {U U' : Word Bool} (f : real V U ⟶ real V U') :
    readMat cups hex unitary unit row ψ (d.adjoint f) = (readMat cups hex unitary unit row ψ f)ᴴ := by
  rw [readMat, readMat, wordCast_adjoint, wordMat_adjoint _ ψ hstar, Matrix.conjTranspose_submatrix]

/-- For a multiplicative character, the matrix read of a tensor is the Kronecker product. -/
theorem readMat_tensor (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b) {U U' W W' : Word Bool}
    (f : real V U ⟶ real V U') (g : real V W ⟶ real V W') :
    readMat cups hex unitary unit row ψ (U := .tensor U W) (U' := .tensor U' W') (f ⊗ₘ g) =
      readMat cups hex unitary unit row ψ f ⊗ₖ readMat cups hex unitary unit row ψ g := by
  rw [readMat, wordCast_tensor, wordMat_tensor _ ψ unitary hmul]
  ext ⟨a, b⟩ ⟨c, e⟩
  rfl

/-- For a unital multiplicative character, the matrix read is injective. -/
theorem readMat_injective (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1)
    (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b)
    (hstar : ∀ a, ψ ((realDaggerFibre (matchReal (cup_hyp cups hex unitary unit row))).daggerOpened.adjoint a) =
      star (ψ a)) {U U' : Word Bool} (f g : real V U ⟶ real V U')
    (e : readMat cups hex unitary unit row ψ f = readMat cups hex unitary unit row ψ g) : f = g := by
  have hz : readMat cups hex unitary unit row ψ (f - g) = 0 := by
    rw [sub_eq_add_neg, readMat_add, ← neg_one_smul ℂ g, readMat_smul, e]
    simp
  have hw : wordMat (cup_hyp cups hex unitary unit row) ψ (wordCast cups (f - g)) = 0 := by
    ext i j
    have := congrFun (congrFun hz ((liftIndex (cupDim cups hex unitary unit row) U').symm i))
      ((liftIndex (cupDim cups hex unitary unit row) U).symm j)
    simpa [readMat] using this
  exact sub_eq_zero.mp (wordCast_injective cups _
    (wordMat_injective _ ψ unitary hone hmul hstar unit _ hw))

/-- Reindexing a permutation matrix gives the conjugated permutation matrix. -/
theorem ofEquiv_submatrix {X Y X' Y' : Type*} [DecidableEq Y] [DecidableEq Y'] (σ : X ≃ Y)
    (e₁ : Y' ≃ Y) (e₂ : X' ≃ X) :
    (ofEquiv σ).submatrix e₁ e₂ = ofEquiv ((e₂.trans σ).trans e₁.symm) := by
  ext y x
  simp only [Matrix.submatrix_apply, ofEquiv_apply, Equiv.trans_apply, Equiv.eq_symm_apply]

/-- The matrix read of the associator is the associator matrix. -/
theorem readMat_assoc (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) (U W X : Word Bool) :
    readMat cups hex unitary unit row ψ (U := .tensor (.tensor U W) X) (U' := .tensor U (.tensor W X))
        (α_ (real V U) (real V W) (real V X)).hom =
      ofEquiv (Equiv.prodAssoc (Word.Index (fun _ => cupDim cups hex unitary unit row ()) U)
        (Word.Index (fun _ => cupDim cups hex unitary unit row ()) W)
        (Word.Index (fun _ => cupDim cups hex unitary unit row ()) X)) := by
  have hc : wordCast cups (U := .tensor (.tensor U W) X) (U' := .tensor U (.tensor W X))
      (α_ (real V U) (real V W) (real V X)).hom =
      evalD (cupDuals cups hex unitary unit) d (.assoc (liftW U) (liftW W) (liftW X)) :=
    eqToHom_associator_conj (real_eq cups (.tensor (.tensor U W) X))
      (real_eq cups (.tensor U (.tensor W X))) (real_eq cups U) (real_eq cups W) (real_eq cups X)
  rw [readMat, hc, wordMat_evalD _ ψ hone]
  refine (ofEquiv_submatrix _ _ _).trans (congrArg ofEquiv (Equiv.ext ?_))
  rintro ⟨⟨a, b⟩, c⟩
  exact Prod.ext (Equiv.symm_apply_apply _ a)
    (Prod.ext (Equiv.symm_apply_apply _ b) (Equiv.symm_apply_apply _ c))

/-- The matrix read of the left unitor is the left unitor matrix. -/
theorem readMat_leftUnitor (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) (U : Word Bool) :
    readMat cups hex unitary unit row ψ (U := .tensor .empty U) (U' := U) (λ_ (real V U)).hom =
      ofEquiv (Equiv.uniqueProd (Word.Index (fun _ => cupDim cups hex unitary unit row ()) U) Unit) := by
  have hc : wordCast cups (U := .tensor .empty U) (U' := U) (λ_ (real V U)).hom =
      evalD (cupDuals cups hex unitary unit) d (.unitL (liftW U)) :=
    eqToHom_leftUnitor_conj (real_eq cups (.tensor .empty U)) (real_eq cups U)
  rw [readMat, hc, wordMat_evalD _ ψ hone]
  refine (ofEquiv_submatrix _ _ _).trans (congrArg ofEquiv (Equiv.ext ?_))
  rintro ⟨u, a⟩
  exact Equiv.symm_apply_apply _ a

/-- The matrix read of the right unitor is the right unitor matrix. -/
theorem readMat_rightUnitor (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) (U : Word Bool) :
    readMat cups hex unitary unit row ψ (U := .tensor U .empty) (U' := U) (ρ_ (real V U)).hom =
      ofEquiv (Equiv.prodUnique (Word.Index (fun _ => cupDim cups hex unitary unit row ()) U) Unit) := by
  have hc : wordCast cups (U := .tensor U .empty) (U' := U) (ρ_ (real V U)).hom =
      evalD (cupDuals cups hex unitary unit) d (.unitR (liftW U)) :=
    eqToHom_rightUnitor_conj (real_eq cups (.tensor U .empty)) (real_eq cups U)
  rw [readMat, hc, wordMat_evalD _ ψ hone]
  refine (ofEquiv_submatrix _ _ _).trans (congrArg ofEquiv (Equiv.ext ?_))
  rintro ⟨a, u⟩
  exact Equiv.symm_apply_apply _ a

/-- The matrix read of a braiding is the swap matrix. -/
theorem readMat_braiding (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) (a b : Bool) :
    readMat cups hex unitary unit row ψ (U := .tensor (.letter a) (.letter b))
        (U' := .tensor (.letter b) (.letter a)) (β_ (V a) (V b)).hom =
      ofEquiv (Equiv.prodComm (Fin (cupDim cups hex unitary unit row ()))
        (Fin (cupDim cups hex unitary unit row ()))) := by
  have hc : wordCast cups (U := .tensor (.letter a) (.letter b))
      (U' := .tensor (.letter b) (.letter a)) (β_ (V a) (V b)).hom =
      evalD (cupDuals cups hex unitary unit) d (.gen (.flip ((), a) ((), b))) :=
    eqToHom_braiding_conj (real_eq cups (.tensor (.letter a) (.letter b)))
      (real_eq cups (.tensor (.letter b) (.letter a))) (real_eq cups (.letter a)) (real_eq cups (.letter b))
  rw [readMat, hc, wordMat_evalD _ ψ hone]
  refine (ofEquiv_submatrix _ _ _).trans (congrArg ofEquiv (Equiv.ext ?_))
  rintro ⟨x, y⟩
  rfl

/-- The matrix read of a cup is the coevaluation matrix. -/
theorem readMat_s (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) :
    readMat cups hex unitary unit row ψ (U := .empty) (U' := .tensor (.letter true) (.letter false)) s =
      coevM (Equiv.refl (Fin (cupDim cups hex unitary unit row ()))) := by
  have hc : wordCast cups (U := .empty) (U' := .tensor (.letter true) (.letter false)) s =
      evalD (cupDuals cups hex unitary unit) d (.gen (.cup ((), true))) := by
    simp [wordCast]
    exact (congrArg (fun t => s ≫ t) (eqToHom_refl (V true ⊗ V false) _)).trans (Category.comp_id s)
  rw [readMat, hc, wordMat_evalD _ ψ hone]
  ext ⟨x, y⟩ u
  rfl

/-- The matrix read of the reversed cup is the coevaluation matrix. -/
theorem readMat_r (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) :
    readMat cups hex unitary unit row ψ (U := .empty) (U' := .tensor (.letter false) (.letter true)) r =
      coevM (Equiv.refl (Fin (cupDim cups hex unitary unit row ()))) := by
  have hc : wordCast cups (U := .empty) (U' := .tensor (.letter false) (.letter true)) r =
      evalD (cupDuals cups hex unitary unit) d (.gen (.cup ((), false))) := by
    simp [wordCast]
    exact (congrArg (fun t => r ≫ t) (eqToHom_refl (V false ⊗ V true) _)).trans (Category.comp_id r)
  rw [readMat, hc, wordMat_evalD _ ψ hone]
  ext ⟨x, y⟩ u
  rfl

/-- **The ordinary fibre on the words in `D, D̄`** at a multiplicative functional on the opened
scalars commuting with the adjoint, for a bound `p` on the dimension. -/
def ordinaryWordFibre (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1)
    (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b)
    (hstar : ∀ a, ψ ((realDaggerFibre (matchReal (cup_hyp cups hex unitary unit row))).daggerOpened.adjoint a) =
      star (ψ a))
    (p : ℕ) (hle : cupDim cups hex unitary unit row () ≤ p) :
    Decision.Spaces.Fibres.OrdinaryWordFibre T d V r s p where
  n := cupDim cups hex unitary unit row ()
  map :=
    { toFun := fun f => readMat cups hex unitary unit row ψ f
      map_add' := readMat_add cups hex unitary unit row ψ
      map_smul' := readMat_smul cups hex unitary unit row ψ }
  injective := fun {_ _} f g e => readMat_injective cups hex unitary unit row ψ hone hmul hstar f g e
  map_id := readMat_id cups hex unitary unit row ψ hone
  map_comp := readMat_comp cups hex unitary unit row ψ hmul
  map_tensor := readMat_tensor cups hex unitary unit row ψ hmul
  map_adjoint := readMat_adjoint cups hex unitary unit row ψ hstar
  map_assoc := readMat_assoc cups hex unitary unit row ψ hone
  map_leftUnitor := readMat_leftUnitor cups hex unitary unit row ψ hone
  map_rightUnitor := readMat_rightUnitor cups hex unitary unit row ψ hone
  map_braiding := readMat_braiding cups hex unitary unit row ψ hone
  map_s := readMat_s cups hex unitary unit row ψ hone
  map_r := readMat_r cups hex unitary unit row ψ hone
  n_le := hle

include cups hex unitary unit row in
/-- The ordinary fibre on the words exists as soon as the loop value is at most `p`. -/
theorem nonempty_ordinaryWordFibre (rows : ∀ X : T, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : T, FiniteDimensional ℂ (X ⟶ Y)) (p : ℕ)
    (hle : cupDim cups hex unitary unit row () ≤ p) :
    Nonempty (Decision.Spaces.Fibres.OrdinaryWordFibre T d V r s p) := by
  obtain ⟨ψ, hone, hmul, hstar⟩ :=
    exists_wordFunctional (cup_hyp cups hex unitary unit row) unitary rows fin unit
  exact ⟨ordinaryWordFibre cups hex unitary unit row ψ hone hmul hstar p hle⟩

end Ordinary

end SymPlGH.Tensor.Symmetry

module

public import SymPlGH.Evaluation.Odd.Record.VerFibre
public import SymPlGH.Decision.Spaces.Pair.ListAlgebra

/-!
# The words of pieces among the ranges of the verification category

Lemmas 15.16 and 15.17 (the words of pieces, their maps and tensor products), Theorem 13.32.

A list `U` of pieces gives the range `VWord.X H U` of the identity of its word, and a map `f : U → V` of the
verification category gives the map `VWord.lift H f : X U → X V` of ranges with the same underlying map
(`VWord.undR_lift`): the lift of the realization of the lists of letters by the words of pieces
(`VWord.listRealization`, `Pair.ListRealization.lift`). The lift is linear, functorial, injective and compatible
with the adjoint; the tensor product of lifts is the lift of the tensor product transported along the
identifications `VWord.cT H U U' : X U ⊗ X U' → X (U ++ U')`, whose underlying maps are identifications of equal
words (`VWord.lift_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} (H : CrossingLaws D)

/-- The underlying map of a map of ranges, in the verification category. -/
abbrev undR {X Y : Ranges H} (f : X ⟶ Y) :
    real (fun a : Fin D.G.pieces => letter (D := D) a) X.obj.X.obj ⟶ real (fun a => letter a) Y.obj.X.obj :=
  und f

/-- Morphisms of range objects are determined by their underlying morphisms. -/
theorem ext_undR {X Y : Ranges H} {f g : X ⟶ Y} (h : undR H f = undR H g) : f = g :=
  ext_und h

/-- Taking the underlying morphism is compatible with composition. -/
theorem undR_comp {X Y Z : Ranges H} (f : X ⟶ Y) (g : Y ⟶ Z) : undR H (f ≫ g) = undR H f ≫ undR H g := rfl

/-- The range of the word of a list of pieces. -/
abbrev X (U : List (Fin D.G.pieces)) : Ranges H := wordObj H (treeOf U)

/-- The map of ranges with a given underlying map, between ranges of identities. -/
def ofUnd {A B : Word (Fin D.G.pieces)}
    (f : real (fun a : Fin D.G.pieces => letter (D := D) a) A ⟶ real (fun a => letter a) B) :
    wordObj H A ⟶ wordObj H B :=
  (listRealization D).ofUnd (centralLetters H) f

/-- **The lift of a map of words of pieces** to their ranges. -/
def lift {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) : X H U ⟶ X H V :=
  (listRealization D).lift (centralLetters H) f

/-- The underlying morphism of a lift is the morphism sandwiched by the realisation transports. -/
theorem undR_lift {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    undR H (lift H f) = eqToHom (real_treeOf U) ≫ f ≫ eqToHom (real_treeOf V).symm := rfl

/-- The realisation of the tree of a word, as a range object. -/
abbrev rl (U : List (Fin D.G.pieces)) := real (fun a : Fin D.G.pieces => letter (D := D) a) (treeOf U)

/-- Lifting is compatible with composition. -/
theorem lift_comp {U V W : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩)
    (g : (⟨V⟩ : VWord laws D) ⟶ ⟨W⟩) : lift H (f ≫ g) = lift H f ≫ lift H g :=
  (listRealization D).lift_comp (centralLetters H) f g

/-- Lifting the identity gives the identity. -/
theorem lift_id (U : List (Fin D.G.pieces)) : lift H (𝟙 (⟨U⟩ : VWord laws D)) = 𝟙 _ :=
  (listRealization D).lift_id (centralLetters H) U

/-- Lifting is compatible with the adjoint. -/
theorem lift_adjoint {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    lift H (monoidalDagger.adjoint f) = (rangesDagger H).adjoint (lift H f) :=
  (listRealization D).lift_adjoint (centralLetters H) f

/-- Lifting is injective. -/
theorem lift_injective {U V : List (Fin D.G.pieces)} {f g : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩}
    (h : lift H f = lift H g) : f = g :=
  (listRealization D).lift_injective (centralLetters H) h

/-- The lift as a linear map. -/
def liftL (U V : List (Fin D.G.pieces)) : ((⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) →ₗ[ℂ] (X H U ⟶ X H V) :=
  (listRealization D).liftL (centralLetters H) U V

/-- The realisation of a tensor of trees is the realisation of the concatenated word. -/
theorem real_tensor_treeOf (U U' : List (Fin D.G.pieces)) :
    real (fun a : Fin D.G.pieces => letter (D := D) a) (.tensor (treeOf U) (treeOf U')) = rl (D := D) (U ++ U') :=
  (listRealization D).real_tensor_treeOf U U'

/-- The identification of the tensor product of the ranges of two words with the range of the joined
word. -/
def cT (U U' : List (Fin D.G.pieces)) : X H U ⊗ X H U' ⟶ X H (U ++ U') :=
  (listRealization D).cT (centralLetters H) U U'

/-- Its inverse. -/
def cTinv (U U' : List (Fin D.G.pieces)) : X H (U ++ U') ⟶ X H U ⊗ X H U' :=
  (listRealization D).cTinv (centralLetters H) U U'

/-- The underlying morphism of the concatenation map is a transport. -/
theorem undR_cT (U U' : List (Fin D.G.pieces)) : undR H (cT H U U') = eqToHom (real_tensor_treeOf U U') := rfl

/-- The underlying morphism of the inverse concatenation map is the inverse transport. -/
theorem undR_cTinv (U U' : List (Fin D.G.pieces)) :
    undR H (cTinv H U U') = eqToHom (real_tensor_treeOf U U').symm := rfl

/-- The inverse concatenation map is a right inverse. -/
theorem cT_cTinv (U U' : List (Fin D.G.pieces)) : cT H U U' ≫ cTinv H U U' = 𝟙 _ :=
  (listRealization D).cT_cTinv (centralLetters H) U U'

/-- The inverse concatenation map is a left inverse. -/
theorem cTinv_cT (U U' : List (Fin D.G.pieces)) : cTinv H U U' ≫ cT H U U' = 𝟙 _ :=
  (listRealization D).cTinv_cT (centralLetters H) U U'

/-- The adjoint of the concatenation map is its inverse. -/
theorem adjoint_cT (U U' : List (Fin D.G.pieces)) : (rangesDagger H).adjoint (cT H U U') = cTinv H U U' :=
  (listRealization D).adjoint_cT (centralLetters H) U U'

omit H in
/-- The tensor product of maps of words, read on the joined words, is the tensor product. -/
theorem tens_eq {U V U' V' : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩)
    (g : (⟨U'⟩ : VWord laws D) ⟶ ⟨V'⟩) : (listRealization D).tens f g = f ⊗ₘ g := by
  show 𝟙 _ ≫ (f ⊗ₘ g) ≫ 𝟙 _ = f ⊗ₘ g
  rw [Category.id_comp, Category.comp_id]

/-- **The tensor product of lifts is the lift of the tensor product.** -/
theorem lift_tensor {U V U' V' : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩)
    (g : (⟨U'⟩ : VWord laws D) ⟶ ⟨V'⟩) :
    lift H (U := U ++ U') (V := V ++ V') (f ⊗ₘ g) = cTinv H U U' ≫ (lift H f ⊗ₘ lift H g) ≫ cT H V V' :=
  (congrArg (lift H (U := U ++ U') (V := V ++ V')) (tens_eq f g).symm).trans
    ((listRealization D).lift_tens (centralLetters H) f g)

end VWord

end SymPlGH.Evaluation.Odd.Record

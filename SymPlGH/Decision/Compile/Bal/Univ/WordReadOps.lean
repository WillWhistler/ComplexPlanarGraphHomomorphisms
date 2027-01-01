module

public import SymPlGH.Decision.Spaces.Sharp.WordReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrix of a word map under an ordinary fibre, operation by operation

Theorem 13.32 and Lemma 43.1, ordinary fibres and their sizes. For central
symmetric letters `D, D̄` of a target with exchanged cups `s`, `r` and an ordinary fibre `φ` of its
symmetric words, the matrix of a map between word readings (`Sharp.wordRead`) is multiplicative,
monoidal for the Kronecker product, carries adjoints to conjugate transposes, the coherence maps to
the coordinate bijections, the cups to the standard cup and the half-braidings of letters to the
flip. These are the cases of `Sharp.wordRead_evalW`, stated for single maps.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Sharp

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Bool → C} {d : MonoidalDagger C}
variable {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
  {p : ℕ} (φ : SymFibre Z r s p)

/-- The word reading of a composite is the product of the word readings. -/
theorem wordRead_comp {X Y W : Word Bool} (f : real D X ⟶ real D Y) (g : real D Y ⟶ real D W) :
    wordRead φ X W (f ≫ g) = wordRead φ Y W g * wordRead φ X Y f := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg (φ.map (U := X) (U' := W)) (conj_comp (symWordIso D X) (symWordIso D Y)
    (symWordIso D W) f g)).trans (φ.map_comp _ _)

/-- The word reading of a tensor of maps is the Kronecker product of the word readings. -/
theorem wordRead_tensor {X Y W V : Word Bool} (f : real D X ⟶ real D Y) (g : real D W ⟶ real D V) :
    wordRead φ (.tensor X W) (.tensor Y V) (f ⊗ₘ g) = wordRead φ X Y f ⊗ₖ wordRead φ W V g := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg (φ.map (U := .tensor X W) (U' := .tensor Y V)) (conj_tensorIso (symWordIso D X)
    (symWordIso D Y) (symWordIso D W) (symWordIso D V) f g)).trans (φ.map_tensor _ _)

/-- The word reading of an adjoint is the conjugate transpose of the word reading. -/
theorem wordRead_adjoint {X Y : Word Bool} (f : real D X ⟶ real D Y) :
    wordRead φ Y X (d.adjoint f) = (wordRead φ X Y f)ᴴ := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg (φ.map (U := Y) (U' := X)) (symConj_adjoint f)).trans (φ.map_adjoint _)

/-- The word reading of an identity is the identity matrix. -/
theorem wordRead_id (X : Word Bool) : wordRead φ X X (𝟙 (real D X)) = 1 := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg φ.map (show (symWordIso D X).hom ≫ 𝟙 _ ≫ (symWordIso D X).inv = 𝟙 _ by
    simp)).trans (φ.map_id X)

/-- The word reading of the associator is the permutation matrix of the product associator. -/
theorem wordRead_assoc (X Y W : Word Bool) :
    wordRead φ (.tensor (.tensor X Y) W) (.tensor X (.tensor Y W))
        (α_ (real D X) (real D Y) (real D W)).hom =
      ofEquiv (Equiv.prodAssoc (Word.Index (fun _ => symDim φ) X) (Word.Index (fun _ => symDim φ) Y)
        (Word.Index (fun _ => symDim φ) W)) := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg φ.map (conj_associator (symWordIso D X) (symWordIso D Y)
    (symWordIso D W))).trans (φ.map_assoc X Y W)

/-- The word reading of the left unitor is the permutation matrix of `Unit × X ≃ X`. -/
theorem wordRead_leftUnitor (X : Word Bool) :
    wordRead φ (.tensor .empty X) X (λ_ (real D X)).hom =
      ofEquiv (Equiv.uniqueProd (Word.Index (fun _ => symDim φ) X) Unit) := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg φ.map (conj_leftUnitor (symWordIso D X))).trans (φ.map_leftUnitor X)

/-- The word reading of the right unitor is the permutation matrix of `X × Unit ≃ X`. -/
theorem wordRead_rightUnitor (X : Word Bool) :
    wordRead φ (.tensor X .empty) X (ρ_ (real D X)).hom =
      ofEquiv (Equiv.prodUnique (Word.Index (fun _ => symDim φ) X) Unit) := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg φ.map (conj_rightUnitor (symWordIso D X))).trans (φ.map_rightUnitor X)

/-- The word reading of the cup `s` is the coevaluation matrix. -/
theorem wordRead_s :
    wordRead φ .empty (.tensor (.letter true) (.letter false)) s = coevM (Equiv.refl (Fin (symDim φ))) := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg φ.map (conj_refl_tensor s)).trans φ.map_s

/-- The word reading of the cup `r` is the coevaluation matrix. -/
theorem wordRead_r :
    wordRead φ .empty (.tensor (.letter false) (.letter true)) r = coevM (Equiv.refl (Fin (symDim φ))) := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg φ.map (conj_refl_tensor r)).trans φ.map_r

/-- The word reading of the swap of two letters is the permutation matrix of the swap of
    coordinates. -/
theorem wordRead_hb (a b : Bool) :
    wordRead φ (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a)) (Z.hb a (D b)) =
      ofEquiv (Equiv.prodComm (Fin (symDim φ)) (Fin (symDim φ))) := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact (congrArg φ.map (conj_refl_tensor₂ (Z.hb a (D b)))).trans (φ.map_braiding a b)

/-- The dimension `symDim φ` is at most `p`. -/
theorem symDim_le : symDim φ ≤ p := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact φ.n_le

end SymPlGH.Decision.Spaces.Sharp

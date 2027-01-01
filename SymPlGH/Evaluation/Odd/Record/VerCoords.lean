module

public import SymPlGH.Evaluation.Odd.Record.VerWords

/-!
# The super fibre on the words of pieces, in coordinates

Theorem 13.32 (the faithful symmetric `*`-functor `ω` into super Hilbert spaces),
Lemma 15.17.

For a unitary super fibre `ω` of the ranges, a map `f : U → V` of words of pieces is read as the matrix
`VWord.psi ω f = ω(lift f)`. The identification of the fibre of a joined word with the tensor product of the
fibres, `VWord.Kmat ω U U' = ω(cT U U') J`, is unitary (`VWord.Kmat_unitary`); the reading of a tensor
product is the Kronecker product conjugated by it (`VWord.psi_tensor`), and it is associative on a word
beginning with one letter (`VWord.Kmat_assoc`). These are the readings of the realization of the lists of letters
by the words of pieces (`Pair.ListRealization.psi`, `Pair.ListRealization.Kmat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))

/-- The dimension of the fibre of a word. -/
abbrev nn (U : List (Fin D.G.pieces)) : ℕ := ω.n (X H U)

/-- **The reading of a map of words** in the fibre. -/
def psi {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    Matrix (Fin (nn ω V)) (Fin (nn ω U)) ℂ :=
  ω.map (lift H f)

/-- The coordinates of a composite are the product of the coordinates in the reverse order. -/
theorem psi_comp {U V W : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩)
    (g : (⟨V⟩ : VWord laws D) ⟶ ⟨W⟩) : psi ω (f ≫ g) = psi ω g * psi ω f :=
  (listRealization D).psi_comp ω f g

/-- The coordinates of the identity are the identity. -/
theorem psi_id (U : List (Fin D.G.pieces)) : psi ω (𝟙 (⟨U⟩ : VWord laws D)) = 1 :=
  (listRealization D).psi_id ω U

/-- The coordinates of the adjoint are the conjugate transpose. -/
theorem psi_adjoint {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    psi ω (monoidalDagger.adjoint f) = (psi ω f)ᴴ :=
  (listRealization D).psi_adjoint ω f

/-- Morphisms are determined by their coordinates. -/
theorem psi_injective {U V : List (Fin D.G.pieces)} {f g : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩}
    (h : psi ω f = psi ω g) : f = g :=
  (listRealization D).psi_injective ω h

/-- The reading as a linear map. -/
def psiL (U V : List (Fin D.G.pieces)) :
    ((⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) →ₗ[ℂ] Matrix (Fin (nn ω V)) (Fin (nn ω U)) ℂ :=
  ω.map.comp (liftL H U V)

/-- The linear coordinate map is the coordinate map. -/
theorem psiL_apply {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    psiL ω U V f = psi ω f := rfl

/-- The identification of the fibre of a joined word with the tensor product of the fibres. -/
def Kmat (U U' : List (Fin D.G.pieces)) :
    Matrix (Fin (nn ω (U ++ U'))) (Fin (nn ω U) × Fin (nn ω U')) ℂ :=
  ω.map (cT H U U') * ω.J (X H U) (X H U')

/-- The coordinates of the concatenation map are unitary. -/
theorem map_cT_unitary (U U' : List (Fin D.G.pieces)) :
    (ω.map (cT H U U'))ᴴ * ω.map (cT H U U') = 1 ∧ ω.map (cT H U U') * (ω.map (cT H U U'))ᴴ = 1 :=
  (listRealization D).map_cT_unitary ω U U'

/-- The concatenation coordinates are unitary. -/
theorem Kmat_unitary (U U' : List (Fin D.G.pieces)) :
    (Kmat ω U U')ᴴ * Kmat ω U U' = 1 ∧ Kmat ω U U' * (Kmat ω U U')ᴴ = 1 :=
  (listRealization D).Kmat_unitary ω U U'

/-- **The reading of a tensor product** is the Kronecker product conjugated by the identifications. -/
theorem psi_tensor {U V U' V' : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩)
    (g : (⟨U'⟩ : VWord laws D) ⟶ ⟨V'⟩) :
    psi ω (U := U ++ U') (V := V ++ V') (f ⊗ₘ g) = Kmat ω V V' * (psi ω f ⊗ₖ psi ω g) * (Kmat ω U U')ᴴ :=
  (congrArg (psi ω (U := U ++ U') (V := V ++ V')) (tens_eq f g).symm).trans
    ((listRealization D).psi_tensor ω f g)

/-- **The identifications are associative** on a word beginning with one letter. -/
theorem Kmat_assoc (a : Fin D.G.pieces) (B C : List (Fin D.G.pieces)) :
    Kmat ω [a] (B ++ C) * ((1 : Matrix (Fin (nn ω [a])) (Fin (nn ω [a])) ℂ) ⊗ₖ Kmat ω B C) =
      Kmat ω ([a] ++ B) C * (Kmat ω [a] B ⊗ₖ (1 : Matrix (Fin (nn ω C)) (Fin (nn ω C)) ℂ)) *
        ofEquiv (Equiv.prodAssoc (Fin (nn ω [a])) (Fin (nn ω B)) (Fin (nn ω C))).symm :=
  (listRealization D).Kmat_assoc ω a B C

end VWord

end SymPlGH.Evaluation.Odd.Record

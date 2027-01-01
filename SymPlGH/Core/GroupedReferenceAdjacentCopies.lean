module

public import SymPlGH.Core.OrderedInterchangeSquare
public import SymPlGH.Core.CableFrobeniusCounits

/-!
# The two adjacent COPYs in three grouped visits

A mixed crossing separates the strands into their original
code words. The adjacent COPY on either grouped pair is the
tensor of the two corresponding COPYs in that order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

local notation "I[" T "]" => (1 : Matrix T T ℂ)
local notation "G" => A × B
local notation "A₂" => A × A
local notation "B₂" => B × B
local notation "A₃" => A × (A × A)
local notation "B₃" => B × (B × B)
local notation "G₃" => G × (G × G)
local notation "src" => ((Equiv.prodAssoc A A A).symm.prodCongr (Equiv.prodAssoc B B B).symm)
local notation "dst" => (Equiv.prodAssoc (A × B) (A × B) (A × B)).symm

/-- Group three pairs by first crossing the last left word
through the first two right words. -/
def groupedReferenceThreeLeft (e : Matrix (B × A) (A × B) ℂ) :
    Matrix G₃ (A₃ × B₃) ℂ :=
  (groupInterchange e ⊗ₖ I[G]).submatrix dst id *
    (orderedInterchange A₂ B (referenceCarrierWordPass e e)).submatrix id src

/-- Group those same three pairs by crossing the first right
word through the last two left words. -/
def groupedReferenceThreeRight (e : Matrix (B × A) (A × B) ℂ) :
    Matrix G₃ (A₃ × B₃) ℂ :=
  (I[G] ⊗ₖ groupInterchange e) * orderedInterchange A B₂ (successiveCablePassage e e)

/-- The first adjacent grouped COPY has the same output as
the two first adjacent COPYs followed by the physical regrouping. -/
theorem groupedReferenceThreeLeft_firstCopy (f : Matrix (A × A) A ℂ)
    (g : Matrix (B × B) B ℂ) (e : Matrix (B × A) (A × B) ℂ)
    (cross : referenceCarrierWordPass e e * (I[A] ⊗ₖ g) = (g ⊗ₖ I[A]) * e) :
    groupedReferenceThreeLeft e * (copyFirstBlock f ⊗ₖ copyFirstBlock g) =
      copyFirstBlock (groupedReferenceCopy f g e) * groupInterchange e := by
  have placed := orderedInterchange_natural f I[A] g I[B] (referenceCarrierWordPass e e) e cross
  have factor : copyFirstBlock f ⊗ₖ copyFirstBlock g =
      ((f ⊗ₖ I[A]) ⊗ₖ (g ⊗ₖ I[B])).submatrix src id := by
    rw [copyFirstBlock_eq,copyFirstBlock_eq]
    rfl
  have move :=
    Matrix.submatrix_mul_equiv (orderedInterchange A₂ B (referenceCarrierWordPass e e))
      ((f ⊗ₖ I[A]) ⊗ₖ (g ⊗ₖ I[B])) id src id
  unfold groupedReferenceThreeLeft
  rw [factor,Matrix.mul_assoc,move,Matrix.submatrix_id_id,placed,Matrix.one_kronecker_one,
    ← Matrix.mul_assoc,groupedReferenceCopy_factor,copyFirstBlock_eq]
  congr 1
  have combine := Matrix.submatrix_mul_equiv (groupInterchange e ⊗ₖ I[G])
    ((f ⊗ₖ g) ⊗ₖ I[G]) dst (Equiv.refl (((A × A) × (B × B)) × G)) id
  simpa only [Equiv.coe_refl,Matrix.submatrix_id_id,← Matrix.mul_kronecker_mul,Matrix.mul_one]
    using combine

/-- The second adjacent grouped COPY keeps the corresponding
second COPY of each code in the same ordered coordinates. -/
theorem groupedReferenceThreeRight_secondCopy (f : Matrix (A × A) A ℂ)
    (g : Matrix (B × B) B ℂ) (e : Matrix (B × A) (A × B) ℂ)
    (cross : MatrixPassNatural e (successiveCablePassage e e) f) :
    groupedReferenceThreeRight e * ((I[A] ⊗ₖ f) ⊗ₖ (I[B] ⊗ₖ g)) =
      (I[G] ⊗ₖ groupedReferenceCopy f g e) * groupInterchange e := by
  have placed := orderedInterchange_natural I[A] f I[B] g (successiveCablePassage e e) e cross
  unfold groupedReferenceThreeRight
  rw [Matrix.mul_assoc,placed,Matrix.one_kronecker_one,
    ← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,groupedReferenceCopy_factor]

end SymPlGH.CopyPartition

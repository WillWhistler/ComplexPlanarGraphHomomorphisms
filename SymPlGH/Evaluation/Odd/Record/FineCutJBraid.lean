module

public import SymPlGH.Evaluation.Odd.Record.FineCutLaws

/-!
# The braided commutativity of the comparison code on the carriers of a fine cut (Lemma 15.17)

See Lemma 15.17.

* `FineCut.cPair3T`: the passage of a pair of host letters through a third host letter, compressed to the
  total-zero range on both sides;
* `FineCut.cJCross`: the crossing of a pair of host letters through a pair, the cable of two `cPair3T`;
* `crossShape`, `mat_coordCross`, `FineCut.mat_cJCross`: the matrix of the crossing from that of `cPair3T`;
* `FineCut.JBraidComm`: **the crossing of the pair through the pair fixes the product on `J′ ⊗ J′`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

/-- The matrix of the crossing of a pair through a pair, from the matrix `p` of the passage of a pair through one
letter. -/
def crossShape {A : Type} [Fintype A] [DecidableEq A] (p : Matrix (A × (A × A)) ((A × A) × A) ℂ) :
    Matrix ((A × A) × (A × A)) ((A × A) × (A × A)) ℂ :=
  SymPlGH.Evaluation.Frames.Coord.permMatrix (Equiv.prodAssoc A A (A × A)).symm * ((1 : Matrix A A ℂ) ⊗ₖ p) *
    SymPlGH.Evaluation.Frames.Coord.permMatrix (Equiv.prodAssoc A (A × A) A) * (p ⊗ₖ (1 : Matrix A A ℂ)) *
    SymPlGH.Evaluation.Frames.Coord.permMatrix (Equiv.prodAssoc (A × A) A A).symm

/-- The coordinates of the shape of the crossing of a pair through a pair. -/
theorem mat_coordCross (A : SymPlGH.Evaluation.Frames.Coord) (P : (A ⊗ A) ⊗ A ⟶ A ⊗ (A ⊗ A)) :
    SymPlGH.Evaluation.Frames.Coord.mat ((α_ (A ⊗ A) A A).inv ≫ (P ▷ A) ≫ (α_ A (A ⊗ A) A).hom ≫ (A ◁ P) ≫
      (α_ A A (A ⊗ A)).inv) = crossShape (SymPlGH.Evaluation.Frames.Coord.mat P) := rfl

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- The passage of a pair of host letters through a third host letter, compressed to the total-zero range on both
sides (`r_(J,C)` of Lemma 15.17), on the carriers. -/
abbrev cPair3T : (c.cHost ⊗ c.cHost) ⊗ c.cHost ⟶ c.cHost ⊗ (c.cHost ⊗ c.cHost) :=
  (c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero)

/-- **The crossing of a pair of host letters through a pair of host letters**, the cable of two passages of the pair
through one host letter, on the carriers. -/
def cJCross : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) :=
  (α_ (c.cHost ⊗ c.cHost) c.cHost c.cHost).inv ≫ (c.cPair3T ▷ c.cHost) ≫
    (α_ c.cHost (c.cHost ⊗ c.cHost) c.cHost).hom ≫ (c.cHost ◁ c.cPair3T) ≫
    (α_ c.cHost c.cHost (c.cHost ⊗ c.cHost)).inv

/-- **The comparison code is braided commutative on the carriers** (Lemma 15.17): the crossing of the pair through
the pair fixes the product between the range projections on `J′ ⊗ J′`. -/
def JBraidComm : Prop :=
  (c.cJRange ⊗ₘ c.cJRange) ≫ c.cJCross ≫ c.cJMulR = (c.cJRange ⊗ₘ c.cJRange) ≫ c.cJMulR

/-- The coordinates of the crossing of the pair through the pair on the carriers. -/
theorem mat_cJCross : PassedCarrier.mat c.cJCross = crossShape (PassedCarrier.mat c.cPair3T) := rfl

end FineCut

end SymPlGH.Evaluation.Odd.Fine

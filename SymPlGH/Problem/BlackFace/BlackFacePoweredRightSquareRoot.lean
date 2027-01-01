module

public import SymPlGH.Problem.BlackFace.BlackFacePoweredSquareRoot
public import SymPlGH.Problem.BlackFace.BlackFaceRootShoreSwap

/-!
# The retained inverse square-class root on the right shore

Apply the actual left root to the transposed interaction, then
exchange the physical shore labels on its ordered cut. The same
scale occurs and the class vector uses the original columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (wide : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    {grade : R.PortCurrent} (perRight : shoreComponent R true grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj (rightSquareRows H) q)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

def transposedRoot (n : ℕ) : CheckerboardSiteRoot (R := R.transpose) false grade.swap n :=
  checkerboardPoweredLeftSquareRoot R.transpose period wide rightPeriod leftPeriod (grade := grade.swap) perRight n

/-- The charged right root with its original fine-colour output. -/
def checkerboardPoweredRightSquareRoot (n : ℕ) : CheckerboardSiteRoot (R := R) true grade n :=
  swapLeftSiteRoot (R := R) (grade := grade) (transposedRoot R period wide leftPeriod rightPeriod perRight n)

/-- The represented column class vector in the original right
carrier, with the inverse phase to the positive arm count. -/
def checkerboardPoweredRightInverseSquareVector (n : ℕ) (a : Fin q) : PortState P 1 := fun pins =>
  checkerboardPoweredInverseSquareVector (H := H.transpose) (P := P.transpose) embed conj n a (Sum.swap ∘ pins)

include block torsion hadamard compatible chart in
/-- The exact root equation holds on the whole ordered right cut
with the same scalar as on the left. -/
theorem checkerboardPoweredRightSquareRoot_read (n : ℕ) (a : Fin q) (pins : Fin 2 → Fin q ⊕ Fin q) :
    (checkerboardPoweredRightSquareRoot R period wide leftPeriod rightPeriod perRight n).table pins one[Sum.inr a] =
      (checkerboardPoweredSquareRootScale (P := P) period edgeScalar n *
        (embed (fieldReaderPhase conj (rightSquareRows H) q a)) ^ (n+1)) *
        checkerboardWorkState (checkerboardPoweredRightInverseSquareVector embed conj n a) (.inr a) pins := by
  let root := transposedRoot R period wide leftPeriod rightPeriod perRight n
  have table := table_swapLeftSiteRoot (R := R) (grade := grade) root (Sum.swap ∘ pins) one[Sum.inl a]
  have pinsTwice : Sum.swap ∘ Sum.swap ∘ pins = pins := funext fun i => Sum.swap_swap (pins i)
  have inputPin : Sum.swap ∘ one[Sum.inl (β := Fin q) a] = one[Sum.inr a] := rfl
  rw [pinsTwice,inputPin] at table
  refine table.trans ?_
  have exchangeBlock (x y : Fin q) : P.transpose.block x y = edgeScalar * embed (H.transpose.block x y) := block y x
  have exchangeTorsion (x y : Fin q) : H.transpose.block x y ^ period = 1 := torsion y x
  have exchangeHadamard : Matrix.IsHadamard (fun x y => H.transpose.field.complexEmbedding (H.transpose.block x y)) :=
    hadamard.transpose
  have read := checkerboardPoweredLeftSquareRoot_read (H := H.transpose) (P := P.transpose) R.transpose period wide
    rightPeriod leftPeriod (grade := grade.swap) perRight embed edgeScalar exchangeBlock exchangeTorsion
    exchangeHadamard conj compatible chart n a (Sum.swap ∘ pins)
  refine read.trans ?_
  have work := checkerboardWorkState_swap (P := P)
    (checkerboardPoweredInverseSquareVector (H := H.transpose) (P := P.transpose) embed conj n a) (Sum.inl a) pins
  exact congrArg (fun value => (checkerboardPoweredSquareRootScale (P := P) period edgeScalar n *
    (embed (fieldReaderPhase conj (rightSquareRows H) q a)) ^ (n+1)) * value) work.symm

end SymPlGH.Record

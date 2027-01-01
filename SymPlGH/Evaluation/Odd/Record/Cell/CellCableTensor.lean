module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.RealizedStructural
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizeAssocTarget
public import SymPlGH.Evaluation.Odd.Record.RecordChainReix
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transport of a cable through a tensor product of words at the cell (Lemmas 15.17 and 13.19)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 13.19 (the passage through a word is the successive passage through its letters).

At the cell of a support pair (`RNatCell`), for a word `X` over the alphabet of the two vacuum lifts passing two
words `U` and `V` by maps `g : X U → U X` and `h : X V → V X`, the transport of their cable
`α⁻¹ ≫ (g ▷ V) ≫ α ≫ (U ◁ h) ≫ α⁻¹` is the product of the transports of `U ◁ h` and `g ▷ V` between the
reassociations of the coordinates of the base words (`cellTransport_cable_tensor`); when the identities of `U` and `V`
transport to `1`, these are the left tensor rule of the transport of `h` through the compressed passage of the base
word of `U` and the right tensor rule of the transport of `g` (`cellTransport_whiskerRight_eq`,
`cellTransport_whiskerLeft_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker


section Whisker

variable {X T Y' : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype Y'] [DecidableEq Y']

/-- The passage of the reference through the first carrier, beside a carrier, is the passage beside the identity,
reassociated. -/
theorem passFirstC_eq_kron (c : Matrix (T × X) (X × T) ℂ) :
    passFirstC c Y' = (c ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix (Equiv.prodAssoc T X Y').symm
      (Equiv.prodAssoc X T Y').symm := by
  ext ⟨t, x, y⟩ ⟨x', t', y'⟩
  simp [passFirstC, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **The passage of the reference through the first carrier is an isometry** when the passage is. -/
theorem passFirstC_adj_mul {c : Matrix (T × X) (X × T) ℂ} (hc : cᴴ * c = 1) :
    (passFirstC c Y')ᴴ * passFirstC c Y' = 1 := by
  rw [passFirstC_eq_kron, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, hc, Matrix.one_mul, one_kronecker_one, Matrix.submatrix_one_equiv]

end Whisker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY
  Notation.WAY Notation.CBaseY

/-- **The transport of a map beside a word whose identity transports to `1`** is the right tensor rule of the
transport of the map, on the pairs of coordinates. -/
theorem cellPairMat_whiskerRight {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (V : Detectors.Alpha.AWords (LObjY))
    (hV : (CTY) (𝟙 V) = 1) : cellPairMat Y g (𝟙 V) = openWhiskerRight _ ((CTY) g) := by
  have hc := (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))).1
  have h1 : openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
      ((CTY) (𝟙 V)) = 1 :=
    (congrArg (openWhiskerLeft _) hV).trans (openWhiskerLeft_one hc)
  exact (cellPairMat_eq Y g (𝟙 V)).trans ((congrArg (openWhiskerRight _ ((CTY) g) * ·) h1).trans
    (Matrix.mul_one _))

/-- **The transport of a map beside a word on its left, whose identity transports to `1`**, is the left tensor rule
of the transport of the map through the compressed passage of the base word, on the pairs of coordinates. -/
theorem cellPairMat_whiskerLeft (U : Detectors.Alpha.AWords (LObjY)) {V W : Detectors.Alpha.AWords (LObjY)}
    (h : V ⟶ W) (hU : (CTY) (𝟙 U) = 1) :
    cellPairMat Y (𝟙 U) h = openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
      Y.O.sort Y.O.res.ι) ((CTY) h) := by
  have h1 : openWhiskerRight (Fine.wordTy (YB) (wireBase Y ((AlphY).rword W))) ((CTY) (𝟙 U)) = 1 :=
    (congrArg (openWhiskerRight _) hU).trans openWhiskerRight_one
  exact (cellPairMat_eq Y (𝟙 U) h).trans ((congrArg (· * openWhiskerLeft _ ((CTY) h)) h1).trans
    (Matrix.one_mul _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record

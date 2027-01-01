module

public import SymPlGH.Paper.Section15Lemma1567Printed
public import SymPlGH.Paper.Section15Lemma1567Renumberings

@[expose] public section

/-!
# Lemma 15.67 ((5c) The bundles, and one numbering)

The bundles of the label wires of the grades, of the centre, of `J` and of `J′` with `𝒞_L` and `𝒞_R` form one family
of codes, and one numbering of the whole family is adjoined to every string of legs, with Lemma 13.19 and Lemmas 13.17,
13.27 and 13.19, stated for the family in `Section15Lemma1567Printed` and `Section15Lemma1567Renumberings`.

* `lemma_15_67_printed`: **Lemma 15.67** at the bundles of the grades, the centre, `J` and `J′`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.OneRestriction
  SymPlGH.Paper.Renumberings SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Lemma 15.67 at the bundles of the grades, the centre, `J` and `J′` -/

section Printed

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted SymPlGH.Evaluation.Frames

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **Lemma 15.67 ((5c) The bundles, and one numbering)**, at the bundles of the label wires of the grades of the two
sides, of the centre, of `J` and of `J′` (`partCFamily`). The bundles are ordinary wires with realisable products and
units, which pass one another, the coarse label wires (the passage `τ_b` of the coarse code `b` through a bundle, realisable
in the first conjunct and unitary in the second) and every string of legs by realisable unitaries; with `𝒞_L` and
`𝒞_R` they form one family of codes (`jointFamily`) of which every string of legs is a carrier, and one numbering of the
whole family is adjoined to every string of legs, with the part of a bundle at a place the lift there of its object
(`partC_one_numbering`). For every numbering of the family (coordinates `Cs` and a resolution `R` of the regular frame)
the part of a bundle at a place is the lift there of its object (`jointPlaces_statement`), and Lemma 13.19,
Lemma 13.17, Lemma 13.18 and Lemma 13.19 hold for the family, at every carrier of the family and
in particular at every string of legs (`jointLegCarrier`): Lemma 13.19 with (b) also in the label basis and with (d)
(`frobLabels_statement`), Lemma 13.17 with (e) (`frobTensorN_statement`), and Lemma 13.27 with (d)
(`frobRenumberings_d_statement`) and (e) (`frobRenumberings_e_statement`). -/
theorem lemma_15_67_printed (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr) :
    type_of% (partC_one_numbering M xfer roots conj keep positive d hpc lxfer) ∧
    (∀ (j : PartCIndex) (b : Bool),
      bundleTau M xfer roots conj keep positive d hpc (partCFamily M xfer roots conj keep positive d hpc j).B.X
          (partCFamily M xfer roots conj keep positive d hpc j).B.i b *
        (bundleTau M xfer roots conj keep positive d hpc (partCFamily M xfer roots conj keep positive d hpc j).B.X
          (partCFamily M xfer roots conj keep positive d hpc j).B.i b)ᴴ = 1 ∧
      (bundleTau M xfer roots conj keep positive d hpc (partCFamily M xfer roots conj keep positive d hpc j).B.X
          (partCFamily M xfer roots conj keep positive d hpc j).B.i b)ᴴ *
        bundleTau M xfer roots conj keep positive d hpc (partCFamily M xfer roots conj keep positive d hpc j).B.X
          (partCFamily M xfer roots conj keep positive d hpc j).B.i b = 1) ∧
    ∀ (Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords) (k : ℕ)
      (R : Cs.FrameResolution k),
      jointPlaces_statement M lxfer (partCFamily M xfer roots conj keep positive d hpc) Cs R ∧
      frobNumbering_statement R ∧ frobTree_statement R ∧ frobRenumberings_statement R ∧
      frobRestriction_statement R (partC_code_P M xfer roots conj keep positive d hpc lxfer) ∧
      frobLabels_statement R ∧ frobTensorN_statement R ∧ frobRenumberings_d_statement R ∧
      frobRenumberings_e_statement R :=
  ⟨partC_one_numbering M xfer roots conj keep positive d hpc lxfer, fun j b =>
    ((bundle_wire_coarse M xfer roots conj keep positive d hpc (partCFamily M xfer roots conj keep positive d hpc j).B.X
      (partCFamily M xfer roots conj keep positive d hpc j).B.i (partCFamily M xfer roots conj keep positive d hpc j).B.hi
      (partCFamily M xfer roots conj keep positive d hpc j).B.hii).2.1 b).1, fun Cs k R =>
    ⟨bundles_joint_places M lxfer _ Cs R, frob_numbering R, frob_tree R, frob_renumberings R,
      frob_restriction R _, frob_labels R, frob_tensorN R,
      frob_renumberings_d R, frob_renumberings_e R⟩⟩

end Printed

end SymPlGH.Paper.Section15Steps

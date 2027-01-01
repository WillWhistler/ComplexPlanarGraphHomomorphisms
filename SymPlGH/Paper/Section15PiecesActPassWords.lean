module

public import SymPlGH.Paper.Section15PiecesT2_1572ActPass
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsWord

/-!
# Clause (T0c): the passages commute with the actions on a piece, also for products of lifts

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, with the lift `𝖠₀^♮` of `𝖠₀ = 𝔄 ⊗ 𝔄` acting on the
doubled wire by the slices `B_l` of `chartAction` (Lemma 15.71), the action of the algebra of every piece:

* `clause_T0c_printed`: **(15.actpass)** for the lift of one object (its bundle `B`) and for the product over `𝒩` of
  the lifts of every word `U` of bundles: `R (1 ⊗ B_l) = Σ_{l'} (B_{l'} ⊗ 1) R (c_{l' l} ⊗ 1)`, `R` the passage through
  the doubled wire (the passages of the factors one after the other, for a word) and `c_{l' l}` the blocks of the
  passage `c_{X,𝖠₀}` of the two lifts (for a word, the composite of the passages of its factors).

Paper: (15.actpass), clause (T0c); Lemma 15.71.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Even.Record
open SymPlGH.Paper.Section15Steps.StrandPass
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

local notation "DW" => strType q [false, true]

variable {k : ℕ}

include lxfer in
/-- **Clause (T0c)** (15.actpass), as printed: for the lift of every object of grade zero (its bundle `B`) and for
the product over `𝒩` of the lifts of every word `U` of bundles, the passage `R` through the doubled wire commutes with
the action of the lift of `𝖠₀` by its slices `B_l`, `R (1 ⊗ B_l) = Σ_{l'} (B_{l'} ⊗ 1) R (c_{l' l} ⊗ 1)`, with
`c_{l' l}` the blocks of the passage of the two lifts (`bundleCross B 𝖠₀`; for a word, `wordZCross U 𝖠₀`, the
composite of the passages of its factors). -/
theorem clause_T0c_printed :
    (∀ (B : LiftObj M xfer roots conj keep positive d hpc) (l : (ZA).L),
      liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B [false, true]) *
          ((1 : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) ⊗ₖ chartSlices M xfer roots conj keep positive d hpc l) =
        ∑ l', (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ chartSlices M xfer roots conj keep positive d hpc l') ⊗ₖ
            (1 : Matrix B.L B.L ℂ)) * liftStrandPass (k := k) (bundlePassB M xfer roots conj keep positive d B [false, true]) *
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
              (Matrix.of fun b c => bundleCross M xfer roots conj keep positive d B (ZA) (l', b) (c, l) :
                Matrix B.L B.L ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ))) ∧
    ∀ (U : List (LiftObj M xfer roots conj keep positive d hpc)) (l : (ZA).L),
      liftStrandPass (k := k) (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) (hpc := hpc) U) *
          ((1 : Matrix (Fin k × WL U) (Fin k × WL U) ℂ) ⊗ₖ chartSlices M xfer roots conj keep positive d hpc l) =
        ∑ l', (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ chartSlices M xfer roots conj keep positive d hpc l') ⊗ₖ
            (1 : Matrix (WL U) (WL U) ℂ)) *
            liftStrandPass (k := k) (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
              (positive := positive) (d := d) (hpc := hpc) U) *
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
              (Matrix.of fun b c => wordZCross M xfer roots conj keep positive d hpc U (ZA) (l', b) (c, l) :
                Matrix (WL U) (WL U) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) :=
  ⟨fun B l => liftStrand_actPass _ _ _ (chartAction_natural M xfer roots conj keep positive d hpc lxfer B) l,
    fun U l => liftStrand_actPass _ _ _ (word_chartNatural M xfer roots conj keep positive d lxfer hpc U) l⟩

end SymPlGH.Paper.Section15Steps

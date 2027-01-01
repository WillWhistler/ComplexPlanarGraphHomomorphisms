module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4G2
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4G3
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4G4
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4G5
public import SymPlGH.Paper.Section15Lemma1572WholeListFinal

/-!
# Lemma 15.76 (T3): the lifts pass the realisable projections on a string of pieces

* `stringLiftPassed_holds`: **the lift of every object of grade zero passes every realisable projection on
  `𝒩 ⊗ (Vᵛ V)^n` that commutes with the two actions** (Lemma 15.76, the proof, with the projection rule
  (15.relrule); Lemma 15.67, the projection rule with the larger numbering), at a family with a nonempty bundle.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e), *two spaces*; Lemma 15.67; Lemma 15.72(iii); Section 15.11, (L4).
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
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

include O in
/-- **The lift of every object of grade zero passes a realisable projection on the string that commutes with the two
actions** (Lemma 15.76, the proof: a realisable projection on `T` that commutes with the two actions is passed by the
lifts, by the projection rule (15.relrule); Lemma 15.67, the projection rule with the larger numbering), at a family
with a nonempty bundle and an outer opening: for every bundle `Z`, `R_{Z,T} (1_Z ⊗_𝒩 X) = (X ⊗ 1_Z) R_{Z,T}`. -/
theorem stringLiftPassed_holds (hne : ∃ t, Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L)
    (n : ℕ) {X : Matrix (Fin k × strType q (doubledWord n)) (Fin k × strType q (doubledWord n)) ℂ}
    (hX : StringRealisableProj M xfer roots conj keep positive d lxfer hpc hper R n X) :
    StringLiftPassed M xfer roots conj keep positive d lxfer hpc R n X := by
  obtain ⟨k', h⟩ := adjoinedLength_of_nonempty M xfer roots conj keep positive d lxfer hpc hne Cs O
  exact stringLiftPassed_of_present M xfer roots conj keep positive d lxfer hpc hper R O h n
    (stringPresentRealisable_holds M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs) O (doubledWord n))
    (stringPresentActs_holds M xfer roots conj keep positive d lxfer hpc R O (doubledWord n))
    (stringRegProjRules_holds M xfer roots conj keep positive d lxfer hpc hper R O (doubledWord n))
    (stringThetaCompress_holds M xfer roots conj keep positive d lxfer hpc R O (doubledWord n)) hX

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Evaluation.Odd.Structure.FinePalette
public import SymPlGH.Problem.Masked.MaskedClassCyclicBraids
public import SymPlGH.Problem.Masked.MaskedNeutralOriginalPlacement

/-!
# The braid of each outer code with its own self-passage (Section 15)

Theorem 15.11: the self-passages of the outer codes have both point flips, with the braid relations and their
mirror.

The self-passage `R` of an outer code (Theorem 15.11, `classSelfPassage`) is not the literal
exchange of its classes, so two slots of one code passing a carrier do not have commuting blocks;
what holds is the half-braid with `R`: `ProbeHalfBraid R (P_n) (P_n)` for the charged passage `P_n`
at every grade, through both carriers, and the self-braid `ProbeHalfBraid R R R`. At the fine palette
of a support pair both outer codes have these (`SupportFinePalette.selfBraids`), from the library
theorem `PlacedMaskedHadamardForm.paidClass_cyclicBraids` and the actual class self-passage
(`nonempty_placedNeutralClassRectangle`, `nonempty_classSelfPassage_of_frt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ}

set_option maxHeartbeats 3000000 in
/-- **(Theorem 15.11) and its mirror for the two outer codes** at the fine palette of a support pair:
for the S-form chart `CR` (code `O_R`) and the T-form chart `CL` (code `O_L`), the self-passage of
each code braids with itself and with the charged passage of the code at every grade, through both
carriers. -/
theorem SupportFinePalette.selfBraids {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    (let V := restrictBetweenCurrentCharts CR.classInclusion CR.classInclusion CR.neutralPassage
     let P := CR.chargedPassage
     let L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H) P
     ProbeHalfBraid V V V ∧
      (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage P n) (carrierPowerPassage P n)) ∧
      (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage L n) (carrierPowerPassage L n))) ∧
    (let V := restrictBetweenCurrentCharts CL.classInclusion CL.classInclusion CL.neutralPassage
     let P := CL.chargedPassage
     let L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource Hᵀ) P
     ProbeHalfBraid V V V ∧
      (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage P n) (carrierPowerPassage P n)) ∧
      (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage L n) (carrierPowerPassage L n))) := by
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, _, _, _, _, maskR, placedMaskR, readMaskR, _, _, _, _, maskL, placedMaskL, readMaskL, _, _, _,
    _⟩ := X
  subst core
  have periodicT : ∀ a b, Q.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    intro a b
    change Q.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have embedTorsion (a b : Fin q) : Q.field.complexEmbedding (Q.block a b) ^ R.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteT {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite _)
  have commonT : R.transpose.rightOrder = R.transpose.leftOrder := common.symm
  have embedTorsionT (a b : Fin q) :
      Q.transpose.field.complexEmbedding (Q.transpose.block a b) ^ R.transpose.leftOrder = 1 := by
    rw [← map_pow, periodicT, map_one]
  let maskT := placedMaskL.swapShores
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := R) Q.field.complexEmbedding embedTorsion
    hadamard common maskR placedMaskR S sLive readMaskR (finite _) (finite _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := R.transpose) Q.transpose.field.complexEmbedding
    embedTorsionT hadamard.transpose commonT maskL maskT T tLive readMaskL (finiteT _) (finiteT _)
  let A : PlacedMaskedHadamardForm R Q.field.complexEmbedding S :=
    ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose Q.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  obtain ⟨GA⟩ := A.nonempty_placedNeutralClassRectangle common periodic hadamard
  obtain ⟨SA⟩ := GA.nonempty_classSelfPassage_of_frt A hadamard M edge left right (finite _)
  obtain ⟨GB⟩ := B.nonempty_placedNeutralClassRectangle commonT periodicT hadamard.transpose
  obtain ⟨SB⟩ := GB.nonempty_classSelfPassage_of_frt B hadamard.transpose M.swapShores
    (fun a b => edge b a) right left (finiteT _)
  exact ⟨A.paidClass_cyclicBraids SA common periodic hadamard M edge left right (finite _) (finite _),
    B.paidClass_cyclicBraids SB commonT periodicT hadamard.transpose M.swapShores (fun a b => edge b a)
      right left (finiteT _) (finiteT _)⟩

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **(Theorem 15.11) and its mirror at a support pair of a cyclic datum**: for the two charts of
Corollary 15.10, the self-passage of each outer code braids with itself and with its charged passage
at every grade through both carriers. -/
theorem OddSupportPair.selfBraids_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    (let V := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
        charts.right.neutralPassage
     let P := charts.right.chargedPassage
     let L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P
     ProbeHalfBraid V V V ∧
      (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage P n) (carrierPowerPassage P n)) ∧
      (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage L n) (carrierPowerPassage L n))) ∧
    (let V := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
        charts.left.neutralPassage
     let P := charts.left.chargedPassage
     let L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) P
     ProbeHalfBraid V V V ∧
      (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage P n) (carrierPowerPassage P n)) ∧
      (∀ n : ℕ, ProbeHalfBraid V (carrierPowerPassage L n) (carrierPowerPassage L n))) := by
  obtain ⟨X, _⟩ := pair.exists_supportFinePalette_of_cyclic C finite conj keep roots
  exact X.selfBraids charts.right charts.rightForm charts.left charts.leftForm

end SymPlGH.Evaluation.Odd

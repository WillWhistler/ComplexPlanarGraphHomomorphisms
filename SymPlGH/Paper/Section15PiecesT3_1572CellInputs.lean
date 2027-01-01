module

public import SymPlGH.Paper.Section15PiecesT3_1572GapBaseAssembly
public import SymPlGH.Paper.Section15PiecesChartUnit
public import SymPlGH.Paper.Section15StepsBundlesUnitPass

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the unit of `𝖠₀` and the arcs

* `t3Unit_exists`: the unit `u` of `𝖠₀`, `∑ u_l B_l = 1`, passing the doubled wire `Vᵛ V` in block form;
* `arcSystemM_printed_gapInputs`: a system of labelled arcs cut by elements of `𝒞` is right- and left-linear and is
  passed by the lift of every object of grade zero ((15.arcpass)).

Paper: Lemma 15.76, the proof.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

/-- **The unit of `𝖠₀`** (Lemma 15.76, the proof): a vector `u` of the doubled wire with `∑ u_l B_l = 1` that passes
`Vᵛ V` unchanged, `R̲_{Z₀,Vᵛ V} (u ⊗ t) = t ⊗ u`, in block form. -/
theorem t3Unit_exists :
    ∃ u : (Z₀).L → ℂ,
      (∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
        ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
          if y = y'' then u l'' else 0) ∧
      ∑ l, u l • B₀ l = 1 := by
  obtain ⟨U, hU, hB⟩ := chartSlices_unit_exists M xfer roots conj keep positive d hpc
  refine ⟨U *ᵥ fun _ => (1 : ℂ), fun y y'' l'' => ?_, hB⟩
  have h := congrFun ((bundlePass_unit M xfer roots conj keep positive d (Z₀) U hU [false, true]).2
    (Pi.single y'' 1)) (y, l'')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul] at h
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **A system of labelled arcs cut by elements of `𝒞`** (Lemma 15.76, (15.arcpass)): it is right-linear and
left-linear, and the lift of every object of grade zero passes it. -/
theorem arcSystemM_printed_gapInputs {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
    {k : ℕ} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ z, Sc z →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z)
    {Ms : List (Cs.X pieceSort)} {a}
    (ha : ArcSystemM (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
      (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) Ms a) :
    RightLinStr (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) (frobRegAlg R)
        (A := Ms) (B := []) a ∧
      LeftLinStr (frobRegAlg R) (A := Ms) (B := []) a ∧
      ArcPassLift M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R
        (A := Ms) (B := []) a :=
  ⟨(arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R (fun z hz => (hSc z hz).1) ha).1,
    (arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R (fun z hz => (hSc z hz).1) ha).2,
    arcSystemM_printed_liftPass M xfer roots conj keep positive d lxfer hpc R O hSc ha⟩

end SymPlGH.Paper.Section15Steps

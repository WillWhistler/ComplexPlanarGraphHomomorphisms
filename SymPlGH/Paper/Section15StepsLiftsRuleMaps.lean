module

public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsLiftsNatural

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L2) for the maps of `𝔉₀`

At a place of the distinguished classes, for the passages `FPc` of Lemma 15.39 (`FinePasses39`), read on the padded
strings, and two objects `X`, `X'` of grade zero with their lifts: every map of `𝔉₀` has exactly one lift, lifting
respects adjoints, and the lifts commute with the passages through every string (`rule_L2_shore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **Rule (L2), lifts of maps** (Lemma 15.43): at a place, for the passages of Lemma 15.39, every map of `𝔉₀`
between two lifted objects of grade zero has exactly one lift; the adjoint of a lift is the lift of the adjoint;
and the lifts commute with the passages through every string. -/
theorem rule_L2_shore (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (h39 : FinePasses39 M d sort pc FPc) {X X' : GradeZeroRange M d sort pc (fun T => FPc (padded T))}
    (Y : Lifted X) (Y' : Lifted X') : rule_L2 Y Y' := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  have hk := GradeZeroRange.keepsAll xfer conj keep X
  refine ⟨fun f hf => ?_, fun f fl _ hfl => isLiftOf_adjoint hpc hfl,
    fun f fl hf hfl T => isLiftOf_passage hpc hfl T (F0Map.pass_natural h39 hk hf T)⟩
  have hex := isLiftOf_liftOfMap hpc Y Y' f (liftHostPass_nat f (F0Map.pass_natural h39 hk hf []))
  exact ⟨_, hex, fun fl' h' => isLiftOf_unique hpc h' hex⟩

end SymPlGH.Paper.Section15Steps

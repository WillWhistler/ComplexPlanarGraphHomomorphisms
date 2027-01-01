module

public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostColumns
public import SymPlGH.Paper.Section15StepsBothSidesColumnsContraction
public import SymPlGH.Paper.Section15StepsBothSidesBraidSides
public import SymPlGH.Paper.Section15StepsLiftsNaturalLetters
public import SymPlGH.Paper.Section15StepsLiftsAnchoredNatural

/-!
# Section 15.11, Lemma 15.43(i): the fine classes pass the host and its two actions

At a place `p_c` of a list of numbers of both kinds, with the passages of the fine classes of rows and of columns
through the strings returning to the place of Lemma 15.39 (`bothSidesPasses`), read on the padded strings:

* `finePasses39_host`: the fine classes of both sides pass the product `m_E = ε_{V,Vᵛ}` of the host and its two
  actions `λ_T = ε_{V, T Vᵛ}`, `ρ_T = ε_{V T, Vᵛ}` on every padded string (Lemma 15.43(i)); the product by
  `rowsPass_hostProduct`, `colsPass_hostProduct`, the two actions from the contraction at the place (Lemma 15.42) for
  the passages at one number of each kind;
* `finePasses39_bothSides`: the passages of Lemma 15.39 have all the properties `FinePasses39` that the lifts use.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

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
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

/-- **Lemma 15.43(i)**: the fine classes of both sides pass the product of the host and its two actions on every
padded string, for the passages of Lemma 15.39 at a place. -/
theorem finePasses39_host
    (hR : CapConcatPasses M (shoreKindCharts M) (listR 1) (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass)
      (stringPass M 1 0))
    (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))
    {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    FineHost M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T)) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  have h8a : ∀ b : Bool, CapConcatPasses M (shoreKindCharts M) sort pc
      (fun T => finePassOf (bothSidesPasses M xfer roots conj keep positive d sort hpc T) b) := by
    intro b
    cases b
    · exact rowsPass_capConcat M xfer roots conj keep positive d hfin hR sort hpc
    · exact colsPass_capConcat M xfer roots conj keep positive d hfinC hC sort hpc
  refine ⟨fun b => ?_, hostLeft_of_capConcat M sort pc _ h8a, hostRight_of_capConcat M sort pc _ h8a⟩
  cases b
  · exact rowsPass_hostProduct M xfer roots conj keep positive d hfin sort hpc
  · exact colsPass_hostProduct M xfer roots conj keep positive d hfinC sort hpc

/-- **The passages of Lemma 15.39 as the lifts use them** (Lemma 15.43): at a place, the passages `bothSidesPasses` of
the fine classes of both sides through the padded strings pass the host and its actions and the junctions, and the
passages of Lemma 15.26, the products, units and cups of the letters and the anchored projections commute with them. -/
theorem finePasses39_bothSides
    (hR : CapConcatPasses M (shoreKindCharts M) (listR 1) (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass)
      (stringPass M 1 0))
    (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))
    {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    FinePasses39 M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  have h8a : ∀ b : Bool, CapConcatPasses M (shoreKindCharts M) sort pc
      (fun T => finePassOf (bothSidesPasses M xfer roots conj keep positive d sort hpc T) b) := by
    intro b
    cases b
    · exact rowsPass_capConcat M xfer roots conj keep positive d hfin hR sort hpc
    · exact colsPass_capConcat M xfer roots conj keep positive d hfinC hC sort hpc
  have hbraid : ∀ (i j : Bool) (T : List Bool), ProbeHalfBraid (finePass d i j)
      (paddedFinePass M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T)) T i)
      (paddedFinePass M d sort pc (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T)) T j) := by
    intro i j T
    set W := bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T)
    refine finePasses_braid_sides M xfer conj keep d i j
      (((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString (padded T)))
      (kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded T))
      (returning_herm M hpc (padded T)) (returning_idem' M hpc (padded T)) (fun b => finePassOf W b) ?_ ?_
      W.seed W.seed_mem W.seed_ne ?_
    · intro b; cases b
      · exact W.onRangeL
      · exact W.onRangeR
    · intro b; cases b
      · exact W.realL
      · exact W.realR
    · intro b; cases b
      · exact W.seed_transparentL
      · exact W.seed_transparentR
  have hpass : ∀ i j : Bool, StringNatural M d sort pc
      (fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc (padded T))
      [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j) :=
    fun i j => stringNatural_pass_of_braid i j (hbraid i j)
  exact
    { host := finePasses39_host M xfer roots conj keep positive d hR hC sort hpc
      junction := junction_of_capConcat M sort pc _ h8a
      pass := hpass
      mul := fun b => stringNatural_mul b
      unit := fun b => stringNatural_unit b
      cup := fun b dualFirst => stringNatural_cup b dualFirst
      anchored := fun L e he => Anchored.stringNatural xfer conj keep hpass he }

end Corner

end SymPlGH.Paper.Section15Steps

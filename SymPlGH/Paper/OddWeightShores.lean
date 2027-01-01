module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairFam
public import SymPlGH.Paper.OddWeightSingleWires

/-!
# The lifts of the single wires at every place of a support pair (Section 15, Step 10, (10g) and (10h))

Steps (10g) and (10h) of the proof of Section 15 at the construction itself. At the matrices `M : ShoreMatrices` of
an odd support pair, on a joint opening, `ShoreMatrices.pairFam` gives a shore of the left side at every position of
the right side (`left j`) and a shore of the right side at every position of the left side (`right l`), over one
wire with its seed and duality. Each shore is the lift of a single wire at a place, and the places are the products
`zL i ≫ zR k` of the left and right positions.

* Equation (15.diag): every place acts alike on the two sides of the lift of each shore
  (`pairFam_left_place_diag`, `pairFam_right_place_diag`).
* Equation (15.hostplaces): the host passage of each shore fixes the right multiplication by every position of the
  other side (`pairFam_left_hostPlace`, `pairFam_right_hostPlace`).
* Equation (15.cuppass): the lift of each shore passes the cup of the leg (`pairFam_left_cupPass`,
  `pairFam_right_cupPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddWeight

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open EndAlgebra EndAlgebra.FrobeniusProbe

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pAR : CPass O.res V M.AR)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

/-- **Equation (15.diag) for the left shores**: every place acts alike on the two sides of the lift of the left
single wire at every position of the right side. -/
theorem pairFam_left_place_diag (j : Fin (Fm).hR) (i : Fin (Fm).hL) (k : Fin (Fm).hR) :
    UnitCommutes ((Fm).zL i ≫ (Fm).zR k) ((Fm).left j).probe.obj :=
  singleWireLift_place_diag ((Fm).left j) i k

/-- **Equation (15.diag) for the right shores**: every place acts alike on the two sides of the lift of the right
single wire at every position of the left side. -/
theorem pairFam_right_place_diag (l : Fin (Fm).hL) (i : Fin (Fm).hL) (k : Fin (Fm).hR) :
    UnitCommutes ((Fm).zL i ≫ (Fm).zR k) ((Fm).right l).probe.obj :=
  Detectors.Alpha.unitCommutes_comp (((Fm).right l).opp_commute i) (((Fm).right l).own_commute k)

/-- **Equation (15.hostplaces) for the left shores**: the host passage of the left single wire fixes the right
multiplication by every position of the right side. -/
theorem pairFam_left_hostPlace (j k : Fin (Fm).hR) :
    ∃ s, FixesState ((Fm).left j).X.c s ∧ ((Fm).left j).A.stateAct s = unitRight ((Fm).zR k) ((Fm).left j).A.M :=
  singleWireLift_hostPlace ((Fm).left j) k

/-- **Equation (15.hostplaces) for the right shores**: the host passage of the right single wire fixes the right
multiplication by every position of the left side. -/
theorem pairFam_right_hostPlace (l i : Fin (Fm).hL) :
    ∃ s, FixesState ((Fm).right l).X.c s ∧
      ((Fm).right l).A.stateAct s = unitRight ((Fm).zL i) ((Fm).right l).A.M :=
  singleWireLift_hostPlace ((Fm).right l) i

/-- **Equation (15.cuppass) for the left shores**: the lift of the left single wire passes the cup of the leg. -/
theorem pairFam_left_cupPass (j : Fin (Fm).hR) :
    CupPasses (Fm).Wi.cup ((Fm).left j).chainPassage ((Fm).left j).matePassage :=
  singleWireLift_cupPass ((Fm).left j)

/-- **Equation (15.cuppass) for the right shores**: the lift of the right single wire passes the cup of the leg. -/
theorem pairFam_right_cupPass (l : Fin (Fm).hL) :
    CupPasses (Fm).Wi.cup ((Fm).right l).chainPassage ((Fm).right l).matePassage :=
  singleWireLift_cupPass ((Fm).right l)

end SymPlGH.Paper.OddWeight

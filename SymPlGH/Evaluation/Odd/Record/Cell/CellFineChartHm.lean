module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineMulActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartCollapse
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product law of the realized fine host at the copied point pair (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the reading at
the last two slots), Lemma 15.17 (the chart of the matching cut on the strand).

At the cell, with `F' = F ι_X` the realized fine host on the wire twin (`fineChartWord`), read at the copied point pair
`t₀` as `U₀(a | p)`, `μ` the product of the wire twin read at `t₀` (`jHostMulRd`) and `m` the fine product on the fine
projection letter read at `t₀`:

* `cellRead_comp_pt`: the reading at one tuple of a composite of actual maps keeps the tuple;
* `fineChart_hm_entry`: **`Σ_(a, a') μ(c | a, a') U₀(a | p) U₀(a' | p') = c_S Σ_r U₀(c | r) m(r | p, p')`**, the entry
  form of the premise `hm` of the matching cut on the strand, in the coordinates of the fine letter at `t₀`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes OrderedCoordinateMatrix

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.EWY

set_option maxHeartbeats 800000 in
/-- **A composite of actual maps read at one tuple of the last two slots**: the intermediate tuple is the same. -/
theorem cellRead_comp_pt {u v w : EWY} {g : u ⟶ v} {h : v ⟶ w} (hg : g ∈ (EActY).actual)
    (hh : h ∈ (EActY).actual) (s : S.outer.Tup (Fine.lastTwo Y.O.sort)) (a : _) (b : _) :
    (CRc) (g ≫ h) (s, a) (s, b) = ∑ c, (CRc) h (s, a) (s, c) * (CRc) g (s, c) (s, b) := by
  have e := cellRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hg hh
  rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single s (fun x _ hx => Finset.sum_eq_zero fun c _ => ?_) (by simp)).trans rfl
  rw [cellRead_diag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    hh s x a c (Ne.symm hx), zero_mul]

open scoped Notation.F'Y

set_option hygiene false in
local notation "AppY" => ((ExtCY).appendIso ((AlphY).rword XW) ((AlphY).rword XW))

end RNatCell

end SymPlGH.Evaluation.Odd.Record

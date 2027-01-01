module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsCompare
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The inputs of the comparison at independent positions for a carried code (Lemma 15.17)

See Lemma 15.17.

For a code whose lift data are those of another code carried along word maps `w`, `wa`
(`Q' = wa Q w`, `U' = (wa ▷) U (◁ w)`, `Q w wa = Q`; at the comparison code on the cut range
`jCutLiftData_Q`, `jCutLiftData_U`, `gradeLiftData_Q_jCutW`):

* `carry_U_hom`: the carried passage as maps of words;
* `carry_Q`, `carry_proj`: **the carried words fix the range and the projection of the carried code**, the inputs of
  `hostAt_transport` and `codeAt_carry`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc
  Notation.WuC Notation.HFc Notation.LtSc Notation.ALc Notation.ARc

variable {c c' : Y.CellSortCode} (Lg : Y.CellLiftData c) (LJ : Y.CellLiftData c')
  (w : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c')) (wa : (RY).wire (Y.sortList c') ⟶ (RY).wire (Y.sortList c))

/-- The carried passage of the lift word, as maps of words. -/
theorem carry_U_hom (x : Bool)
    (hU : LJ.U (TT x) = (wa ▷ (RY).evalTree (TT x)) ≫ Lg.U (TT x) ≫ ((RY).evalTree (TT x) ◁ w)) :
    (LJ.U (TT x)).hom = (wa.hom ▷ TxW x) ≫ (Lg.U (TT x)).hom ≫ (TxW x ◁ w.hom) :=
  (congrArg (fun f => f.hom) hU).trans rfl

/-- **The carried words fix the range of the carried code**: from `Q' = wa Q w` and `Q w wa = Q`. -/
theorem carry_Q (hQ : LJ.Q = wa ≫ Lg.Q ≫ w) (hQw : Lg.Q ≫ w ≫ wa = Lg.Q) : LJ.Q ≫ wa ≫ w = LJ.Q := by
  rw [hQ]
  simp only [Category.assoc]
  rw [reassoc_of% hQw]

/-- **The carried words fix the projection of the carried code**, as maps of words. -/
theorem carry_proj (hQ : LJ.Q = wa ≫ Lg.Q ≫ w) (hQw : Lg.Q ≫ w ≫ wa = Lg.Q) :
    (Y.sortProj c').hom ≫ wa.hom ≫ w.hom = (Y.sortProj c').hom := by
  have e : Y.sortProj c' ≫ wa ≫ w = Y.sortProj c' := by
    rw [← LJ.proj_Q, Category.assoc, carry_Q Y Lg LJ w wa hQ hQw]
  exact congrArg (fun f => f.hom) e

end RNatCell

end SymPlGH.Evaluation.Odd.Record

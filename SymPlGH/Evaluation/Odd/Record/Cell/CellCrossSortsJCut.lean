module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsJ
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The comparison at independent positions for a carried code (Lemma 15.17)

See Lemma 15.17.

* `cross_carry_core`, `cross_carry`: **the comparison for a code carried along an actual word map from the host
  comparison of the first code** (`cross_of_transport'`);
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

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc

set_option maxHeartbeats 1600000 in
/-- The comparison for a carried code at a slot conjugate of the carrying map. -/
theorem cross_carry_core (x : Bool) (d : PositionPair S.outer Y.O) {c c' : Y.CellSortCode} (Lg : Y.CellLiftData c)
    (LJ : Y.CellLiftData c') (w : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c'))
    (wa : (RY).wire (Y.sortList c') ⟶ (RY).wire (Y.sortList c))
    (hQ : LJ.Q = wa ≫ Lg.Q ≫ w) (hQw : Lg.Q ≫ w ≫ wa = Lg.Q)
    (hU : LJ.U (TT x) = (wa ▷ (RY).evalTree (TT x)) ≫ Lg.U (TT x) ≫ ((RY).evalTree (TT x) ◁ w))
    (hnat : ∀ ψ : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c'), Y.SlotConj (cellExch Y d) w.hom ψ.hom →
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        Detectors.WordNatural ((LiftsY) x).wordPassage ((AlphY).realize ψ.hom.hom))
    (hP : Y.CellHostCable c Lg) (ψ : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c'))
    (hs : Y.SlotConj (cellExch Y d) w.hom ψ.hom) (hf : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual) :
    GAc (AXd d) c' x * AAc (AXd d) c' x * TDc c' x d = KXc c' x d * AAc (AXd d) c' x * TDc c' x d := by
  have hC := strandCab_carry Y x (cellExch Y d) w.hom ψ.hom hs (hnat ψ hs hf)
  have hH := hostAt_transport Y x Lg LJ w.hom wa.hom (carry_U_hom Y Lg LJ w wa x hU) (AXd d) (Y.alphaX_unitary d)
  have hVA := codeAt_carry Y x w.hom wa.hom (carry_proj Y Lg LJ w wa hQ hQw) (AXd d) (Y.alphaX_unitary d)
  have ha := rangeAt_carry Y x wa.hom Lg.Q.hom (carry_range Y Lg LJ w wa hQ hQw) (AXd d) (Y.alphaX_unitary d)
  have hb := wire_tdw_comm Y (c := c) (c' := c') x d wa.hom
  have hRW := range_carry _ _ _ _ _ ha hb (codeAt_tdw_comm Y x d c'.U c'.e) (tdw_idem Y x d c'.U)
  exact cross_of_transport' _ _ _ _ _ _ _ _ _ _ _ _ (hostAt_code_lift Y x LJ (AXd d) (Y.alphaX_unitary d)) hH
    (Y.strandK_code x d c') hC hVA (hP.h x d) hRW

set_option maxHeartbeats 1600000 in
/-- **The comparison for a code carried along an actual word map from the host comparison of the first code**
(Lemma 15.17): lift data `L'` of `c'` with `Q' = w_a Q w`, `Q w w_a = Q` and passage `(w_a ▷) U (◁ w)`,
`w` actual with its slot conjugates natural for the lift. -/
theorem cross_carry (x : Bool) (d : PositionPair S.outer Y.O) {c c' : Y.CellSortCode} (Lg : Y.CellLiftData c)
    (LJ : Y.CellLiftData c') (w : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c'))
    (wa : (RY).wire (Y.sortList c') ⟶ (RY).wire (Y.sortList c))
    (hQ : LJ.Q = wa ≫ Lg.Q ≫ w) (hQw : Lg.Q ≫ w ≫ wa = Lg.Q)
    (hU : LJ.U (TT x) = (wa ▷ (RY).evalTree (TT x)) ≫ Lg.U (TT x) ≫ ((RY).evalTree (TT x) ◁ w))
    (hnat : ∀ ψ : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c'), Y.SlotConj (cellExch Y d) w.hom ψ.hom →
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        Detectors.WordNatural ((LiftsY) x).wordPassage ((AlphY).realize ψ.hom.hom))
    (hact : (RY).act w) (hP : Y.CellHostCable c Lg) :
    GAc (AXd d) c' x * AAc (AXd d) c' x * TDc c' x d = KXc c' x d * AAc (AXd d) c' x * TDc c' x d :=
  (SlotConj.exists_act (cellExch Y d) hact).elim fun ψ hψ =>
    Y.cross_carry_core x d Lg LJ w wa hQ hQw hU hnat hP ψ hψ.1 hψ.2


end RNatCell

end SymPlGH.Evaluation.Odd.Record

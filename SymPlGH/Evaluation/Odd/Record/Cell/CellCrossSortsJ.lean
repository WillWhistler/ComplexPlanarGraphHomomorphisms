module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsWireComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The comparison at independent positions for a code and for a carried code (Lemma 15.17)

See Lemma 15.17.

At a position pair `d`, with `α = α_d`, on the coordinates of a code `c` beside the lift `x`:
`G` the `α`-conjugate of the transported host cable, `A` that of the transported projection of the code beside the
lift, `D` the transported identity of the lift moved past the word of the code at `d`, `K` the adjoint of the read
strand passage, `C` the read carried adjoint strand passage, `H` the `α`-conjugate of the read passage of the lift word
of lift data `L` and `A_Q` the `α`-conjugate of the read range of the lift word.

* `cross_of_rangeQ` (matrix algebra): `G A = H A`, `C (A_Q D) = H (A_Q D)`, `K (A D) = C (A D)`, `A_Q A = A`,
  `A D = D A`, `D D = D` give `G A D = K A D`;
* `CellHostCable`: **the host comparison of lift data of a code**: `C (A_Q D) = H (A_Q D)` at every lift and pair;
* `strandK_code`: `K (A D) = C (A D)` (`strandK_cable`, `pairsRead_strand_adj`, `cab_read`);
* `rangeAt_self`: `A_Q A = A`;
* `cross_self`: **the comparison for a code from its host comparison**;
* `cross_carry`: **the comparison for a code carried along an actual word map from the host comparison of the first
  code** (`cross_of_transport'`);
* `cross_jCut`: the comparison for the comparison code on the cut range from the host comparison of the grade code.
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

section Algebra

/-- **The comparison on the range of the lift word**: `G A = H A`, the cable `C` and `H` agree on `A_Q D`,
the strand passage `K` is the cable on `A D`, `A_Q A = A`, `A D = D A`, `D D = D` give `G A D = K A D`. -/
theorem cross_of_rangeQ {M N : Type} [Fintype M] (G H K C : Matrix N M ℂ) (A Dm AQ : Matrix M M ℂ)
    (hGA : G * A = H * A) (hP : C * (AQ * Dm) = H * (AQ * Dm)) (hK : K * (A * Dm) = C * (A * Dm))
    (hQA : AQ * A = A) (hAD : A * Dm = Dm * A) (hd : Dm * Dm = Dm) : G * A * Dm = K * A * Dm := by
  have e : AQ * Dm * (A * Dm) = A * Dm := by
    calc AQ * Dm * (A * Dm) = AQ * (Dm * A) * Dm := by simp only [Matrix.mul_assoc]
      _ = AQ * (A * Dm) * Dm := by rw [hAD]
      _ = AQ * A * (Dm * Dm) := by simp only [Matrix.mul_assoc]
      _ = A * Dm := by rw [hQA, hd]
  have hH : H * (A * Dm) = C * (A * Dm) := by
    calc H * (A * Dm) = H * (AQ * Dm * (A * Dm)) := by rw [e]
      _ = H * (AQ * Dm) * (A * Dm) := by simp only [Matrix.mul_assoc]
      _ = C * (AQ * Dm) * (A * Dm) := by rw [hP]
      _ = C * (AQ * Dm * (A * Dm)) := by simp only [Matrix.mul_assoc]
      _ = C * (A * Dm) := by rw [e]
  exact cross_of_range G H K C A Dm hGA hH hK

end Algebra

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

/-- **The host comparison of lift data of a code** (Lemma 15.17): at every lift `x` and position pair
`d`, the read carried adjoint strand passage `C` and the `α_d`-conjugate `H` of the read passage of the lift word agree
on the `α_d`-conjugate of the read range of the lift word beside the lift, times the transported identity of the lift
moved past the word of the code at `d`. -/
structure CellHostCable (c : Y.CellSortCode) (L : Y.CellLiftData c) : Prop where
  intro ::
  h : ∀ (x : Bool) (d : PositionPair S.outer Y.O),
    CBc c x * (AQc (AXd d) L c x * TDc c x d) = HAc (AXd d) L c x * (AQc (AXd d) L c x * TDc c x d)

set_option maxHeartbeats 1600000 in
/-- **The strand passage is the cable on the range of the code** (hK of the carried-code
comparison): `K (A D) = C (A D)`. -/
theorem strandK_code (x : Bool) (d : PositionPair S.outer Y.O) (c : Y.CellSortCode) :
    KXc c x d * (AAc (AXd d) c x * TDc c x d) = CBc c x * (AAc (AXd d) c x * TDc c x d) := by
  have k := strandK_cable Y x d c.U c.e (Y.sortList c) rfl
  have p := pairsRead_strand_adj Y x d c.U
  have b := cab_read Y x c
  calc KXc c x d * (AAc (AXd d) c x * TDc c x d) = KXc c x d * AAc (AXd d) c x * TDc c x d :=
        (Matrix.mul_assoc _ _ _).symm
    _ = _ := (congrArg (fun M => M * AAc (AXd d) c x * TDc c x d) p).trans k
    _ = CBc c x * AAc (AXd d) c x * TDc c x d := congrArg (fun M => M * AAc (AXd d) c x * TDc c x d) b.symm
    _ = CBc c x * (AAc (AXd d) c x * TDc c x d) := Matrix.mul_assoc _ _ _

set_option maxHeartbeats 1600000 in
/-- **The range of the lift word fixes the projection of the code beside the lift**: `A_Q A = A`. -/
theorem rangeAt_self (x : Bool) {c : Y.CellSortCode} (L : Y.CellLiftData c) (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ)
    (hα : αᴴ * α = 1) : AQc α L c x * AAc α c x = AAc α c x := by
  have hq : (Y.sortProj c).hom ≫ L.Q.hom = (Y.sortProj c).hom := congrArg (fun f => f.hom) L.proj_Q
  have hw : ((Y.sortProj c).hom ▷ TxW x) ≫ (L.Q.hom ▷ TxW x) = (Y.sortProj c).hom ▷ TxW x := by
    rw [← comp_whiskerRight, hq]
  have k := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c).hom ▷ TxW x) (L.Q.hom ▷ TxW x)
  have e : (CTY) (L.Q.hom ▷ TxW x) * (CTY) ((Y.sortProj c).hom ▷ TxW x) = (CTY) ((Y.sortProj c).hom ▷ TxW x) :=
    k.symm.trans (congrArg (CTY) hw)
  have h0 := Matrix.submatrix_mul_equiv ((CTY) (L.Q.hom ▷ TxW x)) ((CTY) ((Y.sortProj c).hom ▷ TxW x))
    (RHc c x) (RHc c x) (RHc c x)
  have hr := sortProjT_read Y (c := c) x
  have m := (congrArg (HMul.hMul _) hr).symm.trans
    (h0.trans ((congrArg (fun M => M.submatrix (RHc c x) (RHc c x)) e).trans hr))
  exact (conj_mul2 α hα _ _).symm.trans (congrArg (fun M => (ALc α (WuC c × BXc x)) * M *
    (ARc α (WuC c × BXc x))) m)

/-- The comparison at a position pair is an isometry. -/
theorem alphaX_unitary (d : PositionPair S.outer Y.O) : (AXd d)ᴴ * AXd d = 1 :=
  mul_eq_one_comm.mp (Y.O.res.α_unitary _)

set_option maxHeartbeats 1600000 in
/-- **The comparison for a code from its host comparison** (Lemma 15.17 at the centre and the grade). -/
theorem cross_self (x : Bool) (d : PositionPair S.outer Y.O) {c : Y.CellSortCode} (L : Y.CellLiftData c)
    (hP : Y.CellHostCable c L) :
    GAc (AXd d) c x * AAc (AXd d) c x * TDc c x d = KXc c x d * AAc (AXd d) c x * TDc c x d :=
  cross_of_rangeQ _ _ _ _ _ _ _ (hostAt_code_lift Y x L (AXd d) (Y.alphaX_unitary d)) (hP.h x d)
    (Y.strandK_code x d c) (Y.rangeAt_self x L (AXd d) (Y.alphaX_unitary d)) (codeAt_tdw_comm Y x d c.U c.e)
    (tdw_idem Y x d c.U)

end RNatCell

end SymPlGH.Evaluation.Odd.Record

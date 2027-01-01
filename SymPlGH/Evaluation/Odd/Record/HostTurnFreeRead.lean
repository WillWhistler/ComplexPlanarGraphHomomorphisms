module

public import SymPlGH.Evaluation.Odd.Codes.LegPassFreeRead
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostTurnRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnReadCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegRSupport
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnChartBlocks
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar
public import SymPlGH.Evaluation.Odd.Record.HostTurnStateLiteral
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCrossedRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnColumn
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned action of the host on a free input factors through the copied row (Lemma 15.17)

Lemma 15.17 (the turned host action: the host passes `Wᵛ`, then acts on the right by the leg of the chart of the
twisted vacuum; the transported index is used at the far end of a passage).

At the pin `t` and a free coordinate `v` of the host word, the reading of the turned host action is
`Σ_b X_b D_t H^t_(b v)` (`hostTurn_read_factor`): `X_b` the leg of the chart of the twisted vacuum at the copied pair
(`cellLegRChart (hostChartU)`), `D_t` the junction block of `t` and `H^t_(b v)` the letter block of the passage of the
host through `Wᵛ` at `t` (`hostPassRow`). The leg read at `t` is `D_t X_b D_t` (`cellMidR_legR_of_cut`), and
`X_b D_t = D_t X_b D_t` since the chart is pinched by the junction blocks (`hostChartU_chart_block_diag`). No
commutation of the passage with the chart or with the blocks is used. Since `D_t` is the block from `t` to the copied
pin of the passage of the pins through `Wᵛ`, `D_t H^t` is the row of the copied pin of the opened passage of the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open ComplexRecordData (codeBlock)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.HostY Notation.YB Notation.CBaseY Notation.BraidedY

/-- **The letter block of the passage of the host through `Wᵛ` at the pin `t`**: from the coordinate `v` of the host
beside `Wᵛ` to the coordinate `b` of the host after `Wᵛ`, on `Fin q`. -/
abbrev hostPassRow (t : oneSlotPt S) (b v : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun j i => pairReadAll Y (hostPassH Y)
    (t, (cellAppendEquiv Y (cellWv Y) (HostY).obj).symm ((cellWireLetterEquiv Y true).symm j, b))
    (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (v, (cellWireLetterEquiv Y true).symm i))

set_option maxHeartbeats 3200000 in
/-- **The turned host action on a free input factors through the copied row**: at the pin `t` and
the coordinate `v` of the host, `ℓ_t(v) = Σ_b X_b (D_t H^t_(b v))`. -/
theorem hostTurn_read_factor (t : oneSlotPt S) (v : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    (Matrix.of fun o i => pairReadAll Y (hostTurn Y) (t, (cellWireLetterEquiv Y true).symm o)
        (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (v, (cellWireLetterEquiv Y true).symm i))) =
      ∑ b, cellLegRChart Y (hostChartU Y) b * (cellWvPinBlock Y (cellPairPt S) t * hostPassRow Y t b v) := by
  have hpass := hostPassH_actual Y
  have hleg := cellLegR_actual Y (hostChartU_actual Y)
  have hR : pairReadAll Y (hostTurn Y) =
      pairReadAll Y (cellLegR Y (hostChartU Y)) * pairReadAll Y (hostPassH Y) :=
    pairReadAll_comp Y hpass hleg
  have k := Codes.legPass_read_eq (pairReadAll Y (cellLegR Y (hostChartU Y)))
    (pairReadAll Y (hostPassH Y)) (cellAppendEquiv Y (HostY).obj (cellWv Y))
    (cellAppendEquiv Y (cellWv Y) (HostY).obj) (cellWireLetterEquiv Y true).symm (pairReadAll_pinDiag' Y hleg) t v
  have hM : ∀ b, (Matrix.of fun o j => pairReadAll Y (cellLegR Y (hostChartU Y))
      (t, (cellWireLetterEquiv Y true).symm o)
      (t, (cellAppendEquiv Y (cellWv Y) (HostY).obj).symm ((cellWireLetterEquiv Y true).symm j, b))) =
      cellWvPinBlock Y (cellPairPt S) t * (cellWvPinBlock Y (cellPairPt S) t *
        (cellLegRChart Y (hostChartU Y) b * cellWvPinBlock Y (cellPairPt S) t)) := by
    intro b
    refine Eq.trans ?_ (cellMidR_legR_of_cut Y (hostChartU_actual Y) (realize_hostChartU_lact Y) t b)
    ext o j
    exact (cellLegR_rd_eq_cutRAct Y (hostChartU_actual Y) t b _ _).symm
  have hQ := headPinBlock_orth Y 0
  have hd : ∀ p, cellWvPinBlock Y (cellPairPt S) p * cellWvPinBlock Y (cellPairPt S) p =
      cellWvPinBlock Y (cellPairPt S) p := fun p => (hQ p p).trans (ite_eq_left_iff.mpr fun h => absurd rfl h)
  have ho : ∀ i p, i ≠ p → cellWvPinBlock Y (cellPairPt S) i * cellWvPinBlock Y (cellPairPt S) p = 0 :=
    fun i p h => (hQ i p).trans (ite_eq_right_iff.mpr fun h' => absurd h' h)
  have hX : ∀ b, cellWvPinBlock Y (cellPairPt S) t * (cellWvPinBlock Y (cellPairPt S) t *
      (cellLegRChart Y (hostChartU Y) b * cellWvPinBlock Y (cellPairPt S) t)) =
      cellLegRChart Y (hostChartU Y) b * cellWvPinBlock Y (cellPairPt S) t := by
    intro b
    rw [← Matrix.mul_assoc, hd, ← Matrix.mul_assoc]
    exact (Codes.diag_leg_right (fun p => cellWvPinBlock Y (cellPairPt S) p) _ hd ho
      (hostChartU_chart_block_diag Y b) t).symm
  have e0 := congrArg (fun G => (Matrix.of fun o i => G (t, (cellWireLetterEquiv Y true).symm o)
    (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (v, (cellWireLetterEquiv Y true).symm i)) :
      Matrix (Fin q) (Fin q) ℂ)) hR
  have e1 := e0.trans k
  have hb : ∀ b, (Matrix.of fun o j => pairReadAll Y (cellLegR Y (hostChartU Y))
      (t, (cellWireLetterEquiv Y true).symm o)
      (t, (cellAppendEquiv Y (cellWv Y) (HostY).obj).symm ((cellWireLetterEquiv Y true).symm j, b))) *
      hostPassRow Y t b v =
      cellLegRChart Y (hostChartU Y) b * (cellWvPinBlock Y (cellPairPt S) t * hostPassRow Y t b v) := fun b =>
    (congrArg (· * hostPassRow Y t b v) ((hM b).trans (hX b))).trans (Matrix.mul_assoc _ _ _)
  exact e1.trans (Finset.sum_congr rfl fun b _ => hb b)

set_option maxHeartbeats 3200000 in
variable {Y} in
/-- **The turned action of the centre on a vector of its code is passed from the copied row**: if
the rows of the opened passage of the host at the copied pin carry the code into its passage `S_Z`,
`Σ_w E(w, z) D_(pin w) H^(pin w)_(b, w) = Σ_k E((t₀, b), k) S_Z(k, z)`, then
`Σ_w E(w, z) A_w = Σ_k N_k S_Z(k, z)` with the middle `N_k = κ Σ_b E((t₀, b), k) X_b` read at the copied row. -/
theorem centreTurnAct_passed_factor {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (K : CellWordCode Y (HostY).obj e mu u) (κ : ℂ)
    (SZ : Matrix (Fin q × K.codeR.H) (K.codeR.H × Fin q) ℂ)
    (hrow : ∀ b z, ∑ w : openedIdx S (keptWord Y (HostY).obj), K.embR w z •
        (cellWvPinBlock Y (cellPairPt S) w.1 * hostPassRow Y w.1 b (cellKeptEquiv Y (HostY).obj w.2)) =
      ∑ k, K.embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k • codeBlock SZ k z)
    (z : K.codeR.H) :
    ∑ w, K.embR w z • centreTurnAct Y κ e w =
      ∑ k, (κ • ∑ b, K.embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k •
        cellLegRChart Y (hostChartU Y) b) * codeBlock SZ k z := by
  have a1 := fun t => (centreTurnAct_column K κ t z).trans (congrArg (κ • ·) (Finset.sum_congr rfl fun v _ =>
    congrArg (K.embR (t, v) z • ·) (hostTurn_read_factor Y t (cellKeptEquiv Y (HostY).obj v))))
  have a2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun t _ => a1 t
  have e2 := Codes.sum_factor_row (fun w => K.embR w z) (cellLegRChart Y (hostChartU Y))
    (fun w b => cellWvPinBlock Y (cellPairPt S) w.1 * hostPassRow Y w.1 b (cellKeptEquiv Y (HostY).obj w.2))
    (fun b k => K.embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k) (fun k => codeBlock SZ k z)
    (fun b => hrow b z)
  have e3 := (congrArg (κ • ·) e2).trans (Finset.smul_sum.trans
    (Finset.sum_congr rfl fun k _ => (Matrix.smul_mul κ _ (codeBlock SZ k z)).symm))
  have s1 := Fintype.sum_prod_type (f := fun w : oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
    (keptWord Y (HostY).obj) => K.embR w z • centreTurnAct Y κ e w)
  have s2 := Fintype.sum_prod_type (f := fun w : oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
    (keptWord Y (HostY).obj) => K.embR w z • ∑ b, cellLegRChart Y (hostChartU Y) b *
      (cellWvPinBlock Y (cellPairPt S) w.1 * hostPassRow Y w.1 b (cellKeptEquiv Y (HostY).obj w.2)))
  have s3 := (Finset.smul_sum (s := Finset.univ) (r := κ) (f := fun t : oneSlotPt S => ∑ v, K.embR (t, v) z •
    ∑ b, cellLegRChart Y (hostChartU Y) b *
      (cellWvPinBlock Y (cellPairPt S) t * hostPassRow Y t b (cellKeptEquiv Y (HostY).obj v)))).symm
  kernel_exact s1.trans (a2.trans (s3.trans ((congrArg (κ • ·) s2.symm).trans e3)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record

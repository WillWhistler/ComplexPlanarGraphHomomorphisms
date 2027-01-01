module

public import SymPlGH.Even.Support.BankDual
public import SymPlGH.Even.Direct.RowLeftCarry
public import SymPlGH.Problem.NativePacket.NativePacketGenuinePair
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Core.DualCoordinateComparison

@[expose] public section

attribute [local simp] Function.swap

/-!
# The inverse label of a bank label and its trace pairing as a paid state

Section 14 (the genuine dual `M^v := M^* = {X^* : X in M}` is a saturated current, the
inverse current of `M`, with vacuum `omega_(M^v) = P_0 W^* / d_Q^(1/2) = omega_M^*`. The trace pairing
`(T, X) -> Tr(T X)` of `M^v` with `M` is the genuine evaluation of the dual `M^v` of `M`, and the bank is closed under
`M -> M^v`), Section 14 (the genuine cups).

The label of the based current of the inverse representative `V^*` is a label of the bank whose chart has the range
of the chart of `V^*`, whose atoms are the conjugate transposed atoms of `V` in permuted order
(`carriedAtomProbeChart_inverseEntry`). So the chart of the inverse label contains the conjugate transposed chart
`τJ` of the label, and the change of chart fixes the root column: the root column of the inverse label is the root
column of `τJ`. For a label `y` whose chart contains `τJ_x`, the genuine cup of the cut of `x` followed by the range
gauge of the dual cut of `x` into the cut of `y` is a paid state on the two cuts with the matrix `J_y^* τJ_x`, the
trace pairing.

* `NativePacketCut.PaidMap.ofRangeGaugeAlong`: the range gauge between cuts with equal words and currents.
* `labelAtomChart`, `labelPacketCut_dual_chart`.
* `exists_inverseLabel`: the inverse label, with the range inclusion and the root column.
* `inversePairState`: the trace pairing as a paid state.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A cut carried into a cut containing its range, across equal words and currents** (Lemma 14.20). -/
def NativePacketCut.PaidMap.ofRangeGaugeAlong {u v : Fin n → Bool} {p q : Fin n → R.PortCurrent}
    (A : NativePacketCut R embed u p X) (B : NativePacketCut R embed v q Y) (hu : u = v) (hp : p = q)
    (range : B.chart * B.chartᴴ * A.chart = A.chart) :
    A.PaidMap B (((A.gauge / B.gauge : ℂˣ) : ℂ) • (B.chartᴴ * A.chart)) := by
  subst hu hp
  exact NativePacketCut.PaidMap.ofRangeGauge A B range

end SymPlGH.TwoSorted

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner Matrix NativeObject MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)

local notation "Atom" => Fin C₀.split.blockCount
local notation "Kp" => physicalPinChart (physicalChannelNumbering colour)

/-- The atom chart of the selected current of a label, read at the root. -/
abbrev labelAtomChart (x : B.Label) : Matrix (I × I) Atom ℂ :=
  C₀.carriedAtomProbeChart x.selected.representative B.root

omit [Nonempty I] in
/-- The dual cut of a label reads the conjugate transposed atom chart through the pin chart. -/
theorem labelPacketCut_dual_chart (x : B.Label) :
    (B.labelPacketCut x).dual.chart = Kp * swapConj (labelAtomChart D B x) := by
  change reverseDualProbeChart (B.labelPacketCut x).chart = _
  rw [B.labelPacketCut_chart]
  exact reverseDual_channelChart (J := labelAtomChart D B x)

/-- **The inverse label** (Section 14): a label of the bank whose chart contains the conjugate transposed chart of
the label, with the conjugate transposed root column as its root column. -/
theorem exists_inverseLabel (x : B.Label) :
    ∃ y : B.Label, labelAtomChart D B y * (labelAtomChart D B y)ᴴ * swapConj (labelAtomChart D B x) =
        swapConj (labelAtomChart D B x) ∧
      ∀ p : I × I, labelAtomChart D B y p B.root = swapConj (labelAtomChart D B x) p B.root := by
  classical
  let M := x.selected
  have line : C₀.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := (B.line B.root).trans (ite_eq_left rfl)
  obtain ⟨p, atoms⟩ := C₀.carriedCurrent_atomPermutation_of_channel B.control B.finiteHost B.root line M
  have rootFixed := C₀.basedCurrent_atomPermutation_fixedRoot B.line M p atoms
  obtain ⟨V, representative⟩ := C₀.exists_nativeBasedCurrentInverse B.control B.finiteHost M p atoms
  let y := ActualCurrentBank.label V
  refine ⟨y, ?_, ?_⟩
  · -- every column of the conjugate transposed chart is a column of the chart of `Vᴴ`
    have column : ∀ b : Atom, ∃ w : Atom → ℂ,
        ∀ q, swapConj (labelAtomChart D B x) q b = (labelAtomChart D B y *ᵥ w) q := by
      intro b
      have mem : (fun q => swapConj (labelAtomChart D B x) q b) ∈ V.occupiedRange := by
        refine ⟨Pi.single (p b) 1, ?_⟩
        funext q
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, representative]
        obtain ⟨i, j⟩ := q
        exact C₀.carriedAtomProbeChart_inverseEntry B.root M.representative M.iso p atoms i j b
      have range : V.occupiedRange = (ActualCurrentBank.selected y).occupiedRange :=
        (ActualCurrentBank.selected_range y).symm
      rw [range] at mem
      obtain ⟨w, hw⟩ := mem
      exact ⟨w, fun q => (congrFun hw q).symm⟩
    choose w hw using column
    have factor : swapConj (labelAtomChart D B x) =
        labelAtomChart D B y * Matrix.of (fun (c : Atom) (b : Atom) => w b c) := by
      ext q b
      rw [hw b q]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply]
    have jyIso : (labelAtomChart D B y)ᴴ * labelAtomChart D B y = 1 :=
      C₀.carriedAtomProbeChart_isometry _ (ActualCurrentBank.selected y).iso (ActualCurrentBank.selected y).coiso
        B.root
    rw [factor]
    calc labelAtomChart D B y * (labelAtomChart D B y)ᴴ *
          (labelAtomChart D B y * Matrix.of (fun (c : Atom) (b : Atom) => w b c))
        = labelAtomChart D B y * ((labelAtomChart D B y)ᴴ * labelAtomChart D B y) *
            Matrix.of (fun (c : Atom) (b : Atom) => w b c) := by
          simp only [Matrix.mul_assoc]
      _ = labelAtomChart D B y * Matrix.of (fun (c : Atom) (b : Atom) => w b c) := by
          rw [jyIso, Matrix.mul_one]
  · -- the change of chart between `V` and the selected current of its label fixes the root column
    let N := ActualCurrentBank.selected y
    let J := C₀.carriedAtomProbeChart V.representative B.root
    let K := C₀.carriedAtomProbeChart N.representative B.root
    let U := Kᴴ * J
    have same : V.occupiedRange = N.occupiedRange := (ActualCurrentBank.selected_range y).symm
    obtain ⟨chart, _, _, _, diagonal, fixed, _⟩ := V.chartChange_sameRange N line same
    change K * U = J at chart
    have uRoot : U.col B.root = Pi.single B.root 1 := by
      funext g
      by_cases same : g = B.root
      · subst g
        simpa only [Matrix.col_apply, Pi.single_eq_same] using fixed
      · have absent : (Pi.single B.root 1 : Atom → ℂ) g = 0 := by simp [same]
        exact (diagonal g B.root same).trans absent.symm
    have kRoot : K.col B.root = J.col B.root := by
      have equal := congrArg (fun X : Matrix (I × I) Atom ℂ => X.col B.root) chart
      rw [Matrix.col_mul_eq_mulVec_col, uRoot, Matrix.mulVec_single_one] at equal
      exact equal
    intro q
    obtain ⟨i, j⟩ := q
    have eq := congrFun kRoot (i, j)
    change C₀.carriedAtomProbeChart N.representative B.root (i, j) B.root =
      C₀.carriedAtomProbeChart V.representative B.root (i, j) B.root at eq
    change C₀.carriedAtomProbeChart N.representative B.root (i, j) B.root =
      star (C₀.carriedAtomProbeChart M.representative B.root (j, i) B.root)
    have raw := C₀.carriedAtomProbeChart_inverseEntry B.root M.representative M.iso p atoms i j B.root
    rw [rootFixed] at raw
    exact eq.trans (by simpa only [representative] using raw)

omit [Nonempty I] in
/-- The trace pairing read in the two cuts: `(K J_y)^* (K τJ_x) = J_y^* τJ_x`. -/
theorem labelPacketCut_pairing (x y : B.Label) :
    (B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart =
      (labelAtomChart D B y)ᴴ * swapConj (labelAtomChart D B x) := by
  have kIso : Kpᴴ * Kp = 1 := physicalPinChart_isometry _
  have labelChart : (B.labelPacketCut y).chart = Kp * labelAtomChart D B y := B.labelPacketCut_chart y
  rw [labelChart, labelPacketCut_dual_chart, Matrix.conjTranspose_mul]
  calc (labelAtomChart D B y)ᴴ * Kpᴴ * (Kp * swapConj (labelAtomChart D B x))
      = (labelAtomChart D B y)ᴴ * (Kpᴴ * Kp) * swapConj (labelAtomChart D B x) := by
        simp only [Matrix.mul_assoc]
    _ = (labelAtomChart D B y)ᴴ * swapConj (labelAtomChart D B x) := by rw [kIso, Matrix.mul_one]

omit [Nonempty I] in
/-- **The trace pairing of a label with a label containing its inverse, as a paid state** (Section 14):
the genuine cup of the cut of `x`, its dual leg carried into the cut of `y` by the range gauge. -/
def inversePairState (x y : B.Label)
    (range : labelAtomChart D B y * (labelAtomChart D B y)ᴴ * swapConj (labelAtomChart D B x) =
      swapConj (labelAtomChart D B x)) :
    (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap
      ((B.labelPacketCut x).tensor (B.labelPacketCut y))
      (Matrix.of fun (w : Atom × Atom) (_ : Unit) =>
        (((B.labelPacketCut x).dual.gauge / (B.labelPacketCut y).gauge : ℂˣ) : ℂ) *
          ((labelAtomChart D B y)ᴴ * swapConj (labelAtomChart D B x)) w.2 w.1) := by
  have hu : neutralChannelWord side ∘ Fin.rev = neutralChannelWord side := by
    rw [neutralChannelWord_constant]
    rfl
  have hp : (fun j : Fin 2 => -(0 : Fin 2 → D.residuePalette.PortCurrent) j.rev) = 0 := by
    funext j
    simp
  have kIso : Kpᴴ * Kp = 1 := physicalPinChart_isometry _
  have rangeCut : (B.labelPacketCut y).chart * (B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart =
      (B.labelPacketCut x).dual.chart := by
    have labelChart : (B.labelPacketCut y).chart = Kp * labelAtomChart D B y := B.labelPacketCut_chart y
    rw [labelChart, labelPacketCut_dual_chart]
    calc Kp * labelAtomChart D B y * (Kp * labelAtomChart D B y)ᴴ * (Kp * swapConj (labelAtomChart D B x))
        = Kp * (labelAtomChart D B y * ((labelAtomChart D B y)ᴴ * (Kpᴴ * Kp) *
            swapConj (labelAtomChart D B x))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Kp * swapConj (labelAtomChart D B x) := by
          rw [kIso, Matrix.mul_one, ← Matrix.mul_assoc (labelAtomChart D B y), range]
  let gauge := NativePacketCut.PaidMap.ofRangeGaugeAlong (B.labelPacketCut x).dual (B.labelPacketCut y) hu hp rangeCut
  let F := (B.labelPacketCut x).genuineCup.series ((NativePacketCut.PaidMap.identity (B.labelPacketCut x)).tensor gauge)
  have cupValue : (pairingRow (1 : Matrix Atom Atom ℂ))ᴴ =
      Matrix.of fun (w : Atom × Atom) (_ : Unit) => (1 : Matrix Atom Atom ℂ) w.1 w.2 := by
    ext ⟨a, b⟩ ⟨⟩
    by_cases agrees : a = b <;> simp [pairingRow, Matrix.one_apply, agrees]
  have hm : ((1 : Matrix Atom Atom ℂ) ⊗ₖ ((((B.labelPacketCut x).dual.gauge / (B.labelPacketCut y).gauge : ℂˣ) : ℂ) •
        ((B.labelPacketCut y).chartᴴ * (B.labelPacketCut x).dual.chart))) * (pairingRow (1 : Matrix Atom Atom ℂ))ᴴ =
      Matrix.of fun (w : Atom × Atom) (_ : Unit) =>
        (((B.labelPacketCut x).dual.gauge / (B.labelPacketCut y).gauge : ℂˣ) : ℂ) *
          ((labelAtomChart D B y)ᴴ * swapConj (labelAtomChart D B x)) w.2 w.1 := by
    rw [cupValue, labelPacketCut_pairing]
    ext ⟨a, n⟩ ⟨⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
      · intro c _ hc
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hc]
      · simp
    · intro c _ hc
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hc]
    · simp
  exact hm ▸ F

end SymPlGH.Even.Support

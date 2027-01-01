module

public import SymPlGH.Paper.SharpCertificate.GradeOne
public import SymPlGH.Paper.SharpCertificate.Gauges

/-!
# The junction of the row strings at grade one, at `h` grades

The entrance of the sharper certificate has `h` grades, `2 h` the period of the phases of the block. Its row junction of
grade one takes the row string of degree one to the strings of degrees one and `h`. It is the junction at grade zero of
the period construction (`EvenTableLetters.rowZeroJoin`) with one change: the left carry of the grade `h + 1` is read as
the left carry of power one. This holds because the left fine phase is an `h`-th root of unity
(`FramedProductData.leftFinePhase_pow_half`), and because the charges `2 (h + 1)` and `2` agree modulo the orders of
the palette, both dividing `2 h` (`charge_identify_at`).

* `charge_identify_at`, `leftPhase_identifyAt`, `leftRow_identifyAt`, `leftIdentifyAt`: the left carries of grades
  congruent to one modulo `h`.
* `EvenTableLetters.rowZeroJoinAt`, `rowZeroJoinAt_read`, `rowZeroJunctionStateAt`, `rowZeroJunctionAt_contract`: the
  junction, its read and its state.
* `rowZeroJunctionAt_fieldLaw`, `row_grade_one_junction`: the junction identity of grade one in the table field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "LFine" => FieldReaderClass (leftPowerRows D.presentation 2)
local notation "β" => fieldReaderPhase DR.control.conjugate (leftPowerRows D.presentation 2) q

section Identify

variable (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]
  {h : ℕ} (hph : phasePeriod = 2 * h) (hL : D.residuePalette.leftOrder ∣ 2 * h)
  (hR : D.residuePalette.rightOrder ∣ 2 * h)

omit [Nonempty (Fin q)] in
include hL hR in
/-- The left charges of grades congruent modulo `h` agree, the orders of the palette dividing `2 h`. -/
theorem charge_identify_at (m : ℕ) (hm : m % h = 1 % h) :
    (fun _ : Fin 1 => ((2 * m : ℕ) : D.residuePalette.PortCurrent)) =
      (fun _ : Fin 1 => ((2 * 1 : ℕ) : D.residuePalette.PortCurrent)) := by
  funext _
  have cong : m ≡ 1 [MOD h] := hm
  have mod (o : ℕ) (ho : o ∣ 2 * h) : ((2 * m : ℕ) : ZMod o) = ((2 * 1 : ℕ) : ZMod o) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (cong.mul_left' 2).of_dvd ho
  exact Prod.ext (mod _ hL) (mod _ hR)

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))] in
include C leftFine hph in
/-- The left fine phases at grades congruent modulo `h` agree. -/
theorem leftPhase_identifyAt (m : ℕ) (hm : m % h = 1 % h) (x : Fin q) : β x ^ m = β x ^ 1 := by
  have root := D.leftFinePhase_pow_half leftFine C.positive h (fun i j => hph ▸ C.phaseTorsion i j) x
  rw [pow_eq_pow_mod m root, hm, ← pow_eq_pow_mod 1 root]

omit [Nonempty (Fin q)] [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))] in
include C leftFine hph in
/-- The rows of left carries at grades congruent modulo `h` agree. -/
theorem leftRow_identifyAt (m : ℕ) (hm : m % h = 1 % h) (x : Fin q) :
    leftRow leftFine m x = leftRow leftFine 1 x := by
  funext c
  simp only [leftRow, phasedClassChart, Matrix.of_apply]
  rw [leftPhase_identifyAt C leftFine hph m hm x]

omit [Nonempty (Fin q)] in
/-- **The left carry of a grade congruent to one modulo `h` is the left carry of power one**: the same chart and
gauge, and the same charge modulo the orders of the palette. -/
def leftIdentifyAt (m : ℕ) (hm : m % h = 1 % h) :
    (leftCarryCut DL C leftFine leftCoarse m).PaidMap (leftCarryCut DL C leftFine leftCoarse 1) 1 := by
  let W := (leftCarryCut DL C leftFine leftCoarse m).retypeCurrents (charge_identify_at hL hR m hm)
  let Y := leftCarryCut DL C leftFine leftCoarse 1
  have chart : W.chart = Y.chart := by
    rw [NativePacketCut.retypeCurrents_chart, leftCarryCut_chart, leftCarryCut_chart]
    congr 2
    funext x
    rw [leftPhase_identifyAt C leftFine hph m hm x]
  have range : Y.chart * Y.chartᴴ * W.chart = W.chart := by
    rw [chart, Matrix.mul_assoc, Y.isometry, Matrix.mul_one]
  refine (NativePacketCut.PaidMap.onOriginalCurrents (charge_identify_at hL hR m hm) rfl
    (NativePacketCut.PaidMap.ofRangeGauge W Y range)).castMatrix ?_
  have gauge : W.gauge = Y.gauge := by
    apply Units.ext
    rw [NativePacketCut.retypeCurrents_gauge]
    rfl
  rw [gauge, div_self', Units.val_one, one_smul, ← chart, W.isometry]

end Identify

variable {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
  (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]
  {h : ℕ} (hph : phasePeriod = 2 * h) (hL : D.residuePalette.leftOrder ∣ 2 * h)
  (hR : D.residuePalette.rightOrder ∣ 2 * h)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The map of the junction at grade one, at `h` grades**: the stored strings of degrees `n + 1` and one carried to
the stored string of degree one, when `n + 2 ≡ 1` modulo `h`. As in the junction at grade zero of the period, both
strings are carried to left carries, the closing pad of the first is capped, the left carries are merged, the product
is read as the left carry of power one, carried back to the letter `W` by the inverse square comparison, and the first
pad is opened by its vacuum state. -/
def rowZeroJoinAt (n : ℕ) (hn : (leftPower n + 1) % h = 1 % h) :
    Σ f : Matrix (E.rowStringChain divides twoPower 1).Index
        ((E.rowStringChain divides twoPower (n + 1)).Index × (E.rowStringChain divides twoPower 1).Index) ℂ,
      ((E.rowStringChain divides twoPower (n + 1)).packet.cut.tensor
        (E.rowStringChain divides twoPower 1).packet.cut).PaidMap (E.rowStringChain divides twoPower 1).packet.cut
            f := by
  let S0 := (E.rowStringChain divides twoPower 0).packet.cut
  let A := E.rowLeftRead divides twoPower leftFine leftCoarse n
  let A1 := E.rowLeftRead divides twoPower leftFine leftCoarse 0
  let step1 := A.2.tensor A1.2
  let step2 := ((NativePacketCut.PaidMap.identity (leftCarryCut DL C leftFine leftCoarse (leftPower n))).tensor
      (padLastR D DL DR C (rowLetter C divides twoPower)).capPaid).tensor
    (NativePacketCut.PaidMap.identity ((leftCarryCut DL C leftFine leftCoarse 1).tensor S0))
  let PN := cutPort (leftCarryCut DL C leftFine leftCoarse (leftPower n))
  let P1 := cutPort (leftCarryCut DL C leftFine leftCoarse 1)
  let PZ := cutPort S0
  let R := ((NativeBodyPort.Reindex.rightUnit PN).tensor (NativeBodyPort.Reindex.refl (P1.tensor PZ))).trans
    (NativeBodyPort.Reindex.assocRight PN P1 PZ).symm
  let G3 := R.chart.output (step1.series step2)
  let G4 := G3.series ((leftMerge C leftFine leftCoarse (leftPower n) 1 (DL := DL)).tensor
    (NativePacketCut.PaidMap.identity S0))
  let G5 := G4.series ((leftIdentifyAt C leftFine leftCoarse hph hL hR (leftPower n + 1) hn (DL := DL)).tensor
    (NativePacketCut.PaidMap.identity S0))
  let G6 := G5.series ((squareOut C leftFine leftCoarse divides twoPower (DL := DL)).tensor
    (NativePacketCut.PaidMap.identity S0))
  let PLZ := cutPort ((C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.tensor S0)
  let G7 := (NativeBodyPort.Reindex.leftUnit PLZ).symm.chart.output G6
  exact ⟨_, G7.series ((padFirstR D DL DR C (rowLetter C divides twoPower)).statePaid.tensor
    (NativePacketCut.PaidMap.identity ((C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.tensor S0)))⟩

/-- **The junction at grade one multiplies the string reads**: the string read of degree one applied to the map of the
junction is a constant times the product of the string reads of degrees `n + 1` and one. -/
theorem rowZeroJoinAt_read (n : ℕ) (hn : (leftPower n + 1) % h = 1 % h) (x : Fin q) :
    E.rowStringRead divides twoPower x 1 ᵥ*
        (E.rowZeroJoinAt divides twoPower leftFine leftCoarse hph hL hR n hn).1 =
      zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n •
        prodVec (E.rowStringRead divides twoPower x (n + 1)) (E.rowStringRead divides twoPower x 1) := by
  have norm : (fun a => star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a ())) ᵥ*
      (padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum = fun _ => 1 := by
    funext u
    have h := congrFun (congrFun (padFirstR D DL DR C (rowLetter C divides twoPower)).norm u) u
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    simpa only [Matrix.vecMul, dotProduct] using h
  have closing : (fun _ : Unit => (1 : ℂ)) ᵥ* ((padLastR D DL DR C (rowLetter C divides twoPower)).vacuum)ᴴ =
      E.rowStringRead divides twoPower x 0 := by
    funext a
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_unique, one_mul, Matrix.conjTranspose_apply]
    rfl
  have idRow : leftRow leftFine 1 x = leftRow leftFine (leftPower n + 1) x :=
    (leftRow_identifyAt C leftFine hph (leftPower n + 1) hn x).symm
  have r0 : prodVec (leftRow leftFine 1 x) (E.rowStringRead divides twoPower x 0) ᵥ*
      (E.rowLeftRead divides twoPower leftFine leftCoarse 0).1 =
      leftReadScale leftFine leftCoarse (C := C) (DL := DL) 0 • E.rowStringRead divides twoPower x 1 :=
    E.rowLeftRead_read divides twoPower leftFine leftCoarse x 0
  have rn : prodVec (leftRow leftFine (leftPower n) x) (E.rowStringRead divides twoPower x 0) ᵥ*
      (E.rowLeftRead divides twoPower leftFine leftCoarse n).1 =
      leftReadScale leftFine leftCoarse (C := C) (DL := DL) n • E.rowStringRead divides twoPower x (n + 1) :=
    E.rowLeftRead_read divides twoPower leftFine leftCoarse x n
  let S0 := (E.rowStringChain divides twoPower 0).packet.cut
  let PN := cutPort (leftCarryCut DL C leftFine leftCoarse (leftPower n))
  let P1 := cutPort (leftCarryCut DL C leftFine leftCoarse 1)
  let PZ := cutPort S0
  let R := ((NativeBodyPort.Reindex.rightUnit PN).tensor (NativeBodyPort.Reindex.refl (P1.tensor PZ))).trans
    (NativeBodyPort.Reindex.assocRight PN P1 PZ).symm
  let PLZ := cutPort ((C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.tensor S0)
  simp only [rowZeroJoinAt]
  conv_lhs => rw [rowStringRead_succ]
  rw [← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, norm, Matrix.vecMul_one]
  erw [vecMul_submatrix_equiv]
  have e7 : prodVec (fun _ : Unit => (1 : ℂ)) (prodVec (rowReading C x) (E.rowStringRead divides twoPower x 0)) ∘
      (NativeBodyPort.Reindex.leftUnit PLZ).symm.chart.labels.symm =
      prodVec (rowReading C x) (E.rowStringRead divides twoPower x 0) := by
    funext w
    simp only [prodVec, Function.comp_apply, one_mul]
    rfl
  erw [e7]
  rw [← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, Matrix.vecMul_one, squareOut_read,
    ← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, Matrix.vecMul_one, Matrix.vecMul_one, idRow,
    ← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, Matrix.vecMul_one, Matrix.smul_vecMul, leftRow_merge]
  erw [vecMul_submatrix_equiv]
  have e3 : prodVec ((squareOutScale C leftFine leftCoarse (DL := DL) * nativeSquareRoot q C.fine.width) •
        (balancedCopyScale leftFine.width • fun w : LFine × LFine =>
          leftRow leftFine (leftPower n) x w.1 * leftRow leftFine 1 x w.2))
        (E.rowStringRead divides twoPower x 0) ∘ R.chart.labels.symm =
      prodVec (prodVec (((squareOutScale C leftFine leftCoarse (DL := DL) * nativeSquareRoot q C.fine.width) *
          balancedCopyScale leftFine.width) • leftRow leftFine (leftPower n) x) (fun _ : Unit => (1 : ℂ)))
        (prodVec (leftRow leftFine 1 x) (E.rowStringRead divides twoPower x 0)) := by
    funext w
    obtain ⟨⟨a, ⟨⟩⟩, b, z⟩ := w
    simp only [prodVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    change (squareOutScale C leftFine leftCoarse (DL := DL) * nativeSquareRoot q C.fine.width) *
        (balancedCopyScale leftFine.width * (leftRow leftFine (leftPower n) x a * leftRow leftFine 1 x b)) *
          E.rowStringRead divides twoPower x 0 z = _
    ring
  erw [e3]
  rw [← Matrix.vecMul_vecMul, prodVec_vecMul_kronecker, prodVec_vecMul_kronecker, Matrix.vecMul_one,
    prodVec_vecMul_kronecker, Matrix.vecMul_one, closing, prodVec_smul_left, Matrix.smul_vecMul, rn, r0]
  funext w
  obtain ⟨a, b⟩ := w
  simp only [prodVec, Pi.smul_apply, smul_eq_mul, zeroJoinScale]
  ring

/-- **The junction at grade one, at `h` grades**: the bend of its map, an actual state on the cut of the word packet
of the junction at grade zero, with the vector of the map. -/
def rowZeroJunctionStateAt (n : ℕ) (hn : (leftPower n + 1) % h = 1 % h) :
    (NativePacketCut.empty D.residuePalette embed).PaidMap (E.rowZeroJunctionPacket divides twoPower n).packet.cut
      (Matrix.of fun (w : (E.rowStringChain divides twoPower 1).Index ×
        ((E.rowStringChain divides twoPower (n + 1)).Index × (E.rowStringChain divides twoPower 1).Index)) (_ : Unit) =>
          (E.rowZeroJoinAt divides twoPower leftFine leftCoarse hph hL hR n hn).1 w.1 w.2) :=
  (E.rowZeroJoinAt divides twoPower leftFine leftCoarse hph hL hR n hn).2.bend

/-- **The junction identity of the row strings at grade one, at `h` grades**: the compressed junction, contracted over
the assignments of the string of degree one with its costate at the colour `x`, is the payment of the junction times its
constant times the costates of the strings of degrees `n + 1` and one. -/
theorem rowZeroJunctionAt_contract (n : ℕ) (hn : (leftPower n + 1) % h = 1 % h) (x : Fin q)
    (ta : WordAssign E.dim (rowStringWord D DL DR C divides twoPower (n + 1)))
    (tb : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1)) :
    ∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
      E.K.complexEmbedding ((E.rowZeroJunctionPacket divides twoPower n).stateEntry
        (E.rowZeroJunctionStateAt divides twoPower leftFine leftCoarse hph hL hR n hn)
        (WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
        E.rowStringCostate divides twoPower x 1 t =
      (NativePacketCut.empty D.residuePalette embed).multiplier (E.rowZeroJunctionPacket divides twoPower n).packet.cut
          (E.rowZeroJunctionStateAt divides twoPower leftFine leftCoarse hph hL hR n hn).scale *
        zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n *
        (E.rowStringCostate divides twoPower x (n + 1) ta * E.rowStringCostate divides twoPower x 1 tb) :=
  E.bend_costateContract (E.rowStringChain divides twoPower 1) (E.rowStringChain divides twoPower (n + 1))
    (E.rowStringChain divides twoPower 1) (E.rowJoinWord_old divides twoPower (n + 1))
    (E.rowZeroJoinAt divides twoPower leftFine leftCoarse hph hL hR n hn).2
    (E.rowStringRead divides twoPower x 1) (E.rowStringRead divides twoPower x (n + 1))
    (E.rowStringRead divides twoPower x 1) (zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n)
    (E.rowZeroJoinAt_read divides twoPower leftFine leftCoarse hph hL hR n hn x) ta tb

end EvenTableLetters

end SymPlGH.Record.Direct

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Envelope
  SymPlGH.TwoSorted.FieldReaderCycle MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C) (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

section Law

variable (leftFine : FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation 2) q)
  [Fintype (FieldReaderClass (leftPowerRows D.presentation 2))]
  (leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q)
  [∀ k : ℕ, Fintype (FieldReaderClass (leftPowerRows D.presentation (2 * k)))]
  {h : ℕ} (hph : phasePeriod = 2 * h) (hL : D.residuePalette.leftOrder ∣ 2 * h)
  (hR : D.residuePalette.rightOrder ∣ 2 * h)

/-- **The junction identity of the row strings at grade one, at `h` grades**, in the table field: the compressed
junction of degree one, contracted with the vector of the string of degree one, is a nonzero constant times the vectors
of the strings of degrees one and `n + 1`, when `n + 2 ≡ 1` modulo `h`. -/
theorem rowZeroJunctionAt_fieldLaw (n : ℕ) (hn : (leftPower n + 1) % h = 1 % h) :
    ∃ κ : E.K.K, κ ≠ 0 ∧ ∀ x, x < q → ∀ w y'', Valid E.dim (rowStringWord D DL DR C divides twoPower 1) w →
      Valid E.dim (rowStringWord D DL DR C divides twoPower (n + 1)) y'' →
      sumOver E.dim (rowStringWord D DL DR C divides twoPower 1) (fun y =>
        (E.rowZeroJunctionPacket divides twoPower n).stateEntry
          (E.rowZeroJunctionStateAt divides twoPower leftFine leftCoarse hph hL hR n hn)
          (y ++ (w.reverse ++ y''.reverse)) * E.rowStringVec divides twoPower 1 x y) =
        κ * (E.rowStringVec divides twoPower 1 x w * E.rowStringVec divides twoPower (n + 1) x y'') := by
  set G : ℂ := ((DR.labelGauge⁻¹ : ℂˣ) : ℂ) with hG
  have hG0 : G ≠ 0 := Units.ne_zero _
  set mult := (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
    (E.rowZeroJunctionPacket divides twoPower n).packet.cut
    (E.rowZeroJunctionStateAt divides twoPower leftFine leftCoarse hph hL hR n hn).scale with hmult_def
  have hmult : mult ≠ 0 := by
    rw [hmult_def]
    unfold NativePacketCut.multiplier
    exact mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (Units.ne_zero _)
  set Z := EvenTableLetters.zeroJoinScale leftFine leftCoarse (C := C) (DL := DL) n with hZ
  have hZ0 : Z ≠ 0 := zeroJoinScale_ne_zero leftFine leftCoarse n
  let X := {p : ℕ × List ℕ × List ℕ // p.1 < q ∧ Valid E.dim (rowStringWord D DL DR C divides twoPower 1) p.2.1 ∧
    Valid E.dim (rowStringWord D DL DR C divides twoPower (n + 1)) p.2.2}
  let f : X → E.K.K := fun p => sumOver E.dim (rowStringWord D DL DR C divides twoPower 1) (fun y =>
      (E.rowZeroJunctionPacket divides twoPower n).stateEntry
        (E.rowZeroJunctionStateAt divides twoPower leftFine leftCoarse hph hL hR n hn)
        (y ++ (p.1.2.1.reverse ++ p.1.2.2.reverse)) * E.rowStringVec divides twoPower 1 p.1.1 y)
  let g : X → E.K.K := fun p =>
    E.rowStringVec divides twoPower 1 p.1.1 p.1.2.1 * E.rowStringVec divides twoPower (n + 1) p.1.1 p.1.2.2
  suffices key : ∀ p : X, E.K.complexEmbedding (f p) = mult * Z * (G ^ (n + 1 + 1))⁻¹ * E.K.complexEmbedding (g p) by
    obtain ⟨κ, hκ, hk⟩ := exists_fieldConstant E.K.complexEmbedding f g (mult * Z * (G ^ (n + 1 + 1))⁻¹)
      (mul_ne_zero (mul_ne_zero hmult hZ0) (inv_ne_zero (pow_ne_zero _ hG0))) key
    exact ⟨κ, hκ, fun x hx w y'' vw vy => hk ⟨(x, w, y''), hx, vw, vy⟩⟩
  rintro ⟨⟨x, w, y''⟩, hx, vw, vy⟩
  obtain ⟨tb, rfl⟩ := exists_wordAssign_of_valid vw
  obtain ⟨ta, rfl⟩ := exists_wordAssign_of_valid vy
  have hidx : ∀ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
      WordAssign.toList _ t ++ ((WordAssign.toList _ tb).reverse ++ (WordAssign.toList _ ta).reverse) =
        WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))) := by
    intro t
    rw [toList_assignAppend_symm, WordAssign.toList_dualEquiv_symm, toList_assignAppend_symm, List.reverse_append]
  have contract := E.rowZeroJunctionAt_contract divides twoPower leftFine leftCoarse hph hL hR n hn ⟨x, hx⟩ ta tb
  have read1t := fun t => E.rowStringVec_read divides twoPower 1 ⟨x, hx⟩ t
  have read1 := E.rowStringVec_read divides twoPower 1 ⟨x, hx⟩ tb
  have readN := E.rowStringVec_read divides twoPower (n + 1) ⟨x, hx⟩ ta
  simp only at contract read1t read1 readN ⊢
  rw [map_sumOver, sumOver_eq_sum_wordAssign, map_mul, read1, readN]
  simp only [map_mul, hidx, read1t]
  rw [show (∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
      E.K.complexEmbedding ((E.rowZeroJunctionPacket divides twoPower n).stateEntry
        (E.rowZeroJunctionStateAt divides twoPower leftFine leftCoarse hph hL hR n hn)
        (WordAssign.toList _ ((assignAppend _ _).symm
          (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
        (G ^ (1 + 1) * E.rowStringCostate divides twoPower ⟨x, hx⟩ 1 t)) =
      G ^ (1 + 1) * ∑ t : WordAssign E.dim (rowStringWord D DL DR C divides twoPower 1),
        E.K.complexEmbedding ((E.rowZeroJunctionPacket divides twoPower n).stateEntry
          (E.rowZeroJunctionStateAt divides twoPower leftFine leftCoarse hph hL hR n hn) (WordAssign.toList _
            ((assignAppend _ _).symm (t, (WordAssign.dualEquiv _).symm ((assignAppend _ _).symm (ta, tb)))))) *
          E.rowStringCostate divides twoPower ⟨x, hx⟩ 1 t by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring, contract]
  field_simp
  ring

end Law

/-- **The junction of the row strings of grade one, at `h` grades**: with `h ≥ 1`, `2 h` the phase period and the
orders of the palette dividing `2 h`, the junction at grade zero of degree one, its left carry of grade `h + 1` read as
the one of power one, takes the row string of degree one to the row strings of degrees one and `h`. -/
theorem row_grade_one_junction (h : ℕ) (hph : phasePeriod = 2 * h) (hpos : 1 ≤ h)
    (hL : D.residuePalette.leftOrder ∣ 2 * h) (hR : D.residuePalette.rightOrder ∣ 2 * h) :
    RowGradeOneJunction E divides twoPower h := by
  classical
  obtain ⟨leftFine⟩ := nonempty_leftCharts (C := C) 2
  have leftCoarse : (k : ℕ) → FieldReaderClassChart DR.control.conjugate (leftPowerRows D.presentation (2 * k)) q :=
    fun k => Classical.choice (nonempty_leftCharts (C := C) (2 * k))
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hn : (leftPower m + 1) % (m + 1) = 1 % (m + 1) := by
    rw [leftPower_eq, Nat.add_mod_left]
  obtain ⟨κ, hκ, law⟩ := rowZeroJunctionAt_fieldLaw E divides twoPower leftFine leftCoarse hph hL hR m hn
  refine ⟨_, E.rowZeroJunctionPacket divides twoPower m, _,
    E.rowZeroJunctionStateAt divides twoPower leftFine leftCoarse hph hL hR m hn, ?_, ?_, κ, hκ, law⟩
  · exact append_old E (E.rowStringWord_old divides twoPower 1)
      (dualWord_old E (E.rowJoinWord_old divides twoPower (m + 1)))
  · rw [WordNode.dualWord_append]

end SymPlGH.Decision.Even.Exist

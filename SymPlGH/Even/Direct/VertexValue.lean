module

public import SymPlGH.Even.Direct.ColumnFieldState

/-!
# The vertex state read through the decoder

Section 14 (`beta_v = a_(r,0)^* f = (I_(W_r) ⊗ k_f)(coev ⊗ f)`), Lemma 14.13 ( `k' = k_f S^*`, the
field state `J f`). Contracted with
the decoder `k'` of the column vertex over the input word `Z_in`, the compressed vertex state is the moment of the
vertex: at the colour `a` and the string assignment `t`, its payment times `√w √m (q √m √w / gauge) f(a)` times
`Σ_c J(a, c) u_c(t)`, `J` the class chart of the decoder carry and `u_c` the encoded class vectors of the string.

* `EvenTableLetters.vertex_decoderSum`: the contraction of the compressed vertex state with the decoder entry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The vertex state read through the decoder** (Lemma 14.13): summed against the decoder
entry over the assignments of `Z_in`, the compressed vertex state at the string assignment `t` and the colour `a` is
its
payment times `√w √m (q √m √w / gauge) f(a) Σ_c J(a, c) u_c(t)`. -/
theorem vertex_decoderSum (g : ℕ) {x : DL.Label}
    (fl : E.ColumnFieldLetter x (stringLabel C divides twoPower g).start)
    (mark : Fin D.presentation.rightFields.length)
    (grade : fieldDegree (stringLabel C divides twoPower g).start.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val % period ≡
        D.residuePalette.right_grade mark [MOD D.residuePalette.rightOrder])
    {mass : ℕ} (chart : FieldReaderClassChart conj (rightRequestedRows conj (D.presentation.rightFields.get mark)
      (stringLabel C divides twoPower g).start.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    [Fintype (FieldReaderClass (rightRequestedRows conj (D.presentation.rightFields.get mark)
      (stringLabel C divides twoPower g).start.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val))]
    (positive : 0 < mass)
    (contained : L.carriedAtomProbeChart x.selected.representative DL.root *
        (L.carriedAtomProbeChart x.selected.representative DL.root)ᴴ *
          fieldRangeInclusion embed (rightRequestedRows conj (D.presentation.rightFields.get mark)
            (stringLabel C divides twoPower g).start.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val)
            mass =
        fieldRangeInclusion embed (rightRequestedRows conj (D.presentation.rightFields.get mark)
          (stringLabel C divides twoPower g).start.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass)
    (tE : WordAssign E.dim (paddedWord D DL DR C (stringLabel C divides twoPower g))) (a : Fin q) :
    ∑ tZ : WordAssign E.dim [(tableLetterIndex D DL DR (.inl (.inl (columnCarry C.large
        (stringLabel C divides twoPower g).mate.power (stringLabel C divides twoPower g).start
        (stringLabel C divides twoPower g).mate.property))), false), (tableLetterIndex D DL DR fl.key, false)],
      E.K.complexEmbedding ((E.vertexPacket divides twoPower g fl).stateEntry
          (E.vertexState divides twoPower g fl (E.columnFieldState (stringLabel C divides twoPower g).start fl mark
              grade
            chart positive contained))
          (WordAssign.toList _ ((assignAppend _ _).symm (tE, tZ)))) *
        E.K.complexEmbedding ((E.columnDatum (stringLabel C divides twoPower g).mate.power
          (stringLabel C divides twoPower g).start (stringLabel C divides twoPower g).mate.property fl chart positive
            contained).entry ((WordAssign.toList _ tZ).reverse ++ [a.val])) =
      (NativePacketCut.empty D.residuePalette embed).multiplier (E.vertexPacket divides twoPower g fl).packet.cut
          (E.vertexState divides twoPower g fl (E.columnFieldState (stringLabel C divides twoPower g).start fl mark
              grade
            chart positive contained)).scale *
        ((Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ) *
          (columnFieldScale q mass chart.width / (fl.packet.cut.gauge : ℂ))) *
        embed (D.presentation.rightFields.get mark a) *
        ∑ c : Fine, (D.rightCarryChartForControl (half := (stringLabel C divides twoPower g).mate.power.val) DR.control
          C.positive C.hadamard C.fine (C.coarse (stringLabel C divides twoPower g).mate.power)).carryChart a c *
          E.classCoord divides twoPower g c tE := by
  let dd := E.columnDatum (stringLabel C divides twoPower g).mate.power (stringLabel C divides twoPower g).start
    (stringLabel C divides twoPower g).mate.property fl chart positive contained
  let st := E.vertexState divides twoPower g fl (E.columnFieldState (stringLabel C divides twoPower g).start fl mark
    grade chart positive contained)
  let mult := (NativePacketCut.empty D.residuePalette embed).multiplier
      (E.vertexPacket divides twoPower g fl).packet.cut
    st.scale
  let fv := fun z => (columnFieldScale q mass chart.width / (fl.packet.cut.gauge : ℂ)) *
    columnFieldVector x (D.presentation.rightFields.get mark) (stringLabel C divides twoPower g).start.val
      (nativeSourceOne (phasePeriod := phasePeriod) C.large).val chart z
  let φ : dd.packet.Index → ℂ := fun w => E.classCoord divides twoPower g w.1 tE * fv w.2
  have hA : ∀ tZ, E.K.complexEmbedding ((E.vertexPacket divides twoPower g fl).stateEntry st
      (WordAssign.toList _ ((assignAppend _ _).symm (tE, tZ)))) = mult * (dd.packet.coord *ᵥ φ) tZ := by
    intro tZ
    refine (WordChain.stateEntry_read (E.vertexPacket divides twoPower g fl) st
      ((assignAppend _ _).symm (tE, tZ))).trans ?_
    congr 1
    change ∑ y : (E.paddedChain (stringLabel C divides twoPower g)).Index × dd.packet.Index,
      ((E.paddedChain (stringLabel C divides twoPower g)).coord ⊗ₖ dd.packet.coord)
        ((assignAppend _ _) ((assignAppend _ _).symm (tE, tZ))) y * E.vertexVector divides twoPower g fv y = _
    simp only [Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, vertexVector,
      Matrix.mulVec, dotProduct, φ, classCoord, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hB : ∀ tZ, E.K.complexEmbedding (dd.entry ((WordAssign.toList _ tZ).reverse ++ [a.val])) =
      (dd.decoder a ᵥ* dd.packet.coordᴴ) tZ := fun tZ => dd.read tZ a
  refine (Finset.sum_congr rfl fun tZ _ => congrArg₂ (· * ·) (hA tZ) (hB tZ)).trans ?_
  have iso : dd.packet.coordᴴ * dd.packet.coord = 1 := (dd.packet.transport true).iso
  have dotEq : ∑ tZ, mult * (dd.packet.coord *ᵥ φ) tZ * (dd.decoder a ᵥ* dd.packet.coordᴴ) tZ =
      mult * (dd.decoder a ⬝ᵥ φ) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have swap : ∑ tZ, (dd.packet.coord *ᵥ φ) tZ * (dd.decoder a ᵥ* dd.packet.coordᴴ) tZ =
        (dd.decoder a ᵥ* dd.packet.coordᴴ) ⬝ᵥ (dd.packet.coord *ᵥ φ) := by
      rw [dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [swap, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, iso, Matrix.vecMul_one]
  rw [dotEq]
  let bank := L.carriedAtomProbeChart x.selected.representative DL.root
  let V := fieldRangeInclusion embed (rightRequestedRows conj (D.presentation.rightFields.get mark)
    (stringLabel C divides twoPower g).start.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val) mass
  let Kf := fieldClassInclusion chart embed
  let occ := rightFieldOccupiedVector conj (D.presentation.rightFields.get mark)
    (stringLabel C divides twoPower g).start.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val chart
  let κ := columnFieldScale q mass chart.width / (fl.packet.cut.gauge : ℂ)
  have envIso : (bankᴴ * V)ᴴ * (bankᴴ * V) = 1 := by
    have contained' : bank * bankᴴ * V = V := contained
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc bank,
      contained', fieldRangeInclusion_isometry chart embed positive DR.control.compatible]
  have gRead : (Kf * (bankᴴ * V)ᴴ) *ᵥ fv = fun j => κ * embed (D.presentation.rightFields.get mark j) := by
    have hfv : fv = κ • ((bankᴴ * V) *ᵥ occ) := rfl
    rw [hfv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, envIso, Matrix.mul_one,
      fieldClassInclusion_mulVec_rightField conj (D.presentation.rightFields.get mark)
        (stringLabel C divides twoPower g).start.val (nativeSourceOne (phasePeriod := phasePeriod) C.large).val chart
        DR.control.compatible (C.source DL.control (stringLabel C divides twoPower g).start).hadamard
        (C.source DL.control (nativeSourceOne C.large)).hadamard]
    rfl
  have hG := congrFun gRead a
  simp only [Matrix.mulVec, dotProduct] at hG
  change mult * ∑ w : Fine × Fin L.split.blockCount, fieldPacketDecoder
      (D.rightCarryChartForControl (half := (stringLabel C divides twoPower g).mate.power.val) DR.control C.positive
        C.hadamard C.fine (C.coarse (stringLabel C divides twoPower g).mate.power)).carryChart
      (Kf * (bankᴴ * V)ᴴ) ((Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ)) a w * φ w = _
  simp only [Fintype.sum_prod_type, fieldPacketDecoder_entry, φ]
  have inner : ∀ c : Fine, ∑ z : Fin L.split.blockCount,
      (Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ) *
        (D.rightCarryChartForControl (half := (stringLabel C divides twoPower g).mate.power.val) DR.control
          C.positive C.hadamard C.fine (C.coarse (stringLabel C divides twoPower g).mate.power)).carryChart a c *
        (Kf * (bankᴴ * V)ᴴ) a z * (E.classCoord divides twoPower g c tE * fv z) =
      (Real.sqrt (chart.width : ℝ) : ℂ) * (Real.sqrt (mass : ℝ) : ℂ) *
        (D.rightCarryChartForControl (half := (stringLabel C divides twoPower g).mate.power.val) DR.control
          C.positive C.hadamard C.fine (C.coarse (stringLabel C divides twoPower g).mate.power)).carryChart a c *
        E.classCoord divides twoPower g c tE * (κ * embed (D.presentation.rightFields.get mark a)) := by
    intro c
    rw [← hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [Finset.sum_congr rfl fun c _ => inner c, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end EvenTableLetters

end SymPlGH.Record.Direct

module

public import SymPlGH.Paper.Section14WireSystemPassages
public import SymPlGH.Paper.Section14StepsBaseVectorMapWire
public import SymPlGH.Paper.Section14StepsDisplacementWiresProj
public import SymPlGH.Paper.Section14StepsEntranceRealisable
public import SymPlGH.Paper.Section14StepsChannelWire
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle

/-!
# The base-vector form on charged strings (Lemma 14.20)

At the colour wire `V` of a side, let the colour pass a charged wire `𝕐` by a realisable passage `f` with the blocks
`P_{zx}`, and let `ψ` be a realisable vector on `𝕐`. The map `B = passCap f ψ`, `Z ↦ ∑ Z(x, z) P_{zx} ψ`, from the
matrices of `V` to `𝕐` is realisable up to a nonzero factor (`passCap_scaledC`); `B^* B` is the Choi matrix of the
adjoint matrices `K_μ^*` of `ψ`, so that the channel of these matrices is realisable on the matrices of `V`
(`sop_of_choi`), with the currents of `𝕐` cancelling.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsEntranceBoxes
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The pass-cap map is realisable up to a nonzero factor**: the vector `ψ` inserted after the colour wire, the
passage through `𝕐`, and the outgoing colour leg bent back by the cap of the colour wire. -/
theorem passCap_scaledC (c : CheckerboardEncoderControl D.residuePalette side colour
      D.presentation.field.complexEmbedding) [Nonempty (Fin q)]
    (Wy : ChargedWire D Y) {f : Matrix (Y × Fin q) (Fin q × Y) ℂ}
    (hf : RealisablePassageC (controlCWire D c) Wy f) {ψ : Y → ℂ} (hψ : RealisableVector Wy ψ) :
    ∃ e : ℂ, e ≠ 0 ∧ RealisableC (prodC (controlCWire D c) (controlCWire D c).dual) Wy
      (e • StepsBaseVectorMap.passCap f ψ) := by
  obtain ⟨e, he, hψ'⟩ := hψ
  set Vc := controlCWire D c
  have I1 : RealisableC Vc (prodC Vc Wy)
      (Matrix.of fun (o : Fin q × Y) (x : Fin q) => if o.1 = x then e * ψ o.2 else 0) :=
    StepsWeightChannel.insertRight_current Vc.unit (ψ := fun μ => e * ψ μ) hψ'
  have P1 := RealisableC.prod I1 (realisableC_id Vc.dual)
  have hf' : RealisableC (prodC Vc Wy) (prodC Wy Vc) f := hf
  have P2 := RealisableC.prod hf' (realisableC_id Vc.dual)
  have A1 := realisableC_assocR Wy Vc Vc.dual
  have I2 : RealisableC Wy (prodC Wy (prodC Vc Vc.dual))
      (Matrix.of fun (o : Y × (Fin q × Fin q)) (μ : Y) => if o.1 = μ then coordinateCupColumn o.2 () else 0) :=
    StepsWeightChannel.insertRight_current Wy.unit (ψ := fun p => coordinateCupColumn p ()) Vc.cupS_holds
  have Cap := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible I2
  have T := RealisableC.comp (RealisableC.comp (RealisableC.comp P1 P2) A1) Cap
  refine ⟨e, he, ?_⟩
  convert T using 1
  ext μ ⟨x, z⟩
  simp only [StepsBaseVectorMap.passCap, passageBlock, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, conjTranspose_apply, perm,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, coordinateCupColumn, mulVec, dotProduct, id]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## From the Choi matrix to the map on the matrices -/

section Choi

variable (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

theorem matricesC_cur : (prodC (controlCWire D c) (controlCWire D c).dual).cur = 0 := by
  change Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent)
    (fun i : Fin 1 => -(0 : Fin 1 → D.residuePalette.PortCurrent) i.rev) = 0
  simp only [Pi.zero_apply, neg_zero]
  exact StepsWeightWireKap.appendZero

/-- **The entrywise conjugate of a realisable map on the matrices of a colour wire is realisable.** -/
theorem conj_matricesC {T : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (h : RealisableC (prodC (controlCWire D c) (controlCWire D c).dual)
      (prodC (controlCWire D c) (controlCWire D c).dual) T) :
    RealisableC (prodC (controlCWire D c) (controlCWire D c).dual)
      (prodC (controlCWire D c) (controlCWire D c).dual) (T.map (starRingEnd ℂ)) := by
  unfold RealisableC at h ⊢
  rw [matricesC_cur] at h ⊢
  have k := D.residuePalette.currentCodeMapBank_conjugate c.mirror c.conjugate c.compatible c.edge c.left c.right h
  have hr : (prodC (controlCWire D c) (controlCWire D c).dual).chart.map (starRingEnd ℂ) =
      (prodC (controlCWire D c) (controlCWire D c).dual).chart :=
    StepsDisplacementWiresProj.matricesChart_real D c
  rw [hr, neg_zero] at k
  exact k

/-- The bank of the matrices of a colour wire, in the order `V ⊗ V`. -/
theorem matricesC_iff {T : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ} :
    RealisableC (prodC (controlCWire D c) (controlCWire D c).dual)
      (prodC (controlCWire D c) (controlCWire D c).dual) T ↔
    RealisableC (prodC (controlCWire D c).dual (controlCWire D c))
      (prodC (controlCWire D c).dual (controlCWire D c)) T := by
  obtain ⟨sw, sc, sh⟩ := controlCWire_self D c
  unfold RealisableC
  change T ∈ D.residuePalette.currentCodeMapBank (Fin.append (controlCWire D c).word ((controlCWire D c).word ∘ Fin.rev))
      (Fin.append (controlCWire D c).word ((controlCWire D c).word ∘ Fin.rev))
      (Fin.append (controlCWire D c).cur (controlCWire D c).dualCur)
      (Fin.append (controlCWire D c).cur (controlCWire D c).dualCur)
      (orderedProductChart (controlCWire D c).chart (reverseDualProbeChart (controlCWire D c).chart))
      (orderedProductChart (controlCWire D c).chart (reverseDualProbeChart (controlCWire D c).chart)) ↔
    T ∈ D.residuePalette.currentCodeMapBank (Fin.append ((controlCWire D c).word ∘ Fin.rev) (controlCWire D c).word)
      (Fin.append ((controlCWire D c).word ∘ Fin.rev) (controlCWire D c).word)
      (Fin.append (controlCWire D c).dualCur (controlCWire D c).cur)
      (Fin.append (controlCWire D c).dualCur (controlCWire D c).cur)
      (orderedProductChart (reverseDualProbeChart (controlCWire D c).chart) (controlCWire D c).chart)
      (orderedProductChart (reverseDualProbeChart (controlCWire D c).chart) (controlCWire D c).chart)
  rw [sw, sc, sh]

/-- **The turned tensor** `T ↦ (p, q) ↦ T((q₁, p₁), (q₂, p₂))` of a realisable map on the matrices of a colour wire
is realisable. -/
theorem turn_matricesC [Nonempty (Fin q)] {T : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (h : RealisableC (prodC (controlCWire D c) (controlCWire D c).dual)
      (prodC (controlCWire D c) (controlCWire D c).dual) T) :
    RealisableC (prodC (controlCWire D c) (controlCWire D c).dual)
      (prodC (controlCWire D c) (controlCWire D c).dual)
      (Matrix.of fun (p p' : Fin q × Fin q) => T (p'.1, p.1) (p'.2, p.2)) :=
  (matricesC_iff c).mpr (StepsDisplacementWiresProj.turned_realisableC c (controlCWire D c) h)

/-- **A map whose Choi matrix is realisable up to a nonzero factor is realisable on the matrices** of the colour
wire: the Choi matrix conjugated is the map with two legs turned, and three more turns bring it back. -/
theorem sop_of_choi [Nonempty (Fin q)] {L : Type} [Fintype L] [DecidableEq L] {H : L → Matrix (Fin q) (Fin q) ℂ}
    {e : ℂ} (he : e ≠ 0)
    (h : RealisableC (prodC (controlCWire D c) (controlCWire D c).dual)
      (prodC (controlCWire D c) (controlCWire D c).dual) (e • StepsChannelBridge.choi H)) :
    RealisableOnMatrices (controlWire D c) (StepsChannel.sop H) := by
  have h1 := turn_matricesC c (turn_matricesC c (turn_matricesC c (conj_matricesC c h)))
  have e1 : (Matrix.of fun (p p' : Fin q × Fin q) =>
      (Matrix.of fun (p p' : Fin q × Fin q) =>
        (Matrix.of fun (p p' : Fin q × Fin q) =>
          ((e • StepsChannelBridge.choi H).map (starRingEnd ℂ)) (p'.1, p.1) (p'.2, p.2)) (p'.1, p.1) (p'.2, p.2))
        (p'.1, p.1) (p'.2, p.2)) = star e • StepsChannel.sop H := by
    ext ⟨a, b⟩ ⟨x, y⟩
    simp only [Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, StepsChannelBridge.choi,
      StepsChannel.sop, map_mul, map_sum]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [← Complex.star_def, star_star]
    ring
  rw [e1] at h1
  unfold RealisableC at h1
  rw [matricesC_cur] at h1
  have h2 := neutralBank_of_currentBank h1
  have h3 := D.neutralCodeMapBank_smul h2 _ (inv_ne_zero (star_ne_zero.mpr he))
  rw [smul_smul, inv_mul_cancel₀ (star_ne_zero.mpr he), one_smul] at h3
  exact h3

end Choi

/-! ## The matrices of a realisable vector on a charged wire (Lemma 14.17 (d)) -/

section Vector

open SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsChannelBridge SymPlGH.Paper.StepsCommutant
  SymPlGH.Paper.StepsDisplacement
open scoped ComplexConjugate ComplexOrder

theorem passCap_adj_mul (f : Matrix (Y × Fin q) (Fin q × Y) ℂ) (ψ : Y → ℂ) :
    (StepsBaseVectorMap.passCap f ψ)ᴴ * StepsBaseVectorMap.passCap f ψ =
      choi (fun μ => (vecMatrices (passageBlock f) ψ μ)ᴴ) := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, StepsBaseVectorMap.passCap, Matrix.of_apply, choi,
    vecMatrices, star_star]

/-- The passage with transposed blocks read backwards: `Q_{zx} = P_{xz}ᵀ`. -/
def backPass (P : Fin q → Fin q → Matrix Y Y ℂ) : Fin q → Fin q → Matrix Y Y ℂ := fun z x => (P x z)ᵀ

theorem backPass_blocks {P : Fin q → Fin q → Matrix Y Y ℂ} (h : PassageBlocks P) : PassageBlocks (backPass P) where
  herm z x := by
    have e := h.herm x z
    ext a b
    have := congrFun (congrFun e a) b
    simp only [backPass, conjTranspose_apply, transpose_apply] at this ⊢
    rw [← this, star_star]
  idem z x := by rw [backPass, ← transpose_mul, h.idem]
  row z := by simp only [backPass]; rw [← transpose_sum, h.col, transpose_one]
  col x := by simp only [backPass]; rw [← transpose_sum, h.row, transpose_one]

theorem vecMatrices_backPass {P : Fin q → Fin q → Matrix Y Y ℂ} (h : PassageBlocks P) (ψ : Y → ℂ) (μ : Y) :
    vecMatrices (backPass P) (fun ν => star (ψ ν)) μ = (vecMatrices P ψ μ)ᴴ := by
  ext z x
  simp only [vecMatrices, backPass, Matrix.of_apply, conjTranspose_apply, mulVec, dotProduct, transpose_apply,
    star_sum, star_mul']
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e := congrFun (congrFun (h.herm x z) ν) μ
  rw [conjTranspose_apply] at e
  rw [← e]

variable (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  {period : ℕ} (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
  {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d)

theorem choi_smul_family {L : Type} [Fintype L] (k : ℂ) (F : L → Matrix (Fin q) (Fin q) ℂ) :
    choi (fun l => k • F l) = (k * star k) • choi F := by
  ext a b
  simp only [choi, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The channel of the adjoint matrices of a realisable vector on a charged wire is read on the matrices**:
`Φ(X) = ‖ψ‖⁻² ∑_μ K_μ^* X K_μ`, with `K_μ(z, x) = ⟨μ, P_{zx} ψ⟩`. -/
theorem isMatrixChannel_backVec [Nonempty (Fin q)] (Wy : ChargedWire D Y) {f : Matrix (Y × Fin q) (Fin q × Y) ℂ}
    (hf : RealisablePassageC (controlCWire D c) Wy f) (blocks : PassageBlocks (passageBlock f)) {ψ : Y → ℂ}
    (hψ0 : ψ ≠ 0) (hψ : RealisableVector Wy ψ) :
    IsMatrixChannel D (controlWire D c) (vecChannel (backPass (passageBlock f)) (fun ν => star (ψ ν))) := by
  have hQ := backPass_blocks blocks
  have hv0 : (fun ν => star (ψ ν)) ≠ 0 := fun h0 => hψ0 (funext fun ν => by
    have := congrFun h0 ν; simpa using this)
  refine ⟨?_, vecChannel_unital hQ hv0, vecChannel_tp hQ hv0, vecChannel_ones hQ hv0⟩
  obtain ⟨e, he, hB⟩ := passCap_scaledC c Wy hf hψ
  have hBa := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible hB
  have hBB := RealisableC.comp hB hBa
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, passCap_adj_mul] at hBB
  set k : ℂ := (((Real.sqrt (nsqR (fun ν => star (ψ ν))))⁻¹ : ℝ) : ℂ)
  have hk : k ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.mpr (nsqR_pos hv0)).ne'
  have hch : choi (vecChannel (backPass (passageBlock f)) (fun ν => star (ψ ν))) =
      (k * star k) • choi (fun μ => (vecMatrices (passageBlock f) ψ μ)ᴴ) := by
    rw [← choi_smul_family]
    congr 1
    funext μ
    rw [vecChannel, vecMatrices_backPass blocks]
  have hkk : k * star k ≠ 0 := mul_ne_zero hk (star_ne_zero.mpr hk)
  have hee : star e * e ≠ 0 := mul_ne_zero (star_ne_zero.mpr he) he
  refine sop_of_choi c (e := star e * e * (k * star k)⁻¹) (mul_ne_zero hee (inv_ne_zero hkk)) ?_
  rw [hch, smul_smul, mul_assoc, inv_mul_cancel₀ hkk, mul_one]
  exact hBB

include periodPositive torsion in
/-- **Lemma 14.17 (d) on a charged wire, at the level of matrices**: for a realisable nonzero vector `ψ` on a wire
that the colour of the side passes by a realisable passage, the adjoint matrices `K_μ^*` of `ψ` lie in one
displacement wire `𝕄 = W 𝒜`, whose channel `W E_g` is read on the matrices of the colour wire. -/
theorem exists_wire_of_vectorC [Nonempty (Fin q)] (finite : FiniteAt D (controlWire D c).matricesWord)
    (least : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D c) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
    (hE : IsMatrixChannel D (controlWire D c) A.E) (Wy : ChargedWire D Y) {f : Matrix (Y × Fin q) (Fin q × Y) ℂ}
    (hf : RealisablePassageC (controlCWire D c) Wy f) (blocks : PassageBlocks (passageBlock f)) {ψ : Y → ℂ}
    (hψ0 : ψ ≠ 0) (hψ : RealisableVector Wy ψ) :
    ∃ M : DisplacementWire A, RealisableOnMatrices (controlWire D c) (sop (fun g => M.W * A.E g)) ∧
      ∀ μ, (vecMatrices (passageBlock f) ψ μ)ᴴ ∈ Submodule.span ℂ (Set.range (basis M)) := by
  set Q := backPass (passageBlock f)
  set v : Y → ℂ := fun ν => star (ψ ν)
  have tb := backPass_blocks blocks
  have hv0 : v ≠ 0 := fun h0 => hψ0 (funext fun ν => by have := congrFun h0 ν; simpa [v] using this)
  have hG := isMatrixChannel_backVec c Wy hf blocks hψ0 hψ
  set k : ℂ := (((Real.sqrt (nsqR v))⁻¹ : ℝ) : ℂ) with hk
  have kk : conj k = k := Complex.conj_ofReal _
  have k2 : k * k = (nsq v)⁻¹ := by
    rw [hk, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (nsqR_nonneg v), nsq_eq, Complex.ofReal_inv]
  have k0 : k ≠ 0 := by
    rw [hk, Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.mpr (nsqR_pos hv0)).ne'
  set w : Y → ℂ := fun μ => k * v μ
  have hv' : ∀ μ, (vecChannel Q v μ)ᴴ *ᵥ (fun _ => (1 : ℂ)) = conj (w μ) • fun _ => (1 : ℂ) := fun μ => by
    rw [vecChannel, conjTranspose_smul, smul_mulVec, vecMatrices_adj_mulVec_one tb]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, w, map_mul, mul_one]
    rw [show star k = conj k from rfl, kk]; rfl
  have hcrit : critMat (vecChannel Q v) w = criterionMatrix Q v := by
    simp only [critMat, vecChannel, criterionMatrix, w, map_mul, kk, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← k2]; congr 1; rw [show star (v μ) = conj (v μ) from rfl]; ring
  obtain ⟨M, hform, -, hmem⟩ := exists_displacementWire A (vecChannel Q v) hG.tp hG.unital
    (hG.finitePowerRays_psi period periodPositive torsion finite) hG.ones (least _ _ hG)
    (least _ _ ((hG.comp hE).adj period periodPositive torsion)) w hv'
    (fun x z => by rw [hcrit]; exact criterionMatrix_nonneg tb v x z)
    (fun x z h μ => by
      rw [hcrit] at h
      have := vecMatrices_eq_zero_of_criterion tb hv0 h μ
      simp only [vecChannel, Matrix.smul_apply, smul_eq_mul]
      rw [this, mul_zero])
  refine ⟨M, ?_, fun μ => ?_⟩
  · have e := kraus_compFamily_eq A (vecChannel Q v) _ hform
    rw [← sop_eq_of_kraus e]
    exact (hG.comp hE).real
  · have e : (vecMatrices (passageBlock f) ψ μ)ᴴ = k⁻¹ • vecChannel Q v μ := by
      rw [vecChannel, smul_smul, inv_mul_cancel₀ k0, one_smul, vecMatrices_backPass blocks]
    rw [e, ← SymPlGH.Paper.StepsWeight.span_WE_eq M]
    exact Submodule.smul_mem _ _ (hmem μ)

end Vector

end SymPlGH.Paper.StepsSystemBV

module

public import SymPlGH.Paper.Section14StepsChargedChannel
public import SymPlGH.Paper.Section14StepsFiveWireSourceCrossing

/-!
# The passage of the other colour through the wire of a weight (Section 14.6, Lemma 14.17 (f), Lemma 14.18)

The displacement wire `𝕄 = W 𝒜` of a weight is read off the channel `Γ ∘ ℰ` of the weight composed with the least
expectation of the side, whose Stinespring isometry carries the current of the weight on its auxiliary wire.

* `crossing_currentBank` : the crossing of `C^{∘a}` at the currents `0`.
* `stineW_realisableC` : the Stinespring isometry of the weight on the charged frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsWeightWireKap

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsWireSystem
  SymPlGH.Paper.StepsWeightChannel SymPlGH.Paper.StepsChargedChannel FieldReaderCycle
open scoped Kronecker ComplexConjugate


section Generic

variable {l r : ℕ} {P' : Presentation l r} {R' : ResiduePalette P'} {D' : FramedProductData P' R'}

/-- **Any realisable map is, up to a nonzero factor, realisable at the currents `0`**: its reading at a pair of
pins with a nonzero entry normalises the scale into the coefficient field. -/
theorem rescale_current {a b : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {u : Fin a → Bool} {v : Fin b → Bool}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ} {T : Matrix Y X ℂ}
    (h : T ∈ D'.neutralCodeMapBank u v A B) (p₀ : Fin b → Fin l ⊕ Fin r) (x₀ : Fin a → Fin l ⊕ Fin r)
    (hne : (B * T * Aᴴ) p₀ x₀ ≠ 0) :
    ((B * T * Aᴴ) p₀ x₀)⁻¹ • T ∈ D'.residuePalette.currentCodeMapBank u v 0 0 A B := by
  have hs := D'.neutralCodeMapBank_smul h _ (inv_ne_zero hne)
  refine current_of_neutral hs p₀ (fun _ : Unit => x₀) ?_
  rw [Fintype.sum_unique, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne]

theorem sop_smul_of_kraus {ι M N : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [Fintype N] [DecidableEq M]
    [DecidableEq N]
    {H : M → Matrix ι ι ℂ} {G : N → Matrix ι ι ℂ} (c : ℂ) (h : ∀ X, kraus H X = c • kraus G X) :
    sop H = c • sop G := by
  refine matrix_ext_vecE fun X => ?_
  rw [sop_mulVec, Matrix.smul_mulVec, sop_mulVec, h]
  rfl

theorem exists_nonzero_reading {a b : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ} {T : Matrix Y X ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hT : T ≠ 0) : ∃ p x, (B * T * Aᴴ) p x ≠ 0 := by
  by_contra h
  push_neg at h
  apply hT
  have e : B * T * Aᴴ = 0 := by ext p x; exact h p x
  calc T = Bᴴ * (B * T * Aᴴ) * A := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hA, Matrix.mul_one, ← Matrix.mul_assoc, hB, Matrix.one_mul]
    _ = 0 := by rw [e]; simp

theorem kraus_prod {ι M N : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [Fintype N]
    (G₁ : M → Matrix ι ι ℂ) (G₂ : N → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    kraus (fun p : M × N => G₁ p.1 * G₂ p.2) X = kraus G₁ (kraus G₂ X) := by
  simp only [kraus, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

theorem kraus_smul_family {ι M : Type} [Fintype ι] [DecidableEq ι] [Fintype M] (c : ℂ)
    (G : M → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : kraus (fun m => c • G m) X = (c * star c) • kraus G X := by
  simp only [kraus, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring_nf

theorem appendZero {m n : ℕ} {Z : Type} [Zero Z] : Fin.append (0 : Fin m → Z) (0 : Fin n → Z) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

end Generic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "pinL" => singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q)
local notation "pinR" => singleHostNumbering (FieldReaderCycle.rightCarryColour q q)
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "C" => blockMatrix D

/-- **The crossing of `C^{∘a}` is realisable at the currents `0`.** -/
theorem crossing_currentBank (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : (blockMatrix D).IsHadamard) {a : ℤ} (ha : a.natAbs.Coprime phasePeriod) :
    crossing (blockMatrix D) a ∈ D.residuePalette.currentCodeMapBank (Fin.append (one[true]) (one[false]))
      (Fin.append (one[false]) (one[true])) 0 0
      (orderedProductChart (physicalPinChart pinR) (physicalPinChart pinL))
      (orderedProductChart (physicalPinChart pinL) (physicalPinChart pinR)) := by
  obtain ⟨u, hu⟩ := exists_sourceUnit D periodPositive dvd torsion ha
  let src := placedNativeSourceUnit lc positive phasePositive leftDivides rightDivides torsion phaseTorsion
    hadamard u
  have hm : src.matrix = StepsRuns.pw (blockMatrix D) a := hu
  rw [crossing_eq, ← hm]
  exact ⟨src.placed, (src.scale : D.presentation.field.K), src.scale.ne_zero, src.read⟩

/-- **The channel of a normal form composed with the least expectation**: if `Φ = ∑_k W E'_k (·) E'_k W^*`, then
`Φ ∘ ℰ = ∑_g W E_g (·) E_g W^*`. -/
theorem kraus_normal_comp_E {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]
    (A : StepsDisplacement.SideAlgebra ι r d) (B : Set (Matrix ι ι ℂ)) (W : Matrix ι ι ℂ) {L : Type} [Fintype L]
    {G : L → Matrix ι ι ℂ}
    (hform : ∀ X, kraus G X = ∑ k : StepsCommutant.Cls A B, W * StepsCommutant.Ep A B k * X *
      StepsCommutant.Ep A B k * Wᴴ) (X : Matrix ι ι ℂ) :
    kraus G (kraus A.E X) = kraus (fun g => W * A.E g) X := by
  rw [hform]
  simp only [kraus, conjTranspose_mul, StepsCommutant.E_herm, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e : ∀ k, W * StepsCommutant.Ep A B k * (A.E g * X * A.E g) * StepsCommutant.Ep A B k * Wᴴ =
      if (Quotient.mk _ g : StepsCommutant.Cls A B) = k then W * A.E g * X * (A.E g * Wᴴ) else 0 := by
    intro k
    rw [show W * StepsCommutant.Ep A B k * (A.E g * X * A.E g) * StepsCommutant.Ep A B k * Wᴴ =
      W * (StepsCommutant.Ep A B k * A.E g) * X * (A.E g * StepsCommutant.Ep A B k) * Wᴴ by
        simp only [Matrix.mul_assoc]]
    rw [StepsCommutant.Ep_mul_E, StepsCommutant.E_mul_Ep]
    split_ifs <;> simp [Matrix.mul_assoc]
  simp only [e]
  rw [Finset.sum_ite_eq]
  simp [Matrix.mul_assoc]

local notation "nn" => (Fintype.card (Fin q) : ℂ)

variable {period : ℕ} (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
  (had : (blockMatrix D).IsHadamard)

include periodPositive torsion had in
/-- **The charged Stinespring isometry of the wire of a weight**: for the displacement wire `𝕄 = W 𝒜` of a normal
form of the channel `Γ` of a weight, the channel `Γ ∘ ℰ`, whose map is a nonzero multiple of that of the family
`W E_g`, has a realisable Stinespring isometry with a charged auxiliary wire. -/
theorem weightWire_stinespring [Nonempty (Fin q)] (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {a b : ℤ} (hA : (StepsRuns.pw C a).IsHadamard) (hB : (StepsRuns.pw C b).IsHadamard) {f : Fin q → ℂ}
    (conjMarks : List (Fin D.presentation.rightFields.length))
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (hg : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))
    {r d : ℕ} [NeZero r] {A : StepsDisplacement.SideAlgebra (Fin q) r d}
    (hE : IsChannel D (controlWire D lc) A.E) (M : StepsDisplacement.DisplacementWire A) (Bs : Set (Matrix (Fin q) (Fin q) ℂ))
    (hform : ∀ X, kraus (StepsWeight.weightFamily (StepsRuns.pw C a) (StepsRuns.pw C b) f) X =
      ∑ k : StepsCommutant.Cls A Bs, M.W * StepsCommutant.Ep A Bs k * X * StepsCommutant.Ep A Bs k * M.Wᴴ)
    (hf : f ≠ 0) :
    ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (_ : Nonempty L) (K : ChargedWire D L)
      (H : L → Matrix (Fin q) (Fin q) ℂ) (c : ℂ), c ≠ 0 ∧
      RealisableC (controlWire D lc).toCharged (prodC (controlWire D lc).toCharged K) (stinespring H) ∧
      ∀ X, kraus H X = c • kraus (fun g => M.W * A.E g) X := by
  obtain ⟨ME, fME, dME, HE, KE, hSE, hkE⟩ := hE.aux
  have hT : stinespring HE ≠ 0 := by
    intro h0
    have e := hkE 1
    have z : ∀ k, HE k = 0 := fun k => by
      ext x z; have := congrFun (congrFun h0 (x, k)) z; simpa [stinespring] using this
    have e0 : kraus HE 1 = 0 := by simp [kraus, z]
    have e2 : kraus A.E 1 = 1 := by
      simp [kraus, StepsCommutant.E_herm, A.orth, A.sum_one]
    rw [e0, e2] at e
    exact zero_ne_one e
  obtain ⟨p0, x0, hne⟩ := exists_nonzero_reading (controlWire D lc).iso ((controlWire D lc).prodWire KE).iso hT
  have hE' := rescale_current hSE p0 x0 hne
  set c₁ := (((controlWire D lc).prodWire KE).chart * stinespring HE * (controlWire D lc).chartᴴ) p0 x0
  have hE2 : RealisableC (controlWire D lc).toCharged (prodC (controlWire D lc).toCharged KE.toCharged)
      (stinespring (fun k => c₁⁻¹ • HE k)) := by
    unfold RealisableC
    have e : stinespring (fun k => c₁⁻¹ • HE k) = c₁⁻¹ • stinespring HE := by ext; simp [stinespring]
    rw [e]
    have hz : Fin.append ((controlWire D lc).toCharged.cur) (KE.toCharged.cur) = 0 := appendZero
    show _ ∈ D.residuePalette.currentCodeMapBank _ _ (controlWire D lc).toCharged.cur
      (Fin.append (controlWire D lc).toCharged.cur KE.toCharged.cur) _ _
    rw [hz]
    exact hE'
  have hΓ : RealisableC (controlWire D lc).toCharged
      (prodC (controlWire D lc).toCharged (chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB))
      (stinespring (fun y => nn • StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f y)) := by
    have h := stineW_bank D periodPositive torsion had leftDivides rightDivides lc rc a b conjMarks hf' hg
    have e : stinespring (fun y => nn • StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f y) = stineW D a b f := by
      ext ⟨x, y⟩ z
      rw [stineW_eq]
      simp [stinespring]
    rw [e]
    exact h
  have hC := RealisableC.comp (RealisableC.comp hE2 (RealisableC.prod hΓ (realisableC_id KE.toCharged)))
    (realisableC_assocR _ _ KE.toCharged)
  have hk0 : ∃ k, HE k ≠ 0 := by
    by_contra h0
    push_neg at h0
    exact hT (by ext ⟨x, k⟩ z; simp [stinespring, h0 k])
  obtain ⟨k0, -⟩ := hk0
  refine ⟨Fin q × ME, inferInstance, inferInstance, ⟨(Classical.arbitrary (Fin q), k0)⟩,
    prodC (chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB) KE.toCharged,
    fun p => (nn • StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f p.1) * (c₁⁻¹ • HE p.2),
    (nn * star nn) * StepsWeight.nf f * (c₁⁻¹ * star c₁⁻¹), ?_, ?_, ?_⟩
  · have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn (star_ne_zero.mpr hn)) (StepsWeight.nf_ne_zero hf))
      (mul_ne_zero (inv_ne_zero hne) (star_ne_zero.mpr (inv_ne_zero hne)))
  · convert hC using 1
    ext ⟨x, y, k⟩ z
    simp only [stinespring, Matrix.of_apply, Matrix.mul_apply, perm, Matrix.submatrix_apply, Matrix.one_apply,
      Matrix.kronecker_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, id]
    simp [Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · intro X
    have hp := kraus_prod (fun y => nn • StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f y)
      (fun k => c₁⁻¹ • HE k) X
    rw [hp, kraus_smul_family, kraus_smul_family, kraus_smul, hkE]
    have hv : StepsWeight.Vm (StepsRuns.pw C a) (StepsRuns.pw C b) f =
        fun y => StepsWeight.snf f • StepsWeight.weightFamily (StepsRuns.pw C a) (StepsRuns.pw C b) f y := by
      funext y
      simp [StepsWeight.weightFamily, smul_smul, mul_inv_cancel₀ (StepsWeight.snf_ne_zero f hf)]
    rw [hv, kraus_smul_family, kraus_normal_comp_E A Bs M.W hform, smul_smul, smul_smul]
    congr 1
    rw [show star (StepsWeight.snf f) = StepsWeight.snf f from StepsWeight.conj_snf f, StepsWeight.snf_mul_snf]
    ring

theorem kraus_sandwich_smul {ι J L M Q : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype L] [Fintype M]
    [Fintype Q] (Aop Bop : J → Q → Matrix ι ι ℂ) {F : L → Matrix ι ι ℂ} {G : M → Matrix ι ι ℂ} (c : ℂ)
    (h : ∀ X, kraus F X = c • kraus G X) (X : Matrix ι ι ℂ) :
    kraus (fun p : J × L => ∑ m, Aop p.1 m * F p.2 * Bop p.1 m) X =
      c • kraus (fun p : J × M => ∑ m, Aop p.1 m * G p.2 * Bop p.1 m) X := by
  rw [StepsOtherPassageChannel.kraus_sandwich_eq, StepsOtherPassageChannel.kraus_sandwich_eq]
  simp only [h, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]

theorem matrices_cur_zero (V : FramedWire D (Fin q)) : V.toCharged.matrices.cur = 0 := by
  change Fin.append (0 : Fin V.len → D.residuePalette.PortCurrent)
    (fun i : Fin V.len => -(0 : Fin V.len → D.residuePalette.PortCurrent) i.rev) = 0
  simp only [Pi.zero_apply, neg_zero]
  exact appendZero

include periodPositive torsion had in
/-- **Lemma 14.17 (f), the channel `Ψ`, for a wire read off a channel with a charged auxiliary wire**: if the
map of `W E_g` is, up to a nonzero factor, that of a family with a realisable Stinespring isometry with a charged
auxiliary wire, then `n^{-1/2} κ_{ŷy}(W E_g)` is a channel on the left colour wire, read on its matrices. -/
theorem isMatrixChannel_kapFamilyW_of_charged (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    {u u' : ℤ} (hu : u.natAbs.Coprime phasePeriod) (hu' : u'.natAbs.Coprime phasePeriod)
    (hU : (StepsRuns.pw C u).IsHadamard) (hU' : (StepsRuns.pw C u').IsHadamard) {r d : ℕ} [NeZero r]
    {A : StepsDisplacement.SideAlgebra (Fin q) r d} (M : StepsDisplacement.DisplacementWire A) {L : Type} [Fintype L]
    [DecidableEq L] [Nonempty L] (K : ChargedWire D L) (H : L → Matrix (Fin q) (Fin q) ℂ) {c : ℂ} (hc : c ≠ 0)
    (hS : RealisableC (controlWire D lc).toCharged (prodC (controlWire D lc).toCharged K) (stinespring H))
    (hk : ∀ X, kraus H X = c • kraus (fun g => M.W * A.E g) X) :
    IsMatrixChannel D (controlWire D lc) (StepsOtherPassageChannel.kapFamilyW M C u u') := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have z2 : Fin.append ((controlWire D rc).toCharged.cur) ((controlWire D lc).toCharged.cur) = 0 := appendZero
  have z2' : Fin.append ((controlWire D lc).toCharged.cur) ((controlWire D rc).toCharged.cur) = 0 := appendZero
  have c1 : RealisableC (prodC (controlWire D rc).toCharged (controlWire D lc).toCharged)
      (prodC (controlWire D lc).toCharged (controlWire D rc).toCharged) (crossing C (-u')) := by
    unfold RealisableC
    show _ ∈ D.residuePalette.currentCodeMapBank _ _ (Fin.append ((controlWire D rc).toCharged.cur)
      ((controlWire D lc).toCharged.cur)) (Fin.append ((controlWire D lc).toCharged.cur)
      ((controlWire D rc).toCharged.cur)) _ _
    rw [z2, z2']
    exact crossing_currentBank D positive lc periodPositive phasePositive dvd leftDivides rightDivides torsion
      phaseTorsion had (by rwa [Int.natAbs_neg])
  have c2 : RealisableC (prodC (controlWire D rc).toCharged (controlWire D lc).toCharged)
      (prodC (controlWire D lc).toCharged (controlWire D rc).toCharged) (crossing C (-u)) := by
    unfold RealisableC
    show _ ∈ D.residuePalette.currentCodeMapBank _ _ (Fin.append ((controlWire D rc).toCharged.cur)
      ((controlWire D lc).toCharged.cur)) (Fin.append ((controlWire D lc).toCharged.cur)
      ((controlWire D rc).toCharged.cur)) _ _
    rw [z2, z2']
    exact crossing_currentBank D positive lc periodPositive phasePositive dvd leftDivides rightDivides torsion
      phaseTorsion had (by rwa [Int.natAbs_neg])
  have c1a := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible c1
  have T := stinespring_passage_bankC (controlWire D lc).toCharged (controlWire D rc).toCharged c1a c2 K hS
  have So := sop_realisableC lc _ _ _ T
  unfold RealisableC at So
  rw [matrices_cur_zero D] at So
  have Sn := neutralBank_of_currentBank So
  have hb2 : ∀ y y', passageBlock (crossing C (-u)) y y' = StepsOtherColour.Pp C u u y' y :=
    StepsOtherPassageRealisable.passageBlock_crossing_neg (StepsWeightRealisable.pw_neg D had u)
  have hb1 : ∀ yh y', (passageBlock (crossing C (-u')) yh y')ᴴ = StepsOtherColour.Pp C u' u' y' yh :=
    fun yh y' => by
      rw [StepsOtherPassageRealisable.passageBlock_crossing_neg (StepsWeightRealisable.pw_neg D had u'),
        StepsBaseVector.Pp_herm]
  have hkr : ∀ X, kraus (fun p : Fin q × (L × Fin q) => ∑ y', passageBlock (crossing C (-u)) p.1 y' * H p.2.1 *
      (passageBlock (crossing C (-u')) p.2.2 y')ᴴ) X =
      (c * (StepsDisplacement.sqd (Fintype.card (Fin q)) * StepsDisplacement.sqd (Fintype.card (Fin q)))) •
        kraus (StepsOtherPassageChannel.kapFamilyW M C u u') X := by
    intro X
    let e : ((Fin q) × (Fin q)) × L ≃ (Fin q) × (L × (Fin q)) :=
      ⟨fun p => (p.1.2, (p.2, p.1.1)), fun p => ((p.2.2, p.1), p.2.1), fun _ => rfl, fun _ => rfl⟩
    rw [← StepsOtherPassageRealisable.kraus_comp_equiv e]
    have h1 : (fun p : (Fin q) × (L × (Fin q)) => ∑ y', passageBlock (crossing C (-u)) p.1 y' *
        H p.2.1 * (passageBlock (crossing C (-u')) p.2.2 y')ᴴ) ∘ e =
        fun p => ∑ m, (1 • StepsOtherColour.Pp C u u m p.1.2) * H p.2 * StepsOtherColour.Pp C u' u' m p.1.1 := by
      funext p
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hb1, hb2, one_smul]
    rw [h1]
    rw [kraus_sandwich_smul (J := Fin q × Fin q) (Q := Fin q) (fun j m => 1 • StepsOtherColour.Pp C u u m j.2)
      (fun j m => StepsOtherColour.Pp C u' u' m j.1) c hk X]
    rw [← StepsOtherPassageRealisable.kraus_comp_equiv (Equiv.prodAssoc (Fin q) (Fin q) (Fin r))
      (StepsOtherPassageChannel.kapFamilyW M C u u')]
    have h2 : StepsOtherPassageChannel.kapFamilyW M C u u' ∘ Equiv.prodAssoc (Fin q) (Fin q) (Fin r) =
        fun p => (StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹ • StepsOtherColour.kap C u u' p.1.1 p.1.2 (M.W * A.E p.2) := rfl
    rw [h2, StepsOtherPassageRealisable.kap_sandwich C u u' _ (fun g => M.W * A.E g)]
    set sq := StepsDisplacement.sqd (Fintype.card (Fin q))
    have hsq : sq ≠ 0 := StepsOtherPassageChannel.sqd_ne_zero' Fintype.card_ne_zero
    have hfam : (fun p : (Fin q × Fin q) × Fin r => ∑ m, (sq⁻¹ • StepsOtherColour.Pp C u u m p.1.2) *
        (M.W * A.E p.2) * StepsOtherColour.Pp C u' u' m p.1.1) = fun p => sq⁻¹ • ∑ m,
          (1 • StepsOtherColour.Pp C u u m p.1.2) * (M.W * A.E p.2) * StepsOtherColour.Pp C u' u' m p.1.1 := by
      funext p; simp only [one_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [hfam, kraus_smul_family, smul_smul]
    congr 1
    rw [show star sq⁻¹ = sq⁻¹ by rw [star_inv₀]; exact congrArg _ StepsDisplacement.conj_sqd]
    field_simp
  have hsop := sop_smul_of_kraus _ hkr
  rw [hsop] at Sn
  have hc' : (c * (StepsDisplacement.sqd (Fintype.card (Fin q)) * StepsDisplacement.sqd (Fintype.card (Fin q)))) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero (StepsOtherPassageChannel.sqd_ne_zero' Fintype.card_ne_zero)
      (StepsOtherPassageChannel.sqd_ne_zero' Fintype.card_ne_zero))
  have Sn' := D.neutralCodeMapBank_smul Sn _ (inv_ne_zero hc')
  rw [smul_smul, inv_mul_cancel₀ hc', one_smul] at Sn'
  exact ⟨Sn', StepsOtherPassageChannel.kapFamilyW_unital M hU hU', StepsOtherPassageChannel.kapFamilyW_tp M hU hU',
    StepsOtherPassageChannel.kapFamilyW_ones M hU hU'⟩

include periodPositive torsion had in
/-- **Lemma 14.17 (f), for the wire of a weight**: at finite type at the four legs of the left colour wire, the
maps `κ^{(u,u')}_{ŷy}` carry the displacement wire `𝕄 = W 𝒜` of a normal form of the channel of a weight into
itself. -/
theorem kap_mem_weightWire (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (finite : FiniteAt D (controlWire D lc).matricesWord)
    {a b : ℤ} (hA : (StepsRuns.pw C a).IsHadamard) (hB : (StepsRuns.pw C b).IsHadamard) {f : Fin q → ℂ}
    (hf : f ≠ 0) (conjMarks : List (Fin D.presentation.rightFields.length))
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (hg : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))
    {r d : ℕ} [NeZero r] {A : StepsDisplacement.SideAlgebra (Fin q) r d}
    (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D lc) G → ∀ Y ∈ StepsCommutant.comm {X | StepsChannel.psi G X = X},
        ∃ cf, Y = StepsCommutant.comb A cf)
    (hE : IsChannel D (controlWire D lc) A.E) (M : StepsDisplacement.DisplacementWire A)
    (Bs : Set (Matrix (Fin q) (Fin q) ℂ))
    (hform : ∀ X, kraus (StepsWeight.weightFamily (StepsRuns.pw C a) (StepsRuns.pw C b) f) X =
      ∑ k : StepsCommutant.Cls A Bs, M.W * StepsCommutant.Ep A Bs k * X * StepsCommutant.Ep A Bs k * M.Wᴴ)
    {u u' : ℤ} (hu : u.natAbs.Coprime phasePeriod) (hu' : u'.natAbs.Coprime phasePeriod)
    (hU : (StepsRuns.pw C u).IsHadamard) (hU' : (StepsRuns.pw C u').IsHadamard) (yh y : Fin q) (g : Fin r) :
    StepsOtherColour.kap C u u' yh y (StepsDisplacement.basis M g) ∈
      Submodule.span ℂ (Set.range (StepsDisplacement.basis M)) := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  obtain ⟨L, _, _, _, K, H, c, hc, hS, hk⟩ := weightWire_stinespring D periodPositive torsion had leftDivides
    rightDivides lc rc hA hB conjMarks hf' hg hE M Bs hform hf
  have hMC := isMatrixChannel_kapFamilyW_of_charged D periodPositive torsion had positive lc rc phasePositive dvd
    leftDivides rightDivides phaseTorsion hu hu' hU hU' M K H hc hS hk
  exact StepsOtherPassageChannel.kap_mem_of_normal M hU hU'
    (hMC.finitePowerRays_psi period periodPositive torsion finite) (hleast _ _ hMC) yh y g

end SymPlGH.Paper.StepsWeightWireKap

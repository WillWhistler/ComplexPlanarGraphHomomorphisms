module

public import SymPlGH.Paper.Section14StepsDisplacementMatricesRoute

/-!
# The displacement wires of Step 4 (Section 14.6, Lemma 14.17 (c), (f))

A channel is a property of a realisable map on the matrices of the colour wire (`IsMatrixChannel`); its
displacement wire is `W 𝒜` for the unitary `W` of a normal form.

* `isMatrixChannel_kapFamilyW_of_matrixChannel` (**Lemma 14.17 (f)**): for the wire of a channel on the matrices,
  the family `n^{-1/2} κ_{ŷy}(W E_g)` is a channel on the matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsDisplacementWires

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsWireSystem
  SymPlGH.Paper.StepsWeightWireKap SymPlGH.Paper.StepsMatricesRoute
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D
local notation "nn" => (Fintype.card (Fin q) : ℂ)

theorem sop_sandwich_flat {ι J L : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype L]
    [DecidableEq L] (Pa Pb : J → J → Matrix ι ι ℂ) (F : L → Matrix ι ι ℂ) (s : ℂ) (a b c e : ι) :
    StepsChannel.sop (fun p : J × J × L => s • ∑ m, Pa m p.2.1 * F p.2.2 * Pb m p.1) (a, b) (c, e) =
      ∑ yh, ∑ y, ∑ g, ∑ m', ∑ e', ∑ b', ∑ m, ∑ c', ∑ a', (s * star s) *
        (Pa m y a a' * F g a' c' * Pb m yh c' c * star (Pa m' y b b' * F g b' e' * Pb m' yh e' e)) := by
  simp only [StepsChannel.sop, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun yh _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun g _ => ?_
  simp only [Complex.star_def, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **The map of the matrices route is a multiple of the matrix of the sandwiched family**. -/
theorem route_eq_sop {ι Y L : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype L]
    [DecidableEq L] (f₁ f₂ : Matrix (ι × Y) (Y × ι) ℂ) (F : L → Matrix ι ι ℂ) (k s : ℂ) (hs : s * star s ≠ 0) :
    (Matrix.of fun (o i : ι × ι) =>
      ∑ y, ∑ m, ∑ a', ∑ b', ∑ m', ∑ c', ∑ e', ∑ yh,
        passageBlock f₂ y m o.1 a' * star (passageBlock f₂ y m' o.2 b') *
          ((k • StepsChannel.sop F) (a', b') (c', e') * (star (passageBlock f₁ yh m i.1 c') *
            passageBlock f₁ yh m' i.2 e'))) =
      (k * (s * star s)⁻¹) • StepsChannel.sop (fun p : Y × Y × L =>
        s • ∑ m, passageBlock f₂ p.2.1 m * F p.2.2 * (passageBlock f₁ p.1 m)ᴴ) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  have hflat := sop_sandwich_flat (fun m y => passageBlock f₂ y m) (fun m yh => (passageBlock f₁ yh m)ᴴ) F s a b c e
  try simp only at hflat
  rw [Matrix.smul_apply, hflat, smul_eq_mul, Finset.mul_sum]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, StepsChannel.sop]
  simp (config := { maxSteps := 4000000 }) only [Finset.mul_sum, Finset.sum_mul]
  have key : ∀ (yh y : Y) (g : L) (m' : Y) (e' b' : ι) (m : Y) (c' a' : ι),
      passageBlock f₂ y m a a' * star (passageBlock f₂ y m' b b') *
        (k * (F g a' c' * (starRingEnd ℂ) (F g b' e')) * (star (passageBlock f₁ yh m c c') *
          passageBlock f₁ yh m' e e')) =
      k * (s * star s)⁻¹ * ((s * star s) * (passageBlock f₂ y m a a' * F g a' c' * star (passageBlock f₁ yh m c c') *
        star (passageBlock f₂ y m' b b' * F g b' e' * star (passageBlock f₁ yh m' e e')))) := by
    intro yh y g m' e' b' m c' a'
    have h1 : s ≠ 0 := left_ne_zero_of_mul hs
    have h2 : (starRingEnd ℂ) s ≠ 0 := by
      have := right_ne_zero_of_mul hs; simpa [Complex.star_def] using this
    simp only [star_mul', star_star, Complex.star_def, Complex.conj_conj]
    field_simp
  calc _ = ∑ t : Y × Y × ι × ι × Y × ι × ι × Y × L,
        passageBlock f₂ t.1 t.2.1 a t.2.2.1 * star (passageBlock f₂ t.1 t.2.2.2.2.1 b t.2.2.2.1) *
          (k * (F t.2.2.2.2.2.2.2.2 t.2.2.1 t.2.2.2.2.2.1 *
            (starRingEnd ℂ) (F t.2.2.2.2.2.2.2.2 t.2.2.2.1 t.2.2.2.2.2.2.1)) *
          (star (passageBlock f₁ t.2.2.2.2.2.2.2.1 t.2.1 c t.2.2.2.2.2.1) *
            passageBlock f₁ t.2.2.2.2.2.2.2.1 t.2.2.2.2.1 e t.2.2.2.2.2.2.1)) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ t : Y × Y × L × Y × ι × ι × Y × ι × ι,
        passageBlock f₂ t.2.1 t.2.2.2.2.2.2.1 a t.2.2.2.2.2.2.2.2 *
          star (passageBlock f₂ t.2.1 t.2.2.2.1 b t.2.2.2.2.2.1) *
          (k * (F t.2.2.1 t.2.2.2.2.2.2.2.2 t.2.2.2.2.2.2.2.1 *
            (starRingEnd ℂ) (F t.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.1)) *
          (star (passageBlock f₁ t.1 t.2.2.2.2.2.2.1 c t.2.2.2.2.2.2.2.1) *
            passageBlock f₁ t.1 t.2.2.2.1 e t.2.2.2.2.1)) :=
        Fintype.sum_equiv
          ⟨fun t => (t.2.2.2.2.2.2.2.1, t.1, t.2.2.2.2.2.2.2.2, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.1, t.2.1,
            t.2.2.2.2.2.1, t.2.2.1),
           fun t => (t.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2, t.2.2.2.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2.2.1,
            t.2.2.2.2.1, t.1, t.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
    _ = _ := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun yh _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun g _ =>
          Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun b' _ =>
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [key]
        simp only [conjTranspose_apply]

variable {period : ℕ} (periodPositive : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
  (had : (blockMatrix D).IsHadamard)

include periodPositive torsion had in
/-- **Lemma 14.17 (f), the channel `Ψ`, for a wire read off a channel on the matrices**: if the map of the family
`W E_g` is realisable on the matrices of the left colour wire, then `n^{-1/2} κ_{ŷy}(W E_g)` is a channel on the
matrices: the right colour, cupped between the two legs of the matrices, passes back through them, the map of
`W E_g` is applied, it passes forward and is capped. -/
theorem isMatrixChannel_kapFamilyW_of_sop (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    {u u' : ℤ} (hu : u.natAbs.Coprime phasePeriod) (hu' : u'.natAbs.Coprime phasePeriod)
    (hU : (StepsRuns.pw C u).IsHadamard) (hU' : (StepsRuns.pw C u').IsHadamard) {r d : ℕ} [NeZero r]
    {A : StepsDisplacement.SideAlgebra (Fin q) r d} (M : StepsDisplacement.DisplacementWire A)
    (hS : RealisableOnMatrices (controlWire D lc) (StepsChannel.sop (fun g => M.W * A.E g))) :
    IsMatrixChannel D (controlWire D lc) (StepsOtherPassageChannel.kapFamilyW M C u u') := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  -- the map of `W E_g` at the currents `0`
  have hT : StepsChannel.sop (fun g => M.W * A.E g) ≠ 0 := by
    intro h0
    have e := StepsChannel.sop_mulVec (fun g => M.W * A.E g) 1
    rw [h0, Matrix.zero_mulVec] at e
    have e1 : StepsChannel.kraus (fun g => M.W * A.E g) 1 = 1 := by
      have := StepsOtherPassageChannel.WE_sum_adj M
      simpa [StepsChannel.kraus] using this
    rw [e1] at e
    obtain ⟨x⟩ := (inferInstance : Nonempty (Fin q))
    have := congrFun e (x, x)
    simp [StepsChannel.vecE] at this
  obtain ⟨p0, x0, hne⟩ := exists_nonzero_reading (matricesChart_iso (controlWire D lc))
    (matricesChart_iso (controlWire D lc)) hT
  have hS0 := rescale_current hS p0 x0 hne
  set k := ((controlWire D lc).matricesChart * StepsChannel.sop (fun g => M.W * A.E g) *
    (controlWire D lc).matricesChartᴴ) p0 x0
  have hSC : RealisableC (prodC (controlWire D lc).toCharged (controlWire D lc).toCharged.dual)
      (prodC (controlWire D lc).toCharged (controlWire D lc).toCharged.dual)
      (k⁻¹ • StepsChannel.sop (fun g => M.W * A.E g)) := by
    unfold RealisableC
    have z := matrices_cur_zero D (controlWire D lc)
    change _ ∈ D.residuePalette.currentCodeMapBank _ _ (controlWire D lc).toCharged.matrices.cur
      (controlWire D lc).toCharged.matrices.cur _ _
    rw [z]
    exact hS0
  have z2 : Fin.append ((controlWire D rc).toCharged.cur) ((controlWire D lc).toCharged.cur) = 0 := appendZero
  have z2' : Fin.append ((controlWire D lc).toCharged.cur) ((controlWire D rc).toCharged.cur) = 0 := appendZero
  have c1 : RealisablePassageC (controlWire D rc).toCharged (controlWire D lc).toCharged (crossing C (-u')) := by
    unfold RealisablePassageC
    rw [z2, z2']
    exact crossing_currentBank D positive lc periodPositive phasePositive dvd leftDivides rightDivides torsion
      phaseTorsion had (by rwa [Int.natAbs_neg])
  have c2 : RealisablePassageC (controlWire D rc).toCharged (controlWire D lc).toCharged (crossing C (-u)) := by
    unfold RealisablePassageC
    rw [z2, z2']
    exact crossing_currentBank D positive lc periodPositive phasePositive dvd leftDivides rightDivides torsion
      phaseTorsion had (by rwa [Int.natAbs_neg])
  have T := matrices_passage_bankC lc _ _ c1 c2 hSC
  rw [route_eq_sop _ _ _ _ ((StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹) (by
    have h := StepsOtherPassageChannel.sqd_ne_zero' (Fintype.card_ne_zero (α := Fin q))
    exact mul_ne_zero (inv_ne_zero h) (star_ne_zero.mpr (inv_ne_zero h)))] at T
  unfold RealisableC at T
  have z := matrices_cur_zero D (controlWire D lc)
  change _ ∈ D.residuePalette.currentCodeMapBank _ _ (controlWire D lc).toCharged.matrices.cur
      (controlWire D lc).toCharged.matrices.cur _ _ at T
  rw [z] at T
  have Tn := neutralBank_of_currentBank T
  have hb2 : ∀ y y', passageBlock (crossing C (-u)) y y' = StepsOtherColour.Pp C u u y' y :=
    StepsOtherPassageRealisable.passageBlock_crossing_neg (StepsWeightRealisable.pw_neg D had u)
  have hb1 : ∀ yh y', (passageBlock (crossing C (-u')) yh y')ᴴ = StepsOtherColour.Pp C u' u' y' yh :=
    fun yh y' => by
      rw [StepsOtherPassageRealisable.passageBlock_crossing_neg (StepsWeightRealisable.pw_neg D had u'),
        StepsBaseVector.Pp_herm]
  have hfam : (fun p : Fin q × Fin q × Fin r => (StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹ •
      ∑ m, passageBlock (crossing C (-u)) p.2.1 m * (M.W * A.E p.2.2) * (passageBlock (crossing C (-u')) p.1 m)ᴴ) =
      StepsOtherPassageChannel.kapFamilyW M C u u' := by
    funext p
    simp only [hb1, hb2, StepsOtherPassageChannel.kapFamilyW, StepsOtherColour.kap]
  rw [hfam] at Tn
  have hk : k⁻¹ * ((StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹ *
      star (StepsDisplacement.sqd (Fintype.card (Fin q)))⁻¹)⁻¹ ≠ 0 := by
    have h := StepsOtherPassageChannel.sqd_ne_zero' (Fintype.card_ne_zero (α := Fin q))
    exact mul_ne_zero (inv_ne_zero hne) (inv_ne_zero (mul_ne_zero (inv_ne_zero h) (star_ne_zero.mpr (inv_ne_zero h))))
  have Tn' := D.neutralCodeMapBank_smul Tn _ (inv_ne_zero hk)
  rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at Tn'
  exact ⟨Tn', StepsOtherPassageChannel.kapFamilyW_unital M hU hU', StepsOtherPassageChannel.kapFamilyW_tp M hU hU',
    StepsOtherPassageChannel.kapFamilyW_ones M hU hU'⟩

end SymPlGH.Paper.StepsDisplacementWires

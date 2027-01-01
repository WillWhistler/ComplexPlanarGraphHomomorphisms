module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedHmul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKills
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeClosed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandWire
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLoop
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The unit of the code of the centre acts through the turned action as the identity (Lemmas 15.17 and 15.16)

Lemma 15.17 (the units act by the junction projections), Lemma 15.16
(the chart carries the unit to the cut coevaluation).

The unscaled unit `u₀` of the host passes `Wᵛ` literally (`hostUnit₀_flip`), the chart of the twisted vacuum carries
it to `s` times the coevaluation of `W Wᵛ` cut by the position (`hostUnit₀_chartU`), and the snake of the wire turns
the leg of that coevaluation into the position on `Wᵛ` (`cellWv_snake`): the unit acts through the turned action of the
centre as `s` times the position on `Wᵛ` (`centreTurn_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The unit of a turned action read through a chart landing on a cut coevaluation**: a point `u` fixed by `e`,
passing `Wᵛ` literally and carried by the chart to `c X`, with the snake of `X` and the evaluation ending in `q`,
acts as `c q`. -/
theorem unit_leg_of_flip {H W Wv : C} (u : 𝟙_ C ⟶ H) (e : H ⟶ H) (pass : H ⊗ Wv ⟶ Wv ⊗ H) (χ : H ⟶ W ⊗ Wv)
    (cap : Wv ⊗ W ⟶ 𝟙_ C) (q : Wv ⟶ Wv) (X : 𝟙_ C ⟶ W ⊗ Wv) (c : ℂ) (hue : u ≫ e = u)
    (hflip : (λ_ Wv).inv ≫ (u ▷ Wv) ≫ pass = (ρ_ Wv).inv ≫ (Wv ◁ u)) (huχ : u ≫ χ = c • X)
    (hsn : (ρ_ Wv).inv ≫ (Wv ◁ X) ≫ (α_ Wv W Wv).inv ≫ (cap ▷ Wv) ≫ (λ_ Wv).hom ≫ q = q) :
    (λ_ Wv).inv ≫ (u ▷ Wv) ≫ (e ▷ Wv) ≫ pass ≫ (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (cap ▷ Wv) ≫ (λ_ Wv).hom ≫ q =
      c • q := by
  rw [← comp_whiskerRight_assoc, hue, reassoc_of% hflip, ← MonoidalCategory.whiskerLeft_comp_assoc, huχ,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hsn]

/-- The snake of the coevaluation cut by an idempotent closed arrow `p`, followed by the right action of `p`. -/
theorem snake_cut {W Wv : C} (X' : 𝟙_ C ⟶ W ⊗ Wv) (cap : Wv ⊗ W ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ 𝟙_ C)
    (hsn : (ρ_ Wv).inv ≫ (Wv ◁ X') ≫ (α_ Wv W Wv).inv ≫ (cap ▷ Wv) ≫ (λ_ Wv).hom = 𝟙 Wv) (hp : p ≫ p = p) :
    (ρ_ Wv).inv ≫ (Wv ◁ (p ≫ X')) ≫ (α_ Wv W Wv).inv ≫ (cap ▷ Wv) ≫ (λ_ Wv).hom ≫
        ((ρ_ Wv).inv ≫ (Wv ◁ p) ≫ (ρ_ Wv).hom) = (ρ_ Wv).inv ≫ (Wv ◁ p) ≫ (ρ_ Wv).hom := by
  have h1 : (ρ_ Wv).inv ≫ (Wv ◁ (p ≫ X')) =
      ((ρ_ Wv).inv ≫ (Wv ◁ p) ≫ (ρ_ Wv).hom) ≫ (ρ_ Wv).inv ≫ (Wv ◁ X') := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hq : ((ρ_ Wv).inv ≫ (Wv ◁ p) ≫ (ρ_ Wv).hom) ≫ ((ρ_ Wv).inv ≫ (Wv ◁ p) ≫ (ρ_ Wv).hom) =
      (ρ_ Wv).inv ≫ (Wv ◁ p) ≫ (ρ_ Wv).hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp]
  rw [reassoc_of% h1, reassoc_of% hsn]
  simpa only [Category.assoc] using hq

/-- A point passing `T` literally after scaling by an invertible scalar passes it literally. -/
theorem unitFlip_of_smul {H T : C} (u u' : 𝟙_ C ⟶ H) (pass : H ⊗ T ⟶ T ⊗ H) (k k' : ℂ) (hu : u' = k' • u)
    (hk : k * k' = 1) (hf : (λ_ T).inv ≫ (u' ▷ T) ≫ pass = (ρ_ T).inv ≫ (T ◁ u')) :
    (λ_ T).inv ≫ (u ▷ T) ≫ pass = (ρ_ T).inv ≫ (T ◁ u) := by
  rw [hu, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul] at hf
  have h := congrArg (fun t => k • t) hf
  simp only [smul_smul, hk, one_smul] at h
  exact h

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

/-- The column of a pin-diagonal matrix against the all-ones column, at a pin. -/
theorem unit_col_apply {P A Z : Type} [Fintype P] [Fintype Z] [DecidableEq P] (c : ℂ) (M : Matrix (P × A) (P × Z) ℂ)
    (hM : ∀ p p' a z, p ≠ p' → M (p, a) (p', z) = 0) (p : P) (a : A) :
    (c • HMul.hMul (α := Matrix (P × A) (P × Z) ℂ) (β := Matrix (P × Z) Unit ℂ) (γ := Matrix (P × A) Unit ℂ) M
      (Matrix.of (fun _ _ => (1 : ℂ)))) (p, a) () = c * ∑ z, M (p, a) (p, z) := by
  rw [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p, smul_eq_mul]
  · simp only [Matrix.of_apply, mul_one]
  · intro p' _ hp
    exact Finset.sum_eq_zero fun z _ => by rw [hM p p' a z (Ne.symm hp), zero_mul]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- **The algebra of the unit law of a turned action at one pin.** -/
theorem unit_pin_algebra {Vk Hh Z : Type} [Fintype Vk] [Fintype Hh] [Fintype Z] (kp : Vk ≃ Hh)
    (hZ : Fintype.card Z = 1) (b κ σ β : ℂ) (U : Vk → ℂ) (R : Hh → Z → ℂ) (G : Hh → ℂ) (Gv : Vk → ℂ)
    (hU : ∀ v, U v = b * ∑ z, R (kp v) z) (hG : ∀ v, Gv v = G (kp v)) (hz : ∀ z, ∑ x, G x * R x z = σ * β) :
    ∑ v, U v * (κ * Gv v) = κ * b * σ * β := by
  have h1 : ∑ v, U v * (κ * Gv v) = κ * b * ∑ z, ∑ x, G x * R x z := by
    simp only [hU, hG, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← kp.sum_comp]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h1]
  simp only [hz, Finset.sum_const, Finset.card_univ, hZ, one_smul]
  ring

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.padιY Notation.sY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.EDagY
  Notation.ιP Notation.MP Notation.CentreNY Notation.CentreY Notation.AWY Notation.Unit₀Y_2

/-! ### The unit through the turned action -/

/-- **The snake of the wire at `Wᵛ`** in the words of the cell. -/
theorem cellWv_snake : (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ (AWY).adjoint (cellCapW Y)) ≫
    (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ (cellCapWvW Y ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom = 𝟙 (cellWv Y) :=
  InducedCategory.hom_ext (ChainData.snake_Wd_adj (D := ExtCY))

set_option maxHeartbeats 1600000 in
/-- **The unscaled unit of the host passes `Wᵛ` literally.** -/
theorem hostUnit₀_flip : (λ_ (cellWv Y)).inv ≫ ((Unit₀Y) ▷ cellWv Y) ≫ (BraidedY).hostDetector.pass (cellWv Y) =
    (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ (Unit₀Y)) := by
  have hf := cellHost_wire_unitFlip Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm (Sum.inl true)
  have hu := cellHost_unit_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
  have ht : 0 < ((VacY) true).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d true : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d true))
  have hfa : 0 < ((VacY) false).s := by
    change (0 : ℝ) < (((cellVacScale Y.M Y.d false : ℕ) : ℝ))⁻¹
    exact inv_pos.mpr (Nat.cast_pos.mpr (cellVacScale_pos Y.M Y.d false))
  have h1 := Detectors.Alpha.rangeClosure_k_mul_k' ht
  have h2 := Detectors.Alpha.rangeClosure_k_mul_k' hfa
  have hkk : (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s) *
      (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s) = 1 := by
    calc (RangeClosure.k ((VacY) true).s * RangeClosure.k ((VacY) false).s) *
          (RangeClosure.k' ((VacY) true).s * RangeClosure.k' ((VacY) false).s)
        = (RangeClosure.k ((VacY) true).s * RangeClosure.k' ((VacY) true).s) *
            (RangeClosure.k ((VacY) false).s * RangeClosure.k' ((VacY) false).s) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  exact Chains.unitFlip_of_smul _ _ _ _ _ hu hkk hf

set_option maxHeartbeats 1600000 in
/-- **The chart of the twisted vacuum carries the unscaled unit of the host to `s` times the coevaluation of `W Wᵛ` cut
by the position** (Lemma 15.16). -/
theorem hostUnit₀_chartU : (Unit₀Y) ≫ hostChartU Y = (sY) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)) := by
  have hincl : (Unit₀Y) ≫ (ιP) = hostLetterUnit (Y := Y) := hostUnit₀_incl Y
  have hs : (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom =
      (sY) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)).hom :=
    (hostAnchor_ext Y).trans (congrArg ((sY) • ·) (state_cut_twoSided (Z := (ExtCY).letter false ⊗ (ExtCY).letter true)
      ((EDagY).adjoint (ExtCY).cap) (PosEY) (posE_idem Y)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.jHostChartL) hincl).trans
    (InducedCategory.hom_ext (hs.trans (Detectors.Alpha.AWords.smul_hom _ _).symm)))

set_option maxHeartbeats 1600000 in
/-- **The unit of the host acts through the turned action of the centre as `s` times the position on `Wᵛ`**
(Lemmas 15.17 and 15.16). -/
theorem centreTurn_unit : (λ_ (cellWv Y)).inv ≫ ((Unit₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e =
    (sY) • cellPosR Y := by
  have hp : cellPosAW Y ≫ cellPosAW Y = cellPosAW Y := InducedCategory.hom_ext (posE_idem Y)
  have hsn := Chains.snake_cut ((AWY).adjoint (cellCapW Y)) (cellCapWvW Y) (cellPosAW Y) (cellWv_snake Y) hp
  exact Chains.unit_leg_of_flip (Unit₀Y) (CentreY).e ((BraidedY).hostDetector.pass (cellWv Y)) (hostChartU Y)
    (cellCapWvW Y) (cellPosR Y) (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)) (sY) (zWordCode Y).unit_proj
    (hostUnit₀_flip Y) (hostUnit₀_chartU Y) hsn

/-! ### The unit read at the pins -/

set_option maxHeartbeats 1600000 in
/-- The coordinates of `𝟙 ⊗ Wᵛ` split off the empty word are the coordinates of `Wᵛ`. -/
theorem wvUnit_snd (b : Fine.wordTy (YB) ((CBaseY) ((𝟙_ (Detectors.Alpha.AWords (LObjY))) ⊗ cellWv Y))) :
    (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) b).2 = b :=
  rfl

set_option maxHeartbeats 1600000 in
/-- The left unitor before the unit beside `Wᵛ` reads as the identity of the coordinates. -/
theorem centreTurn_unit_read_eq :
    pairReadAll Y (((Unit₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) = pairReadAll Y ((λ_ (cellWv Y)).inv ≫ ((Unit₀Y)
        ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) := by
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have hX : (((Unit₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerRight_mem _ (zWordCode Y).hu) (centreTurn_actual Y (zWordCode Y).he)
  have hli : ((λ_ (cellWv Y)).inv).hom ∈ (EActY).actual := ChainData.leftUnitor_inv_actual (act := EActY) _
  have e1 := (pairReadAll_comp Y hli hX).trans (congrArg (pairReadAll Y (((Unit₀Y) ▷ cellWv Y) ≫ centreTurn Y
      (CentreY).e) * ·) (pairReadAll_leftUnitor_inv Y hWv))
  exact (Matrix.mul_one _).symm.trans e1.symm

set_option maxHeartbeats 1600000 in
/-- `s` times the position on `Wᵛ` read at a pin. -/
theorem smul_posR_read (p : oneSlotPt S) (a b : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    pairReadAll Y ((sY) • cellPosR Y) (p, a) (p, b) =
      (sY) * passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) p a b := by
  have hX : (((Unit₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerRight_mem _ (zWordCode Y).hu) (centreTurn_actual Y (zWordCode Y).he)
  have hli : ((λ_ (cellWv Y)).inv).hom ∈ (EActY).actual := ChainData.leftUnitor_inv_actual (act := EActY) _
  have hc := (congrArg (fun f => f.hom ∈ (EActY).actual) (centreTurn_unit Y)).mp ((EActY).comp_mem hli hX)
  exact (pairReadAll_smul Y (cellPosR_actual Y) hc (p, a) (p, b)).trans
    (congrArg ((sY) * ·) (pairReadAll_cellPosR_block Y p a b))

set_option maxHeartbeats 1600000 in
/-- The unit beside `Wᵛ` followed by the turned action, read at a pin: `s` times the junction block of the pin. -/
theorem centreTurn_unit_read_pos (p : oneSlotPt S) (a b : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    pairReadAll Y (((Unit₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) (p, a) (p, b) =
      (sY) * passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) p a b :=
  (congrFun (congrFun (centreTurn_unit_read_eq Y) (p, a)) (p, b)).trans
    ((congrArg (fun f => pairReadAll Y f (p, a) (p, b)) (centreTurn_unit Y)).trans (smul_posR_read Y p a b))

set_option maxHeartbeats 1600000 in
/-- The unit beside `Wᵛ` followed by the turned action, read at a pin, as the sum over the coordinates of `H`. -/
theorem centreTurn_unit_read_sum (p : oneSlotPt S) (a : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (b : Fine.wordTy (YB) ((CBaseY) ((𝟙_ (Detectors.Alpha.AWords (LObjY))) ⊗ cellWv Y))) :
    pairReadAll Y (((Unit₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) (p, a) (p, b) =
      ∑ x, pairReadAll Y (centreTurn Y (CentreY).e) (p, a) (p, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm
          (x, (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) b).2)) *
        pairReadAll Y (Unit₀Y) (p, x) (p, (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) b).1)
            := by
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have hℓ := centreTurn_actual Y (zWordCode Y).he
  have hu := (zWordCode Y).hu
  have huW : ((Unit₀Y) ▷ cellWv Y).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hu
  exact (congrFun (congrFun (pairReadAll_comp Y huW hℓ) _) _).trans
    ((Fine.mul_apply_pinDiag _ _ (pairReadAll_pinDiag' Y hℓ) p p a b).trans
      (Fine.sum_whisker_entry (cellAppendEquiv Y (HostY).obj (cellWv Y))
        (fun u' => pairReadAll Y (centreTurn Y (CentreY).e) (p, a) (p, u'))
        (fun u' => pairReadAll Y ((Unit₀Y) ▷ cellWv Y) (p, u') (p, b))
        (fun x => pairReadAll Y (Unit₀Y) (p, x) (p, (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv
            Y) b).1))
        (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) b).2 fun x y' =>
          (pairReadAll_whiskerRight_apply Y hu hWv _ _).trans (by simp only [Equiv.apply_symm_apply]; congr)))

/-- The opened word of the empty word has one coordinate beside its pins. -/
theorem card_keptWord_unit :
    Fintype.card (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (𝟙_ (Detectors.Alpha.AWords
        (LObjY))))) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨PUnit.unit, fun _ => rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The unit of the code of the centre at its opened word, at a pin**: `b Σ_z u(p, v | p, z)`. -/
theorem zWordCode_unitW_apply (p : oneSlotPt S)
    (v : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj)) :
    (zWordCode Y).unitW (p, v) () = (zWordCode Y).b * ∑ z : WordIdx (fun _ : Fin (Charged.dLetters period) => q)
      (keptWord Y (𝟙_ (Detectors.Alpha.AWords (LObjY)))), pairReadAll Y (Unit₀Y) (p, cellKeptEquiv Y (HostY).obj v)
          (p, cellKeptEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) z) :=
  Fine.unit_col_apply _ (rhat Y (Unit₀Y)) (fun p p' _ _ h => pairReadAll_pinDiag' Y (zWordCode Y).hu p p' _ _ h) p v

set_option maxHeartbeats 1600000 in
/-- The unit beside `Wᵛ` read at a pin against the turned action: `s` times the junction block. -/
theorem centreTurn_unit_entry (p : oneSlotPt S) (a y : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (z : Fine.wordTy (YB) ((CBaseY) (𝟙_ (Detectors.Alpha.AWords (LObjY))))) :
    ∑ x, pairReadAll Y (centreTurn Y (CentreY).e) (p, a) (p, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (x, y)) *
        pairReadAll Y (Unit₀Y) (p, x) (p, z) =
      (sY) * passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) p a y := by
  have hb : cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y) ((cellAppendEquiv Y (𝟙_
      (Detectors.Alpha.AWords (LObjY))) (cellWv Y)).symm (z, y)) = (z, y) :=
    Equiv.apply_symm_apply _ _
  have hbb : (cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y)).symm (z, y) = y :=
    (wvUnit_snd Y ((cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv Y)).symm (z, y))).symm.trans
        (congrArg Prod.snd hb)
  have h1 := centreTurn_unit_read_sum Y p a ((cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv
      Y)).symm (z, y))
  have h2 := centreTurn_unit_read_pos Y p a ((cellAppendEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (cellWv
      Y)).symm (z, y))
  simp only [Equiv.apply_symm_apply] at h1
  exact h1.symm.trans (h2.trans (congrArg (fun c => (sY) *
    passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) p a c) hbb))

set_option maxHeartbeats 1600000 in
/-- **The unit law of the turned action of the coordinates at one pin.** -/
theorem centreTurnAct_unit_pin (κ : ℂ) (p : oneSlotPt S) (y' y : Fin q) :
    ∑ v, (zWordCode Y).unitW (p, v) () * centreTurnAct Y κ (CentreY).e (p, v) y' y =
      κ * (zWordCode Y).b * (sY) * passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) p
        ((cellWireLetterEquiv Y true).symm y') ((cellWireLetterEquiv Y true).symm y) :=
  Fine.unit_pin_algebra (cellKeptEquiv Y (HostY).obj) (card_keptWord_unit Y) (zWordCode Y).b κ (sY)
    (passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) p
      ((cellWireLetterEquiv Y true).symm y') ((cellWireLetterEquiv Y true).symm y))
    (fun v => (zWordCode Y).unitW (p, v) ())
    (fun x z => pairReadAll Y (Unit₀Y) (p, x) (p, cellKeptEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) z))
    (fun x => pairReadAll Y (centreTurn Y (CentreY).e) (p, (cellWireLetterEquiv Y true).symm y')
      (p, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (x, (cellWireLetterEquiv Y true).symm y)))
    (fun v => pairReadAll Y (centreTurn Y (CentreY).e) (p, (cellWireLetterEquiv Y true).symm y')
      (p, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (cellKeptEquiv Y (HostY).obj v,
        (cellWireLetterEquiv Y true).symm y)))
    (zWordCode_unitW_apply Y p) (fun _ => rfl)
    (fun _ => centreTurn_unit_entry Y p _ _ _)

set_option maxHeartbeats 1600000 in
/-- **The turned action of the coordinates of the opened host word is unital** (Lemmas 15.17 and 15.16; the `hunit`
of `centreHostAction_placeAction`): for `κ b s = 1` (with `κ s = a`, `a b = 1`), `Σ_w unitW(w) A_w = 1`. -/
theorem centreTurnAct_unit (κ : ℂ) (hκ : κ * (zWordCode Y).b * (sY) = 1) :
    ∑ w, (zWordCode Y).unitW w () • centreTurnAct Y κ (CentreY).e w = 1 := by
  ext y' y
  have hrow := congrFun (congrFun ((cellPairPassMat_magic Y (cellWv Y)).rowSum (cellPairPt S))
    ((cellWireLetterEquiv Y true).symm y')) ((cellWireLetterEquiv Y true).symm y)
  rw [Matrix.sum_apply] at hrow
  refine (Fine.sum_smul_matrix_apply _ _ _ _).trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Finset.sum_congr rfl fun p _ => centreTurnAct_unit_pin Y κ p y' y).trans ?_
  refine (Finset.mul_sum _ _ _).symm.trans ((congrArg (κ * (zWordCode Y).b * (sY) * ·) hrow).trans ?_)
  rw [hκ, one_mul, Matrix.one_apply, Matrix.one_apply]
  exact if_congr (Equiv.injective _).eq_iff rfl rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record

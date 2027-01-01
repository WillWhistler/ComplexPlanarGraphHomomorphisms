module

public import SymPlGH.Evaluation.Odd.Codes.EndMomentPins
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedPins
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinMove
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandProbe
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnReadCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartLam
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pin reading of the closure of the turned centre through the full right leg (Section 15)

Section 15 (the closure of the passed centre), Lemma 15.17 (frame coordinates for the trace).

Let `ℓ = centreTurn e` be the turned action of the centre and `r` the full right leg of the chart on the wire twin.
The closure `(ℓ* ⊗ 1) α (1 ⊗ r) ℓ` is the adjoint of `α⁻¹ (ℓ ⊗ 1)` followed by `(1 ⊗ r) ℓ`; read at the pin `t` and
the last input `a` it is `Σ ℓ_t(y' | b, y₁) Σ_m K_m(b, k) R_m(y₁ | y₂, a) conj ℓ_t(y | k, y₂)`, `K_m` the pin kernels of
the passage of the pins through the host word and `R_m` the leg at the pin `m` (`closure_read_entry`). With the cut
form of the leg, `R_m = Q_m X_a` (`Q_m` the junction block, `X_a` the leg at the copied point pair), and the closure
read at `t` is the block `A_t (Σ_m K_m ⊗ Q_m X_a) A_tᴴ` of the coordinates of the turned centre (`closure_block`). If
the closure of the scaled turned action is the right leg of `M ≫ χ`, `χ` the chart on the wire twin, the channel of
the coordinates compressed by any `E` whose range fixes them carries `X_a` to the leg of `M ≫ χ` at `a`
(`channel_legR_of_turnClosure`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The adjoint beside a word followed by the associator is the adjoint of the reversed composite.** -/
theorem adjoint_whiskerRight_assoc (D : MonoidalDagger C) {B V H : C} (M : B ⊗ V ⟶ V) :
    (D.adjoint M ▷ H) ≫ (α_ B V H).hom = D.adjoint ((α_ B V H).inv ≫ (M ▷ H)) := by
  have ha : D.adjoint (α_ B V H).inv = (α_ B V H).hom := by
    rw [← D.adjoint_associator, D.adjoint_adjoint]
  rw [D.adjoint_comp, D.adjoint_whiskerRight, ha]

/-- **The closure of a scaled action is the closure of the action times the squared modulus.** -/
theorem passClosure_smul (D : MonoidalDagger C) {B V H : C} (M : B ⊗ V ⟶ V) (r : V ⊗ H ⟶ V) (κ : ℂ) :
    (D.adjoint (κ • M) ▷ H) ≫ (α_ B V H).hom ≫ (B ◁ r) ≫ (κ • M) =
      (star κ * κ) • ((D.adjoint M ▷ H) ≫ (α_ B V H).hom ≫ (B ◁ r) ≫ M) := by
  rw [LinearMap.map_smulₛₗ, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul, smul_smul]
  rfl

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Codes.EndMoment

open Matrix
open scoped Kronecker

variable {V B P : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype P]

/-- **The entry of a sandwich by a pin sum of Kronecker products.** -/
theorem sandwich_kron_apply (A : Matrix V (B × V) ℂ) (C : P → Matrix B B ℂ) (R : P → Matrix V V ℂ) (y' y : V) :
    (A * (∑ s, C s ⊗ₖ R s) * Aᴴ) y' y =
      ∑ k, ∑ y₂, (∑ b, ∑ y₁, A y' (b, y₁) * ∑ m, C m b k * R m y₁ y₂) * star (A y (k, y₂)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply]

/-- **Collapsing a sum over split coordinates against a diagonal factor.** -/
theorem sum_split_collapse {J W B V Hh : Type} [Fintype J] [Fintype W] [Fintype B] [Fintype V] [Fintype Hh]
    [DecidableEq Hh] (e₁ : J ≃ B × W) (e₂ : W ≃ V × Hh) (a : Hh) (n m : J → ℂ) (F : B → W → ℂ) (g : B → V → ℂ)
    (hn : ∀ k v, n (e₁.symm (k, v)) = F k v)
    (hm : ∀ k y₂ a₂, m (e₁.symm (k, e₂.symm (y₂, a₂))) = g k y₂ * if a = a₂ then 1 else 0) :
    ∑ j, n j * star (m j) = ∑ k, ∑ y₂, F k (e₂.symm (y₂, a)) * star (g k y₂) := by
  rw [← Equiv.sum_comp e₁.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp e₂.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  simp only [hn, hm, star_mul', apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]


/-- **The block sandwich from the entries of the closure** (generic form of the pin reading). -/
theorem block_sandwich_of_entry {Vk Fq Br Vr P : Type} [Fintype Vk] [DecidableEq Vk] [Fintype Fq]
    [DecidableEq Fq] [Fintype Br] [Fintype Vr] [Fintype P] (κ : ℂ) (kp : Vk ≃ Br) (ew : Vr ≃ Fq)
    (g : Fq → Br → Vr → ℂ) (K : P → Br → Br → ℂ) (Rr : P → Vr → Vr → ℂ) (Rm : P → Matrix Fq Fq ℂ)
    (L : Matrix Fq Fq ℂ)
    (hL : ∀ y' y, L y' y = ∑ k, ∑ y₂, (∑ b, ∑ y₁, g y' b y₁ * ∑ m, K m b k * Rr m y₁ y₂) * star (g y k y₂))
    (hR : ∀ m y₁ y₂, Rr m (ew.symm y₁) (ew.symm y₂) = Rm m y₁ y₂) :
    (Matrix.of fun (y' : Fq) (vy : Vk × Fq) => κ * g y' (kp vy.1) (ew.symm vy.2)) *
        (∑ s, (Matrix.of fun v v' => K s (kp v) (kp v')) ⊗ₖ Rm s) *
        (Matrix.of fun (y' : Fq) (vy : Vk × Fq) => κ * g y' (kp vy.1) (ew.symm vy.2))ᴴ =
      (star κ * κ) • L := by
  ext y' y
  rw [sandwich_kron_apply, Matrix.smul_apply, hL, smul_eq_mul, Finset.mul_sum, ← Equiv.sum_comp kp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp ew.symm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  have hin : ∑ b, ∑ y₁, g y' b y₁ * ∑ m, K m b (kp k) * Rr m y₁ (ew.symm y₂) =
      ∑ b, ∑ y₁, g y' (kp b) (ew.symm y₁) * ∑ m, K m (kp b) (kp k) * Rm m y₁ y₂ := by
    rw [← Equiv.sum_comp kp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp ew.symm]
    simp only [hR]
  rw [hin]
  simp only [Matrix.of_apply, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **A block absorbing the pin resolution from the cut form of its entries** (generic). -/
theorem block_absorb_of_entry {Vk Fq Br Vr P : Type} [Fintype Vk] [DecidableEq Vk] [Fintype Fq]
    [DecidableEq Fq] [Fintype Br] [Fintype Vr] [Fintype P] (κ : ℂ) (kp : Vk ≃ Br) (ew : Vr ≃ Fq)
    (g : Fq → Br → Vr → ℂ) (K : P → Br → Br → ℂ) (Qr : P → Vr → Vr → ℂ) (Q : P → Matrix Fq Fq ℂ)
    (hg : ∀ y' z y, g y' z y = ∑ a, ∑ y₁, g y' a y₁ * ∑ m, K m a z * Qr m y₁ y)
    (hQ : ∀ m y₁ y, Qr m (ew.symm y₁) (ew.symm y) = Q m y₁ y) :
    (Matrix.of fun (y' : Fq) (vy : Vk × Fq) => κ * g y' (kp vy.1) (ew.symm vy.2)) *
        (∑ s, (Matrix.of fun v v' => K s (kp v) (kp v')) ⊗ₖ Q s) =
      Matrix.of fun (y' : Fq) (vy : Vk × Fq) => κ * g y' (kp vy.1) (ew.symm vy.2) := by
  ext y' ⟨v, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
  rw [hg y' (kp v) (ew.symm y), Finset.mul_sum, ← Equiv.sum_comp kp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp ew.symm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  simp only [hQ, Finset.mul_sum, mul_assoc]

end SymPlGH.Evaluation.Odd.Codes.EndMoment

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.BraidedY Notation.HostY Notation.YB Notation.CBaseY Notation.EDagY
  Notation.AWY Notation.AlphY Notation.PosEY

/-- **The turned action after the full right leg beside the host word, read at the pins**: the leg beside the host
word moved past it by the passage of the pins, `ℓ (1 ⊗ r) = ℓ · ltensorMat c r` on the split coordinates. -/
theorem centreTurn_legR_read {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) :
    (pairReadAll Y (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e)).submatrix id
        (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y ⊗ (Y.jRealWord ⊗ Y.jRealWord))).symm) =
      (pairReadAll Y (centreTurn Y e)).submatrix id (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm) *
        Fine.ltensorMat (cellPairPassMat Y (HostY).obj) (pairReadAll Y (cellLegR Y Y.jHostChartW)) := by
  have hℓ := centreTurn_actual Y he
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have hr := cellLegR_actual Y (jHostChartW_actual Y)
  have hId : (𝟙 (HostY).obj : (HostY).obj ⟶ (HostY).obj).hom ∈ (EActY).actual :=
    (EActY).id_mem (Detectors.Alpha.aread (LObjY) (HostY).obj)
  have hA := pairReadAll_whiskerLeft_comp_lift Y hr (Wm := centreTurn Y e) hℓ
  have hB := pairReadAll_mul_rtensor_id_lift Y hWv hℓ
  have hcomm := Fine.rtensorMat_mul_ltensorMat_comm (cellPairPassMat Y (HostY).obj)
    (pairReadAll Y (cellLegR Y Y.jHostChartW)) (pairReadAll Y (𝟙 (HostY).obj)) (pairReadAll_pinDiag' Y hr)
    (pairReadAll_pinDiag' Y hId) (pairReadAll_pinKernel_comm Y hId)
  exact (Fine.mul_eq_of_absorb _ _ _ _ _ hB hcomm hA).symm

/-- **The closure of the turned action splits as the adjoint of `α⁻¹ (ℓ ⊗ 1)` before `(1 ⊗ r) ℓ`, read at the
pins.** -/
theorem closure_read_split {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) :
    pairReadAll Y (((AWY).adjoint (centreTurn Y e) ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫
        (α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).hom ≫
        ((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e) =
      HMul.hMul (pairReadAll Y (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e))
        (pairReadAll Y ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
          (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord))))ᴴ := by
  have hℓ := centreTurn_actual Y he
  have hr := cellLegR_actual Y (jHostChartW_actual Y)
  have hT : ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
      (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord))).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) ((EActY).whiskerRight_mem _ hℓ)
  have hN : (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerLeft_mem _ hr) hℓ
  have hTa : ((AWY).adjoint ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
      (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord)))).hom ∈ (EActY).actual := (EActY).adjoint_mem hT
  have hL := Chains.adjoint_whiskerRight_assoc (AWY) (H := Y.jRealWord ⊗ Y.jRealWord) (centreTurn Y e)
  have h1 := pairReadAll_comp Y hTa hN
  have h2 := pairReadAll_adjoint Y hT
  have h3 : ((AWY).adjoint (centreTurn Y e) ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫
      (α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).hom ≫
      ((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e =
      (AWY).adjoint ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
        (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord))) ≫
        (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e)) hL)
  have h4 := congrArg (pairReadAll Y) h3
  have h5 := h4.trans h1
  have h6 := congrArg (HMul.hMul (pairReadAll Y (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e))) h2
  exact h5.trans h6


/-- **The closure of the turned action through the full right leg, read at a pin**: at the pin `t`, the
output `y'` and the input `(y, a)` of `Wᵛ ⊗ H`, the closure reads as
`Σ ℓ_t(y' | b, y₁) Σ_m K_m(b, k) r_m(y₁ | y₂, a) conj ℓ_t(y | k, y₂)`. -/
theorem closure_read_entry {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (t : oneSlotPt S)
    (y' y : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (a : Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord))) :
    pairReadAll Y (((AWY).adjoint (centreTurn Y e) ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫
        (α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).hom ≫
        ((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e)
      (t, y') (t, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y, a)) =
    ∑ k, ∑ y₂, (∑ b, ∑ y₁, pairReadAll Y (centreTurn Y e) (t, y')
          (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (b, y₁)) *
        ∑ m, pinKernel (cellPairPassMat Y (HostY).obj) t t m b k *
          pairReadAll Y (cellLegR Y Y.jHostChartW) (m, y₁)
            (m, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y₂, a))) *
      star (pairReadAll Y (centreTurn Y e) (t, y) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k, y₂))) := by
  have hℓ := centreTurn_actual Y he
  have hr := cellLegR_actual Y (jHostChartW_actual Y)
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have hHw : cellWireWords Y (Y.jRealWord ⊗ Y.jRealWord) := jRealWord_pair_wire Y
  have hN : (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerLeft_mem _ hr) hℓ
  have hNe : ∀ k v, pairReadAll Y (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e) (t, y')
      (t, (cellAppendEquiv Y (HostY).obj (cellWv Y ⊗ (Y.jRealWord ⊗ Y.jRealWord))).symm (k, v)) =
      ∑ b, ∑ y₁, pairReadAll Y (centreTurn Y e) (t, y')
          (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (b, y₁)) *
        ∑ m, pinKernel (cellPairPassMat Y (HostY).obj) t t m b k *
          pairReadAll Y (cellLegR Y Y.jHostChartW) (m, y₁) (m, v) := by
    intro k v
    have h1 := congrFun (congrFun (centreTurn_legR_read Y he) (t, y')) (t, (k, v))
    have h2 := Fine.mul_apply_pinDiag ((pairReadAll Y (centreTurn Y e)).submatrix id
      (Prod.map id (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm))
      (Fine.ltensorMat (cellPairPassMat Y (HostY).obj) (pairReadAll Y (cellLegR Y Y.jHostChartW)))
      (fun p p' a b h => pairReadAll_pinDiag' Y hℓ p p' a _ h) t t y' (k, v)
    have h3 := (h1.trans h2).trans (Fintype.sum_prod_type _)
    refine h3.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y₁ _ => ?_)
    exact congrArg (_ * ·) (Fine.ltensorMat_apply_pinDiag (cellPairPassMat Y (HostY).obj)
      (pairReadAll Y (cellLegR Y Y.jHostChartW)) (pairReadAll_pinDiag' Y hr) t t b k y₁ v)
  have hTe : ∀ k y₂ a₂, pairReadAll Y ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
      (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord)))
      (t, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y, a))
      (t, (cellAppendEquiv Y (HostY).obj (cellWv Y ⊗ (Y.jRealWord ⊗ Y.jRealWord))).symm
        (k, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y₂, a₂))) =
      pairReadAll Y (centreTurn Y e) (t, y) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k, y₂)) *
        (if a = a₂ then 1 else 0) := by
    intro k y₂ a₂
    have h := pairReadAll_assocWhisker_entry Y hWv hHw hℓ t
      ((cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y, a)) k
      ((cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y₂, a₂))
    simpa only [Equiv.apply_symm_apply] using h
  have hs := congrFun (congrFun (closure_read_split Y he) (t, y'))
    (t, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y, a))
  have hm := Fine.mul_apply_pinDiag (pairReadAll Y (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e))
    (pairReadAll Y ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
      (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord))))ᴴ (pairReadAll_pinDiag' Y hN) t t y'
    ((cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y, a))
  exact (hs.trans hm).trans (EndMoment.sum_split_collapse
    (cellAppendEquiv Y (HostY).obj (cellWv Y ⊗ (Y.jRealWord ⊗ Y.jRealWord)))
    (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)) a
    (fun j => pairReadAll Y (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e) (t, y') (t, j))
    (fun j => pairReadAll Y ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
      (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord)))
      (t, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y, a)) (t, j))
    (fun k v => ∑ b, ∑ y₁, pairReadAll Y (centreTurn Y e) (t, y')
          (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (b, y₁)) *
        ∑ m, pinKernel (cellPairPassMat Y (HostY).obj) t t m b k *
          pairReadAll Y (cellLegR Y Y.jHostChartW) (m, y₁) (m, v))
    (fun k y₂ => pairReadAll Y (centreTurn Y e) (t, y) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (k, y₂)))
    hNe hTe)


/-- The turned action of the centre at the pin `t`, read with the output on `Fin q`. -/
abbrev centreTurnEntry (e : (HostY).obj ⟶ (HostY).obj) (t : oneSlotPt S) (y' : Fin q)
    (z : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) (y : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) : ℂ :=
  pairReadAll Y (centreTurn Y e) (t, (cellWireLetterEquiv Y true).symm y')
    (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (z, y))

/-- **The block of the turned action of the centre at a pin**: `A_t(y' | v, y) = κ ℓ_t(y' | v, y)` on `Fin q`, the
host word read in the coordinates of its kept word. -/
def centreTurnBlock (κ : ℂ) (e : (HostY).obj ⟶ (HostY).obj) (t : oneSlotPt S) :
    Matrix (Fin q) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj) × Fin q) ℂ :=
  Matrix.of fun y' vy => κ * centreTurnEntry Y e t y' (cellKeptEquiv Y (HostY).obj vy.1)
    ((cellWireLetterEquiv Y true).symm vy.2)

/-- **The pin kernels of the passage of the pins through the host word**, in the coordinates of its kept word. -/
def hostKer (t s : oneSlotPt S) :
    Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj))
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj)) ℂ :=
  Matrix.of fun v v' => pinKernel (cellPairPassMat Y (HostY).obj) t t s (cellKeptEquiv Y (HostY).obj v)
    (cellKeptEquiv Y (HostY).obj v')

/-- **The block of the turned action absorbs the pin resolution beside the host word** (`centreTurn_read_in`):
`A_t (Σ_s K_s ⊗ Q_s) = A_t`. -/
theorem centreTurnBlock_absorb {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (κ : ℂ) (t : oneSlotPt S) :
    centreTurnBlock Y κ e t * (∑ s, hostKer Y t s ⊗ₖ cellWvPinBlock Y (cellPairPt S) s) = centreTurnBlock Y κ e t :=
  EndMoment.block_absorb_of_entry κ (cellKeptEquiv Y (HostY).obj) (cellWireLetterEquiv Y true) (centreTurnEntry Y e t)
    (fun m a z => pinKernel (cellPairPassMat Y (HostY).obj) t t m a z)
    (fun m y₁ y => passageBlock (cellPairPassMat Y (cellWv Y)) (cellPairPt S) m y₁ y)
    (fun m => cellWvPinBlock Y (cellPairPt S) m)
    (fun y' z y => centreTurn_read_in Y he t ((cellWireLetterEquiv Y true).symm y') z y) (fun _ _ _ => rfl)

/-- **The right leg of a chart landing in the cut, read at a pin, with the leg commuting with the pins**:
`r_m(y₁ | y₂, a) = (Q_m X_a)(y₁, y₂)`. -/
theorem legR_read_of_comm {Hc : Detectors.Alpha.AWords (LObjY)} {χ : Hc ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
    (a : Fine.wordTy (YB) ((CBaseY) Hc))
    (hc : ∀ s, cellWvPinBlock Y (cellPairPt S) s * cellLegRChart Y χ a =
      cellLegRChart Y χ a * cellWvPinBlock Y (cellPairPt S) s) (m : oneSlotPt S) (y₁ y₂ : Fin q) :
    pairReadAll Y (cellLegR Y χ) (m, (cellWireLetterEquiv Y true).symm y₁)
        (m, (cellAppendEquiv Y (cellWv Y) Hc).symm ((cellWireLetterEquiv Y true).symm y₂, a)) =
      (cellWvPinBlock Y (cellPairPt S) m * cellLegRChart Y χ a) y₁ y₂ := by
  have h1 := (cellLegR_rd_eq_cutRAct Y hχ m a ((cellWireLetterEquiv Y true).symm y₁)
    ((cellWireLetterEquiv Y true).symm y₂)).symm
  have h2 := congrFun (congrFun (cellMidR_legR_of_cut Y hχ hzχ m a) y₁) y₂
  have h3 : cellWvPinBlock Y (cellPairPt S) m * (cellWvPinBlock Y (cellPairPt S) m *
      (cellLegRChart Y χ a * cellWvPinBlock Y (cellPairPt S) m)) =
      cellWvPinBlock Y (cellPairPt S) m * cellLegRChart Y χ a := by
    rw [← hc m, ← Matrix.mul_assoc, cellWvPinBlock_copied_idem, ← Matrix.mul_assoc, cellWvPinBlock_copied_idem]
  exact h1.trans (h2.trans (congrFun (congrFun h3 y₁) y₂))

/-- **Every leg of the chart on the wire twin commutes with every pin block.** -/
theorem jHostChartW_pin_comm (a : Y.strandIdx) (s : oneSlotPt S) :
    cellWvPinBlock Y (cellPairPt S) s * cellLegRChart Y Y.jHostChartW a =
      cellLegRChart Y Y.jHostChartW a * cellWvPinBlock Y (cellPairPt S) s :=
  jHostChartW_legR_pin_comm Y a s

/-- **Every leg of `M ≫ χ` commutes with every pin block**, `χ` the chart on the wire twin. -/
theorem comp_jHostChartW_pin_comm (Mw : Y.jRealWord ⊗ Y.jRealWord ⟶ Y.jRealWord ⊗ Y.jRealWord)
    (hM : Mw.hom ∈ (EActY).actual) (a : Y.strandIdx) (s : oneSlotPt S) :
    cellWvPinBlock Y (cellPairPt S) s * cellLegRChart Y (Mw ≫ Y.jHostChartW) a =
      cellLegRChart Y (Mw ≫ Y.jHostChartW) a * cellWvPinBlock Y (cellPairPt S) s := by
  have h : cellLegRChart Y (Mw ≫ Y.jHostChartW) a =
      ∑ b, (cellPtRead Y).rd Mw (cellPairPt S, b) (cellPairPt S, a) • cellLegRChart Y Y.jHostChartW b :=
    (cellPtRead Y).chartAt_comp_submatrix Mw Y.jHostChartW rfl hM (jHostChartW_actual Y)
      (Equiv.refl (Fin q × Unit)) (cellPairPt S) (cellWireLetterEquiv Y true).symm a
  rw [h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, jHostChartW_pin_comm Y b s]

/-- **The closure read at a pin is the block sandwich of the coordinates**: at the pin `t` and
the last input `a`, `A_t (Σ_m K_m ⊗ Q_m X_a) A_tᴴ` is `|κ|²` times the closure of the turned action read at `t`. -/
theorem closure_block {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (κ : ℂ) (t : oneSlotPt S)
    (a : Y.strandIdx) :
    centreTurnBlock Y κ e t * (∑ s, hostKer Y t s ⊗ₖ
        (cellWvPinBlock Y (cellPairPt S) s * cellLegRChart Y Y.jHostChartW a)) * (centreTurnBlock Y κ e t)ᴴ =
      (star κ * κ) • Matrix.of fun y' y => pairReadAll Y (((AWY).adjoint (centreTurn Y e) ▷
        (Y.jRealWord ⊗ Y.jRealWord)) ≫ (α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).hom ≫
        ((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e) (t, (cellWireLetterEquiv Y true).symm y')
        (t, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm ((cellWireLetterEquiv Y true).symm y,
          a)) :=
  EndMoment.block_sandwich_of_entry κ (cellKeptEquiv Y (HostY).obj) (cellWireLetterEquiv Y true) (centreTurnEntry Y e t)
    (fun m b k => pinKernel (cellPairPassMat Y (HostY).obj) t t m b k)
    (fun m y₁ y₂ => pairReadAll Y (cellLegR Y Y.jHostChartW) (m, y₁)
      (m, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm (y₂, a)))
    (fun m => cellWvPinBlock Y (cellPairPt S) m * cellLegRChart Y Y.jHostChartW a) _
    (fun y' y => closure_read_entry Y he t ((cellWireLetterEquiv Y true).symm y')
      ((cellWireLetterEquiv Y true).symm y) a)
    (legR_read_of_comm Y (jHostChartW_actual Y) (realize_jHostChartW_lact Y) a (jHostChartW_pin_comm Y a))


/-- **The channel of the coordinates of the turned centre on the legs of the wire twin from the closure**
(Section 15): if the closure `(ℓ_κ* ⊗ 1) α (1 ⊗ r) ℓ_κ` of the scaled turned action
`ℓ_κ = κ • centreTurn e` is the right leg of `M ≫ χ` (`χ` the chart on the wire twin, `M` actual), then for any `E`
whose range fixes the turned action of the coordinates, the channel of the compressed coordinates
`A_z = Σ_j E(j, z) A_j` carries the leg `X_a` of `χ` to the leg of `M ≫ χ` at `a`. -/
theorem channel_legR_of_turnClosure {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (κ : ℂ)
    {Z : Type} [Fintype Z] (E : Matrix (openedIdx S (keptWord Y (HostY).obj)) Z ℂ)
    (hE : ∀ i, ∑ j, (E * Eᴴ) j i • centreTurnAct Y κ e j = centreTurnAct Y κ e i)
    (Mw : Y.jRealWord ⊗ Y.jRealWord ⟶ Y.jRealWord ⊗ Y.jRealWord) (hM : Mw.hom ∈ (EActY).actual)
    (h6 : ((AWY).adjoint (κ • centreTurn Y e) ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫
        (α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).hom ≫
        ((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ (κ • centreTurn Y e) =
      (cellWv Y ◁ Mw) ≫ cellLegR Y Y.jHostChartW)
    (a : Y.strandIdx) :
    EndMoment.channel (fun z => ∑ j, E j z • centreTurnAct Y κ e j) (cellLegRChart Y Y.jHostChartW a) =
      cellLegRChart Y (Mw ≫ Y.jHostChartW) a := by
  have hℓ := centreTurn_actual Y he
  have hr := cellLegR_actual Y (jHostChartW_actual Y)
  have hχ' : (Mw ≫ Y.jHostChartW).hom ∈ (EActY).actual := (EActY).comp_mem hM (jHostChartW_actual Y)
  have hz' : (AlphY).realize (Mw ≫ Y.jHostChartW).hom ≫ lact (PosEY) _ =
      (AlphY).realize (Mw ≫ Y.jHostChartW).hom := by
    have hc := Detectors.Alpha.Realized.realize_comp (AlphY) Mw.hom Y.jHostChartW.hom
    exact (congrArg (· ≫ lact (PosEY) _) hc).trans ((Category.assoc _ _ _).trans
      ((congrArg ((AlphY).realize Mw.hom ≫ ·) (realize_jHostChartW_lact Y)).trans hc.symm))
  have hT : ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
      (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord))).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) ((EActY).whiskerRight_mem _ hℓ)
  have hL := Chains.adjoint_whiskerRight_assoc (AWY) (H := Y.jRealWord ⊗ Y.jRealWord) (centreTurn Y e)
  have hL1' := (EActY).comp_mem ((EActY).adjoint_mem hT) ((EActY).comp_mem ((EActY).whiskerLeft_mem _ hr) hℓ)
  have hL1 : (((AWY).adjoint (centreTurn Y e) ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫
      (α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).hom ≫
      ((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e).hom ∈ (EActY).actual := by
    have h3 : ((AWY).adjoint (centreTurn Y e) ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫
        (α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).hom ≫
        ((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e =
        (AWY).adjoint ((α_ (HostY).obj (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
          (centreTurn Y e ▷ (Y.jRealWord ⊗ Y.jRealWord))) ≫
          (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e) :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (((HostY).obj ◁ cellLegR Y Y.jHostChartW) ≫ centreTurn Y e)) hL)
    exact (congrArg (fun f => f.hom ∈ (EActY).actual) h3).mpr hL1'
  have hR : (cellWv Y ◁ Mw) ≫ cellLegR Y Y.jHostChartW = cellLegR Y (Mw ≫ Y.jHostChartW) :=
    (cellLegR_comp Mw Y.jHostChartW).symm
  have hsm := (Chains.passClosure_smul (AWY) (centreTurn Y e) (cellLegR Y Y.jHostChartW) κ).symm.trans (h6.trans hR)
  have hcg := (congrArg (fun f => f.hom ∈ (EActY).actual) hsm).mpr (cellLegR_actual Y hχ')
  have hr6 : ∀ t, centreTurnBlock Y κ e t * (∑ s, hostKer Y t s ⊗ₖ
      (cellWvPinBlock Y (cellPairPt S) s * cellLegRChart Y Y.jHostChartW a)) * (centreTurnBlock Y κ e t)ᴴ =
      cellWvPinBlock Y (cellPairPt S) t * cellLegRChart Y (Mw ≫ Y.jHostChartW) a := by
    intro t
    refine (closure_block Y he κ t a).trans (Matrix.ext fun y' y => ?_)
    have h1 := pairReadAll_smul Y hL1 hcg (t, (cellWireLetterEquiv Y true).symm y')
      (t, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm ((cellWireLetterEquiv Y true).symm y, a))
    have h2 := congrFun (congrFun (congrArg (pairReadAll Y) hsm) (t, (cellWireLetterEquiv Y true).symm y'))
      (t, (cellAppendEquiv Y (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord)).symm ((cellWireLetterEquiv Y true).symm y, a))
    have h3 := legR_read_of_comm Y hχ' hz' a (comp_jHostChartW_pin_comm Y Mw hM a) t y' y
    exact h1.symm.trans (h2.trans h3)
  exact EndMoment.channel_of_read_cut (centreTurnBlock Y κ e) E (fun s => cellWvPinBlock Y (cellPairPt S) s)
    (fun s t => hostKer Y t s) (centreTurnBlock_absorb Y he κ) hE (sum_cellWvPinBlock Y)
    (cellLegRChart Y Y.jHostChartW a) (cellLegRChart Y (Mw ≫ Y.jHostChartW) a) hr6

end RNatCell

end SymPlGH.Evaluation.Odd.Record

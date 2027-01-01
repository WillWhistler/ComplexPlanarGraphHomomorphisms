module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedRead
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedPins
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMulPinRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairPassOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtReadBase
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turned action of the coordinates of the centre is multiplicative for the product of the code (Lemma 15.17)

Lemma 15.17 (the centre acts on the pair word by the host product, the pins
passing the host word), Lemma 15.17 (proof of (b): the product of the opened word after the base change).

The square of the turned action of the centre read at the pins (`centreTurn_pinned`) and the block of the passage of
the pins carried by the product of two actions (`centreTurn_pinSupp`) give the product of the action at `s` and the
action at `t` as the reading of the product of the code after the passage of the pins through the host word
(`centreTurn_prod_entry`). With the scale `κ s = a` (`s` the scale of `W.dualEnd`, `a` the scale of the product of the
code), the turned action of the coordinates of the opened host word is multiplicative for the product `mulW` of the
code at its opened word (`centreTurnAct_mul`, the `hmul` of `centreHostAction_placeAction`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

/-- A product with a reindexed identity on the right is a reindexing of the columns. -/
theorem mul_one_submatrix_inv_apply {A B C D : Type} [Fintype B] [DecidableEq C] (M : Matrix A B ℂ) (f : B → C)
    (finv : C → B) (hf : ∀ b, finv (f b) = b) (hf' : ∀ c, f (finv c) = c) (g : D → C) (r : A) (j : D) :
    (M * (1 : Matrix C C ℂ).submatrix f g) r j = M r (finv (g j)) := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (finv (g j))]
  · rw [hf']; simp
  · intro b _ hb
    have hne : f b ≠ g j := fun h => hb (by rw [← h, hf])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A sum over split coordinates against a factor beside the identity of the second coordinate. -/
theorem sum_whisker_entry {U Hh L : Type} [Fintype U] [Fintype Hh] [Fintype L] [DecidableEq L] (ap : U ≃ Hh × L)
    (g r : U → ℂ) (m : Hh → ℂ) (y : L) (hr : ∀ x y', r (ap.symm (x, y')) = m x * if y' = y then 1 else 0) :
    ∑ u, g u * r u = ∑ x, g (ap.symm (x, y)) * m x := by
  rw [← ap.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [hr]; simp
  · intro y' _ hy; rw [hr]; simp [hy]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- The entry of a sum of scaled scaled matrices. -/
theorem entry_sum_smul_smul {K R C : Type} [Fintype K] (a : K → ℂ) (c : ℂ) (P : K → Matrix R C ℂ) (r : R) (j : C) :
    (∑ k, a k • (c • P k)) r j = ∑ k, a k * (c * P k r j) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- A sum against an entry supported on one pin and one second coordinate. -/
theorem sum_pin_merge {P V : Type} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V] (R M : P × (V × V) → ℂ)
    (s : P) (v₂ : V) (B : P → V → ℂ) (hM : ∀ a x y, M (a, (x, y)) = if a = s ∧ y = v₂ then B a x else 0) :
    ∑ yy, R yy * M yy = ∑ x, R (s, (x, v₂)) * B s x := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single v₂]
    · rw [hM]; simp
    · intro y _ hy; rw [hM]; simp [hy]
    · intro h; exact absurd (Finset.mem_univ v₂) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun u _ => by rw [hM]; simp [ha]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- The entry of a sum of scaled matrices. -/
theorem sum_smul_matrix_apply {X R C : Type} [Fintype X] (c : X → ℂ) (M : X → Matrix R C ℂ) (r : R) (j : C) :
    (∑ v, c v • M v) r j = ∑ v, c v * M v r j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **The algebra of the product law of a turned action at the merged pins**: the scale `κ κ σ = κ a`, the reindexing of
the coordinates and the pin-diagonal product. -/
theorem turned_mul_algebra {P Vk H : Type} [Fintype P] [DecidableEq P] [Fintype Vk] [Fintype H] (kp : Vk ≃ H)
    (s : P) (κ a σ : ℂ) (hκ : κ * κ * σ = κ * a) (G : H → ℂ) (Rm : H → H → ℂ) (cs : H → ℂ)
    (Rm' : P → Vk → Vk → ℂ) (C : Vk → ℂ) (G' : P → Vk → ℂ) (M : P × Vk → ℂ)
    (hM : ∀ v, M v = a * ∑ x₁, Rm' v.1 v.2 x₁ * C x₁) (hR0 : ∀ p u x₁, p ≠ s → Rm' p u x₁ = 0)
    (hR : ∀ u x₁, Rm' s u x₁ = Rm (kp u) (kp x₁)) (hC : ∀ x₁, C x₁ = cs (kp x₁)) (hG : ∀ u, G' s u = G (kp u)) :
    κ * κ * (σ * ∑ k, cs k * ∑ x, G x * Rm x k) = ∑ v, M v * (κ * G' v.1 v.2) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [hM, hR, hC, hG]
    rw [← kp.sum_comp]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, ← kp.sum_comp]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x₁ _ => ?_
    linear_combination (cs (kp x₁) * G (kp u) * Rm (kp u) (kp x₁)) * hκ
  · intro p _ hp
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hM]
    simp [hR0 p u _ hp]
  · intro h; exact absurd (Finset.mem_univ s) h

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
  Notation.ιP Notation.MP Notation.CentreNY Notation.CentreY

/-! ### The product of two turned actions at the pins -/

set_option maxHeartbeats 400000 in
/-- The product of the code beside `Wᵛ` followed by the turned action, read at a pin, summed over the coordinates. -/
theorem centreTurn_mu_sum (s : oneSlotPt S) (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (k h₂ : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    ∑ u, pairReadAll Y (centreTurn Y (CentreY).e) (s, w) (s, u) *
      pairReadAll Y ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) (s, u)
        (s, (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
          ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, h₂), y)) =
      ∑ x, pairReadAll Y (centreTurn Y (CentreY).e) (s, w) (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (x, y)) *
        pairReadAll Y ((HostY).centreMul₀ (Mul₀Y)) (s, x)
          (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, h₂)) := by
  have hℓ := centreTurn_actual Y (zWordCode Y).he
  have hmu := (zWordCode Y).hmu
  have hWv : cellWireWords Y (cellWv Y) := rfl
  have hmuW : ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hmu
  have hg := (EActY).comp_mem hmuW hℓ
  exact Fine.sum_whisker_entry (cellAppendEquiv Y (HostY).obj (cellWv Y))
    (fun u => pairReadAll Y (centreTurn Y (CentreY).e) (s, w) (s, u))
    (fun u => pairReadAll Y ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) (s, u)
      (s, (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
        ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, h₂), y)))
    (fun x => pairReadAll Y ((HostY).centreMul₀ (Mul₀Y)) (s, x)
      (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, h₂))) y fun x y' =>
    (pairReadAll_whiskerRight_apply Y hmu hWv _ _).trans (by simp only [Equiv.apply_symm_apply])

/-- The reindexing of the coordinates of the inverse associator is inverse to its splitting (left). -/
theorem assocSplit_left (b : (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (((HostY).obj ⊗ (HostY).obj) ⊗ cellWv Y)))) :
    (fun c => (c.1, (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
      ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (c.2.1, c.2.2.1), c.2.2.2))) ((Prod.map id fun x =>
          ((cellAppendEquiv Y (HostY).obj (HostY).obj
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).1,
      ((cellAppendEquiv Y (HostY).obj (HostY).obj (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).2,
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).2))) b) = b := by
  obtain ⟨b₁, b₂⟩ := b
  simp only [Prod.map_apply, id, Prod.mk.eta, Equiv.symm_apply_apply]

include Y in
/-- The reindexing of the coordinates of the inverse associator is inverse to its splitting (right). -/
theorem assocSplit_right (c : (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (HostY).obj) × (Fine.wordTy (YB) ((CBaseY)
    (HostY).obj) × Fine.wordTy (YB) ((CBaseY) (cellWv Y)))))) : (Prod.map id fun x => ((cellAppendEquiv Y (HostY).obj
    (HostY).obj
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).1,
      ((cellAppendEquiv Y (HostY).obj (HostY).obj (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).2,
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).2))) ((fun c => (c.1, (cellAppendEquiv Y
            ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
      ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (c.2.1, c.2.2.1), c.2.2.2))) c) = c := by
  obtain ⟨c₁, c₂, c₃, c₄⟩ := c
  simp only [Prod.map_apply, id, Equiv.apply_symm_apply]

/-- The reindexing of the coordinates of the inverse associator at one entry. -/
theorem centreTurn_assoc_coord (s : oneSlotPt S) (y : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (k h₂ : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    (fun c => (c.1, (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
      ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (c.2.1, c.2.2.1), c.2.2.2))) ((Prod.map id fun x =>
          ((cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y) x).1,
      cellAppendEquiv Y (HostY).obj (cellWv Y) (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y) x).2)) (s,
          (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm (k, (cellAppendEquiv Y (HostY).obj (cellWv
          Y)).symm (h₂, y)))) = (s, (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm ((cellAppendEquiv
          Y (HostY).obj (HostY).obj).symm (k, h₂), y)) := by
  simp only [Prod.map_apply, id, Equiv.apply_symm_apply]

/-- The product with the reindexing of the inverse associator at one entry. -/
theorem centreTurn_assoc_entry (s : oneSlotPt S) (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (k h₂ : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    (pairReadAll Y (((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) *
      (1 : Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (HostY).obj) × (Fine.wordTy (YB) ((CBaseY) (HostY).obj)
          × Fine.wordTy (YB) ((CBaseY) (cellWv Y))))) (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (HostY).obj) ×
          (Fine.wordTy (YB) ((CBaseY) (HostY).obj) × Fine.wordTy (YB) ((CBaseY) (cellWv Y))))) ℂ).submatrix
      (Prod.map id fun x => ((cellAppendEquiv Y (HostY).obj (HostY).obj
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).1,
      ((cellAppendEquiv Y (HostY).obj (HostY).obj (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).2,
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).2)))
      (Prod.map id fun x => ((cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y) x).1,
      cellAppendEquiv Y (HostY).obj (cellWv Y) (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y) x).2))) (s, w)
      (s, (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm (k, (cellAppendEquiv Y (HostY).obj (cellWv
          Y)).symm (h₂, y))) =
      pairReadAll Y (((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) (s, w) (s, (cellAppendEquiv
          Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, h₂),
          y)) :=
  (Fine.mul_one_submatrix_inv_apply _ (Prod.map id fun x => ((cellAppendEquiv Y (HostY).obj (HostY).obj
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).1,
      ((cellAppendEquiv Y (HostY).obj (HostY).obj (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).1).2,
        (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y) x).2))) (fun c => (c.1, (cellAppendEquiv Y
            ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
      ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (c.2.1, c.2.2.1), c.2.2.2)))
    (assocSplit_left Y) (assocSplit_right Y) _ _ _).trans
    (congrArg (fun c => pairReadAll Y (((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) (s, w) c)
        (centreTurn_assoc_coord Y s y k h₂))

/-- The inverse associator before `(μ ▷ Wᵛ) ≫ ℓ` read at a pin: the reindexing of the coordinates. -/
theorem centreTurn_mu_assoc (s : oneSlotPt S) (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (k h₂ : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    pairReadAll Y (((α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫
      ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y)) ≫ centreTurn Y (CentreY).e) (s, w)
        (s, (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm
          (k, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (h₂, y))) =
      pairReadAll Y (((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) (s, w)
        (s, (cellAppendEquiv Y ((HostY).obj ⊗ (HostY).obj) (cellWv Y)).symm
          ((cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, h₂), y)) := by
  have hℓ := centreTurn_actual Y (zWordCode Y).he
  have hmu := (zWordCode Y).hmu
  have hmuW : ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hmu
  have hg := (EActY).comp_mem hmuW hℓ
  have e := (congrArg (pairReadAll Y) (Category.assoc (α_ (HostY).obj (HostY).obj (cellWv Y)).inv
    ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) (centreTurn Y (CentreY).e))).trans
    (pairReadAll_associator_inv_comp Y hg)
  exact (congrFun (congrFun e _) _).trans (centreTurn_assoc_entry Y s w y k h₂)

/-- `(μ ▷ Wᵛ) ≫ ℓ` read at a pin as the sum over the coordinates of `H ⊗ Wᵛ`. -/
theorem centreTurn_mu_comp (s : oneSlotPt S) (w : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (X : Fine.wordTy (YB) ((CBaseY) (((HostY).obj ⊗ (HostY).obj) ⊗ cellWv Y))) :
    pairReadAll Y (((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) ≫ centreTurn Y (CentreY).e) (s, w) (s, X) =
      ∑ u, pairReadAll Y (centreTurn Y (CentreY).e) (s, w) (s, u) *
        pairReadAll Y ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y) (s, u) (s, X) := by
  have hℓ := centreTurn_actual Y (zWordCode Y).he
  have hmu := (zWordCode Y).hmu
  have hmuW : ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hmu
  have hg := (EActY).comp_mem hmuW hℓ
  exact (congrFun (congrFun (pairReadAll_comp Y hmuW hℓ) _) _).trans
    (Fine.mul_apply_pinDiag _ _ (pairReadAll_pinDiag' Y hℓ) s s w X)

/-- **The reading of `(α⁻¹ ≫ (μ ▷ Wᵛ)) ≫ ℓ` at a pin**: `Σ_x ℓ_s(w | x, y) μ_s(x | k, h)`. -/
theorem centreTurn_mu_read (s : oneSlotPt S) (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y)))
    (k h₂ : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    pairReadAll Y (((α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫
      ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y)) ≫ centreTurn Y (CentreY).e) (s, w)
        (s, (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm
          (k, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (h₂, y))) =
      ∑ x, pairReadAll Y (centreTurn Y (CentreY).e) (s, w) (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (x, y)) *
        pairReadAll Y ((HostY).centreMul₀ (Mul₀Y)) (s, x)
          (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, h₂)) :=
  (centreTurn_mu_assoc Y s w y k h₂).trans ((centreTurn_mu_comp Y s w _).trans (centreTurn_mu_sum Y s w y k h₂))

/-- The pinned square of the turned action at one entry. -/
theorem centreTurn_pin_entry (s t : oneSlotPt S) (z h₂ : Fine.wordTy (YB) ((CBaseY) (HostY).obj))
    (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    ∑ y₁, pairReadAll Y (centreTurn Y (CentreY).e) (s, w) (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (z, y₁)) *
        pairReadAll Y (centreTurn Y (CentreY).e) (t, y₁) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (h₂, y)) =
      ∑ k, star (cellPairPassMat Y (HostY).obj (z, t) (s, k)) * ((sY) *
          pairReadAll Y (((α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫
            ((HostY).centreMul₀ (Mul₀Y) ▷ cellWv Y)) ≫ centreTurn Y (CentreY).e) (s, w)
              (s, (cellAppendEquiv Y (HostY).obj ((HostY).obj ⊗ cellWv Y)).symm
                (k, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (h₂, y)))) := by
  have h1 := (centreTurn_pinSupp Y (zWordCode Y).he s t z).symm.trans (centreTurn_pinned Y s z t)
  have h2 := congrFun (congrFun h1 w) ((cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (h₂, y))
  have h3 := h2.trans (Fine.entry_sum_smul_smul _ _ _ _ _)
  simp only [Matrix.mul_apply, Matrix.of_apply] at h3
  exact h3

/-- **The product of the turned action of the centre at `s` with the action at `t`, entry by entry**
    (Lemma 15.17): `Σ_y₁ ℓ_s((w), (z, y₁)) ℓ_t((y₁), (h, y)) = s Σ_k c̄((z, t), (s, k)) Σ_x ℓ_s((w),
    (x, y)) μ_s((x), (k,
    h))`,
`μ` the unscaled product of the code of the centre. -/
theorem centreTurn_prod_entry (s t : oneSlotPt S) (z h₂ : Fine.wordTy (YB) ((CBaseY) (HostY).obj))
    (w y : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    ∑ y₁, pairReadAll Y (centreTurn Y (CentreY).e) (s, w) (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (z, y₁)) *
        pairReadAll Y (centreTurn Y (CentreY).e) (t, y₁) (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (h₂, y)) =
      (sY) * ∑ k, star (cellPairPassMat Y (HostY).obj (z, t) (s, k)) *
        ∑ x, pairReadAll Y (centreTurn Y (CentreY).e) (s, w) (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (x,
            y)) *
          pairReadAll Y ((HostY).centreMul₀ (Mul₀Y)) (s, x)
            (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, h₂)) := by
  refine (centreTurn_pin_entry Y s t z h₂ w y).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := centreTurn_mu_read Y s w y k h₂
  linear_combination (star (cellPairPassMat Y (HostY).obj (z, t) (s, k)) * (sY)) * hk

/-- The conjugate entry of the passage of the pins through a word is the transposed entry (its blocks are
self-adjoint). -/
theorem cellPairPassMat_star_entry (U : Detectors.Alpha.AWords (LObjY)) (z k : Fine.wordTy (YB) ((CBaseY) U))
    (s t : oneSlotPt S) : star (cellPairPassMat Y U (z, t) (s, k)) = cellPairPassMat Y U (k, t) (s, z) := by
  have hh := ((cellPairPassMat_magic Y U).hermitian t s).eq
  have e := congrFun (congrFun hh k) z
  simp only [Matrix.conjTranspose_apply, passageBlock] at e
  exact e

/-- The entry of the product of two turned actions of the coordinates as a sum over the letter. -/
theorem centreTurnAct_mul_entry (κ : ℂ) (s t : oneSlotPt S)
    (k₁ v₂ : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (HostY).obj)) (y' y : Fin q) :
    (centreTurnAct Y κ (CentreY).e (s, k₁) * centreTurnAct Y κ (CentreY).e (t, v₂)) y' y =
      κ * κ * ∑ y₁, pairReadAll Y (centreTurn Y (CentreY).e) (s, (cellWireLetterEquiv Y true).symm y')
          (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (cellKeptEquiv Y (HostY).obj k₁, y₁)) *
        pairReadAll Y (centreTurn Y (CentreY).e) (t, y₁)
          (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (cellKeptEquiv Y (HostY).obj v₂,
            (cellWireLetterEquiv Y true).symm y)) := by
  rw [Matrix.mul_apply]
  unfold centreTurnAct Codes.pinReadAct
  have hc := Equiv.sum_comp (cellWireLetterEquiv Y true).symm (fun y₁ =>
    pairReadAll Y (centreTurn Y (CentreY).e) (s, (cellWireLetterEquiv Y true).symm y')
      (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (cellKeptEquiv Y (HostY).obj k₁, y₁)) *
    pairReadAll Y (centreTurn Y (CentreY).e) (t, y₁)
      (t, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (cellKeptEquiv Y (HostY).obj v₂,
        (cellWireLetterEquiv Y true).symm y)))
  exact (Finset.sum_congr rfl fun j _ => by ring).trans ((Finset.mul_sum _ _ _).symm.trans (congrArg (κ * κ * ·) hc))

/-- The passage of the one-slot algebra through a word at one entry, through the pins of the cell. -/
theorem passOld_entry {U : Detectors.Alpha.AWords (LObjY)}
    (x k₁ : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)) (s t : oneSlotPt S) :
    pairPassage (oldWordCarrier S (keptWord Y U)) (x, t) (s, k₁) =
      cellPairPassMat Y U (cellKeptEquiv Y U x, t) (s, cellKeptEquiv Y U k₁) := by
  have h := congrFun (congrFun (cellPairPass_old Y U) (x, t)) (s, k₁)
  rw [Matrix.submatrix_apply] at h
  exact h.symm

/-- **The product of a code of the cell at its opened word at two coordinates**, through the merged pins and the
passage of the pins through its word. -/
theorem CellWordCode.mulW_pin {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) (s t : oneSlotPt S)
    (k₁ v₂ : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)) (v : openedIdx S (keptWord Y U)) :
    K.mulW v ((s, k₁), (t, v₂)) =
      K.a * ∑ x, pairReadAll Y mu (v.1, cellKeptEquiv Y U v.2)
        (s, (cellAppendEquiv Y U U).symm (cellKeptEquiv Y U x, cellKeptEquiv Y U v₂)) *
          cellPairPassMat Y U (cellKeptEquiv Y U x, t) (s, cellKeptEquiv Y U k₁) := by
  have h := CellWordCode.mulW_eq_pinMerge Y K v ((s, k₁), (t, v₂))
  have h2 := Fine.sum_pin_merge (fun yy => K.rhatMul v yy)
    (fun yy => pinMerge S (keptWord Y U) yy ((s, k₁), (t, v₂))) s v₂
    (fun a x => pairPassage (oldWordCarrier S (keptWord Y U)) (x, t) (a, k₁))
    (fun a x y => pinMerge_apply S (keptWord Y U) a x y s k₁ t v₂)
  exact h.trans (congrArg (K.a * ·) (h2.trans (Finset.sum_congr rfl fun x _ =>
    congrArg₂ (· * ·) (CellWordCode.rhatMul_apply Y K v (s, (x, v₂))) (passOld_entry Y x k₁ s t))))

set_option maxHeartbeats 400000 in
/-- **The turned action of the coordinates of the opened host word is multiplicative for the product of the code of
the centre** (Lemma 15.17; the `hmul` of `centreHostAction_placeAction`): for a scale with
`κ κ s = κ a`, `A_w A_w' = ∑ v, mulW(v, (w, w')) A_v` for `A = centreTurnAct κ e`. -/
theorem centreTurnAct_mul (κ : ℂ) (hκ : κ * κ * (sY) = κ * (zWordCode Y).a)
    (w w' : openedIdx S (keptWord Y (HostY).obj)) :
    centreTurnAct Y κ (CentreY).e w * centreTurnAct Y κ (CentreY).e w' =
      ∑ v, (zWordCode Y).mulW v (w, w') • centreTurnAct Y κ (CentreY).e v := by
  obtain ⟨s, k₁⟩ := w
  obtain ⟨t, v₂⟩ := w'
  have hmu := (zWordCode Y).hmu
  ext y' y
  have hL := centreTurnAct_mul_entry Y κ s t k₁ v₂ y' y
  have hP := centreTurn_prod_entry Y s t (cellKeptEquiv Y (HostY).obj k₁) (cellKeptEquiv Y (HostY).obj v₂)
    ((cellWireLetterEquiv Y true).symm y') ((cellWireLetterEquiv Y true).symm y)
  have hA := Fine.turned_mul_algebra (cellKeptEquiv Y (HostY).obj) s κ (zWordCode Y).a (sY) hκ
    (fun x => pairReadAll Y (centreTurn Y (CentreY).e) (s, (cellWireLetterEquiv Y true).symm y')
      (s, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (x, (cellWireLetterEquiv Y true).symm y)))
    (fun x k => pairReadAll Y ((HostY).centreMul₀ (Mul₀Y)) (s, x)
      (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (k, cellKeptEquiv Y (HostY).obj v₂)))
    (fun k => star (cellPairPassMat Y (HostY).obj (cellKeptEquiv Y (HostY).obj k₁, t) (s, k)))
    (fun p u x₁ => pairReadAll Y ((HostY).centreMul₀ (Mul₀Y)) (p, cellKeptEquiv Y (HostY).obj u)
      (s, (cellAppendEquiv Y (HostY).obj (HostY).obj).symm (cellKeptEquiv Y (HostY).obj x₁,
        cellKeptEquiv Y (HostY).obj v₂)))
    (fun x₁ => cellPairPassMat Y (HostY).obj (cellKeptEquiv Y (HostY).obj x₁, t) (s, cellKeptEquiv Y (HostY).obj k₁))
    (fun p u => pairReadAll Y (centreTurn Y (CentreY).e) (p, (cellWireLetterEquiv Y true).symm y')
      (p, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (cellKeptEquiv Y (HostY).obj u,
        (cellWireLetterEquiv Y true).symm y)))
    (fun v => (zWordCode Y).mulW v ((s, k₁), (t, v₂))) (CellWordCode.mulW_pin Y (zWordCode Y) s t k₁ v₂)
    (fun p u x₁ hp => pairReadAll_pinDiag' Y hmu p s _ _ hp) (fun u x₁ => rfl)
    (fun x₁ => (cellPairPassMat_star_entry Y (HostY).obj (cellKeptEquiv Y (HostY).obj k₁)
      (cellKeptEquiv Y (HostY).obj x₁) s t).symm) (fun u => rfl)
  have hR := Fine.sum_smul_matrix_apply (fun v => (zWordCode Y).mulW v ((s, k₁), (t, v₂)))
    (fun v => centreTurnAct Y κ (CentreY).e v) y' y
  have hR2 : ∑ v, (zWordCode Y).mulW v ((s, k₁), (t, v₂)) * centreTurnAct Y κ (CentreY).e v y' y =
      ∑ v : openedIdx S (keptWord Y (HostY).obj), (zWordCode Y).mulW v ((s, k₁), (t, v₂)) *
        (κ * pairReadAll Y (centreTurn Y (CentreY).e) (v.1, (cellWireLetterEquiv Y true).symm y')
          (v.1, (cellAppendEquiv Y (HostY).obj (cellWv Y)).symm (cellKeptEquiv Y (HostY).obj v.2,
            (cellWireLetterEquiv Y true).symm y))) :=
    Finset.sum_congr rfl fun v _ => rfl
  exact hL.trans ((congrArg (κ * κ * ·) hP).trans (hA.trans (hR2.symm.trans hR.symm)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record

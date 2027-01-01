module

public import SymPlGH.Paper.Section17StepsSlidingClass
public import SymPlGH.Evaluation.Frames.CarrierUnit
public import SymPlGH.Core.JointRegularCableNaturality
/-!
# Lemma 17.13: the building blocks have the two properties

The unit wire, the label wire of the grades (the code `s`, with its numbers) and the tensor product of two wires.
The building blocks of Lemma 17.13 commute with the right action of `𝒩` and slide through every colour wire:

* `good_lift`: the map `1 ⊗ f` for a structural map `f` (a map of carriers natural for every code);
* `good_atnum`: the map `η ⊗ v ↦ η ι_γ(v)` of `𝒩 ⊗ L` to `𝒩`, Lemma 13.19(c);
* `good_atnumAdj`: its adjoint, `η ↦ ∑_δ η ι_γ(k_δ) ⊗ k_δ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-- The unit wire. -/
abbrev Wire.unit : Wire F := ⟨Unit, CodeFamily.Carrier.unitC F⟩

/-- The label wire of the code `s`. -/
abbrev Wire.label : Wire F := ⟨F.X s, F.lineCarrier s⟩

variable {F}

/-- The tensor product of two wires. -/
abbrev Wire.tensor (A B : Wire F) : Wire F := ⟨A.Y × B.Y, A.P.tensor B.P⟩

variable (F)

/-! ### Right multiplications -/

theorem prod_unit_l {x : H → ℂ} (hx : InN F s n x) : prod F s n (F.regularUnit s n) x = x := by
  rw [← rightMulM_mulVec_eq_prod, rightMulM_unit F s n hx]

theorem rightMulM_mul_rightMulM (x y : H → ℂ) :
    rightMulM m x * rightMulM m y = rightMulM m (prod F s n y x) := by
  refine mat_ext_mulVec F s n fun z => ?_
  rw [← Matrix.mulVec_mulVec, rightMulM_mulVec_eq_prod, rightMulM_mulVec_eq_prod, rightMulM_mulVec_eq_prod,
    prod_assoc]

theorem eq_of_rightMulM_eq {x y : H → ℂ} (hx : InN F s n x) (hy : InN F s n y)
    (h : rightMulM m x = rightMulM m y) : x = y := by
  rw [← rightMulM_unit F s n hx, ← rightMulM_unit F s n hy, h]

theorem rightMulM_sum' {ι : Type} [Fintype ι] (x : ι → H → ℂ) :
    rightMulM m (∑ i, x i) = ∑ i, rightMulM m (x i) := rightMulM_sum m Finset.univ x

/-! ### The passage through the colour wire keeps the unit -/

section Passing

variable {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK)

theorem colPassK_unit (u' u : YK) :
    colPassK F s n K u' u (F.regularUnit s n) = if u' = u then F.regularUnit s n else 0 := by
  have nat := (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n K).2.2.2.1
  funext k
  have h := congrFun (congrFun nat (u', k)) ((), u)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at h
  have l : ∀ x : H, ∑ x₁, projectedMatrixPassage O (orderedCablePassage (K.pass s) (n + 2))
      (u', k) (x, x₁) *
      (physicalRegularProductUnit (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s)
        (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s) x () * if x₁ = u then 1 else 0) =
      projectedMatrixPassage O (orderedCablePassage (K.pass s) (n + 2)) (u', k) (x, u) *
        F.regularUnit s n x := by
    intro x
    rw [Finset.sum_eq_single u]
    · simp [CodeFamily.regularUnit]
    · intro b _ hb; simp [hb]
    · simp
  rw [Fintype.sum_congr _ _ l] at h
  rw [Finset.sum_eq_single u' (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at h
  simp only [ite_true, one_mul, Fintype.univ_unit, Finset.sum_singleton] at h
  show ∑ x, projectedMatrixPassage O (orderedCablePassage (K.pass s) (n + 2)) (u', k) (x, u) *
    F.regularUnit s n x = _
  rw [h]
  by_cases e : u' = u
  · subst e; simp [unitCarrierPassage, Matrix.one_apply, CodeFamily.regularUnit]
  · simp [e, unitCarrierPassage, Matrix.one_apply]

theorem colPassK_inN (u' u : YK) (x : H → ℂ) : InN F s n (colPassK F s n K u' u x) := by
  have hO : ((1 : Matrix YK YK ℂ) ⊗ₖ O) * numK F s n K = numK F s n K := by
    unfold numK numPass projectedMatrixPassage
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, F.regularProjection_idem s n]
  funext k
  simp only [Matrix.mulVec, dotProduct, colPassK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e := congrFun (congrFun hO (u', k)) (h, u)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [← e, Finset.sum_mul]
  rw [Finset.sum_eq_single u']
  · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

end Passing

theorem colPass_unit (c : σ) (u' u : F.X c) :
    col_pass F s n c u' u (F.regularUnit s n) = if u' = u then F.regularUnit s n else 0 :=
  colPassK_unit F s n (F.lineCarrier c) u' u

theorem colPass_inN (c : σ) (u' u : F.X c) (x : H → ℂ) : InN F s n (col_pass F s n c u' u x) :=
  colPassK_inN F s n (F.lineCarrier c) u' u x

/-! ### The unit wire -/

theorem pv_unit {w : H → ℂ} (hw : InN F s n w) (a b : Unit) : (Wire.unit F).pv s n a b w = w := by
  show passVec F s n ((Wire.unit F).P.pass s) a b w = w
  rw [passVec_eq_cable F s n _ _ _ hw]
  have e : (Wire.unit F).P.pass s = coordinateCodeExchange (D := F.X s) (X := Unit) := rfl
  rw [e, orderedCablePassage_coordinateCodeExchange]
  funext t
  rw [Finset.sum_eq_single t]
  · simp [coordinateCodeExchange, Matrix.conjTranspose_apply, Matrix.one_apply]
  · intro b _ hb; simp [coordinateCodeExchange, Matrix.conjTranspose_apply, Matrix.one_apply, hb]
  · simp

/-- The passage of a wire `K` through the unit wire. -/
abbrev unitPassK (YK : Type) [Fintype YK] [DecidableEq YK] : Matrix (Unit × YK) (YK × Unit) ℂ :=
  coordinateCodeExchange (D := YK) (X := Unit)

theorem passK_unit {YK : Type} [Fintype YK] [DecidableEq YK] (u' : YK) (a b : Unit) (u : YK) :
    passK (unitPassK YK) u' a b u = if u' = u then 1 else 0 := by
  simp only [passK, Matrix.conjTranspose_apply, coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, id_eq, Prod.mk.injEq]
  by_cases e : u' = u
  · subst e; simp
  · simp [e, Ne.symm e]

theorem wp_unit (c : σ) (u' : F.X c) (a b : Unit) (u : F.X c) :
    (Wire.unit F).wp c u' a b u = if u' = u then 1 else 0 := by
  simp only [Wire.wp, wirePass, Wire.unit, CodeFamily.Carrier.unitC, Matrix.conjTranspose_apply,
    coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    id_eq, Prod.mk.injEq]
  by_cases e : u' = u
  · subst e; simp
  · simp [e, Ne.symm e]

/-! ### Tensor products of wires -/

theorem pv_tensor (A B : Wire F) (a₁ y₁ : A.Y) (a₂ y₂ : B.Y) {w : H → ℂ} (hw : InN F s n w) :
    (A.tensor B).pv s n (a₁, a₂) (y₁, y₂) w = A.pv s n a₁ y₁ (B.pv s n a₂ y₂ w) :=
  passVec_tensor F s n A.P B.P a₁ y₁ a₂ y₂ hw

theorem wp_tensor (A B : Wire F) (c : σ) (u' : F.X c) (a₁ y₁ : A.Y) (a₂ y₂ : B.Y) (u : F.X c) :
    (A.tensor B).wp c u' (a₁, a₂) (y₁, y₂) u = ∑ v, A.wp c u' a₁ y₁ v * B.wp c v a₂ y₂ u := by
  simp only [Wire.wp, wirePass, Wire.tensor, CodeFamily.Carrier.tensor_pass, successiveCarrierPassage_adjoint]
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]

/-! ### The map `1 ⊗ f` -/

/-- The elements of `1 ⊗ f`: `f(a, b) 1_𝒩`. -/
def liftT {A B : Wire F} (f : Matrix B.Y A.Y ℂ) : B.Y → A.Y → H → ℂ := fun a b => f a b • F.regularUnit s n

/-- **`1 ⊗ f` slides through a wire `K`** when `f` commutes with the passages of `K` through the two wires. -/
theorem slidesK_lift {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK) (A B : Wire F)
    (f : Matrix B.Y A.Y ℂ) {SA : Matrix (A.Y × YK) (YK × A.Y) ℂ} {SB : Matrix (B.Y × YK) (YK × B.Y) ℂ}
    (nat : SB * ((1 : Matrix YK YK ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix YK YK ℂ)) * SA)
    (hA : SA * SAᴴ = 1) (hB : SBᴴ * SB = 1) :
    SlidesK F s n K SA SB (liftT F s n f) := by
  intro u'' a' y u
  have inv := matrixCarrierNaturality_inverse _ _ f nat hA hB
  have e := congrFun (congrFun inv (u'', a')) (y, u)
  simp only [MatrixPassNatural, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply] at e
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  rw [Finset.sum_eq_single u'' (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at e
  simp only [ite_true] at e
  simp only [liftT, colPassK_smul, colPassK_unit, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, smul_smul]
  simp only [← Finset.sum_smul]
  congr 1
  simp only [passK]
  rw [e]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **`1 ⊗ f` has the two properties**, for a structural map `f` (Lemma 13.19(d) and the passages of `f`). -/
theorem good_lift (A B : Wire F) (f : Matrix B.Y A.Y ℂ) (hf : CodeFamily.Carrier.Hom A.P B.P f) :
    Good F s n A B (liftT F s n f) := by
  have unitN := inN_unit F s n
  refine ⟨fun a b => inN_smul F s n _ unitN, fun w hw a b => ?_, fun c => ?_⟩
  · -- the right action
    have nat : B.P.pass s * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ f) =
        (f ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * A.P.pass s :=
      (matrixCarrierNaturality_iff_block _ _ f).mpr (fun a b => hf s a b)
    have h : ((1 : Matrix H H ℂ) ⊗ₖ f) * rightAct F s n (A.P.pass s) w =
        rightAct F s n (B.P.pass s) w * ((1 : Matrix H H ℂ) ⊗ₖ f) :=
      (SymPlGH.Paper.AdjoiningNumbering.numbering_carrierMap F s n A.P B.P f nat w).2
    have hb := congrArg (fun M => numBlock F s n M a b) h
    simp only [block_mul, block_one_kron, block_rightAct, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at hb
    have hv := congrArg (fun M => M *ᵥ F.regularUnit s n) hb
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, rightMulM_unit F s n (passVec_inN F s n _ _ _ _)] at hv
    simp only [liftT, prod_smul_r, prod_smul_l, prod_unit F s n _ (passVec_inN F s n _ _ _ _),
      prod_unit_l F s n (passVec_inN F s n _ _ _ _)]
    exact hv
  · -- the passage through the colour wire
    have nat : B.P.pass c * ((1 : Matrix (F.X c) (F.X c) ℂ) ⊗ₖ f) =
        (f ⊗ₖ (1 : Matrix (F.X c) (F.X c) ℂ)) * A.P.pass c :=
      (matrixCarrierNaturality_iff_block _ _ f).mpr (fun a b => hf c a b)
    exact slidesK_lift F s n (F.lineCarrier c) A B f nat (A.P.unitary c).2 (B.P.unitary c).1

/-! ### The maps at the numbers -/

/-- The elements of `atnum γ : 𝒩 ⊗ L → 𝒩`, `η ⊗ v ↦ η ι_γ(v)`: `ι_γ(k_v)`. -/
def atnumT (i : Fin (n + 2)) : (Wire.unit F).Y → (Wire.label F s).Y → H → ℂ := fun _ v => iota F s n i v

/-- The elements of the adjoint of `atnum γ`. -/
def atnumAdjT (i : Fin (n + 2)) : (Wire.label F s).Y → (Wire.unit F).Y → H → ℂ := fun v _ => iota F s n i v

theorem rightImage_eq (x : F.X s) (i : Fin (n + 2)) :
    SymPlGH.Paper.NumberedWires.rightImage F s n x i = rightMulM m (iota F s n i x) := rfl

theorem iota_inN (i : Fin (n + 2)) (x : F.X s) : InN F s n (iota F s n i x) :=
  regularProjection_iota F s n i x

section Passing

variable {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK)

/-- **The passage of `ι_γ(v)` through a wire `K`** is `ι_γ` of the passage of `v` (Lemma 13.19(b)); the label
wire passes `K` by the inverse of the passage of `K` through it, `S_L = (K.pass s)ᴴ`. -/
theorem colPassK_iota (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) (u'' u : YK) (y : F.X s) :
    colPassK F s n K u'' u (iota F s n i y) = ∑ y', passK (K.pass s)ᴴ u'' y' y u • iota F s n i y' := by
  have h := numPass_slotMat F s n full K i
  funext k
  have e := congrFun (congrFun h (u'', k)) (y, u)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at e
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  rw [Finset.sum_eq_single u'' (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at e
  simp only [ite_true] at e
  calc colPassK F s n K u'' u (iota F s n i y) k
      = ∑ x, numPass F s n (K.pass s) (u'', k) (x, u) * NumberedWires.slotMat F s n i x y := rfl
    _ = ∑ x, NumberedWires.slotMat F s n i k x * K.pass s (u'', x) (y, u) := e
    _ = _ := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, passK, Matrix.conjTranspose_conjTranspose, iota,
          NumberedWires.slotMat, Matrix.of_apply]
        ring

/-- **`atnum γ` slides through `K`.** -/
theorem slidesK_atnum (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) :
    SlidesK F s n K (A := Wire.label F s) (B := Wire.unit F) (K.pass s)ᴴ (unitPassK YK) (atnumT F s n i) := by
  intro u'' a' y u
  simp only [atnumT, passK_unit, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Fintype.univ_unit, Finset.sum_singleton]
  exact (colPassK_iota F s n K full i u'' u y).symm

/-- **The adjoint of `atnum γ` slides through `K`.** -/
theorem slidesK_atnumAdj (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) :
    SlidesK F s n K (A := Wire.unit F) (B := Wire.label F s) (unitPassK YK) (K.pass s)ᴴ (atnumAdjT F s n i) := by
  intro u'' a' y u
  have magic := K.magic s
  have blk : ∀ (x : YK) (y' y : F.X s) (z : YK), passK (K.pass s)ᴴ x y' y z = passageBlock (K.pass s) y' y x z := by
    intro x y' y z
    simp only [passK, Matrix.conjTranspose_conjTranspose, passageBlock]
  simp only [atnumAdjT, passK_unit, ite_smul, one_smul, zero_smul, Fintype.univ_unit, Finset.sum_singleton,
    colPassK_iota F s n K full i, Finset.smul_sum, smul_smul]
  have key : ∀ y' : F.X s, ∑ a, ∑ u', passK (K.pass s)ᴴ u' a' a u * passK (K.pass s)ᴴ u'' y' a u' =
      if y' = a' then (if u'' = u then 1 else 0) else 0 := by
    intro y'
    simp only [blk]
    have e : ∀ a, ∑ u', passageBlock (K.pass s) a' a u' u * passageBlock (K.pass s) y' a u'' u' =
        (passageBlock (K.pass s) y' a * passageBlock (K.pass s) a' a) u'' u := by
      intro a; rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e, magic.columnProduct]
    by_cases h : y' = a'
    · subst h
      simp only [ite_true]
      rw [← Matrix.sum_apply, magic.rowSum, Matrix.one_apply]
    · simp [h]
  calc (if u'' = u then iota F s n i a' else 0)
      = ∑ y', (∑ a, ∑ u', passK (K.pass s)ᴴ u' a' a u * passK (K.pass s)ᴴ u'' y' a u') •
          iota F s n i y' := by
        simp only [key, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = _ := by
        simp only [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]

end Passing

/-- The label wire passes the colour wire `c` by the inverse of the passage of `c` through it. -/
theorem label_pass (c : σ) : (Wire.label F s).P.pass c = ((F.lineCarrier c).pass s)ᴴ := by
  simp only [Wire.label, CodeFamily.lineCarrier_pass]
  exact F.opposite s c

/-- **The passage of `ι_γ(v)` through the colour wire** is `ι_γ` of the passage of `v` (Lemma 13.19(b)). -/
theorem colPass_iota (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) (c : σ) (u'' u : F.X c)
    (y : F.X s) :
    col_pass F s n c u'' u (iota F s n i y) = ∑ y', (Wire.label F s).wp c u'' y' y u • iota F s n i y' := by
  have h := colPassK_iota F s n (F.lineCarrier c) full i u'' u y
  have hl : ∀ a b c' d, (Wire.label F s).wp c a b c' d = passK ((F.lineCarrier c).pass s)ᴴ a b c' d := by
    intro a b c' d
    simp only [Wire.wp, wirePass, passK]
    rw [label_pass]
  simp only [hl]
  exact h

/-- **`atnum γ` has the two properties.** -/
theorem good_atnum (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) :
    Good F s n (Wire.label F s) (Wire.unit F) (atnumT F s n i) := by
  refine ⟨fun _ v => iota_inN F s n i v, fun w hw a b => ?_, fun c => ?_⟩
  · have h := rightImage_slide' F s n full i hw b
    simp only [rightImage_eq, rightMulM_mul_rightMulM, ← rightMulM_sum'] at h
    simp only [atnumT, Fintype.univ_unit, Finset.sum_singleton, pv_unit F s n hw]
    exact eq_of_rightMulM_eq F s n (inN_sum F s n _ fun _ => prod_inN F s n _ _) (prod_inN F s n _ _) h
  · have h := slidesK_atnum F s n (F.lineCarrier c) full i
    rw [← label_pass] at h
    exact h

/-- **The adjoint of `atnum γ` has the two properties.** -/
theorem good_atnumAdj (full : Fintype.card (F.X s) = n + 2) (i : Fin (n + 2)) :
    Good F s n (Wire.unit F) (Wire.label F s) (atnumAdjT F s n i) := by
  refine ⟨fun v _ => iota_inN F s n i v, fun w hw a b => ?_, fun c => ?_⟩
  · have h := rightImage_slide F s n full i hw a
    simp only [rightImage_eq, rightMulM_mul_rightMulM, ← rightMulM_sum'] at h
    simp only [atnumAdjT, Fintype.univ_unit, Finset.sum_singleton, pv_unit F s n hw]
    exact (eq_of_rightMulM_eq F s n (inN_sum F s n _ fun _ => prod_inN F s n _ _) (prod_inN F s n _ _) h).symm
  · have h := slidesK_atnumAdj F s n (F.lineCarrier c) full i
    rw [← label_pass] at h
    exact h

end SymPlGH.Paper.Section17Steps

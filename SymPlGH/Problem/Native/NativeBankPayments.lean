module

public import SymPlGH.Problem.Marked.MarkedOwnerPayment
public import SymPlGH.Problem.Placed.PlacedCurrentBanks

/-!
# The exact marked payment of the bank rows

Each occupied identity uses its original projector. Each same-shore
expansion uses the genuine reflected product, and each interchange
uses the reflected transport. The product row has three chart lengths
in its literal read. The output-to-input length ratio uses one of
them, leaving the field-valued atom size in its payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.TwoSorted.NativeBankShoreData
open SymPlGH.NativeOwner
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {embed : P.field.K →+* ℂ}
  {side probeSide : Bool} {colour probeColour : I ↪ (Fin l ⊕ Fin r)}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "E" => MarkedOwnerCut.Category R embed

/-- Read a supported map back in the full numbered word. -/
theorem MarkedOwnerCut.Chart.fullRead_eq {A B : E}
    (J : Chart R embed A) (K : Chart R embed B) (f : A ⟶ B) :
    fullRead R embed f = K.matrix * J.read K f * J.matrixᴴ := by
  have source : fullRead R embed f * (J.matrix * J.matrixᴴ) = fullRead R embed f := by
    rw [← J.projector, ← fullRead_comp, Category.id_comp]
  have target : (K.matrix * K.matrixᴴ) * fullRead R embed f = fullRead R embed f := by
    rw [← K.projector, ← fullRead_comp, Category.comp_id]
  unfold Chart.read
  rw [show K.matrix * (K.matrixᴴ * fullRead R embed f * J.matrix) * J.matrixᴴ =
      (K.matrix * K.matrixᴴ) * fullRead R embed f * (J.matrix * J.matrixᴴ) by
        simp only [Matrix.mul_assoc], target, source]

/-- The positive coordinate length of every selected atom on one shore. -/
def NativeBankShoreData.labelGauge : ℂˣ :=
  Units.mk0 (C.codeAtomLength D.root) (C.atomChartLength_live D.root)

/-- The old physical word and its common atom length. -/
abbrev NativeBankShoreData.labelCut (x : D.Label) : MeasuredCut (D.labelChart x).1 :=
  ⟨bankCut side,D.labelGauge⟩

/-- The cardinality left after the two equal chart lengths are paired. -/
def NativeBankShoreData.atomSizeUnit : P.field.Kˣ := by
  letI : CharZero P.field.K := Algebra.charZero_of_charZero ℚ P.field.K
  exact Units.mk0 ((C.split.size D.root : ℕ) : P.field.K)
    (Nat.cast_ne_zero.mpr (C.split.size_pos D.root).ne')

/-- The square of the label gauge is the embedded atom size. -/
theorem NativeBankShoreData.labelGauge_sq :
    (D.labelGauge : ℂ) * (D.labelGauge : ℂ) = embed (D.atomSizeUnit : P.field.K) := by
  change (C.codeAtomLength D.root) * (C.codeAtomLength D.root) =
    embed ((C.split.size D.root : ℕ) : P.field.K)
  rw [map_natCast]
  unfold NativeUniformCodeModel.codeAtomLength
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

set_option backward.isDefEq.respectTransparency.types false in
/-- The occupied identity is exactly its chosen marked projector. -/
def NativeBankShoreData.paidLabelIdentity (x : D.Label) :
    PaidMap (D.labelCut x) (D.labelCut x) (𝟙 (D.labelChart x).1) := by
  let g : Placement R (.tensor .site .site) (.tensor .site .site) :=
    ⟨bankCut side,bankCut side,x.selected.projector⟩
  refine PaidMap.ofNormalized g rfl rfl x.selected.projectorScale ?_
  rw [MeasuredCut.multiplier_same]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The bank product pays only the reflected field multiplier and the
atom cardinality. Its recipe contains the genuine reflected product. -/
def NativeBankShoreData.paidProduct
    (a b : D.Label) (x y z : PlacedCheckerboardSource R side probeSide colour probeColour embed)
    (H : BankCurrentProduct C D.control D.root D.classes a b x y z)
    (f : (D.labelChart H.output).1 ⟶ (D.labelChart a).1 ⊗ (D.labelChart b).1)
    (fRead : (D.labelChart H.output).2.read ((D.labelChart a).2.tensor (D.labelChart b).2) f = H.productᴴ) :
    PaidMap (D.labelCut H.output) ((D.labelCut a).tensor (D.labelCut b)) f := by
  let g := D.bankProductAdjointPlacement a b H.output
  let α := C.codeAtomLength D.root
  let s := Units.map D.control.conjugate.toMonoidHom H.scale * D.atomSizeUnit
  have factor : (D.labelCut H.output).multiplier ((D.labelCut a).tensor (D.labelCut b)) s =
      D.bankProductAdjointMultiplier H.scale := by
    have len : α * α / α = α := mul_div_cancel_right₀ α (C.atomChartLength_live D.root)
    change embed ((s : P.field.K)) * ((D.labelGauge * D.labelGauge / D.labelGauge : ℂˣ) : ℂ) = _
    rw [Units.val_div_eq_div_val, Units.val_mul]
    change embed (D.control.conjugate (H.scale : P.field.K) * (D.atomSizeUnit : P.field.K)) *
      (α * α / α) = _
    rw [map_mul, len, ← D.labelGauge_sq]
    exact mul_assoc _ _ _
  refine PaidMap.ofNormalized g rfl rfl s ?_
  rw [factor, (D.labelChart H.output).2.fullRead_eq ((D.labelChart a).2.tensor (D.labelChart b).2), fRead]
  exact D.bankProductAdjoint_fullRead a b x y z H

variable {L : NativeUniformCodeModel R false colour embed}
  {N : NativeUniformCodeModel R true probeColour embed}

set_option backward.isDefEq.respectTransparency.types false in
/-- The interchange preserves the two shore lengths and uses its
literal reflected field payment. -/
def paidBankInterchange
    (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
    (a : DL.Label) (b : DR.Label)
    (source : PlacedCheckerboardSource R false true colour probeColour embed)
    (H : BankCurrentInterchange L N DL.control DR.control a b source)
    (f : (DR.labelChart H.output).1 ⊗ (DL.labelChart a).1 ⟶ (DL.labelChart a).1 ⊗ (DR.labelChart b).1)
    (fRead : ((DR.labelChart H.output).2.tensor (DL.labelChart a).2).read
        ((DL.labelChart a).2.tensor (DR.labelChart b).2) f = H.forwardᴴ) :
    PaidMap ((DR.labelCut H.output).tensor (DL.labelCut a)) ((DL.labelCut a).tensor (DR.labelCut b)) f := by
  let s := Units.map DR.control.conjugate.toMonoidHom H.scale
  let g := bankInterchangeAdjointPlacement DL DR a b source H
  have factor : ((DR.labelCut H.output).tensor (DL.labelCut a)).multiplier
      ((DL.labelCut a).tensor (DR.labelCut b)) s = embed (s : P.field.K) := by
    change embed (s : P.field.K) *
      ((DL.labelGauge * DR.labelGauge / (DR.labelGauge * DL.labelGauge) : ℂˣ) : ℂ) = _
    rw [mul_comm DL.labelGauge]
    simp
  refine PaidMap.ofNormalized g rfl rfl s ?_
  rw [factor, ((DR.labelChart H.output).2.tensor (DL.labelChart a).2).fullRead_eq
    ((DL.labelChart a).2.tensor (DR.labelChart b).2), fRead]
  exact bankInterchangeAdjoint_fullRead DL DR a b source H

end SymPlGH.TwoSorted

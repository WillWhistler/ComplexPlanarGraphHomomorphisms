module

public import SymPlGH.Evaluation.Odd.Structure.OpenedFrobenius
public import SymPlGH.Evaluation.Odd.Fine.OpenedLetter
public import SymPlGH.Core.GroupedReferenceCopyNaturality
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Extending a reference by a passed algebra

Let `(X, m, η)` be a special dagger Frobenius reference in the standard form. A **passed algebra**
(`PassedAlgebra`) is a second special dagger Frobenius algebra `(N, mN, ηN)` in the standard form with
a unitary passage `ρ : X ⊗ N → N ⊗ X` that is natural for the coproduct and the unit of the reference
(the algebra passes the reference) and whose inverse is natural for the coproduct and the unit of `N`
(the reference passes the algebra). The **extension** is the opened product
`extMul E = (m ⊗ mN)(1 ⊗ ρᴴ ⊗ 1)` on `X × N` with the unit `η ⊗ ηN`.

* `ext_laws`, `ext_std`: the extension is a special dagger Frobenius reference in the standard form.
* `extK`: the column map `x ↦ x ⊗ ηN`; it acts by `L_m a ⊗ 1` (`ext_leftAction_extK`), is
  multiplicative, unital and compatible with the point adjoints, and `extKᴴ extK = |N| • 1`: the
  data of a column chain.
* `ReferenceLetter`: a letter of a reference, i.e. a special dagger Frobenius algebra `(Y, μ, v)` with a
  unitary passage `c : X ⊗ Y → Y ⊗ X` natural for the coproduct and unit of the reference, whose
  inverse is natural for the coproduct and unit of the letter. Every passed algebra is one
  (`PassedAlgebra.toLetter`).
* `LetterPassage`: a passage `cN : N ⊗ Y → Y ⊗ N` of a letter through the passed algebra with the same
  laws for `N`, braiding with `c` and `ρ` (Yang–Baxter). Then `extLetterPass c cN = (c ⊗ 1)(1 ⊗ cN)`,
  the successive passage of the letter through `X` and `N`, makes `Y` a letter of the extension
  (`ReferenceLetter.extend`), and a passed algebra a passed algebra of the extension
  (`PassedAlgebra.extend`).
* `ReferenceLetter.toOpenedLetterData`: a letter with a component of the reference that it passes is an
  opened letter at that component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section General

variable {X : Type} [Fintype X] [DecidableEq X]

theorem sum_three_reverse {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The unit law of a special dagger Frobenius product, read on entries: left multiplication by the
unit is the identity. -/
theorem unit_mul_apply {Y : Type} [Fintype Y] [DecidableEq Y] {μ : Matrix Y (Y × Y) ℂ}
    {v : Matrix Y Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix μ v 1) (y'' y₁ : Y) :
    ∑ y', v y' () * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0 := by
  have h := congrFun (congrFun laws.leftUnit y'') y₁
  simp only [insertLeftUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The unit law of a special dagger Frobenius product, read on entries: right multiplication by the
unit is the identity. -/
theorem mul_unit_apply {Y : Type} [Fintype Y] [DecidableEq Y] {μ : Matrix Y (Y × Y) ℂ}
    {v : Matrix Y Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix μ v 1) (y'' y : Y) :
    ∑ y₁, μ y'' (y, y₁) * v y₁ () = if y'' = y then 1 else 0 := by
  have h := congrFun (congrFun laws.rightUnit y'') y
  simp only [insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, ite_mul, one_mul, zero_mul] at h
  rw [← h, Finset.sum_comm]
  simp [mul_ite]

/-- The squared norm of the unit of a reference in the standard form is its dimension. -/
theorem unitNormSq_of_std {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace) :
    (ηᴴ * η) () () = Fintype.card X := by
  rw [std, show frobeniusLeftAction m η = 1 from laws.leftUnit, Matrix.trace_one]

/-- A point passes a passage, read on entries. -/
theorem unitPoint_apply {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {c : Matrix (Y × U) (U × Y) ℂ} {v : Matrix U Unit ℂ}
    (h : MatrixPassNatural unitCarrierPassage c v) (s : Y) (y' : U) (b : Y) :
    ∑ y, v y () * c (s, y') (y, b) = if s = b then v y' () else 0 := by
  rw [matrixPassNatural_unitPoint_iff] at h
  have e := congrFun (congrFun (h y') s) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, passageBlock, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero] at e
  exact e

/-- A point passes a successive carrier passage when it passes each carrier. -/
theorem unitPoint_successiveCarrier {A B D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] {P : Matrix (A × D) (D × A) ℂ} {Q : Matrix (B × D) (D × B) ℂ}
    {p : Matrix D Unit ℂ} (hP : MatrixPassNatural unitCarrierPassage P p)
    (hQ : MatrixPassNatural unitCarrierPassage Q p) :
    MatrixPassNatural unitCarrierPassage (successiveCarrierPassage P Q) p := by
  rw [matrixPassNatural_unitPoint_iff]
  intro d
  ext ⟨x, y⟩ ⟨x₀, y₀⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, passageBlock, smul_eq_mul,
    successiveCarrierPassage_apply, Matrix.one_apply, Prod.mk.injEq]
  have e : ∑ b, p b () * ∑ h, P (x, h) (b, x₀) * Q (y, d) (h, y₀) =
      ∑ h, (∑ b, p b () * P (x, h) (b, x₀)) * Q (y, d) (h, y₀) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  simp only [unitPoint_apply hP, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    unitPoint_apply hQ]
  by_cases hx : x = x₀ <;> by_cases hy : y = y₀ <;> simp [hx, hy]

/-- Carrier-side naturality from naturality of the inverse passage: if the inverse of a unitary
passage `c` is natural for `M` with a unitary target `T`, then `M` commutes with `c` and `Tᴴ`. -/
theorem carrierNatural_of_inverse {Y U Z : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    [Fintype Z] [DecidableEq Z] {c : Matrix (Y × U) (U × Y) ℂ} {T : Matrix (U × Z) (Z × U) ℂ}
    {M : Matrix Z Y ℂ} (nat : MatrixPassNatural cᴴ T M) (cu : cᴴ * c = 1) (Tu : Tᴴ * T = 1) :
    Tᴴ * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * c := by
  unfold MatrixPassNatural at nat
  calc Tᴴ * ((1 : Matrix U U ℂ) ⊗ₖ M) = Tᴴ * (((1 : Matrix U U ℂ) ⊗ₖ M) * cᴴ) * c := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, cu, Matrix.mul_one]
    _ = Tᴴ * T * (M ⊗ₖ (1 : Matrix U U ℂ)) * c := by rw [← nat]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Tu, Matrix.one_mul]

/-- The product law of a unitary passage natural for the coproduct of the reference, read on entries
(the `passMul` identity of an opened letter). -/
theorem passMul_of_natural {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix X (X × X) ℂ}
    {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (nat : MatrixPassNatural c (successiveCablePassage c c) mᴴ) (y' : Y) (v x : X) (y'' : X) (y : Y) :
    ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s) := by
  have hc := successiveCablePassage_unitary c c cu cu' cu cu'
  have nat' := nat.adjoint cu' hc.1
  rw [Matrix.conjTranspose_conjTranspose] at nat'
  unfold MatrixPassNatural at nat'
  have h := congrFun (congrFun nat' (y', v)) ((x, y''), y)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_ite, mul_one, mul_zero, successiveCablePassage, passageBlock] at h
  rw [h, Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true, Finset.mul_sum]
  rw [sum_three_reverse]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A point passes a passage when it does on entries. -/
theorem unitPoint_of_apply {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    {c : Matrix (Y × U) (U × Y) ℂ} {v : Matrix U Unit ℂ}
    (h : ∀ s y' b, ∑ y, v y () * c (s, y') (y, b) = if s = b then v y' () else 0) :
    MatrixPassNatural unitCarrierPassage c v := by
  rw [matrixPassNatural_unitPoint_iff]
  intro y'
  ext s b
  simp only [Matrix.sum_apply, Matrix.smul_apply, passageBlock, smul_eq_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  exact h s y' b

/-- **A unitary passage with the `passMul` identity is natural for the coproduct of the reference.** -/
theorem natural_of_passMul {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix X (X × X) ℂ}
    {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s)) :
    MatrixPassNatural c (successiveCablePassage c c) mᴴ := by
  have prod : MatrixPassNatural (successiveCablePassage c c) c m := by
    unfold MatrixPassNatural
    ext ⟨y', v⟩ ⟨⟨x, z⟩, y⟩
    have h := passMul y' v x z y
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one,
      mul_zero, successiveCablePassage, passageBlock]
    rw [h]
    symm
    rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, Finset.mul_sum]
    rw [sum_three_reverse]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      ring
  have hc := successiveCablePassage_unitary c c cu cu' cu cu'
  exact prod.adjoint hc.2 cu

end General

section Letters

variable {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ)

/-- **A letter of a reference**: a special dagger Frobenius algebra `(Y, μ, v)` with a unitary passage
`c : X ⊗ Y → Y ⊗ X` natural for the coproduct and the unit of the reference (the letter passes the
reference), whose inverse is natural for the coproduct and the unit of the letter (the reference
passes the letter). -/
structure ReferenceLetter where
  /-- The coordinates of the letter. -/
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  /-- The passage of the letter through the reference. -/
  c : Matrix (Y × X) (X × Y) ℂ
  cu : cᴴ * c = 1
  cu' : c * cᴴ = 1
  natRef : MatrixPassNatural c (successiveCablePassage c c) mᴴ
  unitRef : MatrixPassNatural unitCarrierPassage c η
  /-- The product of the letter. -/
  μ : Matrix Y (Y × Y) ℂ
  /-- The unit of the letter. -/
  v : Matrix Y Unit ℂ
  laws : SpecialDaggerFrobeniusMatrix μ v 1
  natLetter : MatrixPassNatural cᴴ (successiveCablePassage cᴴ cᴴ) μᴴ
  unitLetter : MatrixPassNatural unitCarrierPassage cᴴ v

attribute [instance] ReferenceLetter.fin ReferenceLetter.dec

/-- **A passed algebra of a reference**: a special dagger Frobenius algebra `(N, mN, ηN)` in the
standard form with a unitary passage `ρ : X ⊗ N → N ⊗ X`, natural for the coproduct and the unit of
the reference, whose inverse is natural for the coproduct and the unit of `N`. -/
structure PassedAlgebra where
  /-- The coordinates of the passed algebra. -/
  N : Type
  [fin : Fintype N]
  [dec : DecidableEq N]
  /-- The product of the passed algebra. -/
  mN : Matrix N (N × N) ℂ
  /-- The unit of the passed algebra. -/
  ηN : Matrix N Unit ℂ
  lawsN : SpecialDaggerFrobeniusMatrix mN ηN 1
  stdN : ∀ a, (ηNᴴ * a) () () = (frobeniusLeftAction mN a).trace
  /-- The passage of the algebra through the reference. -/
  ρ : Matrix (N × X) (X × N) ℂ
  ρu : ρᴴ * ρ = 1
  ρu' : ρ * ρᴴ = 1
  /-- The passage is natural for the coproduct of the reference. -/
  passMul : MatrixPassNatural ρ (successiveCablePassage ρ ρ) mᴴ
  /-- The inverse passage is natural for the coproduct of the passed algebra. -/
  natMul : MatrixPassNatural ρᴴ (successiveCablePassage ρᴴ ρᴴ) mNᴴ
  /-- The unit of the passed algebra passes the reference. -/
  natUnit : MatrixPassNatural unitCarrierPassage ρᴴ ηN
  /-- The unit of the reference passes the algebra. -/
  refUnit : MatrixPassNatural unitCarrierPassage ρ η

attribute [instance] PassedAlgebra.fin PassedAlgebra.dec

variable {m η}

/-- A passed algebra is a letter of the reference. -/
def PassedAlgebra.toLetter (E : PassedAlgebra m η) : ReferenceLetter m η where
  Y := E.N
  c := E.ρ
  cu := E.ρu
  cu' := E.ρu'
  natRef := E.passMul
  unitRef := E.refUnit
  μ := E.mN
  v := E.ηN
  laws := E.lawsN
  natLetter := E.natMul
  unitLetter := E.natUnit

/-- A letter whose algebra is in the standard form is a passed algebra. -/
def ReferenceLetter.toPassed (ℓ : ReferenceLetter m η)
    (std : ∀ a, (ℓ.vᴴ * a) () () = (frobeniusLeftAction ℓ.μ a).trace) : PassedAlgebra m η where
  N := ℓ.Y
  mN := ℓ.μ
  ηN := ℓ.v
  lawsN := ℓ.laws
  stdN := std
  ρ := ℓ.c
  ρu := ℓ.cu
  ρu' := ℓ.cu'
  passMul := ℓ.natRef
  natMul := ℓ.natLetter
  natUnit := ℓ.unitLetter
  refUnit := ℓ.unitRef

namespace ReferenceLetter

variable (ℓ : ReferenceLetter m η)

/-- **The opening of a letter is a special dagger Frobenius algebra**: the product
`(m ⊗ μ)(1 ⊗ cᴴ ⊗ 1)` on `X × Y` with the unit `η ⊗ v`. -/
theorem opened_laws (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    SpecialDaggerFrobeniusMatrix (openedMul m ℓ.cᴴ ℓ.μ) (columnTensor η ℓ.v) 1 :=
  opened_specialDaggerFrobenius m ℓ.c ℓ.μ η ℓ.v laws ℓ.laws ℓ.cu ℓ.cu' ℓ.natRef ℓ.natLetter
    ℓ.unitRef ℓ.unitLetter

/-- **The opening of a letter in the standard form is in the standard form.** -/
theorem opened_std (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
    (stdY : ∀ a, (ℓ.vᴴ * a) () () = (frobeniusLeftAction ℓ.μ a).trace) (a : Matrix (X × ℓ.Y) Unit ℂ) :
    ((columnTensor η ℓ.v)ᴴ * a) () () = (frobeniusLeftAction (openedMul m ℓ.cᴴ ℓ.μ) a).trace :=
  opened_unitValue_eq_leftTrace m ℓ.c ℓ.μ η ℓ.v laws ℓ.laws ℓ.cu ℓ.cu' ℓ.natRef ℓ.natLetter
    ℓ.unitRef ℓ.unitLetter (unitNormSq_of_std laws std) (unitNormSq_of_std ℓ.laws stdY) a

/-- The product law of the passage of a letter, on entries. -/
theorem passMul_apply (y' : ℓ.Y) (v x y'' : X) (y : ℓ.Y) :
    ∑ t, ℓ.c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, ℓ.c (y₁, s) (y'', y) * ℓ.c (y', t) (x, y₁) * m v (t, s) :=
  passMul_of_natural ℓ.cu ℓ.cu' ℓ.natRef y' v x y'' y

/-- The unit of a letter passes the inverse passage, on entries. -/
theorem unit_pass_apply (s : X) (y' : ℓ.Y) (b : X) :
    ∑ y, ℓ.v y () * ℓ.cᴴ (s, y') (y, b) = if s = b then ℓ.v y' () else 0 :=
  unitPoint_apply ℓ.unitLetter s y' b

/-- **Left multiplication by `a ⊗ v` in the opening of a letter is `L_a ⊗ 1`.** -/
theorem opened_leftAction_columnTensor (a : Matrix X Unit ℂ) :
    frobeniusLeftAction (openedMul m ℓ.cᴴ ℓ.μ) (columnTensor a ℓ.v) =
      frobeniusLeftAction m a ⊗ₖ (1 : Matrix ℓ.Y ℓ.Y ℂ) := by
  ext ⟨i, y''⟩ ⟨b, y₁⟩
  simp only [frobeniusLeftAction, insertLeftUnit, openedMul, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, columnTensor_apply, Matrix.one_apply, Fintype.sum_prod_type,
    id, mul_ite, mul_one, mul_zero, Prod.mk.injEq]
  have e1 : ∀ F : X → ℓ.Y → ℂ, (∑ x₂, ∑ x₃, if x₂ = b ∧ x₃ = y₁ then F x₂ x₃ else 0) = F b y₁ := by
    intro F
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  simp only [e1]
  have e2 : ∀ x, (∑ x₁, (∑ x₄, ∑ x₅, m i (x, x₄) * ℓ.cᴴ (x₄, x₅) (x₁, b) * ℓ.μ y'' (x₅, y₁)) *
      (a x () * ℓ.v x₁ ())) = ∑ x₄, ∑ x₅, m i (x, x₄) * ℓ.μ y'' (x₅, y₁) * a x () *
        (∑ x₁, ℓ.v x₁ () * ℓ.cᴴ (x₄, x₅) (x₁, b)) := by
    intro x
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e2, ℓ.unit_pass_apply, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e3 : ∀ x, (∑ x₅, m i (x, b) * ℓ.μ y'' (x₅, y₁) * a x () * ℓ.v x₅ ()) =
      m i (x, b) * a x () * ∑ x₅, ℓ.v x₅ () * ℓ.μ y'' (x₅, y₁) := by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e3, unit_mul_apply ℓ.laws, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- **Right multiplication by `z ⊗ v` in the opening of a letter is the opened right action of `z`**
`(m ⊗ 1)(1 ⊗ cᴴ)(1 ⊗ 1 ⊗ z)`. -/
theorem opened_frobRight_columnTensor (z : Matrix X Unit ℂ) :
    frobRight (openedMul m ℓ.cᴴ ℓ.μ) (columnTensor z ℓ.v) = rightActM m ℓ.cᴴ (fun g => z g ()) := by
  ext ⟨i, y''⟩ ⟨a, y⟩
  simp only [frobRight, rightActM, openedMul, Matrix.of_apply, columnTensor_apply, Fintype.sum_prod_type]
  have e : ∀ b, (∑ y₁, (∑ s, ∑ y', m i (a, s) * ℓ.cᴴ (s, y') (y, b) * ℓ.μ y'' (y', y₁)) *
      (z b () * ℓ.v y₁ ())) = ∑ s, m i (a, s) * (ℓ.cᴴ (s, y'') (y, b) * z b ()) := by
    intro b
    have h : ∀ s y', (∑ y₁, m i (a, s) * ℓ.cᴴ (s, y') (y, b) * ℓ.μ y'' (y', y₁) * (z b () * ℓ.v y₁ ())) =
        m i (a, s) * ℓ.cᴴ (s, y') (y, b) * z b () * ∑ y₁, ℓ.μ y'' (y', y₁) * ℓ.v y₁ () := by
      intro s y'
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    simp only [h, mul_unit_apply ℓ.laws, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **A projection whose right multiplication is itself passes a carrier exactly when it is natural for
the passage.** -/
theorem passesCarrier_iff_natural {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
    (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1) {p : Matrix X X ℂ} (hR : frobRight m (p * η) = p) :
    PassesCarrier m η c p ↔ MatrixPassNatural c c p := by
  unfold PassesCarrier openedRight MatrixPassNatural
  rw [hR]
  constructor
  · intro h
    calc c * (p ⊗ₖ (1 : Matrix Y Y ℂ)) = c * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ p) * c) := by rw [h]
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cu', Matrix.one_mul]
  · intro h
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, cu, Matrix.one_mul]

/-- **A letter passing a component of the reference is an opened letter at the component**, with the
opened product `(m ⊗ μ)(1 ⊗ cᴴ ⊗ 1)`, the unit `η ⊗ v` and the unit of the letter. -/
def toOpenedLetterData {laws : SpecialDaggerFrobeniusMatrix m η 1}
    {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace} {r : ℕ} {V : Matrix X (Fin r) ℂ}
    {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
    (pass : PassesCarrier m η ℓ.c (V * Vᴴ)) : OpenedLetterData laws std hV hp where
  Y := ℓ.Y
  c := ℓ.c
  cu := ℓ.cu
  cu' := ℓ.cu'
  passMul := ℓ.passMul_apply
  μ := ℓ.μ
  u := columnTensor η ℓ.v
  hN := ℓ.opened_laws laws
  ε := fun y => ℓ.v y ()
  hε := ℓ.unit_pass_apply
  hεμ := unit_mul_apply ℓ.laws
  hμε := mul_unit_apply ℓ.laws
  pass := pass

theorem toOpenedLetterData_c {laws : SpecialDaggerFrobeniusMatrix m η 1}
    {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace} {r : ℕ} {V : Matrix X (Fin r) ℂ}
    {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
    (pass : PassesCarrier m η ℓ.c (V * Vᴴ)) :
    (ℓ.toOpenedLetterData (std := std) (hV := hV) (hp := hp) pass).c = ℓ.c := rfl

theorem toOpenedLetterData_μ {laws : SpecialDaggerFrobeniusMatrix m η 1}
    {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace} {r : ℕ} {V : Matrix X (Fin r) ℂ}
    {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
    (pass : PassesCarrier m η ℓ.c (V * Vᴴ)) :
    (ℓ.toOpenedLetterData (std := std) (hV := hV) (hp := hp) pass).μ = ℓ.μ := rfl

end ReferenceLetter

namespace PassedAlgebra

variable (E : PassedAlgebra m η)

/-- **The product of the extension of the reference by a passed algebra**: the opened product
`(m ⊗ mN)(1 ⊗ ρᴴ ⊗ 1)` on `X × N`. -/
def extMul : Matrix (X × E.N) ((X × E.N) × (X × E.N)) ℂ := openedMul m E.ρᴴ E.mN

/-- **The unit of the extension**, `η ⊗ ηN`. -/
def extUnit : Matrix (X × E.N) Unit ℂ := columnTensor η E.ηN

/-- **The extension is a special dagger Frobenius algebra.** -/
theorem ext_laws (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    SpecialDaggerFrobeniusMatrix E.extMul E.extUnit 1 :=
  E.toLetter.opened_laws laws

/-- **The extension is in the standard form**: pairing with its unit is the trace of the left regular
representation. -/
theorem ext_std (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace) (a : Matrix (X × E.N) Unit ℂ) :
    (E.extUnitᴴ * a) () () = (frobeniusLeftAction E.extMul a).trace :=
  E.toLetter.opened_std laws std E.stdN a

/-- **The column map of the extension**, `x ↦ x ⊗ ηN`. -/
def extK : Matrix (X × E.N) X ℂ := Matrix.of fun p x => if p.1 = x then E.ηN p.2 () else 0

theorem extK_mul_col (a : Matrix X Unit ℂ) : E.extK * a = columnTensor a E.ηN := by
  ext ⟨x, n⟩ u
  cases u
  simp only [extK, Matrix.mul_apply, Matrix.of_apply, columnTensor_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The reference acts on the extension through the column map by `L_a ⊗ 1`.** -/
theorem ext_leftAction_extK (a : Matrix X Unit ℂ) :
    frobeniusLeftAction E.extMul (E.extK * a) = frobeniusLeftAction m a ⊗ₖ (1 : Matrix E.N E.N ℂ) := by
  rw [extK_mul_col]
  exact E.toLetter.opened_leftAction_columnTensor a

/-- **The column map is multiplicative on columns.** -/
theorem extK_mul (a b : Matrix X Unit ℂ) :
    E.extK * (frobeniusLeftAction m a * b) =
      frobeniusLeftAction E.extMul (E.extK * a) * (E.extK * b) := by
  rw [E.ext_leftAction_extK, extK_mul_col, extK_mul_col, kronecker_mul_columnTensor, Matrix.one_mul]

/-- **The column map is unital.** -/
theorem extK_unit : E.extK * η = E.extUnit := E.extK_mul_col η

/-- **The column map is compatible with the point adjoints.** -/
theorem extK_star (a : Matrix X Unit ℂ) :
    E.extK * ((frobeniusLeftAction m a)ᴴ * η) =
      (frobeniusLeftAction E.extMul (E.extK * a))ᴴ * E.extUnit := by
  rw [E.ext_leftAction_extK, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, extUnit,
    kronecker_mul_columnTensor, Matrix.one_mul, extK_mul_col]

/-- **`extKᴴ extK = |N| • 1`.** -/
theorem extK_iso : E.extKᴴ * E.extK = (Fintype.card E.N : ℂ) • (1 : Matrix X X ℂ) := by
  have hn := unitNormSq_of_std E.lawsN E.stdN
  ext x x'
  simp only [extK, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hn ⊢
  rw [← hn]
  by_cases h : x = x'
  · subst h
    simp only [ite_true, mul_one]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · simp only [h, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun n _ => ?_
    by_cases hb : b = x <;> simp [hb, h]

theorem card_ne_zero [Nonempty E.N] : (Fintype.card E.N : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

end PassedAlgebra

/-- **The passage of a letter through the extension**: `(c ⊗ 1)(1 ⊗ cN)`, the letter passes `N` and then
`X`. -/
abbrev extLetterPass {Y N : Type} [Fintype Y] [DecidableEq Y] [Fintype N] [DecidableEq N]
    (c : Matrix (Y × X) (X × Y) ℂ) (cN : Matrix (Y × N) (N × Y) ℂ) :
    Matrix (Y × (X × N)) ((X × N) × Y) ℂ :=
  successiveCablePassage c cN

/-- **A passage of a letter through a passed algebra**: unitary, natural for the coproduct and unit of
the passed algebra, with inverse natural for the coproduct and unit of the letter, and braiding with
the passages of the letter and of the algebra through the reference (Yang–Baxter). -/
structure LetterPassage (E : PassedAlgebra m η) (ℓ : ReferenceLetter m η) where
  /-- The passage of the letter through the passed algebra. -/
  cN : Matrix (ℓ.Y × E.N) (E.N × ℓ.Y) ℂ
  cu : cNᴴ * cN = 1
  cu' : cN * cNᴴ = 1
  natMul : MatrixPassNatural cN (successiveCablePassage cN cN) E.mNᴴ
  natUnit : MatrixPassNatural unitCarrierPassage cN E.ηN
  natLetter : MatrixPassNatural cNᴴ (successiveCablePassage cNᴴ cNᴴ) ℓ.μᴴ
  unitLetter : MatrixPassNatural unitCarrierPassage cNᴴ ℓ.v
  /-- The Yang–Baxter relation of the letter, the passed algebra and the reference. -/
  braid : MatrixPassNatural (successiveCablePassage ℓ.c cN) (successiveCablePassage cN ℓ.c) E.ρ

namespace ReferenceLetter

variable {E : PassedAlgebra m η} (ℓ : ReferenceLetter m η) (P : LetterPassage E ℓ)

theorem extLetterPass_unitary :
    (extLetterPass ℓ.c P.cN)ᴴ * extLetterPass ℓ.c P.cN = 1 ∧
      extLetterPass ℓ.c P.cN * (extLetterPass ℓ.c P.cN)ᴴ = 1 :=
  ⟨(successiveCablePassage_unitary ℓ.c P.cN ℓ.cu ℓ.cu' P.cu P.cu').1,
    (successiveCablePassage_unitary ℓ.c P.cN ℓ.cu ℓ.cu' P.cu P.cu').2⟩

/-- **The passage of the letter through the extension is natural for its coproduct.** -/
theorem extLetterPass_natRef :
    MatrixPassNatural (extLetterPass ℓ.c P.cN)
      (successiveCablePassage (extLetterPass ℓ.c P.cN) (extLetterPass ℓ.c P.cN)) E.extMulᴴ := by
  have h := groupedReferenceCopy_natural ℓ.natRef P.natMul P.braid
  rwa [PassedAlgebra.extMul, openedMul_eq_groupedProduct, Matrix.conjTranspose_conjTranspose]

/-- **The unit of the extension passes the letter.** -/
theorem extLetterPass_unitRef : MatrixPassNatural unitCarrierPassage (extLetterPass ℓ.c P.cN) E.extUnit :=
  MatrixPassNatural.joint_transparent_point ℓ.c P.cN η E.ηN ℓ.unitRef P.natUnit

/-- **The extension passes the coproduct of the letter.** -/
theorem extLetterPass_natLetter :
    MatrixPassNatural (extLetterPass ℓ.c P.cN)ᴴ
      (successiveCablePassage (extLetterPass ℓ.c P.cN)ᴴ (extLetterPass ℓ.c P.cN)ᴴ) ℓ.μᴴ := by
  have cc : ℓ.cᴴᴴ * ℓ.cᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ℓ.cu'
  have cc' : ℓ.cᴴ * ℓ.cᴴᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ℓ.cu
  have nn : P.cNᴴᴴ * P.cNᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact P.cu'
  have nn' : P.cNᴴ * P.cNᴴᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact P.cu
  have tL := successiveCablePassage_unitary ℓ.cᴴ ℓ.cᴴ cc cc' cc cc'
  have tR := successiveCablePassage_unitary P.cNᴴ P.cNᴴ nn nn' nn nn'
  have cL := carrierNatural_of_inverse ℓ.natLetter ℓ.cu tL.1
  have cR := carrierNatural_of_inverse P.natLetter P.cu tR.1
  have both : successiveCablePassage (successiveCarrierPassage ℓ.c ℓ.c) (successiveCarrierPassage P.cN P.cN) *
      ((1 : Matrix (X × E.N) (X × E.N) ℂ) ⊗ₖ ℓ.μᴴ) =
      (ℓ.μᴴ ⊗ₖ (1 : Matrix (X × E.N) (X × E.N) ℂ)) * successiveCablePassage ℓ.c P.cN :=
    successiveCablePassage_carrierNaturality ℓ.c P.cN _ _ ℓ.μᴴ cL cR
  rw [← successiveCarrierPassage_successiveCablePassage] at both
  have u := ℓ.extLetterPass_unitary P
  have tU := successiveCarrierPassage_unitary (extLetterPass ℓ.c P.cN) (extLetterPass ℓ.c P.cN)
    u.1 u.2 u.1 u.2
  have inv := matrixCarrierNaturality_inverse _ _ _ both u.2 tU.1
  rwa [successiveCarrierPassage_adjoint] at inv

/-- **The unit of the letter passes the extension.** -/
theorem extLetterPass_unitLetter :
    MatrixPassNatural unitCarrierPassage (extLetterPass ℓ.c P.cN)ᴴ ℓ.v := by
  have e : (extLetterPass ℓ.c P.cN)ᴴ = successiveCarrierPassage ℓ.cᴴ P.cNᴴ := by
    rw [successiveCarrierPassage, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rw [e]
  exact unitPoint_successiveCarrier ℓ.unitLetter P.unitLetter

/-- **A letter passing a passed algebra is a letter of the extension**, with the passage
`(c ⊗ 1)(1 ⊗ cN)`. -/
def extend : ReferenceLetter E.extMul E.extUnit where
  Y := ℓ.Y
  c := extLetterPass ℓ.c P.cN
  cu := (ℓ.extLetterPass_unitary P).1
  cu' := (ℓ.extLetterPass_unitary P).2
  natRef := ℓ.extLetterPass_natRef P
  unitRef := ℓ.extLetterPass_unitRef P
  μ := ℓ.μ
  v := ℓ.v
  laws := ℓ.laws
  natLetter := ℓ.extLetterPass_natLetter P
  unitLetter := ℓ.extLetterPass_unitLetter P

theorem extend_c : (ℓ.extend P).c = extLetterPass ℓ.c P.cN := rfl

theorem extend_μ : (ℓ.extend P).μ = ℓ.μ := rfl

theorem extend_v : (ℓ.extend P).v = ℓ.v := rfl

end ReferenceLetter

/-- **A passed algebra passing another passed algebra is a passed algebra of the extension by the
other**, with the passage `(ρ' ⊗ 1)(1 ⊗ cN)`. -/
def PassedAlgebra.extend (E E' : PassedAlgebra m η) (P : LetterPassage E E'.toLetter) :
    PassedAlgebra E.extMul E.extUnit :=
  (E'.toLetter.extend P).toPassed E'.stdN

theorem PassedAlgebra.extend_ρ (E E' : PassedAlgebra m η) (P : LetterPassage E E'.toLetter) :
    (E.extend E' P).ρ = extLetterPass E'.ρ P.cN := rfl

theorem PassedAlgebra.extend_mN (E E' : PassedAlgebra m η) (P : LetterPassage E E'.toLetter) :
    (E.extend E' P).mN = E'.mN := rfl

theorem PassedAlgebra.extend_ηN (E E' : PassedAlgebra m η) (P : LetterPassage E E'.toLetter) :
    (E.extend E' P).ηN = E'.ηN := rfl

namespace PassedAlgebra

variable (E : PassedAlgebra m η)

/-- An element of the regular algebra is the left multiplication by its value at the unit. -/
theorem leftAction_of_mem {laws : SpecialDaggerFrobeniusMatrix m η 1} {T : Matrix X X ℂ}
    (hT : T ∈ regularAlg m laws) : frobeniusLeftAction m (T * η) = T := by
  have h : T * m = m * (T ⊗ₖ (1 : Matrix X X ℂ)) := hT
  unfold frobeniusLeftAction
  rw [insertLeftUnit_mul', ← Matrix.mul_assoc]
  calc m * (T ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit η = T * m * insertLeftUnit η := by rw [h]
    _ = T := by rw [Matrix.mul_assoc, show m * insertLeftUnit η = 1 from laws.leftUnit, Matrix.mul_one]

/-- **An element `T` of the regular algebra of the reference acts on the extension as `T ⊗ 1`**, the
left multiplication by its image under the column map. -/
theorem kron_one_eq_leftAction {laws : SpecialDaggerFrobeniusMatrix m η 1} {T : Matrix X X ℂ}
    (hT : T ∈ regularAlg m laws) :
    T ⊗ₖ (1 : Matrix E.N E.N ℂ) = frobeniusLeftAction E.extMul (E.extK * (T * η)) := by
  rw [E.ext_leftAction_extK, leftAction_of_mem hT]

/-- **The regular algebra of the reference lies in the regular algebra of the extension** as `T ⊗ 1`. -/
theorem kron_one_mem {laws : SpecialDaggerFrobeniusMatrix m η 1} {T : Matrix X X ℂ}
    (hT : T ∈ regularAlg m laws) : T ⊗ₖ (1 : Matrix E.N E.N ℂ) ∈ regularAlg E.extMul (E.ext_laws laws) := by
  rw [E.kron_one_eq_leftAction hT]
  exact frobeniusLeftAction_intertwines _ _ (E.ext_laws laws).assoc

/-- **Right multiplication by the image of a projection passing the algebra is `p ⊗ 1`.** -/
theorem frobRight_kron_one {p : Matrix X X ℂ} (hρ : PassesCarrier m η E.ρ p) :
    frobRight E.extMul ((p ⊗ₖ (1 : Matrix E.N E.N ℂ)) * E.extUnit) = p ⊗ₖ (1 : Matrix E.N E.N ℂ) := by
  rw [extUnit, kronecker_mul_columnTensor, Matrix.one_mul]
  refine (E.toLetter.opened_frobRight_columnTensor (p * η)).trans ?_
  rw [← hρ]
  exact (openedRight_eq_rightActM E.ρu E.ρu' E.toLetter.passMul_apply p).symm

/-- **A projection of the reference passing the algebra and a letter passes the extended letter** as
`p ⊗ 1`. -/
theorem extend_passes (ℓ : ReferenceLetter m η) (P : LetterPassage E ℓ) {p : Matrix X X ℂ}
    (hR : frobRight m (p * η) = p) (hρ : PassesCarrier m η E.ρ p) (hc : PassesCarrier m η ℓ.c p) :
    PassesCarrier E.extMul E.extUnit (ℓ.extend P).c (p ⊗ₖ (1 : Matrix E.N E.N ℂ)) := by
  rw [ReferenceLetter.passesCarrier_iff_natural (ℓ.extend P).cu (ℓ.extend P).cu' (E.frobRight_kron_one hρ)]
  rw [ReferenceLetter.passesCarrier_iff_natural ℓ.cu ℓ.cu' hR] at hc
  exact hc.kronecker (MatrixPassNatural.one P.cN)

end PassedAlgebra

end Letters

end SymPlGH.Paper.Section15

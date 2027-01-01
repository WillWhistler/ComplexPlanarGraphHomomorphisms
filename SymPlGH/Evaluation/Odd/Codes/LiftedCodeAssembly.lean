module

public import SymPlGH.Evaluation.Odd.Codes.LiftedCode
public import SymPlGH.Evaluation.Odd.Codes.BlockReading
public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lifted codes in coordinates fibred over the points (Lemma 15.17)

Section 15: the bundle of a lifted code is read over each point `α` of the old
algebra (the multiplicity reading, `BlockReading`); its coordinates are the copied points at every
`α`, `s` points over each old point. The crossing of two codes
on a common old point is the reading of the crossing of the symmetric neutral family; on two
different points it is the crossing of the independent slots (at the first and the second pair
of slots of `K = A ⊗ A`, the bundle product `X_ ⊗ Y_` of the lifts is `U_K(X¹ ⊗_K Y²)`), given here as
data with its laws (`IndependentCrossings`). The passage of a code through a physical letter `V` is
read through the blocks `W_(αβ)` of the opened letter, identified with the ranges of the passage
blocks of the old algebra through `V` (proof of (b): `U_A(X ⊗_A F_A(T)) = X_ ⊗ T` and
`U_A(F_A(T) ⊗_A X) = T ⊗ X_` give "the ordinary passage of X_ through T").

* `IndependentCrossings L B`: the crossings of the codes at independent points.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {Λ : Type} {letter : Λ → C}

section UnitRight

variable {Xi Yi Ii : Type} [Fintype Xi] [DecidableEq Xi] [Fintype Yi] [DecidableEq Yi] [Fintype Ii]
  [DecidableEq Ii]

/-- Placing a right unit and contracting with the unit column gives the unit carrier passage. -/
theorem unitRight_placement (rU : Matrix Xi Ii ℂ) :
    ((1 : Matrix Yi Yi ℂ) ⊗ₖ rU) *
        (Matrix.of fun (y : Yi) (p : Yi × Ii) => if p.1 = y then (1 : ℂ) else 0)ᴴ * unitIn Yi =
      ((1 : Matrix Yi Yi ℂ) ⊗ₖ (rU * Matrix.of (fun (_ : Ii) (_ : Unit) => (1 : ℂ)))) *
        unitCarrierPassage (H := Yi) := by
  ext ⟨y, x⟩ ⟨u, y'⟩
  have hM : ∀ b, (((1 : Matrix Yi Yi ℂ) ⊗ₖ rU) *
      (Matrix.of fun (y : Yi) (p : Yi × Ii) => if p.1 = y then (1 : ℂ) else 0)ᴴ) (y, x) b =
      if y = b then ∑ i, rU x i else 0 := by
    intro b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · by_cases h : y = b
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, h]
    · intro y1 _ hy1; simp [Ne.symm hy1]
    · simp
  have hR : ((1 : Matrix Yi Yi ℂ) ⊗ₖ (rU * Matrix.of (fun (_ : Ii) (_ : Unit) => (1 : ℂ))) *
      unitCarrierPassage (H := Yi)) (y, x) (u, y') = if y = y' then ∑ i, rU x i else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · by_cases h : y = y'
      · subst h; simp [unitCarrierPassage, Matrix.mul_apply]
      · simp [unitCarrierPassage, h]
    · intro y1 _ hy1; simp [Ne.symm hy1]
    · simp
  rw [hR, Matrix.mul_apply]
  simp only [hM, unitIn, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases h : y = y'
  · subst h; simp
  · simp [h]

end UnitRight

namespace LiftedCodeFamily

variable {N : SymmetricNeutralFamily act letter} {σ : Type}
  (L : LiftedCodeFamily N σ) (B : BlockReading d)

/-- The multiplicity space of the code `s` at the point `α`. -/
abbrev pt (s : σ) (α : B.Pt) : Type := B.idx (N.obj (L.mem s)) α α

/-- The product of the code `s` read at the point `α`. -/
def readMul (s : σ) (α : B.Pt) : Matrix (L.pt B s α) (L.pt B s α × L.pt B s α) ℂ :=
  B.read (L.mul s) α α * B.cmpL (N.obj (L.mem s)) (N.obj (L.mem s)) α α

/-- The unit of the code `s` read at the point `α`. -/
def readUnit (s : σ) (α : B.Pt) : Matrix (L.pt B s α) Unit ℂ :=
  B.read (L.unit s) α α * Matrix.of (fun (_ : B.idx (𝟙_ C) α α) (_ : Unit) => (1 : ℂ))

/-- The crossing of `s` through `t` read on a common point `α`. -/
def readCross (s t : σ) (α : B.Pt) : Matrix (L.pt B t α × L.pt B s α) (L.pt B s α × L.pt B t α) ℂ :=
  (B.cmpL (N.obj (L.mem t)) (N.obj (L.mem s)) α α)ᴴ * B.read (N.cross (L.mem s) (L.mem t)).map α α *
    B.cmpL (N.obj (L.mem s)) (N.obj (L.mem t)) α α

end LiftedCodeFamily

/-- **The crossings at independent points** (Lemma 15.17): a unitary crossing of `s` at `α`
through `t` at `β` for every pair of different points, natural for the product and the unit of
`s` at `α`, inverse to the opposite crossing, with the braid relations whenever not all three
points agree (the case of one common point is read from the symmetric neutral family). -/
structure IndependentCrossings {N : SymmetricNeutralFamily act letter} {σ : Type}
    (L : LiftedCodeFamily N σ) (B : BlockReading d) where
  U : ∀ s t (α β : B.Pt), Matrix (L.pt B t β × L.pt B s α) (L.pt B s α × L.pt B t β) ℂ
  /-- On a common point the crossing is the read crossing. -/
  diag : ∀ s t α, U s t α α = L.readCross B s t α
  iso : ∀ s t α β, α ≠ β → (U s t α β)ᴴ * U s t α β = 1
  coiso : ∀ s t α β, α ≠ β → U s t α β * (U s t α β)ᴴ = 1
  mul : ∀ s t α β, α ≠ β →
    MatrixPassNatural (successiveCablePassage (U s t α β) (U s t α β)) (U s t α β) (L.readMul B s α)
  unit : ∀ s t α β, α ≠ β →
    MatrixPassNatural (unitCarrierPassage (H := L.pt B t β)) (U s t α β) (L.readUnit B s α)
  opposite : ∀ s t α β, α ≠ β → U t s β α = (U s t α β)ᴴ
  braid : ∀ s t u (α β γ : B.Pt), ¬(α = β ∧ β = γ) →
    ProbeHalfBraid (U s t α β) (U s u α γ) (U t u β γ)

namespace LiftedCodeFamily

variable {N : SymmetricNeutralFamily act letter} {σ : Type}
  (L : LiftedCodeFamily N σ) (B : BlockReading d)

/-- `c * (cᴴ * Y) = Y` for a coisometry `c`. -/
theorem coiso_cancel {P Q T : Type} [Fintype P] [DecidableEq P] [Fintype Q] {c : Matrix P Q ℂ}
    (h : c * cᴴ = 1) (Y : Matrix P T ℂ) : c * (cᴴ * Y) = Y := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

variable (hN : ∀ s, B.neutral (N.obj (L.mem s)))
include hN

/-- The block reading of the crossing of lifted codes is the crossing reading conjugated by the
    left comparisons. -/
theorem readCross_read (s t : σ) (α : B.Pt) :
    B.read (N.cross (L.mem s) (L.mem t)).map α α =
      B.cmpL (N.obj (L.mem t)) (N.obj (L.mem s)) α α * L.readCross B s t α *
        (B.cmpL (N.obj (L.mem s)) (N.obj (L.mem t)) α α)ᴴ := by
  rw [readCross]
  simp only [Matrix.mul_assoc]
  rw [coiso_cancel (B.cmpL_coiso (hN t) _ α α), B.cmpL_coiso (hN s) _ α α, Matrix.mul_one]

/-- The block reading of the crossing of two lifted codes at a point is an isometry. -/
theorem readCross_iso (s t : σ) (α : B.Pt) :
    (L.readCross B s t α)ᴴ * L.readCross B s t α = 1 := by
  have h := congrArg (fun f => B.read f α α) (N.cross (L.mem s) (L.mem t)).unitary_left
  simp only [B.read_comp, B.read_id, B.read_adjoint] at h
  rw [readCross]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    coiso_cancel (B.cmpL_coiso (hN t) _ α α)]
  rw [← Matrix.mul_assoc (B.read _ α α)ᴴ, h, Matrix.one_mul, B.cmpL_iso (hN s) _ α α]

/-- The block reading of the crossing of two lifted codes at a point is a coisometry. -/
theorem readCross_coiso (s t : σ) (α : B.Pt) :
    L.readCross B s t α * (L.readCross B s t α)ᴴ = 1 := by
  have h := congrArg (fun f => B.read f α α) (N.cross (L.mem s) (L.mem t)).unitary_right
  simp only [B.read_comp, B.read_id, B.read_adjoint] at h
  rw [readCross]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    coiso_cancel (B.cmpL_coiso (hN s) _ α α)]
  rw [← Matrix.mul_assoc (B.read _ α α), h, Matrix.one_mul, B.cmpL_iso (hN t) _ α α]

/-- The reversed crossing reading is the adjoint. -/
theorem readCross_opposite (s t : σ) (α : B.Pt) :
    L.readCross B t s α = (L.readCross B s t α)ᴴ := by
  rw [readCross, readCross, ← N.cross_adjoint, B.read_adjoint]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The self-crossing reading fixes the adjoint multiplication reading. -/
theorem readCross_fixesCopy (s : σ) (α : B.Pt) :
    L.readCross B s s α * (L.readMul B s α)ᴴ = (L.readMul B s α)ᴴ := by
  have h := congrArg (fun f => B.read f α α) (L.fixesCopy s)
  simp only [B.read_comp, B.read_adjoint] at h
  rw [readCross, readMul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc, coiso_cancel (B.cmpL_coiso (hN s) _ α α)]
  rw [h]

/-- The block reading of the multiplication of a lifted code at a point is the multiplication
    reading times the adjoint left comparison. -/
theorem read_mul_eq (s : σ) (α : B.Pt) :
    B.read (L.mul s) α α = L.readMul B s α * (B.cmpL (N.obj (L.mem s)) (N.obj (L.mem s)) α α)ᴴ := by
  rw [readMul, Matrix.mul_assoc, B.cmpL_coiso (hN s) _ α α, Matrix.mul_one]

/-- The crossing on a common point is natural for the product of the passing code. -/
theorem readCross_mul (s t : σ) (α : B.Pt) :
    MatrixPassNatural (successiveCablePassage (L.readCross B s t α) (L.readCross B s t α))
      (L.readCross B s t α) (L.readMul B s α) := by
  have hX := hN s
  have hY := hN t
  have hXX := B.neutral_tensor hX hX
  have hXY := B.neutral_tensor hX hY
  have hYX := B.neutral_tensor hY hX
  have h := congrArg (fun f => B.read f α α) (L.cross_mul s t)
  simp only [B.read_comp] at h
  rw [B.read_whiskerRight _ _ hXX hX, B.read_whiskerLeft _ _ hX, B.read_whiskerRight _ _ hXY hYX,
    B.read_whiskerLeft _ _ hY, B.read_assocL _ hX hX, B.read_assocL _ hY hX,
    ← d.adjoint_associator, B.read_adjoint, B.read_assocL _ hX hY] at h
  have key := congrArg (fun M => (B.cmpL (N.obj (L.mem t)) (N.obj (L.mem s)) α α)ᴴ * M *
    (B.cmpL (N.obj (L.mem s) ⊗ N.obj (L.mem s)) (N.obj (L.mem t)) α α *
      (B.cmpL (N.obj (L.mem s)) (N.obj (L.mem s)) α α ⊗ₖ
        (1 : Matrix (B.idx (N.obj (L.mem t)) α α) (B.idx (N.obj (L.mem t)) α α) ℂ)))) h
  simp only [L.read_mul_eq B hN, L.readCross_read B hN, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    Matrix.mul_assoc, BlockReading.kron_mul_kron_assoc, Matrix.mul_one,
    BlockReading.iso_cancel (B.cmpL_iso hX _ α α), BlockReading.iso_cancel (B.cmpL_iso hY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hXX _ α α), BlockReading.iso_cancel (B.cmpL_iso hXY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hYX _ α α), B.cmpL_iso hX _ α α,
    Matrix.one_kronecker_one, ← Matrix.mul_kronecker_mul] at key
  unfold MatrixPassNatural
  rw [successive_eq_assocMat]
  simpa only [Matrix.mul_assoc] using key

/-- The crossing on a common point is natural for the unit of the passing code. -/
theorem readCross_unit (s t : σ) (α : B.Pt) :
    MatrixPassNatural (unitCarrierPassage (H := L.pt B t α)) (L.readCross B s t α)
      (L.readUnit B s α) := by
  have hX := hN s
  have hY := hN t
  have h := congrArg (fun f => B.read f α α) (L.cross_unit s t)
  simp only [B.read_comp] at h
  rw [B.read_whiskerRight _ _ B.neutral_unit hX, ← d.adjoint_leftUnitor, B.read_adjoint,
    B.read_leftUnitor, B.read_whiskerLeft _ _ hY, ← d.adjoint_rightUnitor, B.read_adjoint,
    B.read_rightUnitor, ← B.cmp_agree hY B.neutral_unit] at h
  have key := congrArg (fun M => (B.cmpL (N.obj (L.mem t)) (N.obj (L.mem s)) α α)ᴴ * M *
    unitIn (B.idx (N.obj (L.mem t)) α α)) h
  simp only [L.readCross_read B hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, BlockReading.iso_cancel (B.cmpL_iso hX _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso B.neutral_unit _ α α)] at key
  unfold MatrixPassNatural
  rw [readUnit, ← unitLeft_placement, ← unitRight_placement]
  simpa only [Matrix.mul_assoc] using key

/-- The crossings on a common point satisfy the braid relation. -/
theorem readCross_braid (s t u : σ) (α : B.Pt) :
    ProbeHalfBraid (L.readCross B s t α) (L.readCross B s u α) (L.readCross B t u α) := by
  have hX := hN s
  have hY := hN t
  have hZ := hN u
  have hXY := B.neutral_tensor hX hY
  have hYX := B.neutral_tensor hY hX
  have hXZ := B.neutral_tensor hX hZ
  have hZX := B.neutral_tensor hZ hX
  have hYZ := B.neutral_tensor hY hZ
  have hZY := B.neutral_tensor hZ hY
  have h := congrArg (fun f => B.read f α α) (L.braid s t u)
  simp only [B.read_comp, ← d.adjoint_associator, B.read_adjoint] at h
  rw [B.read_whiskerRight _ _ hXY hYX, B.read_whiskerRight _ _ hYZ hZY,
    B.read_whiskerRight _ _ hXZ hZX, B.read_whiskerLeft _ _ hX, B.read_whiskerLeft _ _ hY,
    B.read_whiskerLeft _ _ hZ, B.read_assocL _ hY hX, B.read_assocL _ hY hZ, B.read_assocL _ hZ hY,
    B.read_assocL _ hX hY, B.read_assocL _ hX hZ, B.read_assocL _ hZ hX] at h
  have key := congrArg (fun M =>
    (((1 : Matrix (B.idx (N.obj (L.mem u)) α α) (B.idx (N.obj (L.mem u)) α α) ℂ) ⊗ₖ
        B.cmpL (N.obj (L.mem t)) (N.obj (L.mem s)) α α)ᴴ *
      (B.cmpL (N.obj (L.mem u)) (N.obj (L.mem t) ⊗ N.obj (L.mem s)) α α)ᴴ) * M *
    (B.cmpL (N.obj (L.mem s) ⊗ N.obj (L.mem t)) (N.obj (L.mem u)) α α *
      (B.cmpL (N.obj (L.mem s)) (N.obj (L.mem t)) α α ⊗ₖ
        (1 : Matrix (B.idx (N.obj (L.mem u)) α α) (B.idx (N.obj (L.mem u)) α α) ℂ)) *
      (assocMat (B.idx (N.obj (L.mem s)) α α) (B.idx (N.obj (L.mem t)) α α)
        (B.idx (N.obj (L.mem u)) α α))ᴴ)) h
  simp only [L.readCross_read B hN, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc,
    BlockReading.kron_mul_kron_assoc, Matrix.mul_one, Matrix.one_mul,
    BlockReading.iso_cancel (B.cmpL_iso hX _ α α), BlockReading.iso_cancel (B.cmpL_iso hY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hZ _ α α), BlockReading.iso_cancel (B.cmpL_iso hXY _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hYX _ α α), BlockReading.iso_cancel (B.cmpL_iso hXZ _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hZX _ α α), BlockReading.iso_cancel (B.cmpL_iso hYZ _ α α),
    BlockReading.iso_cancel (B.cmpL_iso hZY _ α α), B.cmpL_iso hX _ α α, B.cmpL_iso hY _ α α,
    Matrix.one_kronecker_one, BlockReading.assocMat_mul_adjoint] at key
  rw [probeHalfBraid_iff_matrices]
  simp only [firstTwoProbeMatrix, submatrix_assoc_symm, Matrix.mul_assoc]
  exact key.symm

omit hN in
/-- The code `s` as a Frobenius algebra of the opened category. -/
def alg (s : σ) : FrobeniusAlgebra d where
  obj := N.obj (L.mem s)
  mul := L.mul s
  unit := L.unit s
  mul_assoc := L.mul_assoc s
  unit_mul := L.unit_mul s
  mul_unit := L.mul_unit s
  special := L.special s
  frobenius := L.frobenius s

/-- The code `s` read at the point `α`, given that its read product is commutative. -/
abbrev pointCode (s : σ) (α : B.Pt)
    (comm : ∀ x y z, L.readMul B s α x (y, z) = L.readMul B s α x (z, y)) : MatrixCode where
  H := L.pt B s α
  P := 1
  m := L.readMul B s α
  η := L.readUnit B s α
  idem := Matrix.one_mul 1
  adj := Matrix.conjTranspose_one
  supp :=
    { output := Matrix.one_mul _
      left_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      right_input := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
      unitSupport := Matrix.one_mul _
      leftUnit := (B.frobenius_matrix (L.alg s) (hN s) α).leftUnit
      rightUnit := (B.frobenius_matrix (L.alg s) (hN s) α).rightUnit
      assoc := (B.frobenius_matrix (L.alg s) (hN s) α).assoc }
  frob := B.frobenius_matrix (L.alg s) (hN s) α
  comm := comm

end LiftedCodeFamily

/-- **The lifted codes in coordinates over the points** (Lemma 15.17): with the crossings at
independent points and the commutativity of every read product, the copies of the codes at the
points form a family of codes in matrix coordinates, on the sorts `σ × Pt`. -/
def IndependentCrossings.family {N : SymmetricNeutralFamily act letter} {σ : Type}
    [Fintype σ] [DecidableEq σ] {L : LiftedCodeFamily N σ} {B : BlockReading d}
    (I : IndependentCrossings L B) (hN : ∀ s, B.neutral (N.obj (L.mem s)))
    (comm : ∀ s α x y z, L.readMul B s α x (y, z) = L.readMul B s α x (z, y)) :
    MatrixCodeFamily (σ × B.Pt) where
  code p := L.pointCode B hN p.1 p.2 (comm p.1 p.2)
  T p q := I.U p.1 q.1 p.2 q.2
  laws p q := by
    obtain ⟨s, α⟩ := p
    obtain ⟨t, β⟩ := q
    by_cases h : α = β
    · subst h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [I.diag]; exact L.readCross_iso B hN s t α
      · rw [I.diag]; exact L.readCross_coiso B hN s t α
      · change _ * ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)) = ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)) * _
        rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
      · rw [I.diag]; exact L.readCross_mul B hN s t α
      · rw [I.diag]; exact L.readCross_unit B hN s t α
    · refine ⟨I.iso s t α β h, I.coiso s t α β h, ?_, I.mul s t α β h, I.unit s t α β h⟩
      change _ * ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)) = ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)) * _
      rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  carrier p q := by
    change _ * ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)) = ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)) * _
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  opposite p q := by
    obtain ⟨s, α⟩ := p
    obtain ⟨t, β⟩ := q
    change I.U t s β α * ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)) =
      (I.U s t α β)ᴴ * ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ))
    by_cases h : α = β
    · subst h
      rw [I.diag, I.diag, L.readCross_opposite B hN s t α]
    · rw [I.opposite s t α β h]
  braid p q r := by
    obtain ⟨s, α⟩ := p
    obtain ⟨t, β⟩ := q
    obtain ⟨u, γ⟩ := r
    by_cases h : α = β ∧ β = γ
    · obtain ⟨rfl, rfl⟩ := h
      change ProbeHalfBraid (I.U s t α α) (I.U s u α α) (I.U t u α α)
      rw [I.diag, I.diag, I.diag]
      exact L.readCross_braid B hN s t u α
    · exact I.braid s t u α β γ h
  fixesCopy p := by
    obtain ⟨s, α⟩ := p
    change I.U s s α α * (L.readMul B s α)ᴴ = (L.readMul B s α)ᴴ
    rw [I.diag]
    exact L.readCross_fixesCopy B hN s α

end SymPlGH.Evaluation.Odd.Codes

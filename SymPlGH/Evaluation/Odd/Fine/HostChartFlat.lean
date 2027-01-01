module

public import SymPlGH.Evaluation.Odd.Fine.HostFrobenius
public import SymPlGH.Evaluation.Odd.Fine.FlatMatrixChart
public import SymPlGH.Evaluation.Odd.Fine.BalFrobeniusFlat
public import SymPlGH.Evaluation.Odd.Codes.BimBlockReading
public import SymPlGH.Decision.Spaces.Pair.BalObj
public import SymPlGH.Evaluation.Odd.Chains.BimBlockTensor
public import SymPlGH.Evaluation.Odd.Chains.RefBlockTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host read by blocks, from its flat algebra (Section 15)

Lemma 15.16 (the fine host as an algebra of matrices: with the product `X ∘ Y := m^(-1/2) X Y` and the unit
`m^(1/2) I_V`, `G` is an algebra isomorphism; in matrix units the product is matrix multiplication divided by
`m^(1/2)`) and Lemma 15.17 (in right multiplicity coordinates `U` is the sum over `β` of `M_β ⊗ (ℂ^(d_β))^*` and
`K` is the sum of the `M_(d_β)`).

Let `Hs` be a graded host of the balanced word category over the reference `K` whose product and unit
satisfy the laws of a special dagger Frobenius algebra (`GradedHost.FrobeniusLaws`). Its flat algebra
(`hostFlatMul`, `hostFlatUnit`: the product in the Kronecker coordinates of two copies of the host, and
the image of `1 ∈ K`) is then a special dagger Frobenius matrix algebra in which the actions of `K` are the
multiplications by the image of `K` (`FlatFrobeniusData.ofLaws`, through the host as a letter). If its unit
has squared norm its dimension and its centre is `ℂ`, it is `κ` times matrix multiplication on
`End(ℂ^s)` through a unitary `c` (`exists_flatMatrixChart`). Then:

* the image of `x ∈ K` is `κ⁻¹ c (ρ x)` for a unital `*`-homomorphism `ρ : K → End(ℂ^s)`, and the left and
  right actions of `x` on the host are `c (ρ x ⊗ 1) c^*` and `c (1 ⊗ (ρ x)ᵀ) c^*` (`left_eq_chart`,
  `right_eq_chart`);
* with `P_α := ρ(e_α)` and isometric coordinates `W_α` of its range (`F α := Fin (rank P_α)`), the
  corner `e_α H e_β` is `c (P_α ⊗ P_βᵀ) c^*`, and `V α β := W_H(α, β)^* c (W_α ⊗ W̄_β)` is unitary;
* the product read through the comparison at the middle point `γ` is `κ_γ κ` times the contraction of the
  reduced blocks, `|κ_γ κ|² = d_γ κ²` with `d_γ` the size of the block `γ` of the reference, and the unit
  is read as `1 / (κ_α κ)` times the identity of the reduced block `α`.

This is `exists_hostBlockChart`: a `HostBlockChart` of the reading by blocks of the balanced word
category, for every block chart of the reference.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-! ### The matrix multiplication of `End(ℂ^s)` -/

section MatMul

variable {s : ℕ}

/-- Inserting a left unit is homogeneous. -/
theorem insertLeftUnit_smul {X : Type} [Fintype X] [DecidableEq X] (a : ℂ) (v : Matrix X Unit ℂ) :
    insertLeftUnit (a • v) = a • insertLeftUnit v := by
  ext p q
  simp [insertLeftUnit, kroneckerMap_apply, mul_assoc]

/-- Inserting a right unit is homogeneous. -/
theorem insertRightUnit_smul {X : Type} [Fintype X] [DecidableEq X] (a : ℂ) (v : Matrix X Unit ℂ) :
    insertRightUnit (a • v) = a • insertRightUnit v := by
  ext p q
  simp [insertRightUnit, kroneckerMap_apply, mul_left_comm]

/-- Inserting the left unit `v` acts on `y` as `v ⊗ y`. -/
theorem insertLeftUnit_mulVec' {X : Type} [Fintype X] [DecidableEq X] (v : Matrix X Unit ℂ)
    (y : X → ℂ) : insertLeftUnit v *ᵥ y = vecTensor (fun q => v q ()) y := by
  funext ⟨q, r⟩
  simp [insertLeftUnit, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, vecTensor]

/-- Inserting the right unit `v` acts on `y` as `y ⊗ v`. -/
theorem insertRightUnit_mulVec' {X : Type} [Fintype X] [DecidableEq X] (v : Matrix X Unit ℂ)
    (y : X → ℂ) : insertRightUnit v *ᵥ y = vecTensor y (fun q => v q ()) := by
  funext ⟨q, r⟩
  simp [insertRightUnit, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, vecTensor, mul_comm]

/-- `Y ⊗ₖ 1` acts on coordinates as left multiplication. -/
theorem kron_one_mulVec_matCoords (Y Z : Matrix (Fin s) (Fin s) ℂ) :
    (Y ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) *ᵥ matCoords Z = matCoords (Y * Z) := by
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, matCoords, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.mul_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single b (fun h _ hh => by simp [Ne.symm hh]) (by simp)]
  simp

/-- The conjugate isometry `W̄`: `W̄^* W̄ = 1`. -/
theorem map_star_iso {m n : Type} [Fintype m] [DecidableEq n] (W : Matrix m n ℂ) (h : Wᴴ * W = 1) :
    (W.map star)ᴴ * W.map star = 1 := by
  ext a b
  have := congrArg star (congrFun (congrFun h a) b)
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, map_apply, star_star]
  rw [Matrix.mul_apply] at this
  simp only [conjTranspose_apply, star_sum, star_mul', star_star] at this
  rw [show (1 : Matrix n n ℂ) a b = star ((1 : Matrix n n ℂ) a b) by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab], ← this]

/-- Conjugation by an isometry is injective. -/
theorem conj_inj {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] {c : Matrix m n ℂ}
    (hiso : cᴴ * c = 1) {T T' : Matrix n n ℂ} (h : c * T * cᴴ = c * T' * cᴴ) : T = T' := by
  calc T = (cᴴ * c) * T * (cᴴ * c) := by rw [hiso, Matrix.one_mul, Matrix.mul_one]
    _ = cᴴ * (c * T * cᴴ) * c := by simp only [Matrix.mul_assoc]
    _ = cᴴ * (c * T' * cᴴ) * c := by rw [h]
    _ = (cᴴ * c) * T' * (cᴴ * c) := by simp only [Matrix.mul_assoc]
    _ = T' := by rw [hiso, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation by an isometry is multiplicative. -/
theorem conj_mul_conj {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] {c : Matrix m n ℂ}
    (hiso : cᴴ * c = 1) (T T' : Matrix n n ℂ) :
    (c * T * cᴴ) * (c * T' * cᴴ) = c * (T * T') * cᴴ := by
  calc (c * T * cᴴ) * (c * T' * cᴴ) = c * T * (cᴴ * c) * T' * cᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hiso, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Conjugation commutes with adjoints. -/
theorem conj_adj {m n : Type} [Fintype m] [Fintype n] (c : Matrix m n ℂ) (T : Matrix n n ℂ) :
    (c * T * cᴴ)ᴴ = c * Tᴴ * cᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end MatMul

/-! ### The flat algebra of a graded host of the balanced word category -/

section Flat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- **The flat product of the host**: the product in the Kronecker coordinates of two copies. -/
def hostFlatMul (Hs : GradedHost (BalObj.monoidalDagger A) Γ) :
    Matrix Hs.H.bo.bim.ι (Hs.H.bo.bim.ι × Hs.H.bo.bim.ι) ℂ :=
  mat (BalObj.hom Hs.mul) * (Eb Hs.H.bo Hs.H.bo)ᴴ

/-- **The flat unit of the host**: the image of `1 ∈ K`. -/
def hostFlatUnit (Hs : GradedHost (BalObj.monoidalDagger A) Γ) : Matrix Hs.H.bo.bim.ι Unit ℂ :=
  mat (BalObj.hom Hs.unit) * refOne F

/-- **The flat unit of an algebra on a bimodule is standard** (Lemma 15.17: the squared norm of its unit is its
dimension): the image `η(1_K)` of the unit of the reference has squared norm the number of coordinates. For the unit
of a graded host this is `GradedHost.FlatStandard`. -/
def FlatStandard {V : BimCat F} (unit : 𝟙_ (BimCat F) ⟶ V) : Prop :=
  ((mat unit * refOne F)ᴴ * (mat unit * refOne F)) () () = Fintype.card V.bim.ι

/-- **The flat host is standard** (Section 15): its flat unit has squared norm the dimension
of the host, equivalently its counit is an ordinary trace (Lemma 15.17, standardness lemma); the standardness of the
unit of the host (`FlatStandard`). -/
def GradedHost.FlatStandard (Hs : GradedHost (BalObj.monoidalDagger A) Γ) : Prop :=
  SymPlGH.Evaluation.Odd.Fine.FlatStandard (BalObj.hom Hs.unit)

/-- The host as the letter of a balanced word category with one letter. -/
abbrev hostLetter (H : BalObj A) : Unit → BimCat F := fun _ => H.bo

variable (Hs : GradedHost (BalObj.monoidalDagger A) Γ)

/-- The flat reading of the product, with the host as a letter, is the flat product. -/
theorem bflat_hostMul :
    BalObj.bflat (A := hostLetter Hs.H) (X := letterObj (hostLetter Hs.H) () ⊗ letterObj (hostLetter Hs.H) ())
      (Y := letterObj (hostLetter Hs.H) ()) Hs.mul = hostFlatMul Hs := by
  unfold BalObj.bflat BalObj.bQ
  show (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) * mat (BalObj.hom Hs.mul) *
    (BimTree.Q (BimTree.node (BimTree.leaf Hs.H.bo) (BimTree.leaf Hs.H.bo)))ᴴ = _
  simp only [BimTree.Q, one_kronecker_one, Matrix.one_mul]
  rfl

/-- The flat reading of the unit, with the host as a letter, is the matrix of the unit. -/
theorem bflat_hostUnit :
    BalObj.bflat (A := hostLetter Hs.H) (X := 𝟙_ (BalObj (hostLetter Hs.H)))
      (Y := letterObj (hostLetter Hs.H) ()) Hs.unit = mat (BalObj.hom Hs.unit) := by
  unfold BalObj.bflat BalObj.bQ
  show (1 : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ) * mat (BalObj.hom Hs.unit) *
    (BimTree.Q (BimTree.leaf (unitObj F)))ᴴ = _
  simp only [BimTree.Q, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable (laws : Hs.FrobeniusLaws)
include laws

/-- **The flat data of the host**, through the host as a letter. -/
def hostFlatData : FlatFrobeniusData (hostLetter Hs.H) () :=
  FlatFrobeniusData.ofLaws (A := hostLetter Hs.H) (a := ()) Hs.mul Hs.unit laws.assoc laws.unit_mul
    laws.mul_unit laws.special laws.frobenius

/-- The flat multiplication of the host flat data is the flat host multiplication. -/
theorem hostFlatData_mF : (hostFlatData Hs laws).mF = hostFlatMul Hs := bflat_hostMul Hs

/-- The flat unit of the host flat data is the flat host unit. -/
theorem hostFlatData_unitVec : (hostFlatData Hs laws).unitVec = hostFlatUnit Hs := by
  change BalObj.bflat (A := hostLetter Hs.H) (X := 𝟙_ (BalObj (hostLetter Hs.H)))
      (Y := letterObj (hostLetter Hs.H) ()) Hs.unit * refOne F = _
  rw [bflat_hostUnit]
  rfl

/-- **The flat algebra of the host is a special dagger Frobenius matrix algebra.** -/
theorem hostFlat_laws : SpecialDaggerFrobeniusMatrix (hostFlatMul Hs) (hostFlatUnit Hs) 1 := by
  rw [← hostFlatData_mF Hs laws, ← hostFlatData_unitVec Hs laws]
  exact (hostFlatData Hs laws).specialDaggerFrobenius

/-- **The left action of `x ∈ K` is the left multiplication by its image.** -/
theorem hostFlat_mulLeft (x : K) :
    hostFlatMul Hs * insertLeftUnit (Hs.H.bo.bim.left x * hostFlatUnit Hs) = Hs.H.bo.bim.left x := by
  rw [← hostFlatData_mF Hs laws, ← hostFlatData_unitVec Hs laws]
  exact (hostFlatData Hs laws).mul_leftUnit x

/-- **The right action of `x ∈ K` is the right multiplication by its image.** -/
theorem hostFlat_mulRight (x : K) :
    hostFlatMul Hs * insertRightUnit (Hs.H.bo.bim.right (op x) * hostFlatUnit Hs) =
      Hs.H.bo.bim.right (op x) := by
  rw [← hostFlatData_mF Hs laws, ← hostFlatData_unitVec Hs laws]
  exact (hostFlatData Hs laws).mul_rightUnit x

/-- The image of `x ∈ K` is the same vector from both sides. -/
theorem hostFlat_left_eq_right (x : K) :
    Hs.H.bo.bim.left x * hostFlatUnit Hs = Hs.H.bo.bim.right (op x) * hostFlatUnit Hs := by
  rw [← hostFlatData_unitVec Hs laws]
  exact (hostFlatData Hs laws).left_unitVec_eq_right x

end Flat

/-! ### The image of the reference in a flat chart -/

section Chart

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (X : BimCat F)
  {M : Matrix X.bim.ι (X.bim.ι × X.bim.ι) ℂ} {u : Matrix X.bim.ι Unit ℂ} {s : ℕ}
  {c : Matrix X.bim.ι (Fin s × Fin s) ℂ} {κ : ℝ}

variable (hco : c * cᴴ = 1) (hiso : cᴴ * c = 1) (hκ : κ ≠ 0)
  (hmul : M * (c ⊗ₖ c) = (κ : ℂ) • (c * matMulTensor s))
  (hL : ∀ x, M * insertLeftUnit (X.bim.left x * u) = X.bim.left x)
  (hR : ∀ x, M * insertRightUnit (X.bim.right (op x) * u) = X.bim.right (op x))
  (hLR : ∀ x, X.bim.left x * u = X.bim.right (op x) * u)

variable (G : RefChart K)

end Chart

/-! ### The reduced coordinates of the corners -/

section Coords

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : RefChart K)
  (X : BimCat F) {s : ℕ} {P : G.Pt → Matrix (Fin s) (Fin s) ℂ} (Wc : ∀ α, ProjCoords (P α))

/-- The coordinates `W_α ⊗ W̄_β` of the corner `(α, β)` in the coordinates `X_{ab}`. -/
def chartCoord (α β : G.Pt) : Matrix (Fin s × Fin s) (Fin (Wc α).d × Fin (Wc β).d) ℂ :=
  (Wc α).W ⊗ₖ ((Wc β).W).map star

variable {c : Matrix X.bim.ι (Fin s × Fin s) ℂ} (hiso : cᴴ * c = 1)
  (hcorner : ∀ α β, X.bim.cornerP G α β = c * (P α ⊗ₖ (P β)ᵀ) * cᴴ)

/-- **The reduced coordinates of the corner `(α, β)`**: `V = W_H(α, β)^* c (W_α ⊗ W̄_β)`. -/
def chartV (c : Matrix X.bim.ι (Fin s × Fin s) ℂ) (α β : G.Pt) :
    Matrix (X.bim.blockIdx G α β) (Fin (Wc α).d × Fin (Wc β).d) ℂ :=
  (X.bim.cornerW G α β)ᴴ * (c * chartCoord G Wc α β)

end Coords

/-! ### The chart of the host -/

section Assembly

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] (G : RefChart K)

/-- **The product read through the comparison at `γ`** is `κ_γ` times the flat product between the
corner coordinates. -/
theorem read_mul_cmp (Hs : GradedHost (BalObj.monoidalDagger A) Γ) (α γ β : G.Pt) :
    BimCat.bread G (BalObj.hom Hs.mul) α β * bimCmp F G Hs.H.bo Hs.H.bo α γ β =
      unitKappa F G γ • ((Hs.H.bo.bim.cornerW G α β)ᴴ * hostFlatMul Hs *
        (Hs.H.bo.bim.cornerW G α γ ⊗ₖ Hs.H.bo.bim.cornerW G γ β)) := by
  unfold bimCmp BimCat.bread BimHom.blockRead
  rw [Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc]
  erw [W_cmpC G Hs.H.bo Hs.H.bo α γ β]
  rw [hostFlatMul]
  simp only [Matrix.mul_assoc]

variable {G}

end Assembly

end SymPlGH.Evaluation.Odd.Fine

module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentreFacts
public import SymPlGH.Paper.Section15ReferenceLoopsBlock

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reference lies in the range of the centre projection of the vacuum, read flat

Let `Hs` be a graded host of the balanced word category over a reference `K`, with a range vacuum `B` on its grade
`0` whose unit is a multiple of the unit of the host. The flat centre projection `Z_f` (`centreFlat`) is the matrix of a
map of bimodules, so it commutes with the left action `l(x)` of every `x ∈ K`, and it fixes the unit `η`. Hence:

* `left_unit_mem_flatZ`: **`l(x) η` lies in the range of `Z_f`** for every `x ∈ K`;
* `left_mul_comm_of_flatZ_comm`: **if the product of the host is commutative on the range of `Z_f`, the reference
  acts commutatively on the host**, `l(x y) = l(y x)`, since the left multiplication by `l(x) η` is `l(x)`;
* `not_flatZ_comm_of_matrixUnits`: so for a reference with a matrix block of order two acting faithfully on the
  host, the range of `Z_f` is not a commutative algebra under the flat product;
* `FineCut.not_centreZFlat_comm_of_matrixUnits`: the same at a component of the fine opening.

The centre of the grade-zero algebra is commutative in the sense of the passage. Read flat over a reference that is
not commutative, its range contains the reference acting on the unit, and so it is not commutative.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

section Host

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {Hs : GradedHost (BalObj.monoidalDagger Aw) Γ} {B : RangeCentre (BalObj.monoidalDagger Aw) Hs.H}

variable (Hs B) in
/-- The flat centre projection of a range vacuum on a host: the matrix of `Z = sepMorW m η s`. -/
abbrev centreFlat : Matrix Hs.H.bo.bim.ι Hs.H.bo.bim.ι ℂ :=
  mat (BalObj.hom (sepMorW (BalObj.monoidalDagger Aw) B.mul B.unit B.self))

/-- The flat centre projection fixes the unit of the host. -/
theorem centreFlat_unit {k' : ℂ} (hk' : k' ≠ 0) (hu : B.unit = k' • Hs.unit) :
    centreFlat Hs B * hostFlatUnit Hs = hostFlatUnit Hs := by
  have h : mat (BalObj.hom (sepMorW (BalObj.monoidalDagger Aw) B.mul B.unit B.self)) * mat (BalObj.hom B.unit) =
      mat (BalObj.hom B.unit) := congrArg (fun f => mat (BalObj.hom f)) B.unit_sepMorW
  have hu' : mat (BalObj.hom B.unit) = k' • mat (BalObj.hom Hs.unit) := by
    rw [hu]; rfl
  rw [hu', Matrix.mul_smul] at h
  have h2 := congrArg (fun M => k'⁻¹ • (M * refOne F)) h
  simp only [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hk', one_smul] at h2
  unfold hostFlatUnit
  rw [← Matrix.mul_assoc]
  exact h2

/-- **The reference acting on the unit lies in the range of the flat centre projection.** -/
theorem left_unit_mem_flatZ {k' : ℂ} (hk' : k' ≠ 0) (hu : B.unit = k' • Hs.unit) (x : K) :
    centreFlat Hs B * (Hs.H.bo.bim.left x * hostFlatUnit Hs) = Hs.H.bo.bim.left x * hostFlatUnit Hs := by
  have hc : centreFlat Hs B * Hs.H.bo.bim.left x = Hs.H.bo.bim.left x * centreFlat Hs B :=
    (BalObj.hom (sepMorW (BalObj.monoidalDagger Aw) B.mul B.unit B.self)).left_comm x
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, centreFlat_unit hk' hu]

/-- **If the flat product is commutative on the range of the flat centre projection, the reference acts
commutatively on the host.** -/
theorem left_mul_comm_of_flatZ_comm (laws : Hs.FrobeniusLaws) {k' : ℂ} (hk' : k' ≠ 0)
    (hu : B.unit = k' • Hs.unit)
    (hcomm : ∀ a b : Matrix Hs.H.bo.bim.ι Unit ℂ, centreFlat Hs B * a = a → centreFlat Hs B * b = b →
      frobeniusLeftAction (hostFlatMul Hs) a * b = frobeniusLeftAction (hostFlatMul Hs) b * a) (x y : K) :
    Hs.H.bo.bim.left (x * y) = Hs.H.bo.bim.left (y * x) := by
  have h := hcomm _ _ (left_unit_mem_flatZ hk' hu x) (left_unit_mem_flatZ hk' hu y)
  have hx : frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * hostFlatUnit Hs) = Hs.H.bo.bim.left x :=
    hostFlat_mulLeft Hs laws x
  have hy : frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left y * hostFlatUnit Hs) = Hs.H.bo.bim.left y :=
    hostFlat_mulLeft Hs laws y
  rw [hx, hy] at h
  calc Hs.H.bo.bim.left (x * y)
      = frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left (x * y) * hostFlatUnit Hs) :=
        (hostFlat_mulLeft Hs laws (x * y)).symm
    _ = frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left (y * x) * hostFlatUnit Hs) := by
        rw [map_mul, map_mul, Matrix.mul_assoc, Matrix.mul_assoc, h]
    _ = Hs.H.bo.bim.left (y * x) := hostFlat_mulLeft Hs laws (y * x)

/-- **Over a reference with a faithful matrix block of order two, the range of the flat centre projection is not
commutative under the flat product.** -/
theorem not_flatZ_comm_of_matrixUnits (laws : Hs.FrobeniusLaws) {k' : ℂ} (hk' : k' ≠ 0)
    (hu : B.unit = k' • Hs.unit) {e₁₁ e₁₂ e₂₁ e₂₂ : K} (h12 : e₁₂ * e₂₁ = e₁₁)
    (h21 : e₂₁ * e₁₂ = e₂₂) (h2111 : e₂₁ * e₁₁ = e₂₁) (h1112 : e₁₁ * e₁₂ = e₁₂) (h1211 : e₁₂ * e₁₁ = 0)
    (hne : Hs.H.bo.bim.left (e₁₁ + e₂₂) ≠ 0) :
    ¬ ∀ a b : Matrix Hs.H.bo.bim.ι Unit ℂ, centreFlat Hs B * a = a → centreFlat Hs B * b = b →
      frobeniusLeftAction (hostFlatMul Hs) a * b = frobeniusLeftAction (hostFlatMul Hs) b * a := by
  intro hcomm
  have e := left_mul_comm_of_flatZ_comm laws hk' hu hcomm e₁₁ e₁₂
  rw [h1112, h1211, map_zero] at e
  exact (left_matrixUnit_ne_zero Hs.H.bo.bim.left h12 h21 h2111 hne).2 e

end Host

section Fine

open SymPlGH.TwoSorted

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

/-- **At a component of the fine opening whose corner has a faithful matrix block of order two, the range of the
flat centre projection of the vacuum is not commutative under the flat product.** -/
theorem FineCut.not_centreZFlat_comm_of_matrixUnits (c : FineCut d) {e₁₁ e₁₂ e₂₁ e₂₂ : cornerAlg c.hV}
    (h12 : e₁₂ * e₂₁ = e₁₁) (h21 : e₂₁ * e₁₂ = e₂₂) (h2111 : e₂₁ * e₁₁ = e₂₁) (h1112 : e₁₁ * e₁₂ = e₁₂)
    (h1211 : e₁₂ * e₁₁ = 0) (hne : c.strands.host.H.bo.bim.left (e₁₁ + e₂₂) ≠ 0) :
    ¬ ∀ a b : Matrix c.strands.host.H.bo.bim.ι Unit ℂ, centreFlat c.strands.host c.vacuum.V * a = a → centreFlat c.strands.host c.vacuum.V * b = b →
      frobeniusLeftAction (hostFlatMul c.strands.host) a * b =
        frobeniusLeftAction (hostFlatMul c.strands.host) b * a :=
  not_flatZ_comm_of_matrixUnits (Hs := c.strands.host) (B := c.vacuum.V) c.laws (right_ne_zero_of_mul_eq_one c.vacuum.k_mul)
    c.vacuum.unit_eq h12 h21 h2111 h1112 h1211 hne

end Fine

end SymPlGH.Paper.Section15

module

public import SymPlGH.Evaluation.Odd.Structure.BankVectors
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The point projections `z_{I,J}` of a double-Hadamard form (Corollary 15.10)

See Corollary 15.10.

Everything is stated for an `SForm H` (rows `Λ × ρ`, columns `𝒥 × σ`) with unimodular `K`
and a map `outer : Λ → ι` sending a fine class to its left outer class. `z^R_J` is
`(|σ||ρ|)⁻¹ H P_J H^*`; in the application `|σ||ρ| = a h_R = q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix
open scoped BigOperators ComplexConjugate

variable {Λ ρ 𝒥 σ ι : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ] [Fintype ι]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ] [DecidableEq ι]

namespace SForm

variable {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} (F : SForm H)

/-- The transported outer projection `H P_J H^*` (unnormalized). -/
def transport (H : Matrix (Λ × ρ) (𝒥 × σ) ℂ) (J : 𝒥) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  H * outerProj J * Hᴴ

theorem transport_eq (J : 𝒥) : transport H J = H * outerProj J * Hᴴ := rfl

/-- The entries of the transported outer projection:
`(H P_J H^*)((λ,r),(λ',r')) = [λ = λ'] |σ| K_λ(r,J) conj K_λ(r',J)`. -/
theorem transport_apply (J : 𝒥) (x y : Λ × ρ) :
    transport H J x y =
      if x.1 = y.1 then (Fintype.card σ : ℂ) * (F.K x.1 x.2 J * conj (F.K y.1 y.2 J)) else 0 := by
  rw [transport_eq,F.outer_transport J]
  obtain ⟨l,r⟩ := x
  obtain ⟨l',r'⟩ := y
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,vecMulVec_apply,bank,Pi.star_apply,
    Complex.star_def]
  by_cases same : l = l'
  · subst same
    simp only [ite_true,apply_ite conj,map_zero,mul_ite,mul_zero,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ]
  · simp only [same,ite_false,mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : l = m
    · subst hm; simp [Ne.symm same]
    · simp [hm]

include F in
/-- A diagonal constant on the left fine classes commutes with every `H P_J H^*`. -/
theorem diagonal_commute_transport (d : Λ × ρ → ℂ) (constant : ∀ x y : Λ × ρ, x.1 = y.1 → d x = d y)
    (J : 𝒥) : diagonal d * transport H J = transport H J * diagonal d := by
  ext x y
  rw [diagonal_mul,mul_diagonal]
  simp only [F.transport_apply]
  by_cases same : x.1 = y.1
  · simp only [same,ite_true,constant x y same]
    ring
  · simp [same]

/-- The diagonal projection onto the rows of the left outer class `I`. -/
def leftOuterProj (outer : Λ → ι) (I : ι) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  diagonal fun x => if outer x.1 = I then 1 else 0

/-- The transported outer projection `z^R_J = (|σ||ρ|)⁻¹ H P_J H^*`. -/
def rightOuter (H : Matrix (Λ × ρ) (𝒥 × σ) ℂ) (J : 𝒥) : Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  ((Fintype.card σ : ℂ) * Fintype.card ρ)⁻¹ • transport H J

include F in
/-- **For Corollary 15.10**: `z^L_I` commutes with `z^R_J`. -/
theorem leftOuter_commute_rightOuter (outer : Λ → ι) (I : ι) (J : 𝒥) :
    leftOuterProj (ρ := ρ) outer I * rightOuter H J = rightOuter H J * leftOuterProj outer I := by
  rw [rightOuter,Matrix.mul_smul,Matrix.smul_mul,leftOuterProj,
    F.diagonal_commute_transport _ (fun x y same => by rw [same])]

include F in
/-- **For Corollary 15.10**: `P_λ` commutes with `z^R_J`. -/
theorem fine_commute_rightOuter (l : Λ) (J : 𝒥) :
    fineProj (ρ := ρ) l * rightOuter H J = rightOuter H J * fineProj l := by
  rw [rightOuter,Matrix.mul_smul,Matrix.smul_mul,fineProj,
    F.diagonal_commute_transport _ (fun x y same => by rw [same])]

/-- **For Corollary 15.10**: `P_λ ≤ z^L_{I(λ)}`. -/
theorem fine_le_leftOuter (outer : Λ → ι) (l : Λ) :
    fineProj (ρ := ρ) l * leftOuterProj outer (outer l) = fineProj l := by
  rw [fineProj,leftOuterProj,diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : x.1 = l <;> simp [h]

theorem leftOuter_hermitian (outer : Λ → ι) (I : ι) :
    (leftOuterProj (ρ := ρ) outer I).IsHermitian := by
  rw [leftOuterProj,IsHermitian,diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : outer x.1 = I <;> simp [h]

theorem leftOuter_idempotent (outer : Λ → ι) (I : ι) :
    IsIdempotentElem (leftOuterProj (ρ := ρ) outer I) := by
  rw [IsIdempotentElem,leftOuterProj,diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : outer x.1 = I <;> simp [h]

/-- The left outer projections resolve the identity. -/
theorem sum_leftOuter (outer : Λ → ι) : ∑ I, leftOuterProj (ρ := ρ) outer I = 1 := by
  ext x y
  simp only [leftOuterProj,Matrix.sum_apply,diagonal_apply,Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

private theorem sum_K_col' (l : Λ) (J : 𝒥) :
    ∑ r, F.K l r J * conj (F.K l r J) = (Fintype.card ρ : ℂ) := by
  have h := congrFun (congrFun (F.colK l) J) J
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_one,
    ite_true] at h
  simpa [Complex.star_def,mul_comm] using h

include F in
theorem rightOuter_hermitian (J : 𝒥) : (rightOuter H J).IsHermitian := by
  ext x y
  rw [conjTranspose_apply,rightOuter,Matrix.smul_apply,Matrix.smul_apply,F.transport_apply,
    F.transport_apply]
  by_cases same : x.1 = y.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true same.symm),ite_eq_left_of_eq_true _ _ (eq_true same)]
    simp only [smul_eq_mul,star_mul',star_inv₀,star_natCast,Complex.star_def,Complex.conj_conj]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm same)),ite_eq_right_of_eq_false _ _ (eq_false same)]
    simp

include F in
/-- `(H P_J H^*)^2 = |σ||ρ| H P_J H^*`. -/
theorem transport_mul_self (J : 𝒥) :
    transport H J * transport H J = ((Fintype.card σ : ℂ) * Fintype.card ρ) • transport H J := by
  let c : ℂ := Fintype.card σ
  ext x y
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [F.transport_apply]
  by_cases same : x.1 = y.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true same)]
    calc
      _ = ∑ r : ρ, (c * (F.K x.1 x.2 J * conj (F.K x.1 r J))) *
          (c * (F.K x.1 r J * conj (F.K y.1 y.2 J))) := by
        rw [Fintype.sum_prod_type,Fintype.sum_eq_single x.1]
        · refine Finset.sum_congr rfl fun r _ => ?_
          simp only [ite_true,same]
          rfl
        · intro m hm
          apply Finset.sum_eq_zero
          intro r _
          simp [Ne.symm hm]
      _ = c * c * (F.K x.1 x.2 J * conj (F.K y.1 y.2 J)) *
          ∑ r : ρ, F.K x.1 r J * conj (F.K x.1 r J) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      _ = _ := by
        rw [F.sum_K_col']
        ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false same),mul_zero]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : x.1 = z.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => same (hz.trans h))),mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz),zero_mul]

include F in
/-- `z^R_J` is idempotent. -/
theorem rightOuter_idempotent (J : 𝒥) :
    IsIdempotentElem (rightOuter H J) := by
  rw [IsIdempotentElem,rightOuter,Matrix.smul_mul,Matrix.mul_smul,F.transport_mul_self,smul_smul,
    smul_smul]
  congr 1
  field_simp

include F in
/-- **For Corollary 15.10**: the `z^R_J` resolve the identity (when `|ρ| = |𝒥|`). -/
theorem sum_rightOuter (live : (Fintype.card σ : ℂ) * Fintype.card ρ ≠ 0)
    (square : Fintype.card ρ = Fintype.card 𝒥) : ∑ J, rightOuter H J = 1 := by
  have row := F.fine_resolution
  ext x y
  simp only [rightOuter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,F.transport_apply,Matrix.one_apply]
  rw [← Finset.mul_sum]
  obtain ⟨l,r⟩ := x
  obtain ⟨l',r'⟩ := y
  by_cases same : l = l'
  · subst same
    simp only [ite_true]
    have h := congrFun (congrFun (row l) (l,r)) (l,r')
    simp only [Matrix.smul_apply,smul_eq_mul,fineProj,diagonal_apply,Matrix.sum_apply,vecMulVec_apply,
      bank,Pi.star_apply,Complex.star_def,ite_true,Prod.mk.injEq,true_and] at h
    rw [← Finset.mul_sum,← h,square]
    by_cases hr : r = r'
    · subst hr
      simp only [ite_true,mul_one]
      rw [← square]
      exact inv_mul_cancel₀ live
    · simp [hr]
  · simp [same]

/-- The point projection `z_{I,J} := z^L_I z^R_J` (Corollary 15.10). -/
def pointProj (H : Matrix (Λ × ρ) (𝒥 × σ) ℂ) (outer : Λ → ι) (I : ι) (J : 𝒥) :
    Matrix (Λ × ρ) (Λ × ρ) ℂ :=
  leftOuterProj outer I * rightOuter H J

include F in
/-- **For Corollary 15.10**: `z_{I,J}` is an orthogonal projection. -/
theorem pointProj_hermitian (outer : Λ → ι) (I : ι) (J : 𝒥) :
    (pointProj H outer I J).IsHermitian := by
  rw [pointProj,IsHermitian,conjTranspose_mul,(F.rightOuter_hermitian J).eq,
    (leftOuter_hermitian outer I).eq,F.leftOuter_commute_rightOuter]

include F in
theorem pointProj_idempotent (outer : Λ → ι) (I : ι) (J : 𝒥) : IsIdempotentElem (pointProj H outer I J) := by
  have e := F.rightOuter_idempotent J
  have f := leftOuter_idempotent (ρ := ρ) outer I
  rw [IsIdempotentElem,pointProj]
  calc
    _ = leftOuterProj outer I * (rightOuter H J * leftOuterProj outer I) * rightOuter H J := by
      simp only [Matrix.mul_assoc]
    _ = leftOuterProj outer I * leftOuterProj outer I * (rightOuter H J * rightOuter H J) := by
      rw [← F.leftOuter_commute_rightOuter]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [f.eq,e.eq]

include F in
/-- **For Corollary 15.10**: the `z_{I,J}` resolve the identity. -/
theorem sum_pointProj (live : (Fintype.card σ : ℂ) * Fintype.card ρ ≠ 0)
    (square : Fintype.card ρ = Fintype.card 𝒥) (outer : Λ → ι) :
    ∑ I, ∑ J, pointProj H outer I J = 1 := by
  simp only [pointProj,← Matrix.mul_sum,F.sum_rightOuter live square,
    Matrix.mul_one,sum_leftOuter]

/-- **For Corollary 15.10**: with unimodular `K`, `Tr z_{I,J}` is the number of left fine classes in `I`
(the constant `m`); `z_{I,J}` being a projection, this is its rank. -/
theorem trace_pointProj (live : (Fintype.card σ : ℂ) * Fintype.card ρ ≠ 0)
    (unit : ∀ l r J, F.K l r J * conj (F.K l r J) = 1) (outer : Λ → ι) (I : ι) (J : 𝒥) :
    trace (pointProj H outer I J) = (Fintype.card {l : Λ // outer l = I} : ℂ) := by
  have dLive : (Fintype.card ρ : ℂ) ≠ 0 := right_ne_zero_of_mul live
  have cLive : (Fintype.card σ : ℂ) ≠ 0 := left_ne_zero_of_mul live
  have diag (x : Λ × ρ) : (pointProj H outer I J) x x =
      if outer x.1 = I then ((Fintype.card ρ : ℂ))⁻¹ else 0 := by
    simp only [pointProj,leftOuterProj,diagonal_mul,rightOuter,Matrix.smul_apply,smul_eq_mul,
      F.transport_apply,ite_true,unit]
    by_cases h : outer x.1 = I
    · simp only [h,ite_true,one_mul,mul_one]
      field_simp
    · simp [h]
  have row (l : Λ) : ∑ _y : ρ, (if outer l = I then ((Fintype.card ρ : ℂ))⁻¹ else 0) =
      if outer l = I then 1 else 0 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    split_ifs
    · exact mul_inv_cancel₀ dLive
    · exact mul_zero _
  rw [trace]
  simp only [diag_apply,diag]
  rw [Fintype.sum_prod_type]
  simp only [row]
  rw [Finset.sum_boole,Fintype.card_subtype]

end SForm

end SymPlGH.Evaluation.Odd.Structure

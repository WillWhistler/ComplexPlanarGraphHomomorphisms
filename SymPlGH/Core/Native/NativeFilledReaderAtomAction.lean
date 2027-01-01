module

public import SymPlGH.Core.Native.NativeFilledReaderAnchors

/-!
# The action on the coefficient rows of the original filled reader
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix

variable {I G X : Type} [Fintype I] [Fintype G] [Fintype X] [DecidableEq I] [DecidableEq G]
  [DecidableEq X] {pass : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections pass)

include blocks

/-- Multiplying the old block by any occupied coefficient row
is measured by the corresponding physical matrix entry. -/
theorem filledReader_atomCoefficient_action (ψ : X → ℂ) (E : G → Matrix I I ℂ)
    (hermitian : ∀ a, (E a).IsHermitian) (projectors : ∀ a b, E a * E b = if a = b then E a else 0)
    (c : ℂ) (diagonal : ∀ a x, E a x x = c)
    (W : Matrix I I ℂ) (iso : Wᴴ * W = 1) (V : Matrix G X ℂ)
    (reads : ∀ u, filledReaderKraus pass ψ u = ∑ a, V a u • (W * E a)) (y x : I) (g : G) :
    c • (passageBlock pass y x *ᵥ V.row g) =
      star ((W * E g) y x) • (passageBlock pass y x *ᵥ ψ) := by
  let v (a : G) := W * E a
  let a (z : I) := passageBlock pass z x *ᵥ ψ
  have gram (g h : G) : (∑ z, star (v g z x) * v h z x) = if g = h then c else 0 := by
    have read : (v g)ᴴ * v h = E g * E h := by
      calc
        _ = E g * (Wᴴ * W) * E h := by
          simp only [v,Matrix.conjTranspose_mul,(hermitian g).eq,Matrix.mul_assoc]
        _ = _ := by rw [iso,Matrix.mul_one]
    have entry := congrArg (fun M : Matrix I I ℂ => M x x) read
    change (∑ z, star (v g z x) * v h z x) = (E g * E h) x x at entry
    rw [entry,projectors]
    by_cases same : g = h
    · rw [ite_eq_left same,ite_eq_left same,diagonal]
    · rw [ite_eq_right same,ite_eq_right same,Matrix.zero_apply]
  have slices (z : I) : a z = ∑ h, v h z x • V.row h := by
    funext u
    have entry := congrArg (fun M : Matrix I I ℂ => M z x) (reads u)
    change a z u = (∑ g, V g u • v g) z x at entry
    rw [entry]
    simp only [Matrix.sum_apply,Matrix.smul_apply, Finset.sum_apply,Pi.smul_apply,Matrix.row_apply,
      smul_eq_mul,mul_comm]
  have recover : (∑ z, star (v g z x) • a z) = c • V.row g := by
    calc
      _ = ∑ h, (∑ z, star (v g z x) * v h z x) • V.row h := by
        simp only [slices,Finset.smul_sum,smul_smul,Finset.sum_smul]
        exact Finset.sum_comm
      _ = _ := by
        simp only [gram,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have column (z : I) : passageBlock pass y x *ᵥ a z = if y = z then a y else 0 := by
    change passageBlock pass y x *ᵥ (passageBlock pass z x *ᵥ ψ) = _
    rw [Matrix.mulVec_mulVec,blocks.columnProduct]
    by_cases equal : y = z
    · rw [ite_eq_left equal,ite_eq_left equal]
    · rw [ite_eq_right equal,ite_eq_right equal,Matrix.zero_mulVec]
  change c • (passageBlock pass y x *ᵥ V.row g) = star (v g y x) • a y
  rw [← Matrix.mulVec_smul,recover.symm,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,column,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- Once the implementing unitary fixes the original uniform
vector, the distinguished coefficient row is the state itself. -/
theorem filledReader_atomCoefficient_root [Nonempty I]
    (ψ : X → ℂ) (E : G → Matrix I I ℂ) (root : G)
    (uniform : ∀ a, E a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0)
    (W : Matrix I I ℂ) (unit : W *ᵥ (1 : I → ℂ) = 1) (V : Matrix G X ℂ)
    (reads : ∀ u, filledReaderKraus pass ψ u = ∑ a, V a u • (W * E a)) : V.row root = ψ := by
  let η : I → ℂ := 1
  have action (a : G) : (W * E a) *ᵥ η = if a = root then η else 0 := by
    rw [← Matrix.mulVec_mulVec,uniform]
    by_cases same : a = root
    · rw [ite_eq_left same,unit]
    · rw [ite_eq_right same,Matrix.mulVec_zero]
  funext u
  have uniformRead := (filledReaderKraus_uniform blocks ψ u).1
  change filledReaderKraus pass ψ u *ᵥ η = ψ u • η at uniformRead
  rw [reads u,Matrix.sum_mulVec] at uniformRead
  simp only [Matrix.smul_mulVec,action,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true] at uniformRead
  simpa only [Matrix.row_apply,η,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using
    congrFun uniformRead (Classical.choice ‹Nonempty I›)

end SymPlGH.CopyPartition

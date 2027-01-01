module

public import SymPlGH.Core.Finite.FiniteAnchoredChannelReturns
public import SymPlGH.Core.ProjectionPartialTraceRange

/-!
# Finite-ray transport of a projection through an anchored passage

The slice at the transparent unit gives an eigenvalue-one vector
of the normalized partial trace. Its positive powers force a
projector. A second transparent anchor identifies the transported
projection with the original one when both sides are the same.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Matrix
open scoped Classical Matrix Kronecker ComplexOrder

variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X]

local notation "tvec[" u "," v "]" => (fun i => u (Prod.fst i) * v (Prod.snd i))

private theorem kronecker_mulVec_tvec {I J K L : Type*} [Fintype K] [Fintype L]
    (S : Matrix I K ℂ) (T : Matrix J L ℂ) (s : K → ℂ) (t : L → ℂ) :
    (S ⊗ₖ T) *ᵥ tvec[s,t] = tvec[(S *ᵥ s),(T *ᵥ t)] := by
  funext ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l k => S i k * s k * (T j l * t l))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

variable [DecidableEq X] [DecidableEq A] [DecidableEq B]

/-- Partial trace of the transported projection, normalized by
the dimension of the entire transparent carrier. -/
def anchoredProjectionMarginal (h : Matrix (B × X) (X × A) ℂ) (P : Matrix A A ℂ) : Matrix B B ℂ :=
  ((Fintype.card X : ℂ)⁻¹) • traceSecondFactor (h * ((1 : Matrix X X ℂ) ⊗ₖ P) * hᴴ)

/-- A transparent unit and finite positive power rays of the
actual marginal force the transported range to be a tensor
factor. Both input and output carrier cuts retain their types. -/
theorem anchoredProjection_eq_tensor [Nonempty X]
    (h : Matrix (B × X) (X × A) ℂ) (P : Matrix A A ℂ)
    (isometry : hᴴ * h = 1)
    (adj : P.IsHermitian) (projector : IsIdempotentElem P)
    (inputUnit : A → ℂ) (outputUnit : B → ℂ) (nonzero : outputUnit ≠ 0)
    (anchor : P *ᵥ inputUnit = inputUnit)
    (unitFlip : ∀ x : X → ℂ, h *ᵥ tvec[x,inputUnit] = tvec[outputUnit,x])
    (finite : (Set.range fun n : ℕ => projectiveRay ℂ ((anchoredProjectionMarginal h P)^(n+1))).Finite) :
    h * ((1 : Matrix X X ℂ) ⊗ₖ P) * hᴴ = anchoredProjectionMarginal h P ⊗ₖ (1 : Matrix X X ℂ) := by
  let S := (1 : Matrix X X ℂ) ⊗ₖ P
  let Z := h * S * hᴴ
  let T := anchoredProjectionMarginal h P
  let k : ℂ := Fintype.card X
  have kNonzero : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have sAdj : Sᴴ = S := by simp only [S,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,show Pᴴ = P from adj]
  have sProj : S*S=S := by
    dsimp only [S]
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,projector.eq]
  have zAdj : Z.IsHermitian := by
    change (h * S * hᴴ)ᴴ = h * S * hᴴ
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,sAdj,Matrix.mul_assoc]
  have zProj : IsIdempotentElem Z := by
    change (h*S*hᴴ)*(h*S*hᴴ)=h*S*hᴴ
    calc
      _ = h*(S*(hᴴ*h)*S)*hᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [isometry,Matrix.mul_one,sProj]
  have zPSD : Z.PosSemidef := by
    have same : Zᴴ * Z = Z := by rw [show Zᴴ = Z from zAdj,zProj.eq]
    exact same ▸ Matrix.posSemidef_conjTranspose_mul_self _
  have tPSD : T.PosSemidef := by
    change (k⁻¹ • traceSecondFactor Z).PosSemidef
    have nonneg : 0 ≤ k⁻¹ := by
      change (0 : ℂ) ≤ (Fintype.card X : ℂ)⁻¹
      rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr (by positivity))
    exact (traceSecondFactor_posSemidef zPSD).smul nonneg
  have fixed (x : X → ℂ) : Z *ᵥ tvec[outputUnit,x] = tvec[outputUnit,x] := by
    rw [← unitFlip x]
    change (h*S*hᴴ) *ᵥ (h *ᵥ tvec[x,inputUnit]) = h *ᵥ tvec[x,inputUnit]
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc (h*S) hᴴ h,isometry,Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    congr 1
    dsimp only [S]
    rw [kronecker_mulVec_tvec,Matrix.one_mulVec,anchor]
  have traceFixed : traceSecondFactor Z *ᵥ outputUnit = k • outputUnit := by
    funext b
    calc
      _ = ∑ x : X, (Z *ᵥ tvec[outputUnit,(Pi.single x 1 : X → ℂ)]) (b,x) := by
        simp only [Matrix.mulVec,dotProduct,traceSecondFactor,Matrix.of_apply,Fintype.sum_prod_type,
          Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b' _
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ different
          simp [Pi.single_eq_of_ne different]
        · simp
      _ = _ := by
        simp only [fixed,Pi.single_eq_same,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Pi.smul_apply,
          smul_eq_mul,k]
  have tFixed : T *ᵥ outputUnit = outputUnit := by
    change (k⁻¹ • traceSecondFactor Z) *ᵥ outputUnit = _
    rw [Matrix.smul_mulVec,traceFixed,smul_smul,inv_mul_cancel₀ kNonzero,one_smul]
  have tProj := psd_idempotent_of_finite_fixed_powerRays T tPSD outputUnit nonzero tFixed finite
  have marginal : traceSecondFactor Z = (Fintype.card X : ℂ) • T := by
    change traceSecondFactor Z = k • (k⁻¹ • traceSecondFactor Z)
    rw [smul_smul,mul_inv_cancel₀ kNonzero,one_smul]
  exact projection_eq_tensor_of_traceSecondFactor Z T zAdj zProj tPSD.isHermitian tProj marginal

/-- When both sides carry the same code and the other unit is
transparent as well, the range stays the original projection. -/
theorem anchoredProjection_commute_of_two_units [Nonempty X]
    (h : Matrix (A × X) (X × A) ℂ) (P : Matrix A A ℂ)
    (isometry : hᴴ * h = 1)
    (adj : P.IsHermitian) (projector : IsIdempotentElem P)
    (unit : A → ℂ) (carrierUnit : X → ℂ) (unitLive : unit ≠ 0) (carrierLive : carrierUnit ≠ 0)
    (anchor : P *ᵥ unit = unit)
    (unitFlip : ∀ x : X → ℂ, h *ᵥ tvec[x,unit] = tvec[unit,x])
    (carrierFlip : ∀ a : A → ℂ, h *ᵥ tvec[carrierUnit,a] = tvec[a,carrierUnit])
    (finite : (Set.range fun n : ℕ => projectiveRay ℂ ((anchoredProjectionMarginal h P)^(n+1))).Finite) :
    h * ((1 : Matrix X X ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix X X ℂ)) * h := by
  let S := (1 : Matrix X X ℂ) ⊗ₖ P
  let T := anchoredProjectionMarginal h P
  have moved : h*S*hᴴ = T ⊗ₖ (1 : Matrix X X ℂ) :=
    anchoredProjection_eq_tensor h P isometry adj projector unit unit unitLive anchor unitFlip finite
  have onInput : h*S = (T ⊗ₖ (1 : Matrix X X ℂ))*h := by
    rw [← moved,Matrix.mul_assoc (h*S) hᴴ h,isometry,Matrix.mul_one]
  have coeff (x : A → ℂ) : tvec[(P *ᵥ x),carrierUnit] = tvec[(T *ᵥ x),carrierUnit] := by
    have forward := congrArg (fun M => M *ᵥ tvec[carrierUnit,x]) onInput
    dsimp only [S] at forward
    simp only [← Matrix.mulVec_mulVec,kronecker_mulVec_tvec,Matrix.one_mulVec,carrierFlip] at forward
    exact forward
  obtain ⟨i, live⟩ : ∃ i, carrierUnit i ≠ 0 := by
    by_contra! zero
    exact carrierLive (funext zero)
  have point : P = T := Matrix.ext_of_mulVec_single fun j => by
    funext a
    exact mul_right_cancel₀ live (congrFun (coeff (Pi.single j 1)) (a,i))
  simpa only [← point] using onInput

end SymPlGH

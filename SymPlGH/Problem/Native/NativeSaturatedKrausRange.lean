module

public import SymPlGH.Problem.Native.NativeCommonCodeSaturation
public import SymPlGH.Core.KrausColumnProjection

/-!
# The original reader in the native saturated range

The common expectation has the identity in its Kraus span.
Precomposition by this expectation therefore keeps every
original Kraus line in the new span. The literal Choi cut of
the saturated channel projects onto the conjugated lines.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "hostWord[" s "]" => MarkedRectangularOperator.neutralChannelWord s
local notation "W" => C.split.unitary
local notation "d" => C.split.size
local notation "m" => C.split.multiplicity
local notation "H" => SplitBlockCarrier d m
local notation "QKraus" => transportedKrausFactor W (splitBlockKrausFactor d m)

private theorem exists_identity_coefficients :
    ∃ a : SplitBlockKrausLabels m → ℂ, (1 : Matrix I I ℂ) = ∑ k, a k • adjacentKraus QKraus k := by
  obtain ⟨a,write⟩ := (exists_mulVec_splitBlockKraus_iff d m C.split.multiplicity_pos (1 : Matrix H H ℂ)).mpr
      ⟨fun _ => 1,by
        simp only [Matrix.one_kronecker_one]
        exact Matrix.blockDiagonal'_one.symm⟩
  rw [krausColumnFactor_mulVec] at write
  have h : (1 : Matrix H H ℂ) = ∑ k, a k • adjacentKraus (splitBlockKrausFactor d m) k := by
    ext i j
    exact congrFun write (i,j)
  refine ⟨a,?_⟩
  calc
    _ = W * (1 : Matrix H H ℂ) * Wᴴ := by rw [Matrix.mul_one,C.split.coisometry]
    _ = _ := by
      rw (occs := .pos [1]) [h]
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        adjacentKraus_transportedKrausFactor]

/-- The calibrated Choi projection of a saturation fixes the
conjugate of every Kraus matrix of the original channel. -/
theorem saturated_kraus_range {Z : Type} [Fintype Z]
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (Q : Matrix (I×I) (I×I) ℂ) (projection : IsIdempotentElem Q)
    (c : ℂ) (cLive : c ≠ 0)
    (rot : adjacentChoiOperator (normalizedGramChannel U mass * C.expectation) = c • Q) :
    ∀ z, Q *ᵥ entries ((adjacentKraus U z).map (starRingEnd ℂ)) =
      entries ((adjacentKraus U z).map (starRingEnd ℂ)) := by
  let T := normalizedGramChannel U mass
  let S := T*C.expectation
  let V := composeKrausFactors U QKraus
  let F := adjointAdjacentFactor V
  have readS : S = normalizedGramChannel V mass := by
    calc
      _ = T * normalizedGramChannel QKraus 1 := congrArg (T * ·) C.split.read
      _ = _ := by change normalizedGramChannel U mass * normalizedGramChannel QKraus 1 = _
                  rw [normalizedGramChannel_compose,one_mul]
  have mLive : (mass : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have gram : F*Fᴴ = ((mass : ℂ) * c) • Q := by
    have read := (congrArg adjacentChoiOperator readS).symm.trans rot
    rw [adjacentChoiOperator_normalizedGramChannel] at read
    have h := congrArg ((mass : ℂ) • ·) read
    simpa only [smul_smul,mul_inv_cancel₀ mLive,one_smul] using h
  have live : (mass : ℂ)*c ≠ 0 := mul_ne_zero mLive cLive
  obtain ⟨a,identity⟩ := C.exists_identity_coefficients
  intro z
  apply (fixed_of_factorGram_iff_mulVec F Q projection _ live gram _).mpr
  let coeff (p : Z × SplitBlockKrausLabels m) : ℂ := if p.1 = z then star (a p.2) else 0
  refine ⟨coeff,?_⟩
  have expand : adjacentKraus U z =
      ∑ k, a k • (adjacentKraus U z * adjacentKraus QKraus k) := by
    calc
      _ = adjacentKraus U z * (1 : Matrix I I ℂ) := (Matrix.mul_one _).symm
      _ = _ := by
        rw [identity,Matrix.mul_sum]
        simp only [Matrix.mul_smul]
  funext ⟨i,j⟩
  simp only [entries,Matrix.map_apply,starRingEnd_apply,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,coeff,mul_ite,mul_zero]
  rw [Finset.sum_eq_single z]
  · have h := congrArg (fun B : Matrix I I ℂ => star (B i j)) expand
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,star_sum,star_mul] at h
    simpa only [F,V,adjointAdjacentFactor,composeKrausFactors,Matrix.of_apply,starRingEnd_apply,ite_true] using h
  · intro k _ off
    simp [off]
  · simp

end SymPlGH.TwoSorted.NativeUniformCodeModel

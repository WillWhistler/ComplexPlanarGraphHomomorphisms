module

public import SymPlGH.Paper.Section15StepsBundlesHostModules
public import SymPlGH.Paper.Section15StepsLiftsMoritaAssembly

/-!
# Section 15.11, group D10: the lift over the longer lists, assembled

Lemma 15.56, construction of the lift over `𝒩' = 𝒩 ⊗ ℛ` at a place of `𝒩`: given the isometry `i` onto the range of
the projection `Π` of the lift over `𝒩` (Lemma 15.43(iv)) and an isometry `J` that carries `Π ⊗ 1` onto the
projection `Π'` over `𝒩'` (`J (Π ⊗ 1) J^* = Π'`, the identity of the proof of Lemma 15.56, (v)), the lift over `𝒩'`
is the lift on the range of `i' = J (i ⊗ 1)`, whose space is `X^♮ × ℛ`.

* `longLiftIso`, `longLiftIso_iso`, `longLiftIso_range`: `i'`, `i'^* i' = 1`, `i' i'^* = Π'`.
* `longLift`, `longLift_L`: the lift over `𝒩'` (`liftAtOfIso`), on `X^♮ × ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Assembly

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n P : ℕ} {s : Fin (n + 2) → Bool} {t : Fin P → Bool}
  {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {sX : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded []))) ℂ}
  {sX' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) × Xo)
    (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded []))) ℂ}
  {L : Type} [Fintype L] [DecidableEq L] {J : Matrix (Xo × (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ×
      ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])))
      ((Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) ×
        (shoreFamily M).Tup t) ℂ}
  {i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ}

/-- The isometry of the lift over the longer lists: `i' = J (i ⊗ 1)`. -/
def longLiftIso (J : Matrix (Xo × (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ×
      ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true])))
      ((Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) ×
        (shoreFamily M).Tup t) ℂ)
    (i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ) :
    Matrix (Xo × (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [false]) ×
      ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q [true]))) (L × (shoreFamily M).Tup t) ℂ :=
  J * (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))

theorem longLiftIso_iso (hJ : Jᴴ * J = 1)
    (hi : iᴴ * i = 1) : (longLiftIso J i)ᴴ * longLiftIso J i = 1 := by
  unfold longLiftIso
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, hi, Matrix.one_mul, one_kronecker_one]

theorem longLiftIso_range
    (hii : i * iᴴ = hostPiFull pc c sX)
    (hcore : J * (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * Jᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX') :
    longLiftIso J i * (longLiftIso J i)ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX' := by
  unfold longLiftIso
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_assoc (i ⊗ₖ _),
    ← mul_kronecker_mul, Matrix.mul_one, hii, ← Matrix.mul_assoc, hcore]

/-- **The lift over the longer lists is the lift over `𝒩` beside `ℛ`** (Lemma 15.56, construction): on the range of
`i' = J (i ⊗ 1)`, its space is `X^♮ × ℛ`. -/
def longLift (H' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (hJ : Jᴴ * J = 1) (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc c sX)
    (hcore : J * (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * Jᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (cX' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T))) ℂ) (hcX : cX' [] = sX') :
    LiftAt (shoreKindCharts M) (CodeFamily.appendSort t s) ((shoreFamily M).appendedConst t s pc) Xo cX' :=
  liftAtOfIso H' (longLiftIso J i) (longLiftIso_iso hJ hi) (longLiftIso_range hii hcore) cX' hcX

theorem longLift_L (H' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (hJ : Jᴴ * J = 1) (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc c sX)
    (hcore : J * (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) * Jᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (cX' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T))) ℂ) (hcX : cX' [] = sX') :
    (longLift H' hJ hi hii hcore cX' hcX).L = (L × (shoreFamily M).Tup t) := rfl

end Assembly

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Paper.Section15StepsBundlesLiftTauLaws

/-!
# Section 15.11, Lemma 15.56: the further lists act on the lift over the longer lists through a unitary passage

On the lift over `𝒩' = 𝒩 ⊗ ℛ`, constructed on the range of `i' = J (i ⊗ 1)` (`longLift`, `J = longEmbed` with
`q_{XM} = Φ_N^*`), an element `ρ` of `ℛ` acts from the left through the unitary
`τ : ℛ ⊗ X^♮ → X^♮ ⊗ ℛ`, the compression by `i` of the passage `Ψ` of `ℛ` through `H`, the letters of `X` and `M`
(`besidePass`), followed by the product of `ℛ`; `τ` satisfies the two conditions (13.passage) for the product of `ℛ`.

* `longEmbed_lact_tail`: `J` carries the left action of `1 ⊗ ρ` to the action through `Ψ`;
* `hostPi_besidePass_comm`: `Ψ` commutes with the projection `Π` of the lift over `𝒩` (from the identity
  `J (Π ⊗ 1) J^* = Π'`);
* `longLift_l_tail`: **`l(1 ⊗ ρ)` is the action of `ρ` through `τ`**;
* `longTau_unitary`, `longTau_unit`, `longTau_mul`: `τ` is unitary and satisfies (13.passage).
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

section LiftTail

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n P : ℕ} {s : Fin (n + 2) → Bool} {t : Fin P → Bool}
  {pc : (shoreFamily M).Tup s → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {sX : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded []))) ℂ}
  {sX' : Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded [])) × Xo)
    (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded []))) ℂ}
  {L : Type} [Fintype L] [DecidableEq L]
  {i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ}

/-- **The passage of the further lists through the leg `H = r(p_c)(𝒩 ⊗ Vᵛ)`**: through the lists, then `Vᵛ`. -/
abbrev legHPass (M : pair.ShoreMatrices C finite charts) (s : Fin (n + 2) → Bool) (t : Fin P → Bool) :
    Matrix (((shoreFamily M).Tup s × strType q [false]) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × ((shoreFamily M).Tup s × strType q [false])) ℂ :=
  successiveCarrierPassage (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
    ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) t)

/-- **The embedding of the lift beside the further lists**, `J = longEmbed` with `q_{XM} = Φ_N^*`. -/
abbrev besideEmbed (M : pair.ShoreMatrices C finite charts) (s : Fin (n + 2) → Bool) (t : Fin P → Bool)
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ) :=
  longEmbed (shoreFamily M) t ΦNᴴ (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]))
    (longOut (shoreFamily M) s t ((shoreKindCharts M).strCarrier [true]))

theorem besideEmbed_isometry
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ) (hN : ΦN * ΦNᴴ = 1) :
    (besideEmbed M s t ΦN)ᴴ * besideEmbed M s t ΦN = 1 :=
  longEmbed_isometry (shoreFamily M) t ΦNᴴ _ _ (by rw [conjTranspose_conjTranspose]; exact hN)
    (longOut_unitary _ s t _).1 (longOut_unitary _ s t _).1

/-- **`J` carries the left action of `1 ⊗ ρ` on the space of the lift over `𝒩'` to the action of `ρ` through the
passage `Ψ` of `ℛ` through `X ⊗ H ⊗ M`.** -/
theorem longEmbed_lact_tail
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ)
    (hL : LeftProductLaw ΦN ((shoreFamily M).frameMul t)) (hN : ΦNᴴ * ΦN = 1) (ρ : (shoreFamily M).Tup t → ℂ) :
    lactY (M := M) (n := P + n) (sort := CodeFamily.appendSort t s) (Xo := Xo) (tailVec (shoreFamily M) s t ρ) *
        besideEmbed M s t ΦN =
      besideEmbed M s t ΦN * passLeftAct ((shoreFamily M).frameMul t)
        (besidePass (shoreFamily M) t (legHPass M s t) ΦN) ρ := by
  unfold lactY
  exact longEmbed_passLeft (shoreFamily M) t ΦN _ _ _ _ ρ
    (longOut_adjLeft_tailVec (shoreFamily M) s t ((shoreKindCharts M).strCarrier [false]) ρ)
    (longOut_unitary _ s t _).2 (longOut_unitary _ s t _).1 hL hN

/-- **The passage of `ℛ` through `X ⊗ H ⊗ M` commutes with the projection of the lift over `𝒩`** (proof of Lemma
15.56, (v)): the projection over `𝒩'` commutes with the left action of `𝒩'`, and it is `J (Π ⊗ 1) J^*`. -/
theorem hostPi_besidePass_comm
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ)
    (hL : LeftProductLaw ΦN ((shoreFamily M).frameMul t)) (hN : ΦN * ΦNᴴ = 1 ∧ ΦNᴴ * ΦN = 1)
    (hcore : besideEmbed M s t ΦN *
        (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        (besideEmbed M s t ΦN)ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX') :
    (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        besidePass (shoreFamily M) t (legHPass M s t) ΦN =
      besidePass (shoreFamily M) t (legHPass M s t) ΦN *
        ((1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ) ⊗ₖ hostPiFull pc c sX) := by
  refine passLeftAct_comm_of _ ((shoreFamily M).frame_mul_unit t) _ _ fun ρ => ?_
  set J := besideEmbed M s t ΦN with hJdef
  set Q := hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)
  set Λ := passLeftAct ((shoreFamily M).frameMul t) (besidePass (shoreFamily M) t (legHPass M s t) ΦN) ρ
  set Y := lactY (M := M) (n := P + n) (sort := CodeFamily.appendSort t s) (Xo := Xo) (tailVec (shoreFamily M) s t ρ)
  have hJ : Jᴴ * J = 1 := besideEmbed_isometry ΦN hN.1
  have hYJ : Y * J = J * Λ := longEmbed_lact_tail ΦN hL hN.2 ρ
  have hP : hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX' * Y =
      Y * hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX' :=
    hostPiFull_lact (tailVec (shoreFamily M) s t ρ)
  rw [← hcore] at hP
  calc Q * Λ = Jᴴ * (J * Q * Jᴴ * (J * Λ)) := by
        simp only [← Matrix.mul_assoc, hJ, Matrix.one_mul]
        rw [Matrix.mul_assoc (Q) Jᴴ J, hJ, Matrix.mul_one]
    _ = Jᴴ * (J * Q * Jᴴ * Y * J) := by rw [← hYJ]; simp only [Matrix.mul_assoc]
    _ = Jᴴ * (Y * (J * Q * Jᴴ) * J) := by rw [hP]
    _ = Jᴴ * (Y * J) * Q * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = Λ * Q := by
        rw [hYJ, hJ, Matrix.mul_one, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

/-- **The passage of the further lists through the lift**, `τ : ℛ ⊗ X^♮ → X^♮ ⊗ ℛ` (proof of Lemma 15.56, (v)): the
compression by `i` of the passage of `ℛ` through `H`, the letters of `X` and `M`. -/
abbrev longTau (M : pair.ShoreMatrices C finite charts) (s : Fin (n + 2) → Bool) (t : Fin P → Bool)
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ)
    (i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) L ℂ) :
    Matrix (L × (shoreFamily M).Tup t) ((shoreFamily M).Tup t × L) ℂ :=
  compressThrough (besidePass (shoreFamily M) t (legHPass M s t) ΦN) i

/-- **Lemma 15.56: an element of `ℛ` acts on the lift over the longer lists from the left through `τ`**: on the range
of `i' = J (i ⊗ 1)`, `l(1 ⊗ ρ)` carries `ρ` past `X^♮` by `τ` and multiplies it with the factor `ℛ`. -/
theorem longLift_l_tail (H' : HostHyps (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ)
    (hL : LeftProductLaw ΦN ((shoreFamily M).frameMul t)) (hN : ΦN * ΦNᴴ = 1 ∧ ΦNᴴ * ΦN = 1)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c sX)
    (hcore : besideEmbed M s t ΦN *
        (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        (besideEmbed M s t ΦN)ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX')
    (cX' : ∀ T : List Bool, Matrix (((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T)) × Xo)
      (Xo × ((shoreFamily M).Tup (CodeFamily.appendSort t s) × strType q (padded T))) ℂ) (hcX : cX' [] = sX')
    (ρ : (shoreFamily M).Tup t → ℂ) :
    (longLift H' (besideEmbed_isometry ΦN hN.1) hi hii hcore cX' hcX).bim.l (tailVec (shoreFamily M) s t ρ) =
      passLeftAct ((shoreFamily M).frameMul t) (longTau M s t ΦN i) ρ := by
  set J := besideEmbed M s t ΦN with hJdef
  have hJ : Jᴴ * J = 1 := besideEmbed_isometry ΦN hN.1
  have hYJ := longEmbed_lact_tail (Xo := Xo) ΦN hL hN.2 ρ
  rw [← hJdef] at hYJ
  change (longLiftIso J i)ᴴ * lactY (M := M) (n := P + n) (sort := CodeFamily.appendSort t s) (Xo := Xo)
    (tailVec (shoreFamily M) s t ρ) * longLiftIso J i = _
  unfold longLiftIso
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ J, hYJ]
  calc (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))ᴴ * Jᴴ *
        (J * passLeftAct ((shoreFamily M).frameMul t) (besidePass (shoreFamily M) t (legHPass M s t) ΦN) ρ *
          (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)))
      = (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ))ᴴ * (Jᴴ * J) *
          passLeftAct ((shoreFamily M).frameMul t) (besidePass (shoreFamily M) t (legHPass M s t) ΦN) ρ *
          (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hJ, Matrix.mul_one]
        exact passLeftAct_compress _ _ _ _

/-- **`τ` is unitary.** -/
theorem longTau_unitary
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ)
    (hL : LeftProductLaw ΦN ((shoreFamily M).frameMul t)) (hN : ΦN * ΦNᴴ = 1 ∧ ΦNᴴ * ΦN = 1)
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c sX)
    (hcore : besideEmbed M s t ΦN *
        (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        (besideEmbed M s t ΦN)ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX') :
    longTau M s t ΦN i * (longTau M s t ΦN i)ᴴ = 1 ∧ (longTau M s t ΦN i)ᴴ * longTau M s t ΦN i = 1 := by
  have hH : legHPass M s t * (legHPass M s t)ᴴ = 1 ∧ (legHPass M s t)ᴴ * legHPass M s t = 1 := by
    refine successiveCarrierPassage_unitary' _ _ ?_ (framePassage_unitary _ t _)
    have hu := framePassage_unitary (shoreFamily M) s (longTailCarrier (shoreFamily M) t)
    exact ⟨by rw [listRhoPass, conjTranspose_conjTranspose]; exact hu.2,
      by rw [listRhoPass, conjTranspose_conjTranspose]; exact hu.1⟩
  have hc := hostPi_besidePass_comm ΦN hL hN hcore
  rw [← hii] at hc
  exact compressThrough_unitary _ i hi hc (besidePass_unitary _ t _ ΦN hH hN)

/-- **`τ` satisfies the two conditions (13.passage) for the product of `ℛ`**: it carries the unit of `ℛ` across, and
`τ (m ⊗ 1) = (1 ⊗ m)(τ ⊗ 1)(1 ⊗ τ)`. -/
theorem longTau_passage
    (ΦN : Matrix ((Xo × ((shoreFamily M).Tup s × strType q [true])) × (shoreFamily M).Tup t)
      ((shoreFamily M).Tup t × (Xo × ((shoreFamily M).Tup s × strType q [true]))) ℂ)
    (hL : LeftProductLaw ΦN ((shoreFamily M).frameMul t)) (hN : ΦN * ΦNᴴ = 1 ∧ ΦNᴴ * ΦN = 1)
    (hU : UnitAcross ΦN) (hHL : LeftProductLaw (legHPass M s t) ((shoreFamily M).frameMul t))
    (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc c sX)
    (hcore : besideEmbed M s t ΦN *
        (hostPiFull pc c sX ⊗ₖ (1 : Matrix ((shoreFamily M).Tup t) ((shoreFamily M).Tup t) ℂ)) *
        (besideEmbed M s t ΦN)ᴴ =
      hostPiFull (M := M) (n := P + n) ((shoreFamily M).appendedConst t s pc) c sX') :
    MatrixPassNatural unitCarrierPassage (longTau M s t ΦN i) (furtherUnitCol ((shoreFamily M).Tup t)) ∧
      MatrixPassNatural (successiveCablePassage (longTau M s t ΦN i) (longTau M s t ΦN i)) (longTau M s t ΦN i)
        ((shoreFamily M).frameMul t) := by
  have hH : legHPass M s t * (legHPass M s t)ᴴ = 1 ∧ (legHPass M s t)ᴴ * legHPass M s t = 1 := by
    refine successiveCarrierPassage_unitary' _ _ ?_ (framePassage_unitary _ t _)
    have hu := framePassage_unitary (shoreFamily M) s (longTailCarrier (shoreFamily M) t)
    exact ⟨by rw [listRhoPass, conjTranspose_conjTranspose]; exact hu.2,
      by rw [listRhoPass, conjTranspose_conjTranspose]; exact hu.1⟩
  have hc := hostPi_besidePass_comm ΦN hL hN hcore
  rw [← hii] at hc
  refine ⟨compressThrough_unit _ i hi _ ?_, compressThrough_mul _ i hi hc _ ?_⟩
  · rw [← unitAcross_iff]
    exact besidePass_unitAcross _ t _ ΦN (furtherPass_unitAcross _ s t _) hU
  · exact passNatural_mul_of_leftProductLaw _ _ (besidePass_unitary _ t _ ΦN hH hN)
      (besidePass_leftProductLaw _ t _ ΦN hHL hL)

end LiftTail

end SymPlGH.Paper.Section15Steps

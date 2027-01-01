module

public import SymPlGH.Paper.Section15StepsCapsUncutColsFalseAssembly
public import SymPlGH.Paper.Section15StepsCapsUncutColsCarry
public import SymPlGH.Paper.Section15StepsColumnsListBanksPass

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the uncut caps on the strings without lists

For nonempty strings `S`, `S'` and both orders of the two letters, the uncut cap of the leg on the two middle letters
of `S (b, !b) S'` commutes with the passages `u'_T` of the fine classes of columns through the strings without lists:
the cap commutes with the passages through the mirror strings at one number (`V Vᵛ` by the gluing of the host,
`Vᵛ V` by (15.uncutcap)), and the edge and the carrying pass it to the strings without lists.

* `Corner.stripPassC_capStr_commutes`: **(10h) on the strings without lists**, both orders of the two letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

namespace Corner

include xfer roots conj keep positive in
/-- **Lemma 15.52 ((10h)) on the strings without lists**: for nonempty strings `S`, `S'` of legs and both orders of
the two letters, the cap of the leg on the two middle letters of `S (b, !b) S'`, uncut, commutes with the passages
`u'_T` of the fine classes of columns through the strings without lists. -/
theorem stripPassC_capStr_commutes :
    ∀ (S₁ S₂ : List Bool), S₁ ≠ [] → S₂ ≠ [] → ∀ b : Bool,
      CommutesPass (stripPassC M (S₁ ++ ([b, !b] ++ S₂))) (stripPassC M (S₁ ++ S₂)) (capStr (q := q) S₁ S₂ b) := by
  intro S₁ S₂ h₁ h₂ b
  have hfin := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  refine stripUncut_of_mirror M hfin S₁ S₂ b ?_
  cases b
  · exact stringPass_uncutCapFalse M 1 0 hfin Nat.one_pos S₁ S₂ h₁ h₂
  · obtain ⟨S₀, a, rfl⟩ : ∃ S₀ a, S₁ = S₀ ++ [a] := by
      rcases List.eq_nil_or_concat S₁ with h0 | ⟨L, c, hc⟩
      · exact absurd h0 h₁
      · exact ⟨L, c, by rw [hc, List.concat_eq_append]⟩
    obtain ⟨a', S₃, rfl⟩ : ∃ a' S₃, S₂ = a' :: S₃ := by
      cases S₂ with
      | nil => exact absurd rfl h₂
      | cons c L => exact ⟨c, L, rfl⟩
    exact stringPass_uncutCapTrue M 1 0 S₀ a a' S₃ hfin Nat.one_pos

end Corner

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Paper.Section15StepsCapsUncutRowsGluing

/-!
# Section 15.11, Lemma 15.52 ((10h)) for the fine classes of rows: the uncut caps on the strings

On the strings at one number of the coarse classes of columns, the uncut cap of the leg on the two middle letters of
`S (b, !b) S'` commutes with the passages `u_T` of the fine classes of rows, once the cup of `b (!b)` is transparent:
read through the gluing maps beside the cap it is `Θ_{S,S'} ((1 ⊗ Γ_b) ⊗ 1) R P`, a composite of maps that commute with
the passages, and the gluing maps are onto the strings returning to the place.

* `Corner.capStr_strip_commutes_of_cup`: the uncut caps commute with the passages of the strings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))

local notation "JJ" => Fin q × Fin q

include hfin in
/-- **The uncut cap commutes with the passages of the strings** (10h at one number), for `S = L₀ c₀` and `S' = s₁ L₁`,
once the cup of `b (!b)` is transparent. -/
theorem capStrG_commutes (L₀ : List Bool) (c₀ b s₁ : Bool) (L₁ : List Bool)
    (hcup : Transparent (stripPass M [b, !b]) (cupStr (q := q) b)) :
    CommutesPass (stripPass M ((L₀ ++ [c₀]) ++ (b :: (!b) :: s₁ :: L₁))) (stripPass M ((L₀ ++ [c₀]) ++ (s₁ :: L₁)))
      (capStrG (q := q) L₀ c₀ b s₁ L₁) := by
  set X := L₀ ++ [c₀] with hX
  set Y := s₁ :: L₁ with hY
  set T₁ := X ++ (b :: (!b) :: s₁ :: L₁) with hT₁
  set T₂ := X ++ Y with hT₂
  set cJ := transferStripPass M with hcJ
  set G := stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
    ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ stripGluingPair M b s₁ L₁) with hGdef
  -- the gluing maps commute with the passages
  have h1 := stripGluing_commutes M hfin L₀ c₀ b ((!b) :: s₁ :: L₁)
  have h2' := stripGluing_commutes M hfin [b] (!b) s₁ L₁
  have h2 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stripPass M [b, !b]) cJ)
      (stripPass M Y)) (stripPass M (b :: (!b) :: s₁ :: L₁)) (stripGluingPair M b s₁ L₁) := h2'
  have hG : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stripPass M X) cJ)
      (successiveCarrierPassage (successiveCarrierPassage (stripPass M [b, !b]) cJ) (stripPass M Y)))
      (stripPass M T₁) G :=
    ((CommutesPass.passOne (cX := successiveCarrierPassage (stripPass M X) cJ)).passKron h2).passComp h1
  -- the right-hand side of the identity commutes with the passages
  have hP : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stripPass M X) cJ)
      (successiveCarrierPassage (successiveCarrierPassage (stripPass M [b, !b]) cJ) (stripPass M Y)))
      (successiveCarrierPassage (successiveCarrierPassage (stripPass M X) cJ)
      (successiveCarrierPassage (successiveCarrierPassage (stripPass M [b, !b]) cJ) (stripPass M Y)))
      ((refBlock M X ⊗ₖ blockAA M) ⊗ₖ ((refBlock M [b, !b] ⊗ₖ blockAA M) ⊗ₖ refBlock M Y)) :=
    ((stripPass_onRange M hfin X).commutesPass_proj.passKron (transferStripPass_onRange M hfin).commutesPass_proj).passKron
      (((stripPass_onRange M hfin [b, !b]).commutesPass_proj.passKron
        (transferStripPass_onRange M hfin).commutesPass_proj).passKron (stripPass_onRange M hfin Y).commutesPass_proj)
  have hRg := regroupFive_commutes (stripPass M X) cJ (stripPass M [b, !b]) (stripPass M Y)
  have hM := ((CommutesPass.passOne (cX := stripPass M X)).passKron (uncutMiddle_commutes M hfin b hcup)).passKron
    (CommutesPass.passOne (cX := stripPass M Y))
  have h3 := stripGluing_commutes M hfin L₀ c₀ s₁ L₁
  have hR := ((hP.passComp hRg).passComp hM).passComp h3
  have hfT : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stripPass M X) cJ)
      (successiveCarrierPassage (successiveCarrierPassage (stripPass M [b, !b]) cJ) (stripPass M Y)))
      (stripPass M T₂) ((capStrG (q := q) L₀ c₀ b s₁ L₁ * refBlock M T₁) * G) := by
    have e : (capStrG (q := q) L₀ c₀ b s₁ L₁ * refBlock M T₁) * G = capStrG (q := q) L₀ c₀ b s₁ L₁ * G := by
      rw [hGdef, Matrix.mul_assoc, ← Matrix.mul_assoc (refBlock M T₁), refBlock_stripGluing]
    rw [e, hGdef, capStr_gluing M L₀ c₀ b s₁ L₁]
    simpa only [Matrix.mul_assoc] using hR
  -- the source of the gluing maps is onto the string
  have hTT : G * Gᴴ = (lamR pair ^ 2 * lamR pair ^ 2) • refBlock M T₁ := by
    have c2 : stripGluingPair M b s₁ L₁ * (stripGluingPair M b s₁ L₁)ᴴ =
        lamR pair ^ 2 • refBlock M (b :: (!b) :: s₁ :: L₁) := stripGluing_coiso M [b] (!b) s₁ L₁
    have c1 := stripGluing_coiso M L₀ c₀ b ((!b) :: s₁ :: L₁)
    have hB : stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) *
        ((1 : Matrix (strType q X × JJ) (strType q X × JJ) ℂ) ⊗ₖ refBlock M (b :: (!b) :: s₁ :: L₁)) =
        stripGluing M L₀ c₀ b ((!b) :: s₁ :: L₁) := by
      rw [stripGluing_eq, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, refBlock_idem]
    rw [hGdef, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, c2, kronecker_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hB, c1, smul_smul]
  have hc : stripPass M T₁ * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ refBlock M T₁) =
      stripPass M T₁ := mul_oneKron_of_blocks fun a e => ((stripPass_onRange M hfin T₁).2.2.1 a e).1
  have hf : capStrG (q := q) L₀ c₀ b s₁ L₁ * refBlock M T₁ * refBlock M T₁ =
      capStrG (q := q) L₀ c₀ b s₁ L₁ * refBlock M T₁ := by rw [Matrix.mul_assoc, refBlock_idem]
  have hκ : lamR pair ^ 2 * lamR pair ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 lamR_ne_zero) (pow_ne_zero 2 lamR_ne_zero)
  have hcut := commutesPass_of_mul_onto hκ hG hfT hTT hf hc
  -- the cap itself
  rw [commutesPass_iff_block] at hcut ⊢
  intro a e
  have h₂ := (stripPass_onRange M hfin T₂).2.2.1 a e
  have h₁ := (stripPass_onRange M hfin T₁).2.2.1 a e
  calc passageBlock (stripPass M T₂) a e * capStrG (q := q) L₀ c₀ b s₁ L₁
      = passageBlock (stripPass M T₂) a e * (refBlock M T₂ * capStrG (q := q) L₀ c₀ b s₁ L₁) := by
        rw [← Matrix.mul_assoc, h₂.1]
    _ = passageBlock (stripPass M T₂) a e * (capStrG (q := q) L₀ c₀ b s₁ L₁ * refBlock M T₁) := by
        rw [refBlock_capStrG]
    _ = capStrG (q := q) L₀ c₀ b s₁ L₁ * refBlock M T₁ * passageBlock (stripPass M T₁) a e := hcut a e
    _ = _ := by rw [Matrix.mul_assoc, h₁.2]

include hfin in
/-- **The uncut caps commute with the passages of the strings without lists** (10h at one number), for all nonempty
strings `S`, `S'` and both orders of the two letters, once the cups of `V Vᵛ` and `Vᵛ V` are transparent. -/
theorem capStr_strip_commutes_of_cup (hcup : ∀ b : Bool, Transparent (stripPass M [b, !b]) (cupStr (q := q) b)) :
    ∀ (S₁ S₂ : List Bool), S₁ ≠ [] → S₂ ≠ [] → ∀ b : Bool,
      CommutesPass (stripPass M (S₁ ++ ([b, !b] ++ S₂))) (stripPass M (S₁ ++ S₂)) (capStr (q := q) S₁ S₂ b) := by
  intro S₁ S₂ hS₁ hS₂ b
  obtain ⟨L₀, c₀, rfl⟩ : ∃ L₀ c₀, S₁ = L₀ ++ [c₀] := by
    rcases List.eq_nil_or_concat S₁ with h0 | ⟨L, c, hc⟩
    · exact absurd h0 hS₁
    · exact ⟨L, c, by rw [hc, List.concat_eq_append]⟩
  obtain ⟨s₁, L₁, rfl⟩ : ∃ s₁ L₁, S₂ = s₁ :: L₁ := by
    cases S₂ with
    | nil => exact absurd rfl hS₂
    | cons c L => exact ⟨c, L, rfl⟩
  exact capStrG_commutes M hfin L₀ c₀ b s₁ L₁ (hcup b)

end Corner

end Strip

end SymPlGH.Paper.Section15Steps

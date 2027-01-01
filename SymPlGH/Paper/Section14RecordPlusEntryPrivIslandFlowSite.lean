module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandFlowPremises

/-!
# The flow at a detached site from the origins of its outputs (Section 14.10; proof of Lemma 14.23)

At a detached site both readings are valued along their strands (`FlowValL`): every output letter whose origin is not
the output of an occurrence carries the value of its framed origin. So the two outputs are equal
(`siteFlow_of_origins`) when they write the same letters, agree at the output letters of `d` with an occurrence output
as origin (the fact (R1) of `IslandReadings`), and at every other output letter of `d` the private origin is an origin
with the same framed value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {carries carries' : Fin R₀.signature.coupons → Bool}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

/-- **The flow at a detached site from the origins of its outputs**: both readings valued along their strands, the
same output letters, the outputs equal at the output letters of `d` with an occurrence output as origin, and at the
other output letters of `d` a private origin with the same framed value; then the two outputs are equal. -/
theorem siteFlow_of_origins {ρ : H} {σ : TSel R₀.readerCount} {e e' : CExpr R₀.signature}
    {ys ys' ts ts' : List (Fin d)} (hys : ys.length = nVars e) (hys' : ys'.length = nVars e')
    (hts : ts.length = nTurns X ws letterCup e) (hts' : ts'.length = nTurns X' ws' letterCup' e')
    (hV : FlowValL T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL carries tabF tabOrig
      tabSteps ρ e 0 0 ys ts σ)
    (hV' : FlowValL T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL carries' tabF'
      tabOrig' tabSteps' ρ e' 0 0 ys' ts' σ)
    (hout : outLettersC X' ws' e' = outLettersC X ws e)
    (hR1 : ∀ k < (outLettersC X ws e).length, (outOrigins X ws letterCup tabOrig e 0 0).getD k .occOut = .occOut →
      R₀.posOf (T.flowCL hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ e'
          ys' ts' σ) k =
        R₀.posOf (T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ e ys ts σ) k)
    (hOM : ∀ k < (outLettersC X ws e).length, (outOrigins X ws letterCup tabOrig e 0 0).getD k .occOut ≠ .occOut →
      (outOrigins X' ws' letterCup' tabOrig' e' 0 0).getD k .occOut ≠ .occOut ∧
        FOrig.val (R := R₀) ys' ts' σ
            ((outFlowL T code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' tabOrig' ρ e' 0 0 ys').getD k
              FOrig.dflt) =
          FOrig.val (R := R₀) ys ts σ
            ((outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ e 0 0 ys).getD k
              FOrig.dflt)) :
    T.flowCL hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ e' ys' ts' σ =
      T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ e ys ts σ := by
  have hA : flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ e 0 0 ys ts σ =
      T.flowCL hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ e ys ts σ := by
    simp only [flowAt, List.drop_zero, List.take_of_length_le (le_of_eq hys), List.take_of_length_le (le_of_eq hts)]
  have hA' : flowAt T hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ e' 0 0
      ys' ts' σ =
      T.flowCL hreaders code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' couponOutL tabF' ρ e' ys' ts' σ := by
    simp only [flowAt, List.drop_zero, List.take_of_length_le (le_of_eq hys'),
      List.take_of_length_le (le_of_eq hts')]
  obtain ⟨hl, hpos, -⟩ := hV
  obtain ⟨hl', hpos', -⟩ := hV'
  rw [hA] at hl hpos
  rw [hA'] at hl' hpos'
  refine TSel.eq_of_letters_pos (by rw [hl, hl', hout]) fun k hk => ?_
  have hk' : k < (outLettersC X ws e).length := by
    have := congrArg List.length hl'
    simp only [TSel.letters, List.length_map] at this
    rw [← hout, ← this]; exact hk
  by_cases ho : (outOrigins X ws letterCup tabOrig e 0 0).getD k .occOut = .occOut
  · exact hR1 k hk' ho
  · obtain ⟨ho', hv⟩ := hOM k hk' ho
    have e1 := hpos k hk' (by rw [fst_getD_outFlowL]; exact ho)
    have e2 := hpos' k (by rw [hout]; exact hk') (by rw [fst_getD_outFlowL]; exact ho')
    show R₀.posOf _ k = R₀.posOf _ k
    rw [e1, e2, hv]

end SymPlGH.Paper.Section14Record

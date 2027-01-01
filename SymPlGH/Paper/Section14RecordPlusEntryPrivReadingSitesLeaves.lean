module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandChainValues
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLetterSteps
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLAlg

/-!
# The chain of a leaf of an island core moves nothing (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

A leaf of an island core, on the source `[Aᵛ] Z [A]` and the target `Z`, passes the letter `j + 1` of its source to its
letter `j`. The two letters are read at the same lift when the letters of the rail have the permutation `1`
(`wordPerm_leafSource`), so the crossing step of the leaf has the value `1` (`chainStepPair_leafCross`): the chain from
a letter of the target of a leaf back to the read of its decoder moves nothing at the leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A change of lift to the same lift is `1`.** -/
theorem liftPair_self (l : H) : liftPair hτ l l = 1 := by
  simp only [liftPair, inv_mul_cancel]
  rfl

/-- The permutation of a word whose letters have permutation `1` is `1`. -/
theorem wordPerm_one {n : ℕ} (σ : Fin n → H) : ∀ (w : List (Fin n)), (∀ a ∈ w, σ a = 1) → wordPerm σ w = 1
  | [], _ => rfl
  | a :: w, h => by
      simp only [wordPerm, h a List.mem_cons_self, mul_one]
      exact wordPerm_one σ w fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The permutation of a word followed by a word of permutation `1`. -/
theorem wordPerm_append_one {n : ℕ} (σ : Fin n → H) (u v : List (Fin n)) (hv : ∀ a ∈ v, σ a = 1) :
    wordPerm σ (u ++ v) = wordPerm σ u := by
  induction v generalizing u with
  | nil => simp
  | cons b v ih =>
      rw [show u ++ b :: v = (u ++ [b]) ++ v by simp, ih (u ++ [b]) fun a ha => hv a (List.mem_cons_of_mem _ ha)]
      induction u with
      | nil => simp [wordPerm, hv b List.mem_cons_self]
      | cons a u ihu => simp only [List.cons_append, wordPerm, ihu]

/-- **The prefixes of a leaf source and target have one permutation**: the source `[Aᵛ] Z [A]` up to the letter `j + 1`
and the target `Z` up to the letter `j`, the first letter of the rail having permutation `1`. -/
theorem wordPerm_leafSource {n : ℕ} (σ : Fin n → H) (aV a : Fin n) (hV : σ aV = 1) (Z : List (Fin n)) {j : ℕ}
    (hj : j ≤ Z.length) :
    wordPerm σ ((aV :: (Z ++ [a])).take (j + 1)) = wordPerm σ (Z.take j) := by
  rw [List.take_succ_cons, List.take_append_of_le_length hj]
  simp only [wordPerm, hV, mul_one]

/-- **The permutation of a leaf source is that of its target**, the letters of the rail having permutation `1`. -/
theorem wordPerm_leafWhole {n : ℕ} (σ : Fin n → H) (aV a : Fin n) (hV : σ aV = 1) (hA : σ a = 1)
    (Z : List (Fin n)) : wordPerm σ (aV :: (Z ++ [a])) = wordPerm σ Z := by
  simp only [wordPerm, hV, mul_one]
  exact wordPerm_append_one σ Z [a] (by simpa using hA)

/-- **The crossing step of a leaf of an island core has the value `1`**: its letter `j` continues the letter `j + 1`
of its source `[Aᵛ] Z [A]`, read at the same lift when the letters of the rail have permutation `1`. -/
theorem chainStepPair_leafCross (c : CExpr R₀.signature) (y : List (Fin d)) (o j : ℕ) (dir : Bool) (l : ℕ)
    (s t : ℕ × Bool) (ρ : H) (hleaf : leafAtX T X ws c o = some (.table l s t, ρ)) (aV a : Letter) (Z : Word)
    (hs : portWordAt ws s = aV :: (Z ++ [a])) (ht : portWordAt ws t = Z) (hj : j ≤ Z.length)
    (htc : tableCont ws s (portWordAt ws s).length j = j + 1)
    (hV : T.σ (X.letterOf aV) = 1) (hA : T.σ (X.letterOf a) = 1) :
    chainStepPair T hτ code X ws c y (some (.cross o j), dir) = 1 := by
  have hl : wordPerm T.σ ((inLettersC X ws (.table l s t)).take (tableCont ws s (portWordAt ws s).length j)) *
      permLift (inPC T X ws (.table l s t)) ρ =
      wordPerm T.σ ((outLettersC X ws (.table l s t)).take j) * permLift (outPC T X ws (.table l s t)) ρ := by
    have hin : inLettersC X ws (.table l s t) = X.letterOf aV :: ((Z.map X.letterOf) ++ [X.letterOf a]) := by
      simp [inLettersC, hs]
    have hout : outLettersC X ws (.table l s t) = Z.map X.letterOf := by simp [outLettersC, ht]
    have hjm : j ≤ (Z.map X.letterOf).length := by simpa using hj
    simp only [inPC, outPC, htc, hin, hout]
    rw [wordPerm_leafSource T.σ _ _ hV _ hjm, wordPerm_leafWhole T.σ _ _ hV hA]
  simp only [chainStepPair, hleaf, hl, liftPair_self]
  cases dir <;> simp

/-- **A band into a table moves nothing**: the letter enters the table at once, crossing no tensor product. -/
theorem bandPair_table (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (i k : ℕ) (l : ℕ) (s t : ℕ × Bool)
    (hi : ((compInfo (outP := outPC T X ws) ρ c 0 0).getD i (1, c, c, 0, 0)).2.2.1 = .table l s t) :
    bandPair hτ code (inProgram := inPC T X ws) (outP := outPC T X ws) (X := X) (ws := ws) ρ c y i k = 1 := by
  unfold bandPair srcPair
  simp only [hi, srcMovesL]
  rfl

/-- **A chain whose every step has the value `1` has the value `1`.** -/
theorem chainStepsVal_eq_one (c : CExpr R₀.signature) (y : List (Fin d)) :
    ∀ steps : List (Option FlowStep × Bool), (∀ st ∈ steps, chainStepPair T hτ code X ws c y st = 1) →
      chainStepsVal T hτ code X ws c y steps = 1
  | [], _ => rfl
  | st :: rest, h => by
      simp only [chainStepsVal, h st List.mem_cons_self,
        chainStepsVal_eq_one c y rest fun s hs => h s (List.mem_cons_of_mem _ hs), mul_one]

/-- **A band step into a table has the value `1`.** -/
theorem chainStepPair_bandTable (c : CExpr R₀.signature) (y : List (Fin d)) (i k : ℕ) (dir : Bool) (l : ℕ)
    (s t : ℕ × Bool) (hi : ((compInfo (outP := outPC T X ws) 1 c 0 0).getD i (1, c, c, 0, 0)).2.2.1 = .table l s t) :
    chainStepPair T hτ code X ws c y (some (.band i k), dir) = 1 := by
  simp only [chainStepPair, bandPair_table T hτ code X ws 1 c y i k l s t hi]
  cases dir <;> simp

/-- **A band into the written word of an enlarged leaf moves nothing** (the band from the reads of the decoder to the
identity of the written word, before the rail cap and the empty word): the letter enters the identity of the written
word, the first arm of a tensor product whose second arm has no occurrence and no output, and the letters of the rail
have permutation `1`. -/
theorem bandPair_leafWord (hactOne : ∀ t, act t 1 = 1) (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (i k : ℕ)
    (pw pV pe : ℕ × Bool)
    (hi : ((compInfo (outP := outPC T X ws) ρ c 0 0).getD i (1, c, c, 0, 0)).2.2.1 =
      .tensor (.identity pw) (.tensor (.cap pV) (.identity pe)))
    (hk : k < (portWordAt ws pw).length) (hpe : portWordAt ws pe = [])
    (hV : ∀ a ∈ portWordAt ws pV, T.σ (X.letterOf a) = 1) (hVd : ∀ a ∈ portWordAt ws pV, T.σ (X.letterOf (dualLetter a)) = 1) :
    bandPair hτ code (inProgram := inPC T X ws) (outP := outPC T X ws) (X := X) (ws := ws) ρ c y i k = 1 := by
  unfold bandPair srcPair
  simp only [hi]
  have hkl : k < inLen ws (CExpr.identity (S := R₀.signature) pw) := by simpa [inLen] using hk
  simp only [srcMovesL, hkl, if_true]
  rw [topCL_occFree code act (inPC T X ws) (outPC T X ws) hactOne _ (by rfl)]
  simp only [movesPair]
  have hout : outPC T X ws (CExpr.tensor (CExpr.cap (S := R₀.signature) pV) (.identity pe)) = 1 := by
    simp [outPC, outLettersC, hpe, wordPerm]
  have hin : inPC T X ws (CExpr.tensor (CExpr.identity (S := R₀.signature) pw)
      (.tensor (.cap pV) (.identity pe))) = inPC T X ws (CExpr.identity (S := R₀.signature) pw) := by
    simp only [inPC, inLettersC, hpe, List.map_nil, List.append_nil]
    rw [wordPerm_append_one]
    intro a ha
    simp only [List.mem_map, List.mem_append, WordNode.dualWord, List.mem_reverse] at ha
    obtain ⟨b, hb | hb, rfl⟩ := ha
    · obtain ⟨b', hb', rfl⟩ := hb
      exact hVd b' hb'
    · exact hV b hb
  have htk : (inLettersC X ws (CExpr.tensor (CExpr.identity (S := R₀.signature) pw)
      (.tensor (.cap pV) (.identity pe)))).take k = (inLettersC X ws (CExpr.identity (S := R₀.signature) pw)).take k := by
    simp only [inLettersC]
    rw [List.take_append_of_le_length (by simpa using hk.le)]
  rw [hout, hin, htk]
  simp only [permLift, inv_one, one_mul, inv_mul_cancel, mul_one]
  rfl

/-- **The chain of a letter of a leaf of an island core moves nothing** (the chain `islLeafChain`: from the read of
the decoder along the band into the written word, along the band into the leaf, and across the leaf), when the first
band enters the written word before the rail cap and the empty word, the second enters the leaf table, the leaf has
the source `[Aᵛ] Z [A]` and the target `Z`, and the letters of the rail have permutation `1`. -/
theorem chainStepsVal_leafChain (hactOne : ∀ t, act t 1 = 1) (c : CExpr R₀.signature) (y : List (Fin d))
    (i₂ k₂ i₁ k₁ o k : ℕ) (pw pV pe : ℕ × Bool)
    (hi₂ : ((compInfo (outP := outPC T X ws) 1 c 0 0).getD i₂ (1, c, c, 0, 0)).2.2.1 =
      .tensor (.identity pw) (.tensor (.cap pV) (.identity pe)))
    (hk₂ : k₂ < (portWordAt ws pw).length) (hpe : portWordAt ws pe = [])
    (hV : ∀ a ∈ portWordAt ws pV, T.σ (X.letterOf a) = 1)
    (hVd : ∀ a ∈ portWordAt ws pV, T.σ (X.letterOf (dualLetter a)) = 1)
    (l₁ : ℕ) (s₁ t₁ : ℕ × Bool)
    (hi₁ : ((compInfo (outP := outPC T X ws) 1 c 0 0).getD i₁ (1, c, c, 0, 0)).2.2.1 = .table l₁ s₁ t₁)
    (l : ℕ) (s t : ℕ × Bool) (ρ : H) (hleaf : leafAtX T X ws c o = some (.table l s t, ρ)) (aV a : Letter) (Z : Word)
    (hs : portWordAt ws s = aV :: (Z ++ [a])) (ht : portWordAt ws t = Z) (hk : k ≤ Z.length)
    (htc : tableCont ws s (portWordAt ws s).length k = k + 1)
    (haV : T.σ (X.letterOf aV) = 1) (ha : T.σ (X.letterOf a) = 1) :
    chainStepsVal T hτ code X ws c y [(some (FlowStep.band i₂ k₂), true), (some (FlowStep.band i₁ k₁), true),
      (some (FlowStep.cross o k), true)] = 1 := by
  apply chainStepsVal_eq_one
  intro st hst
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · simp only [chainStepPair, bandPair_leafWord T hτ code X ws hactOne 1 c y i₂ k₂ pw pV pe hi₂ hk₂ hpe hV hVd]
    rfl
  · exact chainStepPair_bandTable T hτ code X ws c y i₁ k₁ true l₁ s₁ t₁ hi₁
  · exact chainStepPair_leafCross T hτ code X ws c y o k true l s t ρ hleaf aV a Z hs ht hk htc haV ha

end SymPlGH.Paper.Section14Record

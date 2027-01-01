module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafShape
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSegments
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigPub

/-!
# The chain of a letter of a decoder leaf has move one (Section 14.10, Lemma 14.47; Lemma 14.37)

At a position of an expression, the letter `k` of the target of the leaf table of a decoder leaf is reached from a
reader of the outputs of the decoder carrying the variable `k` after the variables of the reader of the inputs and of
the occurrence, along the band of the inner composite, the band of the leaf and across the table, by a chain whose move
is the identity (`decoderLeaf_chainS`): the second arms of the two composites have no occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Chain

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {sm : Fin R₀.letters → Bool}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {y : List (Fin d)}

/-- **The letter `k` of the target of the leaf table of a decoder leaf is reached from a reader of the outputs of the
decoder by a chain of move one**, the reader carrying the variable `k` after the variables of the reader of the inputs
and of the occurrence of the decoder. -/
theorem decoderLeaf_chainS (hactOne : ∀ t, act t 1 = 1) {ρ : H} {c : CExpr R₀.signature}
    {kd : Fin R₀.signature.coupons} {pV pw pe : ℕ × Bool} {pa l : ℕ} {p₁ p₀ : ℕ × Bool} {o₀ i₀ vb₀ : ℕ} {ρD : H}
    (hpos : PosAtL outP ρ c (decoderLeafC kd pV pw pe pa l p₁ p₀) o₀ i₀ vb₀ ρD)
    (hV : (portWordAt ws pV).length = 1) (he : (portWordAt ws pe).length = 0) {k : ℕ}
    (hk : k < (portWordAt ws pw).length) (hko : k < ((R₀.signature.output kd).dropLast).length)
    (hs : 1 + k < (portWordAt ws p₁).length) (hcont : tableCont ws p₁ (portWordAt ws p₁).length k = 1 + k)
    (hkt : k < (portWordAt ws p₀).length) (hpass : passes l p₁ p₀ k) :
    ∃ x₀, (x₀, vb₀ + (R₀.signature.input kd).length + 1 + k) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup passes tabTurns c x₀
        [(some (FlowStep.band (i₀ + 1) k), true), (some (FlowStep.band i₀ (1 + k)), true),
          (some (FlowStep.cross (o₀ + 10) k), true)] (o₀ + 10, (portWordAt ws p₁).length + k) ∧
      chainTransportS T code act inProgram outP X ws ρ c y
        [(some (FlowStep.band (i₀ + 1) k), true), (some (FlowStep.band i₀ (1 + k)), true),
          (some (FlowStep.cross (o₀ + 10) k), true)] = 1 := by
  have hch := islLeafChain_decoderLeafC ws hpos.posAt hV he hk hko hs hcont
  unfold islLeafChain at hch
  obtain ⟨⟨y₁, i₁, k₁⟩, h₁, hch⟩ := Option.bind_eq_some_iff.mp hch
  obtain ⟨⟨y₂, i₂, k₂⟩, h₂, hch⟩ := Option.bind_eq_some_iff.mp hch
  obtain ⟨v', hv, hee⟩ := Option.map_eq_some_iff.mp hch
  simp only [Prod.mk.injEq, List.cons.injEq, Option.some.injEq, FlowStep.band.injEq, and_true] at hee
  obtain ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ := hee
  subst v' i₂ k₂ i₁ k₁
  have hJ : (o₀ + 10, (CExpr.table l p₁ p₀ : CExpr R₀.signature)) ∈ leavesFrom c 0 := by
    refine leavesFrom_posAt hpos.posAt _ ?_
    simp [decoderLeafC, leavesFrom, leafCount, decoderExpr]
  have hb₂ := bandTlPartner_sound (passes := passes) ws h₂
  have hb₁ := bandTlPartner_sound (passes := passes) ws h₁
  refine ⟨y₂, varAt_sound hv, ⟨y₁, hb₂, _, hb₁, _, ⟨l, p₁, p₀, hJ, hkt, hpass, rfl, rfl⟩, rfl⟩, ?_⟩
  -- the moves of the two bands
  obtain ⟨m0, hm0, hp0⟩ : ∃ m, (compMoves T code act inProgram outP X ws ρD (decoderLeafC kd pV pw pe pa l p₁ p₀) vb₀ y)[0]? =
      some m ∧ ∀ j, movesPerm (m j) = 1 :=
    ⟨_, rfl, fun j => movesPerm_srcMoves_occFree T code act inProgram outP X ws hactOne _ rfl _ _ y j⟩
  obtain ⟨m1, hm1, hp1⟩ : ∃ m, (compMoves T code act inProgram outP X ws ρD (decoderLeafC kd pV pw pe pa l p₁ p₀) vb₀ y)[1]? =
      some m ∧ ∀ j, movesPerm (m j) = 1 :=
    ⟨_, rfl, fun j => movesPerm_srcMoves_occFree T code act inProgram outP X ws hactOne _ rfl _ _ y j⟩
  have e0 := bandMoves_posAtL hpos y hm0 (1 + k)
  have e1 := bandMoves_posAtL hpos y hm1 k
  rw [Nat.add_zero] at e0
  simp only [chainTransportS, stepPerm, ↓reduceIte, stepMoves, e0, e1, hp0, hp1, one_mul]
  rfl

end Chain

end SymPlGH.Paper.Section14Record

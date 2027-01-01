module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHoleLeavesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSplice
public import SymPlGH.Paper.Section14RecordPlusEntryValuesBendTurns
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# The transports of the second filling lie off the holes (Section 14.10, Lemma 14.47; Lemmas 14.37, 14.38)

A leaf of the second filling of a context lies in a common subterm or among the leaves of the second site of a hole
(`leavesFrom_offAtR_or_ctxHole`). At the kit the second sites of the holes hold no table with the transport label
(`kit_holeLeaf`), so every transport word node of the second filling of a context of the sites of a record is a leaf of
a common subterm (`kit_transport_offAtR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section HolesR

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **A leaf of the second filling lies in a common subterm or among the leaves of the second site of a hole.** -/
theorem leavesFrom_offAtR_or_ctxHole : ∀ (K : SiteCtx R₀.signature) (vb vb' : ℕ) (ρ : H) (o o' p : ℕ)
    (J : CExpr R₀.signature), (p, J) ∈ leavesFrom K.fillR o' →
    K.OffAtR o' p ∨ ∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE' ∧ (p, J) ∈ leavesFrom e' oE'
  | .leaf c, _, _, _, _, o', p, J, h => by
      have := leavesFrom_fst_bounds c o' h
      exact Or.inl ⟨this.1, this.2⟩
  | .hole e e', vb, vb', ρ, o, o', _, _, h => Or.inr ⟨e, e', vb, vb', ρ, o, o', .here, h⟩
  | .comp f g, vb, vb', ρ, o, o', p, J, h => by
      simp only [SiteCtx.fillR, leavesFrom] at h
      rcases List.mem_append.mp h with h | h
      · rcases leavesFrom_offAtR_or_ctxHole f vb vb' ρ o o' p J h with h | ⟨e, e', a, b, c, oE, oE', hH, h3⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨e, e', a, b, c, oE, oE', .compL hH, h3⟩
      · rcases leavesFrom_offAtR_or_ctxHole g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL)
          (o' + leafCount f.fillR) p J h with h | ⟨e, e', a, b, c, oE, oE', hH, h3⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e, e', a, b, c, oE, oE', .compR hH, h3⟩
  | .tensor f g, vb, vb', ρ, o, o', p, J, h => by
      simp only [SiteCtx.fillR, leavesFrom] at h
      rcases List.mem_append.mp h with h | h
      · rcases leavesFrom_offAtR_or_ctxHole f vb vb' (permLift (outPC T X ws g.fillL) ρ) o o' p J h with
          h | ⟨e, e', a, b, c, oE, oE', hH, h3⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨e, e', a, b, c, oE, oE', .tensorL hH, h3⟩
      · rcases leavesFrom_offAtR_or_ctxHole g (vb + nVars f.fillL) (vb' + nVars f.fillR) ρ (o + leafCount f.fillL)
          (o' + leafCount f.fillR) p J h with h | ⟨e, e', a, b, c, oE, oE', hH, h3⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e, e', a, b, c, oE, oE', .tensorR hH, h3⟩

end HolesR

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit)

set_option hygiene false in
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄" => kitEvalData X B V
set_option hygiene false in
local notation "𝐑" => routeTyping X

/-- **A transport of the second filling of a context of the sites of a record lies in a common subterm.** -/
theorem kit_transport_offAtR (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool) (r : Record)
    (hsP : ((evalFrom (𝐂) (𝐄) K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {Kc : SiteCtx (plusDataKit X B V).R.signature} (hC : Record.StripSiteCtx (𝐂) (𝐄) K starts r Kc)
    {c : CExpr (plusDataKit X B V).R.signature} (hR : Kc.fillR = c) {u o : ℕ} {s t : ℕ × Bool}
    (he : (u, o, CExpr.table (plusTrLabel X 𝐑) s t) ∈ wordNodesFrom c 0 0) : Kc.OffAtR 0 o := by
  subst hR
  have hl := mem_leavesFrom_of_wordNodes _ he
  rcases leavesFrom_offAtR_or_ctxHole (T := (⟨fun _ => 1, fun a => (plusDataKit X B V).R.letterDim a, fun _ a => a,
      fun _ _ => rfl⟩ : LiftedLetters (plusDataKit X B V).R (plusDataKit X B V).R.letters Unit)) (X := (plusDataKit X B V).X) (ws := []) Kc 0 0 (1 : Unit) 0 0 o _ hl with
    h | ⟨e, e', vbE, vbE', ρE, oE, oE', hH, hJ⟩
  · exact h
  · exact absurd rfl ((kit_holeLeaf X B V K starts slL r hsP hsQ hC hH hJ).2.2 _ s t rfl)

end Kit

end SymPlGH.Paper.Section14Record

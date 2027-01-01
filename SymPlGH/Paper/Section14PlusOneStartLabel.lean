module

public import SymPlGH.Paper.Section14PlusOneStart
public import SymPlGH.Paper.Section14PlusOneStartRuns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubCarriers
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubBranch
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubTurnsIn

/-!
# A run of the text has one label, at its start (Lemma 14.36)

At a closed record of the run of Lemma 14.23, two readers of variables of the text whose letters are joined by chains
of letters to letters carrying one turn coordinate are one reader (`plusOneStart_runs`, the first clause of
`PlusOneStart`): the carrier of a turn coordinate is unique (`plusOneStart_carrier`), the chains are good joins of
`D⁺` (`letterChain_goodReachD`), and a cut component of `D⁺` holds one reader (`Record.oneReader_plusD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

/-- **The carrier of a turn coordinate of the text is unique**: the coordinates are numbered leaf by leaf and every
leaf carries each of its coordinates by one letter. -/
theorem plusOneStart_carrier {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps))
    {x x' : ℕ × ℕ} {k : ℕ}
    (h : (x, k) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0)
    (h' : (x', k) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0) : x = x' := by
  obtain ⟨p, e, tbE, he, h1, h2⟩ := turnsIn_carrier_leaf (U := fun _ => True) c 0 0
    (plusTurnsIn X (routeTyping X) (concExtra X) ws (𝐜𝐮) (fun _ => True) c 0 0 hE) x x' k h h' trivial trivial
  obtain ⟨hc1, hc2⟩ := leaf_not_comp c 0 _ he
  refine leafTurnsInj_of e hc1 hc2 (fun l s t _ q q' hq hq' _ => ?_) tbE p x x' k h1 h2
  simp only [plusTabTurns, List.mem_singleton] at hq hq'
  rw [hq, hq']

/-- **A run of the text has one label, at its start** (Lemma 14.36): at a closed record of the run, two readers of
variables whose letters are joined by chains to letters carrying one turn coordinate are one reader. -/
theorem plusOneStart_runs {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (hE : ∃ E ps, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) :
    ∀ (x₀ x₀' x₁ x₁' : ℕ × ℕ) (v v' m : ℕ) (s s' : List (FlowStep × Bool)),
      (x₀, v) ∈ varLetters (runText X Cp r) 0 0 → (x₀', v') ∈ varLetters (runText X Cp r) 0 0 →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀ s x₁ →
      LetterChainOK (runWs X Cp r) (plusPasses (runWs X Cp r)) (runText X Cp r) x₀' s' x₁' →
      (x₁, m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
        (runText X Cp r) 0 0 →
      (x₁', m) ∈ turnLetters (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (𝐜𝐮) plusTabTurns
        (runText X Cp r) 0 0 → x₀ = x₀' := by
  intro x₀ x₀' x₁ x₁' v v' m s s' hv hv' hs hs' hm hm'
  obtain ⟨E, ps, hE⟩ := hE
  obtain ⟨-, -, -, -, hinv, hplus, -, -, hlt, hsrc, htgt⟩ := S.pieces.outcome_spec h
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hcov := hplus.covered
  have e1 : x₁ = x₁' := plusOneStart_carrier X hE hm hm'
  subst e1
  have r1 := letterChain_goodReachD (K := recordKit X Cp.tagPeriod) htr hcov hs
  have r2 := letterChain_goodReachD (K := recordKit X Cp.tagPeriod) htr hcov hs'
  have rev : ∀ {a b : ℕ × ℕ},
      Relation.ReflTransGen (Record.GoodAdjD (concreteCat X) (recordKit X Cp.tagPeriod) r) a b →
        Relation.ReflTransGen (Record.GoodAdjD (concreteCat X) (recordKit X Cp.tagPeriod) r) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (Record.goodAdjD_symm hbc)).trans ih
  exact Record.oneReader_plusD hinj htr hcov hl hold hinv.typed hlt ⟨hsrc, htgt⟩ hv hv' (r1.trans (rev r2))

end SymPlGH.Paper.Section14Record

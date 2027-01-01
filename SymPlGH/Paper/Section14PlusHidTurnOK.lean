module

public import SymPlGH.Paper.Section14PlusHidStart
public import SymPlGH.Paper.Section14RecordPlusRunsChainNormStarts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHoleCoords

/-!
# The turn indices read by the search (Lemma 14.55 (b), Lemma 14.23)

The search for the normalised start of the run through a letter of a read cup, a read cap or a table of `D⁺`
(`Record.letterWalk`, then `Record.normStart`) succeeds when the letter is no colour letter and no occurrence letter
of a letter node of the flattened prefix (`Record.letterStart_isSome_of`): the run of the letter has an auxiliary end,
and its start carries no colour. So a turn index whose carrier is such a letter is read (`plusHidTurnOK_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The search for the start of the run of a letter of a read cup, a read cap or a table -/

section Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wl : ℕ → Word}
  (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
  (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
  (hroot : r.rootNode < r.exprs.length)
  (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
  (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r)
  {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
  (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)

include hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha in
/-- **The start of the run through a letter of a read cup, a read cap or a table is found**, when the letter is no
colour letter and no occurrence letter of a letter node of the flattened prefix. -/
theorem Record.letterStart_isSome_of {o : ℕ} {d : CExpr P.R.signature}
    (hD : (o, d) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (hd : (∃ q, d = .cup q) ∨ (∃ q, d = .cap q) ∨ (∃ l s t, d = .table l s t)) {x : ℕ × ℕ} (hxo : x.1 = o)
    (hx : x ∈ (runSrc (Record.tws Cat K r) d o).map Prod.fst ∨ x ∈ (runTgt (Record.tws Cat K r) d o).map Prod.fst)
    (hcolx : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x = false)
    (hres : ∀ L B, L < Cat.n0 r.program → Record.isLetterNode Cat K r L = true →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 L B → x ≠ blockLetter (Record.tws Cat K r) L B 0) :
    ((Record.letterWalk Cat K r x).bind (Record.normStart Cat K r)).isSome := by
  have hT : (o, d) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 := by
    obtain ⟨c, hc', h | ⟨⟨i, j, o', a, -, -, hdd⟩, -⟩⟩ := leaf_tagged_of_plusD htr hcov hD
    · obtain ⟨rfl, -⟩ := h
      exact hc'
    · exfalso
      rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o') (a := a) with h | h | h <;>
        rw [h] at hdd <;> rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨l, s, t, rfl⟩ <;> cases hdd
  have hrlT : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x := ⟨(o, d), hT, hxo.symm, hx⟩
  have hrlD : RunLetter (Record.tws Cat K r) (Record.plusD Cat K r) x := ⟨(o, d), hD, hxo.symm, hx⟩
  obtain ⟨a₁, -, -, haE, -, hxa, -, -⟩ := (plusRunInvW_closed hc hinv).1.2.1 _ hrlT
  have hA₁ : Record.AuxEnd Cat K r a₁ := by
    refine auxEnd_of_colAt htr hcov hinj haE ?_
    rw [← Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hxa]
    exact hcolx
  have hsel : ∀ o' ls, (o', CExpr.select ls) ∈ leavesFrom (Record.plusD Cat K r) 0 →
      x ≠ (o', 0) ∧ ((¬ ∃ k', (x.1, CExpr.occ k') ∈ leavesFrom (Record.plusD Cat K r) 0) ∨
        ∀ φ, ¬ RunJoins (Record.tws Cat K r) (Record.plusD Cat K r) 0 x (o', 0) φ) := by
    intro o' ls hs
    refine ⟨fun h => ?_, Or.inl fun ⟨k', hk'⟩ => ?_⟩
    · have h1 : o' = o := by rw [← hxo, h]
      rw [h1] at hs
      have := leaf_unique_of hs hD rfl
      simp only [Prod.mk.injEq, true_and] at this
      rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨l, s, t, rfl⟩ <;> cases this
    · rw [hxo] at hk'
      have := leaf_unique_of hk' hD rfl
      simp only [Prod.mk.injEq, true_and] at this
      rcases hd with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨l, s, t, rfl⟩ <;> cases this
  obtain ⟨⟨x₁, steps⟩, hw⟩ := Option.isSome_iff_exists.mp
    (Record.letterWalk_isSome hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha hrlD
      ⟨a₁, hA₁, hxa⟩ hsel hres)
  obtain ⟨hseed, hchain⟩ := Record.letterWalk_sound hw
  have hlk := Record.startChain_linked htr hcov hLC hR hc hinv hflatT hf ha
    (Record.letterWalk_letterRibbons hw) hchain
  have hcol : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x₁ = false := by
    rw [Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords (Relation.EqvGen.trans _ _ _ hlk hxa)]
    exact colAt_auxEnd htr hcov hinj hA₁
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (Record.normStart_isSome htr hcov hinj (w := (x₁, steps)) hseed hcol)
  rw [hw, Option.bind_some, hb]
  rfl

end Record

/-! ## The read turn indices at a closed record of the run -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))

set_option maxHeartbeats 4000000 in
/-- **A turn index whose carrier is no colour letter and no occurrence letter of a letter node is read** (Lemma
14.55 (b)), at a closed record of the run whose text closes. -/
theorem plusHidTurnOK_of {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 (runWs X Cp r) (runText X Cp r) = some (⟨[], [], E⟩, ps)) {m : ℕ} {x₁ : ℕ × ℕ}
    (hcar : plusHidCarrier (runWs X Cp r) (runText X Cp r) m = some x₁)
    (hcol : colAt 𝐂 r.program (leavesFrom (Record.plusTagged 𝐂 𝐊 r).2 0) x₁ = false)
    (hres : ∀ L B, L < 𝐂.n0 r.program → Record.isLetterNode 𝐂 𝐊 r L = true →
      OccAt (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 L B → x₁ ≠ blockLetter (Record.tws 𝐂 𝐊 r) L B 0) :
    PlusHidTurnOK X Cp r m := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  obtain ⟨-, hR, hLW⟩ := plusRunInvW_closed hcl hplus.runs
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have hcov := hplus.covered
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  have hpass := concTablesPassC (X := X) (Option.isSome_iff_exists.mpr ⟨_, hE⟩)
  refine ⟨x₁, by rw [plusHidCarR_eq hE]; exact hcar, ?_⟩
  have hx₁ := plusHidCarrier_spec hcar
  obtain ⟨p, J, tb', hJ, hxp, hxJ, -⟩ := mem_turnLetters_leaf 𝐗 (runWs X Cp r) (𝐜𝐮) plusTabTurns _ 0 0 x₁ m hx₁
  unfold plusHidSW
  refine Record.letterStart_isSome_of hinj htr hl hold hinv.typed hcov hlt ⟨hs, ht⟩ hLW
    (legWiresC_closed hcl hplus.runs) hR hcl hplus.runs hflat hf ha hJ ?_ hxp ?_ hcol hres
  · cases J with
    | cup w => exact Or.inl ⟨w, rfl⟩
    | cap w => exact Or.inr (Or.inl ⟨w, rfl⟩)
    | table l s t => exact Or.inr (Or.inr ⟨l, s, t, rfl⟩)
    | comp f g => exact absurd rfl ((leaf_not_comp _ 0 _ hJ).1 f g)
    | tensor f g => exact absurd rfl ((leaf_not_comp _ 0 _ hJ).2 f g)
    | _ => simp [turnLetters] at hxJ
  · cases J with
    | cup w =>
        simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hxJ
        obtain ⟨k, hk, hk1, -⟩ := hxJ
        rw [List.getD_eq_getElem _ _ hk] at hk1
        exact Or.inr (List.mem_map.mpr ⟨_, List.getElem_mem hk, hk1⟩)
    | cap w =>
        simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hxJ
        obtain ⟨k, hk, hk1, -⟩ := hxJ
        rw [List.getD_eq_getElem _ _ hk] at hk1
        exact Or.inl (List.mem_map.mpr ⟨_, List.getElem_mem hk, hk1⟩)
    | table l s t =>
        simp only [turnLetters, plusTabTurns, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hxJ
        obtain ⟨Y, a, a', -, htY, -, -⟩ := hpass p l s t hJ
        right
        simp only [runTgt, List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
        have hlen := congrArg List.length htY
        simp only [List.length_cons] at hlen
        exact ⟨0, lt_of_lt_of_eq (Nat.succ_pos _) hlen.symm, by rw [hxJ.1]; rfl⟩
    | comp f g => exact absurd rfl ((leaf_not_comp _ 0 _ hJ).1 f g)
    | tensor f g => exact absurd rfl ((leaf_not_comp _ 0 _ hJ).2 f g)
    | _ => simp [turnLetters] at hxJ

end Route

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsStartVar
public import SymPlGH.Paper.Section14PlusLeafNames

/-!
# The name of the letter of a leaf at an occurrence from the start of its run (Lemma 14.47, at the text)

At a closed record of the run, the start of the run of a labelled leaf `Y` of the program is found (`startSteps_spec`):
a reader `x₀` whose label is the variable `startVar Y`, joined to the letter of `Y` at its reference occurrence by the
chain found by the search, whose move follows the bijection of the leaf. The letter at the reference occurrence is
joined to the letter at every occurrence `x` of `Y` by a chain following `a_x` (Lemma 14.47). So the reader of the
variable `startVar Y` is joined to the letter of `Y` at `x` by a chain following `a_x ∘ w_Y` (`leaf_name_seed`): the
reader named by the start of the name `ν_Y` of the fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

set_option maxHeartbeats 8000000 in
/-- **The reader of the variable at the start of the run of a labelled leaf is joined to its letter at an occurrence
by a chain following `a_x ∘ w_Y`** (Lemma 14.47): at a closed record of the run, for a labelled leaf `Y` of the program,
its reference occurrence `x0` (the head of its path) and an occurrence `x` of `Y`, at every text tuple `y`. -/
theorem leaf_name_seed {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) {Y : ℕ}
    (hY : (𝐃𝐠).progNode Y = .leaf) (hlab : Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y)
    {x0 : Occ} (hx0 : ((𝐃𝐠).path Y).head? = some x0) {xo : Occ} (hxo : xo ∈ (𝐃𝐠).path Y) :
    ∃ x₀, Record.startVar 𝐂 𝐊 r Y = Record.startLabel 𝐂 𝐊 r x₀ ∧
      (x₀, Record.startLabel 𝐂 𝐊 r x₀) ∈ varLetters (Record.plusD 𝐂 𝐊 r) 0 0 ∧
      PairChainOK (concTL X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        (plusAct X (routeTyping X) (concExtra X))
        (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂 𝐊 r))
        (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂 𝐊 r))
        (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂 𝐊 r) (plusPasses (Record.tws 𝐂 𝐊 r)) 1
        (Record.plusD 𝐂 𝐊 r) y x₀ (blockLetter (Record.tws 𝐂 𝐊 r) Y (Record.occOf 𝐂 𝐊 r xo) 0)
        (listHom (concHτ X).act (concHτ X).mul
          ((𝐃𝐠).aOcc (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
              (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y xo.1 xo.2 *
            (𝐃𝐠).wLeaf (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
              (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y)) := by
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
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (concreteCat X)
    (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) r hl hold hinv.typed
    hplus.covered hlt ⟨hs, ht⟩
  have htyp : LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws 𝐂 𝐊 r) (Record.plusD 𝐂 𝐊 r) :=
    letTyped_of_expandVars _ _ _ hE
  have hd : (𝐃𝐠).descOf Y ≠ [] := RibbonDiagram.descOf_ne_nil_of_mem (List.mem_of_mem_head? hx0)
  obtain ⟨hY', hL, Ch, hC⟩ := descOf_rd_ne_nil hd
  have haux := Record.startFound_of hinj htr hl hold hinv.typed hcov hlt ⟨hs, ht⟩
    (plusRunInvW_closed hcl hplus.runs).1 hcl hplus.runs hflat hY' hlab hC
  obtain ⟨x₀, hseed, hv, hch⟩ := Record.startSteps_spec hinj htr hl hold hinv.typed hcov hlt ⟨hs, ht⟩ hLW
    (legWiresC_closed hcl hplus.runs) hR hcl hplus.runs hflat hf ha hY' (isLetterNode_of_leaf hY) hC haux
  have hspec : ∀ X' C', X' < (concreteCat X).n0 r.program → 0 < Record.flen 𝐂 𝐊 r X' →
      Record.chainOfF 𝐂 𝐊 r X' = some C' → Record.ChainSpec 𝐂 𝐊 r X' C' :=
    fun X' C' hX hL' => (Record.chainOfF_spec htr hcov hcl hplus.runs hflat hX hL').1 C'
  have hpass : ∀ {X' : ℕ}, X' < (concreteCat X).n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 X' B →
      OccAt (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 X' B' → ∀ {o : ℕ},
      CrossStep (Record.tws 𝐂 𝐊 r) (Record.plusTagged 𝐂 𝐊 r).2 X' o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged 𝐂 𝐊 r).2 0 ∧
        ∀ p < Record.flen 𝐂 𝐊 r X', ∃ j, j < (portWordAt (Record.tws 𝐂 𝐊 r) t).length ∧
          plusPasses (Record.tws 𝐂 𝐊 r) l s t j ∧
          blockLetter (Record.tws 𝐂 𝐊 r) X' B' p = (o, (portWordAt (Record.tws 𝐂 𝐊 r) s).length + j) ∧
          blockLetter (Record.tws 𝐂 𝐊 r) X' B p =
            (o, tableCont (Record.tws 𝐂 𝐊 r) s (portWordAt (Record.tws 𝐂 𝐊 r) s).length j) :=
    fun hX _ _ hB hB' _ h' => crossStep_passes 𝐂 𝐊 htr r hcov hX hB hB' h'
  have hσ : ∀ x', (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x')) *
      (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x') = 1 :=
    plusLifts_mate X (routeTyping X) (concExtra X)
  have hdualL : ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (x' : Letter),
      (concTL X).lo ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x') * l)
        ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x')) =
      (plusTDatum X (routeTyping X) (concExtra X)).dual
        ((concTL X).lo l ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x')) :=
    fun l x' => plusLifts_dual X (routeTyping X) (concExtra X) l x'
  have hds : ∀ b, (plusTDatum X (routeTyping X) (concExtra X)).letterSort
      ((plusTDatum X (routeTyping X) (concExtra X)).dual b) =
        (plusTDatum X (routeTyping X) (concExtra X)).letterSort b :=
    plusTDatum_sort_dual X (routeTyping X) (concExtra X)
  have hpc := @pairChainOK_startChain _ 𝐂 𝐊 r _ _ _ (concTL X) _ _ _ _ (concHτ X) _
    (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (concPrincipal X) htr hcov (by omega) htyp hpass hσ
    hdualL hds hspec y
    _ x₀ _ hch (leafEntry_of_varLetters 𝐂 𝐊 r (concTL X) hv)
  have hocc : Record.occOf 𝐂 𝐊 r x0 = Ch.2.1 := by
    have h1 := congrArg (Option.map (Record.occOf 𝐂 𝐊 r)) hx0
    rw [← List.head?_map, path_rd hY' hL, pathOf_eq 𝐂 𝐊 r hC, (hspec Y Ch hY' hL hC).path.1] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    exact h1.symm
  have h1447 := lemma_14_47_concrete X S h y
  have hJ := h1447.2.2.1 Y x0 hx0 xo hxo
  have hJ0 := hJ 0 hL
  rw [hocc] at hJ0
  have htrans := PairChainOK.trans (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
    (plusAct X (routeTyping X) (concExtra X)) _ (fun _ => rfl) (fun _ => rfl) hσ hdualL hds hpc hJ0
  rw [← map_mul] at htrans
  have hw : (𝐃𝐠).wLeaf (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X)
      (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) y) Y =
      Record.startVal 𝐂 𝐊 (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r y
        (Record.startSteps 𝐂 𝐊 r Y) := by
    unfold RibbonDiagram.wLeaf
    rw [ite_cond_eq_false _ _ (eq_false hd), startEndOf_rd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [stTrV_rd _ hY']
    erw [leafVals_start]
  have e : Record.startVar 𝐂 𝐊 r Y = Record.startLabel 𝐂 𝐊 r x₀ := by
    unfold Record.startVar
    unfold Record.startSeed at hseed
    obtain ⟨⟨x₁, st⟩, hw', rfl⟩ := Option.map_eq_some_iff.mp hseed
    have hw'' : Record.startWalkN 𝐂 𝐊 r Y = some (x₁, st) := hw'
    rw [hw'']
    rfl
  refine ⟨x₀, e, hv, ?_⟩
  rw [hw]
  exact htrans

end SymPlGH.Paper.Section14Record

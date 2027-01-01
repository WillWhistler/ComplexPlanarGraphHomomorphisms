module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootRouteLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsOffSite
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsPublic
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxNodeValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootPremises
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsKit
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowOracle
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableReads
public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.Route.RouteKeptExpansion
public import SymPlGH.Even.Direct.Elim.ElimMergeTyping
public import SymPlGH.Even.Direct.TurnStartFacts
public import SymPlGH.Paper.Restored.TurnStartFacts
public import SymPlGH.Even.Direct.Route.RouteNormLifts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurnValuesSlotLettersKit
public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend
/-!
# The reference slots of the private oracle carried by letters of common subterms (Section 14.10,
Lemma 14.47; Lemma 14.37)

At every closed record of the run of Lemma 14.23, at the route kit, a reference datum of the private oracle at a turn
coordinate carried by a letter of a common subterm of the root context is reached from a reader of its variable by a
bijection following its value, ending at the sort of its letter (`kit_slotFollows_offSite`, from `slotFollows_ctx`):

* the data of the two oracles are related at their values and at the second coordinates of their labels on the common
  subterms (`nodesRel_valLab_record`); every letter of the decorated program of `D⁺` has a label `(v, 0)`
  (`letter_label_plusP0R`), so every public reference datum has one (`label_snd_turnDataL`);
* the public coordinate is reached along a chain ending at a typed letter of its carrier (`publicCoord_end_concrete`);
* the private copy of a variable of `D⁺` is a private variable read at the start datum of the public one
  (`kit_varStart_privVarOf_varLetters`, `exists_varLetters_of_kind`);
* the read cups, the read caps and the entries of the table of `D⁺` read their read letters at typed letters of their
  carriers, one read letter per turn slot (`length_nodeReadLetters_of_expands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The labels of the decorated program of `D⁺` -/

section Labels

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

/-- **Every letter of the decorated program of the walk on `D⁺` has a label `(v, 0)`.** -/
theorem letter_label_plusP0R {p : Letter × (ℕ × ℕ)} (hp : DecoNode.letter p ∈ Record.plusP0R Cat wl K r) :
    p.2.2 = 0 := by
  unfold Record.plusP0R Record.plusDecoProgram plusDeco at hp
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨i, k, hk⟩ := label_of_letter_mem_decoFlat wl _ _ p hp
    rw [hk]
    rfl
  · simp only [liftWords, List.mem_map] at hp
    obtain ⟨n, -, hn⟩ := hp
    cases n with
    | letter a o =>
        simp only [liftWordNode, DecoNode.letter.injEq] at hn
        rw [← hn]
    | empty => cases hn
    | cat _ _ => cases hn
    | dual _ => cases hn
  · simp only [wordExtras, List.mem_map] at hp
    obtain ⟨e, -, he⟩ := hp
    simp only [DecoNode.letter.injEq] at he
    rw [← he]
    rfl

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]

/-- **When every letter of a program has a label `(v, 0)`, so has every reference datum of the turn slots.** -/
theorem label_snd_turnDataL (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
    (tl : Letter → H → Letter) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (Pp : DecoProgram)
    (hP : ∀ p, DecoNode.letter p ∈ Pp → p.2.2 = 0) (c : CExpr R₀.signature) {m : ℕ} {dl : ℕ × DecoLetter}
    (h : (turnDataL T lo tl hreaders₀ turns lifts Pp c 0)[m]? = some (.inl dl)) : dl.2.2.1.2 = 0 := by
  obtain ⟨j, b, u, hu, hl, -⟩ := exists_of_inl_mem_turnDataL T lo tl hreaders₀ hdual turns lifts Pp c 0 dl
    (List.mem_of_getElem? h)
  obtain ⟨p, hp, -, hpl⟩ := exists_letterNode_of_mem_decoWordAt hu
  rw [hl, hpl]
  exact hP p hp

end Labels

/-! ## The variables of an expression and the read letters of its leaves -/

section Reads

variable {n : ℕ} {S : CouponSignature n}

/-- **A table leaf of an expression is a word node.** -/
theorem exists_wordNode_of_table_leaf : ∀ (c : CExpr S) (off o : ℕ) {p l : ℕ} {s t : ℕ × Bool},
    (p, CExpr.table l s t) ∈ leavesFrom c o → ∃ k, (k, p, CExpr.table l s t) ∈ wordNodesFrom c off o
  | .comp f g, off, o, p, l, s, t, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨k, hk⟩ := exists_wordNode_of_table_leaf f off o h
        exact ⟨k, by simp only [wordNodesFrom]; exact List.mem_append_left _ hk⟩
      · obtain ⟨k, hk⟩ := exists_wordNode_of_table_leaf g (off + nWord f) (o + leafCount f) h
        exact ⟨k, by simp only [wordNodesFrom]; exact List.mem_append_right _ hk⟩
  | .tensor f g, off, o, p, l, s, t, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨k, hk⟩ := exists_wordNode_of_table_leaf f off o h
        exact ⟨k, by simp only [wordNodesFrom]; exact List.mem_append_left _ hk⟩
      · obtain ⟨k, hk⟩ := exists_wordNode_of_table_leaf g (off + nWord f) (o + leafCount f) h
        exact ⟨k, by simp only [wordNodesFrom]; exact List.mem_append_right _ hk⟩
  | .table l' s' t', off, o, p, l, s, t, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      cases h2
      exact ⟨off, by simp [wordNodesFrom]⟩
  | .occ _, _, _, _, _, _, _, h | .read _, _, _, _, _, _, _, h | .select _, _, _, _, _, _, _, h
  | .identity _, _, _, _, _, _, _, h | .cup _, _, _, _, _, _, _, h | .cap _, _, _, _, _, _, _, h => by
      simp [leavesFrom] at h

/-- **Every reader variable of an expression is read at a letter.** -/
theorem exists_varLetters_of_kind : ∀ (c : CExpr S) (vb o v : ℕ) {a : Fin n},
    (CExpr.varKinds c)[v]? = some (some a) → ∃ x, (x, vb + v) ∈ varLetters c vb o
  | .comp f g, vb, o, v, a, hv => by
      simp only [CExpr.varKinds] at hv
      by_cases h : v < (CExpr.varKinds f).length
      · rw [List.getElem?_append_left h] at hv
        obtain ⟨x, hx⟩ := exists_varLetters_of_kind f vb o v hv
        exact ⟨x, by simp only [varLetters]; exact List.mem_append_left _ hx⟩
      · rw [List.getElem?_append_right (by omega)] at hv
        obtain ⟨x, hx⟩ := exists_varLetters_of_kind g (vb + nVars f) (o + leafCount f) _ hv
        refine ⟨x, ?_⟩
        simp only [varLetters]
        refine List.mem_append_right _ ?_
        rwa [show vb + nVars f + (v - (CExpr.varKinds f).length) = vb + v by unfold nVars; omega] at hx
  | .tensor f g, vb, o, v, a, hv => by
      simp only [CExpr.varKinds] at hv
      by_cases h : v < (CExpr.varKinds f).length
      · rw [List.getElem?_append_left h] at hv
        obtain ⟨x, hx⟩ := exists_varLetters_of_kind f vb o v hv
        exact ⟨x, by simp only [varLetters]; exact List.mem_append_left _ hx⟩
      · rw [List.getElem?_append_right (by omega)] at hv
        obtain ⟨x, hx⟩ := exists_varLetters_of_kind g (vb + nVars f) (o + leafCount f) _ hv
        refine ⟨x, ?_⟩
        simp only [varLetters]
        refine List.mem_append_right _ ?_
        rwa [show vb + nVars f + (v - (CExpr.varKinds f).length) = vb + v by unfold nVars; omega] at hx
  | .read _, vb, o, v, a, hv => by
      have hv0 : v = 0 := by
        cases v with
        | zero => rfl
        | succ v => simp [CExpr.varKinds] at hv
      subst hv0
      exact ⟨(o, 1), by simp [varLetters]⟩
  | .select ls, vb, o, v, a, hv => by
      have hv' : v < ls.length := by
        simp only [CExpr.varKinds] at hv
        have := (List.getElem?_eq_some_iff.mp hv).1
        simpa using this
      exact ⟨(o, ls.length + v), by simp only [varLetters, List.mem_map, List.mem_range]; exact ⟨v, hv', rfl⟩⟩
  | .occ _, _, _, v, a, hv => by
      cases v with
      | zero => simp [CExpr.varKinds] at hv
      | succ v => simp [CExpr.varKinds] at hv
  | .identity _, _, _, _, _, hv | .cup _, _, _, _, _, hv | .cap _, _, _, _, _, hv
  | .table _ _ _, _, _, _, _, hv => by simp [CExpr.varKinds] at hv

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **A leaf with an expansion has one read letter per turn slot**, the cups of the expansion being the read cups of
letter cups that read no slot. -/
theorem length_nodeReadLetters_leaf (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcupR : ∀ a, readSlots (letterCup a) = []) (ρ : H) (J : CExpr R₀.signature)
    (hJ1 : ∀ f g, J ≠ .comp f g) (hJ2 : ∀ f g, J ≠ .tensor f g) (hJ : (CExpr.expandVars X ws J).isSome) :
    (nodeReadLetters T X ws ρ J).length = nTurns X ws letterCup J := by
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp hJ
  have hword : ∀ (hw : IsWordNode J), (nodeReadLetters.nodeReadAt T X ws ρ J).length =
      (turnCoords X letterCup ws J).length := by
    intro hw
    rw [turnCoords_eq_readSlots (letterCup := letterCup) hcupX hcupR J hw hE]
    simp only [nodeReadLetters.nodeReadAt, hE, List.length_zipWith, T.length_readLifts, length_readLetters,
      min_self]
  cases J with
  | comp f g => exact absurd rfl (hJ1 f g)
  | tensor f g => exact absurd rfl (hJ2 f g)
  | occ _ => simp [nodeReadLetters, nTurns, wordCoords]
  | read _ => simp [nodeReadLetters, nTurns, wordCoords]
  | select _ => simp [nodeReadLetters, nTurns, wordCoords]
  | table l s t => exact hword trivial
  | identity q => exact hword trivial
  | cup q => exact hword trivial
  | cap q => exact hword trivial

/-- **The leaves of an expression with an expansion have one read letter per turn slot.** -/
theorem length_nodeReadLetters_of_expands (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcupR : ∀ a, readSlots (letterCup a) = []) (c : CExpr R₀.signature)
    (hc : (CExpr.expandVars X ws c).isSome) (ρ : H) :
    ∀ e ∈ leafInfo (outP := outPC T X ws) ρ c 0,
      (nodeReadLetters T X ws e.2.2 e.2.1).length = nTurns X ws letterCup e.2.1 := by
  intro e he
  have hr := leafInfo_range ρ c 0 e he
  have hl : (e.1, e.2.1) ∈ leavesFrom c 0 := by
    rw [leavesFrom_eq_leafInfo (outP := outPC T X ws) ρ c 0]
    exact List.mem_map_of_mem he
  exact length_nodeReadLetters_leaf T hcupX hcupR e.2.2 e.2.1 hr.2.2.2.1 hr.2.2.2.2
    (expands_of_mem_leavesFrom X ws c 0 hc _ hl)

end Reads

/-! ## The data at the common subterms, related at their values and labels -/

section Rel

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (slL dlL : ℕ → Bool)
  {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (varOf : ℕ → ℕ) (lo : Letter → Fin P.R.letters) (tl : Letter → G → Letter)

/-- **At the root context the common subterms have data related at their values and labels** (the premise `hN` of
`corr_of_nodesRel`, Lemma 14.47): at a context whose first filling is `D⁺` and whose second filling is the
evaluation expression, every word node of a common subterm of the second filling sent by the site map to the word node
of `D⁺` at the mapped leaf (the site map of `ctx_plus_eval`), the oracle table of the walk of `D⁺` under the members
`· + Record.publicM` over its decorated program, read at the lifts of the evaluation expression at the mapped leaves
(`SiteCtx.liftsL`), and the oracle table of the evaluation expression under the members `· + |privP0I|` over the
private decorated program at its lifts, have data related at their values and at the second coordinates of their labels (`ValRel`, `LabRel`) at the private values and the
public leaves, when every table of `D⁺` is a transport and no cap of `D⁺` is on a rail word. -/
theorem nodesRel_valLab_record (r : Record) (y : List (Fin d)) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (cb : ℕ → ℕ)
    (Kc : SiteCtx P.R.signature) (hKL : Kc.fillL = Record.plusD Cat K r)
    (hKR : Kc.fillR = (Record.evalWith Cat Ev K starts r).2)
    (hS : ∀ (k o : ℕ) (N : CExpr P.R.signature), (k, o, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
        Kc.OffAtR 0 o → ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧
          Record.privSiteMap Cat Ev K starts r (k, o, N) = some (k', Kc.offMapR 0 0 o, N))
    (hT : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ q, e.2.2 = .cap q →
      railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false)
    (lifts' : List (List G)) :
    Kc.NodesRel TL lo lo tl tl hreaders
      (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r))
      (renameMembers (· + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length)
        (privTurns (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
          (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length
          (Record.evalWith Cat Ev K starts r).2))
      (Kc.liftsL lifts') lifts' (Record.plusP0R Cat wl K r) (Record.privP0I Cat Ev wl K starts slL dlL varOf r)
      (fun a b => ValRel G (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length (Record.publicN Cat wl K r)
        (leafOfList hτ.act hτ.mul (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y))
        (Record.publicLeaf Cat wl K TL hτ code r y) (Record.privP0I Cat Ev wl K starts slL dlL varOf r)
        (Record.plusP0R Cat wl K r) varOf a b ∧ LabRel a b) 0 0 0 0 := by
  have hlPd : (Record.plusDecoProgram Cat wl K r).length = (Cat.plusProgram r.program).length := by
    have h := congrArg List.length (eraseDecorated_recordPlusDeco Cat wl K r hflat)
    unfold eraseDecorated at h
    rw [List.length_mapIdx] at h
    exact h
  obtain ⟨rest, hrest⟩ := privP0I_eq_privP0_append Cat Ev wl K starts slL dlL varOf r
  have H0 := nodesRel_ctx_record Cat Ev wl K starts TL lo tl hreaders varOf r hflat hwt hcov hst hsP hsQ rail slL dlL
    cb [] rest Kc hKL hKR hS hT hrail (· + Record.publicM Cat wl K r)
    (· + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length) lifts'
    (fun a b => ValRel G (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).length
      (Record.publicN Cat wl K r)
      (leafOfList hτ.act hτ.mul (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y))
      (Record.publicLeaf Cat wl K TL hτ code r y) (Record.privP0I Cat Ev wl K starts slL dlL varOf r)
      (Record.plusP0R Cat wl K r) varOf a b ∧ LabRel a b)
    (fun e' e he' hs j b l t hj ht => by
      have he := (privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hs).1
      rw [List.append_nil] at ht
      exact ⟨valRel_ref_record Cat Ev wl K starts X slL dlL TL hτ code varOf lo tl r y he' hs he j b l t
        (hj.imp_left fun h => by omega) ht, rfl⟩)
    (fun x => ⟨rfl, trivial⟩)
  rw [List.append_nil, ← hrest] at H0
  exact H0

end Rel

/-! ## At the kit -/

section KitKinds

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (c₁ : Fin d) (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hσ in
/-- **At the kit the private copy of a kept reader variable of `D⁺` is a reader variable of the evaluation expression
reading the letter of the public one.** -/
theorem kit_varKinds_privVarOf (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more) (Lt : ℕ → Prop)
    (hwt : r.WellTyped K) (hcov : r.Covered (𝐂) K)
    (hc : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e : OExpr 𝐐.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r) = some (⟨[], [], e⟩, ps))
    {v : ℕ} (hkept : some v ∈ (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
      (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1)
    {a : Fin 𝐐.R.letters} (hk : (CExpr.varKinds (Record.plusD (𝐂) K r))[v]? = some (some a)) :
    (CExpr.varKinds (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2)[Record.privVarOf
      (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁) (Record.plusD (𝐂) K r)
        (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 v]? = some (some a) := by
  have hmemi : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w → (𝐂).NodeCovered r.program K (.detached t w) := by
    intro i t w hi
    have hlt : i < r.exprs.length := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
      cases hi
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hP := pairLifts_siteFrom (𝐂) 𝐄 K TL r ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r))
    (islandSitesB (kitForced X 𝐁 𝐕) c₁) more Lt
    (fun i j o a => PlusCatalogue.pb_stdLegS _ _ i j o a) hwt hcov
    (fun i o a ha => ⟨legOne_stdLegS (𝐂) r.program _ _ i 0 o a, outLettersC_stdLegS (𝐂) r.program _ _ i 0 o a ha⟩)
    (fun i t s g _ => flatW_mem_letters (𝐂) (legWord r.program g))
    (fun i t w env c c'' hi h1 h2 hEc => by
      obtain ⟨⟨Ec, pc⟩, hEc'⟩ := Option.isSome_iff_exists.mp hEc
      exact kit_island_pairLifts X TL c₁ hσ K hK r hb more hmore env hi (hmemi i t w hi) h1 h2
        (letTyped_of_expandVars 𝐐.X ((𝐂).plusProgram r.program) c hEc'))
    (plusFrom_root_of_isSome (𝐂) K r _ hc) (evalFrom_root_of_isSome (𝐂) 𝐄 K r _ hc') (by rw [hE]; rfl)
  exact (hP.2.2.2.2 _ v a (privVarOf_spec hkept) hk).1

end KitKinds


section KitOff

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬𝐩)
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (𝐂𝐚) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (𝐄) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2
set_option hygiene false in
local notation "𝐲𝐩" => fillTuple dflt (𝐬𝐫𝐜𝐬) yP w
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬" => renameMembers (· + Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
  (Record.plusTurnsR (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)
set_option hygiene false in
local notation "𝐏𝐩" => Record.plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐍𝐩" => Record.publicN (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐏" => Record.publicLeaf (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (concTL X) (concHτ X)
  (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r yP
set_option hygiene false in
local notation "𝐏𝐪" => Record.privP0I (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (Record.privVarOf (𝐬𝐫𝐜𝐬)) r
set_option hygiene false in
local notation "𝐕𝐪" => Record.privValues (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
  (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r yP
set_option hygiene false in
local notation "𝐥𝐞𝐚𝐟𝐐" => leafOfList (concHτ X).act (concHτ X).mul (𝐕𝐪)
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬𝐪" => renameMembers (· + (𝐏𝐪).length)
  (privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X) (𝐂𝐚).transLabel (coreStripL (𝐤)) (coreLeafL (𝐤))
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
    (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝" => fun j : ℕ => ((concTL X).liftKinds 1 e').getD j .unit
set_option hygiene false in
local notation "𝐤𝐢𝐧𝐝𝐏" => coordKind (concTL X) (outPC (concTL X) (𝐐).X (𝐰𝐬)) a₀ (𝐃𝐩) psC
set_option hygiene false in
local notation "𝐭𝐅" => (concTL X).liftTabF I laws (concReaders X) (𝐐).X (𝐰𝐬) couponOutL
set_option hygiene false in
local notation "𝐭𝐅𝐫" => (concTL X).liftTabF I laws (concReaders X) (𝐗) (𝐰𝐬𝐩) couponOutL

set_option hygiene false in
local notation "𝐝𝐚𝐭𝐚" => turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) (𝐞𝐯) 0

set_option maxHeartbeats 1000000 in
/-- **A reference datum of the private oracle at a turn coordinate carried by a letter of a common subterm is
reached from a reader of its variable by a bijection following its value, ending at the sort of its letter**
(Lemma 14.47; Lemma 14.37): at every closed record of the run of Lemma 14.23, at the route
kit, at a context of `D⁺` and the evaluation expression matched along the public flow, its sites mapped by the site
map, for the data of the turn slots of the private decorated program with the input references under the oracle table
of the evaluation expression renamed past it, read at any lifts, a reference datum at a turn coordinate carried by a
letter of a common subterm whose typed letter is the read letter at the coordinate has a label `(v, 0)`, with `v` the
private copy of a variable of `D⁺`, and is reached from a typed letter of a reader of `v` by a bijection following its
value, to a typed letter of the sort of its letter. -/
theorem kit_slotFollows_offSite {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (yP : List (Fin 𝐝))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    (lifts' : List (List (Equiv.Perm 𝐕))) (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩)
    (hKR : Kc.fillR = 𝐞𝐯)
    {couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms →
      TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount} {carries : Fin (𝐐).R.signature.coupons → Bool}
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {y y' t t' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩)
      (𝐜𝐮) (𝐜𝐮) tabF tabF' y y' t t' Kc 0 0 0 0 1 σ)
    (hS : ∀ (k o : ℕ) (N : CExpr (𝐐).R.signature), (k, o, N) ∈ wordNodesFrom (𝐞𝐯) 0 0 → Kc.OffAtR 0 o →
      ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (𝐃𝐩) 0 0 ∧
        Record.privSiteMap (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r (k, o, N) = some (k', Kc.offMapR 0 0 o, N))
    (hKt : CtxTags (Record.specNode r) (Record.SpecSiteK (𝐂𝐚) (𝐄) (𝐫𝐤)
      ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r) Kc
      (Record.pubTags (𝐂𝐚) (𝐫𝐤) r) (Record.privTags (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r))
    {m : ℕ} {dl : ℕ × DecoLetter} (hdm : (𝐝𝐚𝐭𝐚)[m]? = some (.inl dl))
    {x' : ℕ × ℕ} (hx' : Kc.OffAtR 0 x'.1) (hxm : (x', m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0)
    (hcar : CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) Kc.fillR x')
    (hZ : (nodeReadLetters (concTL X) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯))[m]? = some ((plusTD X 𝐑 𝐱).lo dl.2.1)) :
    dl.2.2.1.2 = 0 ∧
      (∃ (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters) (φ : Equiv.Perm ℕ),
        (x₀, dl.2.2.1.1) ∈ varLetters (𝐞𝐯) 0 0 ∧
        LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a ∧
        Follows φ (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (𝐝𝐚𝐭𝐚) (𝐥𝐞𝐚𝐟𝐐) m) a a' ∧
        (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort ((plusTD X 𝐑 𝐱).lo dl.2.1)) ∧
      ∃ (u : ℕ) (x₁ : ℕ × ℕ), (x₁, u) ∈ varLetters (𝐃𝐩) 0 0 ∧ dl.2.2.1.1 = Record.privVarOf (𝐬𝐫𝐜𝐬) u := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, hs0, ht0⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hsP := evalRoot_outcome X Cp.tagPeriod hinv hplus hcl
  have hnc := kit_hnc_ctx X (routeBlocks X) (routeBanks X) (𝐫𝐤) r hwt hcov hsQ Kc hKL hKt plusTabTurns
  obtain ⟨hT, hrail⟩ := plusD_tables_caps_outcome X Cp.tagPeriod hinv hplus hcl
  have hN := nodesRel_valLab_record (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (𝐗) (coreStripL (𝐤)) (coreLeafL (𝐤))
    (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) (Record.privVarOf (𝐬𝐫𝐜𝐬)) (𝐐).X.letterOf (concTl X) r yP rfl hwt hcov rfl
    hsP hsQ (routeRail X)
    (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r) Kc hKL hKR hS hT hrail lifts'
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  obtain ⟨⟨Ep, psp⟩, hEp⟩ := Option.isSome_iff_exists.mp (kit_plus_root X (𝐫𝐤) r (𝐬𝐭) hwt hcov hroot).2
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  obtain ⟨eP, psP, hEP⟩ := Record.plusWith_closes (𝐂𝐚) (𝐬𝐭) (𝐫𝐤) r
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hwt hcov hroot ⟨hs0, ht0⟩
  have hTp : TurnsIn (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns (fun _ => True) Kc.fillL 0 0 := by
    rw [hKL]
    exact plusTurnsIn_kit X (routeBlocks X) (routeBanks X) (𝐰𝐬) (𝐜𝐮) (fun _ => True) (𝐃𝐩) 0 0 hEP
  have hfL : ∀ e ∈ wordNodesFrom Kc.fillL 0 0, (nodeData (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬)
      (Kc.liftsL lifts') (𝐏𝐩) e).length = nTurns (𝐐).X (𝐰𝐬) (𝐜𝐮) e.2.2 := fun e he => by
    rw [hKL] at he
    exact plusTurns_fit_kit X (routeBlocks X) (routeBanks X) (𝐫𝐤) r (concTL X) (concTl X)
      (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (concReaders X)
      (Record.publicM (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r) (Kc.liftsL lifts') (𝐜𝐮) hwt hcov
      (Option.isSome_iff_exists.mpr ⟨_, hEP⟩) e he
  have hfR : ∀ e ∈ wordNodesFrom Kc.fillR 0 0, (nodeData (concTL X) (𝐗).letterOf (concTl X) (concReaders X)
      (𝐭𝐮𝐫𝐧𝐬𝐪) lifts' (𝐏𝐪) e).length = nTurns (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) e.2.2 := fun e he => by
    rw [hKR] at he
    exact privTurns_fit_kit X (routeBlocks X) (routeBanks X) (concTL X) (concTl X) (concReaders X)
      (fun y => plusWord_hmate X 𝐑 𝐱 y) (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭)
      (Record.privVarOf (𝐬𝐫𝐜𝐬)) r hwt hcov rfl hY (Option.isSome_iff_exists.mpr ⟨_, hE⟩) (𝐏𝐪).length lifts' e he
  have htab : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom Kc.fillL 0 → (𝐓𝐓) l s t = plusTabTurns l s t := by
    intro p l s t hm
    rw [hKL] at hm
    obtain ⟨k, hk⟩ := exists_wordNode_of_table_leaf (𝐃𝐩) 0 0 hm
    have hl : l = plusTrLabel X 𝐑 := hT _ hk l s t rfl
    rw [hl]
    simp [privTabTurns, plusTabTurns]

  have hp0 : (𝐥𝐞𝐚𝐟𝐏) 0 = (1, 1) := Record.publicLeaf_zero (Cat := 𝐂𝐚) (wl := (routeBlocks X).wl) (K := 𝐫𝐤) (r := r)
    (concTL X) (concHτ X) (𝐜𝐨𝐝𝐞) yP
  have hEPs : (CExpr.expandVars (𝐐).X (𝐰𝐬) (𝐃𝐩)).isSome := Option.isSome_iff_exists.mpr ⟨_, hEP⟩
  have hpub : ∀ (xl : ℕ × ℕ) (m₀ : ℕ), Kc.OffAt 0 xl.1 →
      (xl, m₀) ∈ turnLetters (𝐐).X (𝐰𝐬) (𝐜𝐮) plusTabTurns Kc.fillL 0 0 →
      ∃ (a'' : ℕ) (tP : DecoLetter) (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters) (φ : Equiv.Perm ℕ),
        (turnDataL (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬) (Kc.liftsL lifts') (𝐏𝐩)
          Kc.fillL 0)[m₀]? = some (.inl (a'', tP)) ∧
        (x₀, tP.2.1.1) ∈ varLetters Kc.fillL 0 0 ∧ tP.2.1.2 = 0 ∧
        LeafEntry (concTL X) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL 0 x₀ a ∧
        Follows φ (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐍𝐩)) (𝐏𝐩)
          (turnDataL (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬) (Kc.liftsL lifts') (𝐏𝐩)
            Kc.fillL 0) (𝐥𝐞𝐚𝐟𝐏) m₀) a a' ∧
        LeafEntry (concTL X) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL 0 xl a' := by
    intro xl m₀ hx hm
    rw [hKL] at hm ⊢
    obtain ⟨tP, a'', x₀, s, a, a', h1, h2, h3, h4, h5, h6⟩ :=
      publicCoord_end_concrete X H.concrete h (Kc.liftsL lifts') yP hm (hnc xl hx)
    exact ⟨a'', tP, x₀, a, a', _, h1, h2,
      label_snd_turnDataL (concTL X) (𝐐).X.letterOf (concTl X) (concReaders X)
        (fun y l => plusWord_hdual X 𝐑 𝐱 y l) (𝐭𝐮𝐫𝐧𝐬) (Kc.liftsL lifts') (𝐏𝐩)
        (fun p hp => letter_label_plusP0R (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r hp) (𝐃𝐩) h1, h4, h5, h6⟩
  have hstart : ∀ (x₀ : ℕ × ℕ) (v : ℕ) (a : Fin (plusTDatum X 𝐑 𝐱).letters), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
      LeafEntry (concTL X) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL 0 x₀ a →
      ∃ (x₁ : ℕ × ℕ) (a₁ : Fin (plusTDatum X 𝐑 𝐱).letters),
        (x₁, Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0 ∧
        LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR 0 x₁ a₁ ∧
        (plusTDatum X 𝐑 𝐱).letterSort a₁ = (plusTDatum X 𝐑 𝐱).letterSort a := by
    intro x₀ v a hv ha
    rw [hKL] at hv ha
    rw [hKR]
    rw [show Record.tws (𝐂𝐚) (𝐫𝐤) r = (𝐂𝐚).plusProgram r.program from rfl] at ha ⊢
    obtain ⟨-, -, b, hb⟩ := varKinds_of_varLetters (𝐃𝐩) 0 0 hv
    simp only [Nat.sub_zero] at hb
    have hkept := kit_some_mem_siteFrom_of_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
      (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward (fun l : ℕ => l = plusTrLabel X 𝐑) hcov hsQ hsP
      hEPs hv
    have hk' := kit_varKinds_privVarOf X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
      (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more hmore (fun l : ℕ => l = plusTrLabel X 𝐑) hwt
      hcov hsQ hsP hEP hkept hb
    obtain ⟨x₁, hx₁⟩ := exists_varLetters_of_kind (𝐞𝐯) 0 0 _ hk'
    rw [Nat.zero_add] at hx₁
    obtain ⟨a₁, ha₁⟩ := leafEntry_of_varLettersX (concTL X) (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) hx₁
    refine ⟨x₁, a₁, hx₁, ha₁, ?_⟩
    have e1 := leafEntry_varStart (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) b
      (𝐞𝐯) (Record.privVarOf (𝐬𝐫𝐜𝐬) v, 0) x₁ a₁ hx₁ ha₁
    have e2 := leafEntry_varStart (concTL X) (inPC (concTL X) (𝐐).X ((𝐂𝐚).plusProgram r.program))
      (outPC (concTL X) (𝐐).X ((𝐂𝐚).plusProgram r.program)) (𝐐).X ((𝐂𝐚).plusProgram r.program) b (𝐃𝐩) (v, 0) x₀ a hv ha
    have e3 := kit_varStart_privVarOf_varLetters X (concTL X) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) hσ (𝐫𝐤)
      (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more hmore (fun l : ℕ => l = plusTrLabel X 𝐑) hwt
      hcov hsQ hsP hEPs hv b 0
    have hout : outPC (concTL X) (𝐗) (𝐰𝐬𝐩) = outPC (concTL X) (𝐐).X ((𝐂𝐚).plusProgram r.program ++ more) := by
      rw [← hmore]
      exact outPC_congr _ (concTL X) rfl
    rw [show Record.tws (𝐂𝐚) (𝐫𝐤) r = (𝐂𝐚).plusProgram r.program from rfl] at e1
    have e3' : varStart (concTL X) (outPC (concTL X) (𝐐).X ((𝐂𝐚).plusProgram r.program ++ more)) b (𝐞𝐯)
        (Record.privVarOf (siteFrom (𝐐).X ((𝐂𝐚).plusProgram r.program) (fun l : ℕ => l = plusTrLabel X 𝐑)
          (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)))
          (𝐃𝐩) (𝐞𝐯)).1 v, 0) =
        varStart (concTL X) (outPC (concTL X) (𝐐).X ((𝐂𝐚).plusProgram r.program)) b (𝐃𝐩) (v, 0) := e3
    rw [e1, e2, hout, e3']
  have hfitR := length_nodeReadLetters_of_expands (concTL X) (X := 𝐗) (ws := 𝐰𝐬𝐩) (letterCup := 𝐜𝐮)
    (fun w => rfl) (readSlots_letterCupOf _ _) Kc.fillR (by rw [hKR]; exact Option.isSome_iff_exists.mpr ⟨_, hE⟩) 1
  have hTq := privTurnsIn_carriers (routeRail X) (𝐰𝐬𝐩) Kc.fillR Kc.fillR 0 0 (by rw [hKR]; exact hE) (fun e he => he)
  have hmate' : ∀ y, (concTL X).σ ((𝐗).letterOf (dualLetter y)) = ((concTL X).σ ((𝐗).letterOf y))⁻¹ :=
    fun y => plusWord_hmate X 𝐑 𝐱 y
  have hleaf : ∀ e ∈ leafInfo (outP := outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) 1 Kc.fillR 0, ∀ (i : ℕ)
      (b : Fin (plusTDatum X 𝐑 𝐱).letters), LeafTurn (R₀ := (𝐐).R) (𝐰𝐬𝐩) (𝐓𝐓) e.1 e.2.1 x' i →
      (nodeReadLetters (concTL X) (𝐗) (𝐰𝐬𝐩) e.2.2 e.2.1)[i]? = some b →
        LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 Kc.fillR 0 x' b := by
    rintro ⟨o, J, ρo⟩ he i b hlt hb
    have hlt' := hlt
    rcases hlt' with ⟨q, hq, -, -⟩ | ⟨q, hq, -, -⟩ | ⟨l, s, t, p, hq, -, hxp, -⟩
    · simp only at hq
      subst hq
      refine leafEntry_carrier_cup (concTL X) (𝐗) (𝐰𝐬𝐩) (𝐓𝐓) (fun e he => ?_) he hlt hb
      have he' : readCup (𝐗).letterOf (𝐜𝐮) (portWordAt (𝐰𝐬𝐩) q) = e := Option.some.inj he
      subst he'
      exact ⟨readsInRunAt_readCup (concTL X) _ _ (readSlots_letterCupOf _ _) _,
        readLetters_readCup _ (readSlots_letterCupOf _ _) _⟩
    · simp only at hq
      subst hq
      refine leafEntry_carrier_cap (concTL X) (𝐗) (𝐰𝐬𝐩) (𝐓𝐓) (fun e he => ?_) he hlt hb
      have he' : wordCapAt (𝐗).letterOf (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
          ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K))) (routeRail X) (portWordAt (𝐰𝐬𝐩) q) = e :=
        Option.some.inj he
      subst he'
      have hw := wordPerm_dualWord_append (T := concTL X) hmate' (portWordAt (𝐰𝐬𝐩) q)
      refine ⟨readsInRunAt_wordCapAt (concTL X) _ _ (readSlots_letterCapOf _ _) _ _ hw, ?_, hw⟩
      unfold wordCapAt
      split_ifs
      · refine ⟨0, ?_⟩
        rw [List.take_zero]
        exact readLetters_eq_nil_of_readSlots (readSlots_wordCap_of (readSlots_letterCapOf _ _) _)
      · refine ⟨((WordNode.dualWord (portWordAt (𝐰𝐬𝐩) q) ++ portWordAt (𝐰𝐬𝐩) q).map (𝐗).letterOf).length, ?_⟩
        exact (readLetters_readCap _ (readSlots_letterCapOf _ _) _).trans List.take_length.symm
    · simp only at hq hxp
      subst hq
      have hoR : Kc.OffAtR 0 o := by rw [hxp] at hx'; exact hx'
      have hlf : (o, CExpr.table l s t) ∈ leavesFrom Kc.fillR 0 := by
        rw [leavesFrom_eq_leafInfo (R₀ := (𝐐).R) (outP := outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) 1 Kc.fillR 0]
        exact List.mem_map_of_mem he
      have hlL := leavesFrom_ctxR Kc 0 0 o _ hoR hlf
      rw [hKL] at hlL
      obtain ⟨k, hk⟩ := exists_wordNode_of_table_leaf (𝐃𝐩) 0 0 hlL
      have hl : l = plusTrLabel X 𝐑 := hT _ hk l s t rfl
      subst hl
      refine leafEntry_carrier_table (concTL X) (𝐗) (𝐰𝐬𝐩) (𝐓𝐓) (fun e he => ?_) (fun p hp => ?_) he hlt hb
      · change plusEvalTableT X 𝐑 𝐱 (kitIslandTableI X (routeBlocks X) (routeBanks X)) (plusTrLabel X 𝐑)
          (portWordAt (𝐰𝐬𝐩) s) (portWordAt (𝐰𝐬𝐩) t) = some e at he
        rw [plusEvalTableT_tr] at he
        have h1 := plusTableT_readLetters X 𝐑 𝐱 _ _ _ he
        rw [if_pos rfl] at h1
        refine ⟨readsInRunAt_plusTableT X 𝐑 𝐱 (concTL X) he, 1, h1.trans ?_⟩
        obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X 𝐑 𝐱 he
        · obtain ⟨s', Y, -, hv, -⟩ := crossTable_shape X 𝐑 𝐱 hc
          rw [hv]
          rfl
        · unfold transTable at ht
          obtain ⟨Y, N, -, hv, -⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht
          rw [hv]
          rfl
      · have hp' : p = (0, 0) := by simpa [privTabTurns] using hp
        rw [hp']
  exact slotFollows_ctx_at (K := Kc) (X := (𝐐).X) (X' := 𝐗) (ws := 𝐰𝐬) (ws' := 𝐰𝐬𝐩) (lo := (𝐐).X.letterOf)
    (lo' := (𝐗).letterOf) (concHτ X).act (concHτ X).mul rfl hKL hKR hM htab (𝐕𝐪).length (𝐍𝐩) (𝐥𝐞𝐚𝐟𝐐) (𝐥𝐞𝐚𝐟𝐏)
    (if_pos rfl) hp0 (𝐏𝐪) (𝐏𝐩) (Record.privVarOf (𝐬𝐫𝐜𝐬)) hN hfL hfR hTp hpub hstart (plusLifts_mate X 𝐑 𝐱)
    (fun l y => plusLifts_dual X 𝐑 𝐱 l y) (plusTDatum_sort_dual X 𝐑 𝐱) hfitR _ hTq ((plusTD X 𝐑 𝐱).lo)
    hdm hx' hxm hcar hleaf hZ

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct.CompileProg in
/-- **`kit_slotFollows_offSite` at the data printed by the programs of the tuple** (Lemma 14.47; Lemma 14.37): the data of the turn slots read at the lifts of the route over the erased private decorated
program, the typed letter of every reference datum being the read letter at its turn coordinate
(`privSlotLetter_kit`). -/
theorem kit_slotFollows_offSite_printed {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (yP : List (Fin 𝐝))
    {e' : OExpr (𝐐).R.signature [] []} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬𝐩) (𝐞𝐯) = some (⟨[], [], e'⟩, ps'))
    (hY : ∀ e ∈ wordNodesFrom (𝐞𝐯) 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂𝐚).transLabel → coreStripL (𝐤) l = true → ∃ hh o q,
        Record.privStripSite (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) t))
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩)
    (hKR : Kc.fillR = 𝐞𝐯)
    {couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms →
      TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount} {carries : Fin (𝐐).R.signature.coupons → Bool}
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {y y' t t' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) (𝐰𝐬𝐩)
      (𝐜𝐮) (𝐜𝐮) tabF tabF' y y' t t' Kc 0 0 0 0 1 σ)
    (hS : ∀ (k o : ℕ) (N : CExpr (𝐐).R.signature), (k, o, N) ∈ wordNodesFrom (𝐞𝐯) 0 0 → Kc.OffAtR 0 o →
      ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (𝐃𝐩) 0 0 ∧
        Record.privSiteMap (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r (k, o, N) = some (k', Kc.offMapR 0 0 o, N))
    (hKt : CtxTags (Record.specNode r) (Record.SpecSiteK (𝐂𝐚) (𝐄) (𝐫𝐤)
      ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r) Kc
      (Record.pubTags (𝐂𝐚) (𝐫𝐤) r) (Record.privTags (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r))
    {Ctx : Type} (cb : BitEncoding Ctx)
    (exprDecoP : Program Ctx (CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram) cb
      (prodBitEncoding compressBits decoProgramBits))
    (turnsP : Program (Ctx × List (Fin 𝐝)) (List (ℕ × DecoSel (plusRD X 𝐑 𝐱) ℕ))
      (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝)))
      (listBitEncoding (prodBitEncoding NB (EvenProg.decoSelBits (R := plusRD X 𝐑 𝐱) NB))))
    (xc : Ctx) (ys : List (Fin 𝐝)) (hrun : exprDecoP.run xc = ((𝐞𝐯), 𝐏𝐪))
    (hturnsR : turnsP.run (xc, ys) = privTurns (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) (routeRail X) (plusTrLabel X 𝐑)
      (coreStripL (𝐤)) (coreLeafL (𝐤))
      (Record.privCopyBase (𝐂𝐚) (𝐄) (routeBlocks X).wl (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) (coreLeafL (𝐤))
        (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
      (privDecoPrefix (Record.privPlusDeco (𝐂𝐚) (routeBlocks X).wl (𝐫𝐤) (Record.privVarOf (𝐬𝐫𝐜𝐬)) r)
        (Record.privIsl (𝐂𝐚) (𝐄) (𝐫𝐤) r)).length (𝐞𝐯))
    {more : WordProgram} (hwsm : eraseDecorated (𝐏𝐪) = 𝐰𝐬𝐩 ++ more) (hc : (𝐞𝐯).PortsBelow (𝐰𝐬𝐩).length)
    {m : ℕ} {dl : ℕ × DecoLetter}
    (hdm : (turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪)
      (routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X) (eraseDecorated (𝐏𝐪)) (𝐞𝐯))
      (𝐏𝐪) (𝐞𝐯) 0)[m]? = some (.inl dl))
    {x' : ℕ × ℕ} (hx' : Kc.OffAtR 0 x'.1) (hxm : (x', m) ∈ turnLetters (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0)
    (hcar : CarrierAt (𝐗) (𝐰𝐬𝐩) (𝐜𝐮) Kc.fillR x') :
    dl.2.2.1.2 = 0 ∧
      (∃ (x₀ : ℕ × ℕ) (a a' : Fin (plusTDatum X 𝐑 𝐱).letters) (φ : Equiv.Perm ℕ),
        (x₀, dl.2.2.1.1) ∈ varLetters (𝐞𝐯) 0 0 ∧
        LeafEntry (concTL X) (inPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯) 0 x₀ a ∧
        Follows φ (turnValue (Equiv.Perm 𝐕) (plusTau X 𝐑 𝐱) (leafBase (𝐕𝐪).length) (𝐏𝐪) (turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X) (𝐭𝐮𝐫𝐧𝐬𝐪)
          (routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X) (eraseDecorated (𝐏𝐪)) (𝐞𝐯))
          (𝐏𝐪) (𝐞𝐯) 0) (𝐥𝐞𝐚𝐟𝐐) m) a a' ∧
        (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort ((plusTD X 𝐑 𝐱).lo dl.2.1)) ∧
      ∃ (u : ℕ) (x₁ : ℕ × ℕ), (x₁, u) ∈ varLetters (𝐃𝐩) 0 0 ∧ dl.2.2.1.1 = Record.privVarOf (𝐬𝐫𝐜𝐬) u := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hE₀ : CExpr.expandVars (𝐗) (eraseDecorated (exprDecoP.run xc).2) (exprDecoP.run xc).1 =
      some (⟨[], [], e'⟩, ps') := by
    rw [hrun]
    change CExpr.expandVars (𝐗) (eraseDecorated (𝐏𝐪)) (𝐞𝐯) = _
    rw [hwsm, expandVars_append (𝐗) (𝐰𝐬𝐩) more _ hc]
    exact hE
  have hdm₀ : (turnDataL (concTL X) (𝐗).letterOf (concTl X) (concReaders X)
      (renameMembers (· + (𝐏𝐪).length) (turnsP.run (xc, ys)))
      (routeSlotLifts (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (concTL X)
        (eraseDecorated (exprDecoP.run xc).2) (exprDecoP.run xc).1)
      (exprDecoP.run xc).2 (exprDecoP.run xc).1 0)[m]? = some (.inl dl) := by
    rw [hturnsR, hrun]
    exact hdm
  have hZ₀ := privSlotLetter_kit X cb exprDecoP Cp.tagPeriod hinv hplus hcl (routeBlocks X).wl
    (Record.privVarOf (𝐬𝐫𝐜𝐬)) rfl hY turnsP xc ys hrun hturnsR hE₀ (𝐏𝐪).length hdm₀
  have hZ : (nodeReadLetters (concTL X) (𝐗) (𝐰𝐬𝐩) 1 (𝐞𝐯))[m]? = some ((plusTD X 𝐑 𝐱).lo dl.2.1) := by
    rw [hrun] at hZ₀
    rw [← nodeReadLetters_append (concTL X) (𝐗) (𝐰𝐬𝐩) more 1 _ hc, ← hwsm]
    exact hZ₀
  exact kit_slotFollows_offSite X H h yP hE hY _ Kc hKL hKR hM hS hKt hdm hx' hxm hcar hZ

end KitOff

end SymPlGH.Paper.Section14Record

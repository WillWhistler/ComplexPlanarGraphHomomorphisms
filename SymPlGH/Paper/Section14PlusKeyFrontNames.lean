module

public import SymPlGH.Paper.Section14PlusCrossReadsLetter
public import SymPlGH.Paper.Section14PlusWrapRightNames
public import SymPlGH.Paper.Section14PlusWrapCrossBandExpand
public import SymPlGH.Paper.Section14PlusExpandAt
public import SymPlGH.Paper.Section14DiscLinkedBalance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐓𝐬" => turnLetters (𝐗) ws (𝐜𝐮) plusTabTurns c 0 0

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 5000000

local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))


local notation "𝐕" => WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c
  (List.ofFn (plusCodes ws hE z))

/-- The right wire lies beside the crossing and the inner disc. No restriction
on the tuple is needed to follow it. -/
theorem plusWrapCross_rightWire {r₀ : Record} (hws : ws = (𝐂).plusProgram r₀.program)
    (z : 𝒵)
    {p : List Step} {pW Y : Word} {chiF b : CExpr (𝐔).signature}
    (hp : compressedSub c p = some (.comp (.tensor ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW))
      ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y)))
      (.comp (.tensor chiF ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program (WordNode.dualWord Y))))
        (.tensor ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y))
          (.tensor b ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program (WordNode.dualWord Y))))))))
    (hl : (𝐂).Listed Y) (hld : (𝐂).Listed (WordNode.dualWord Y))
    {np nb : ℕ} {vd : List (Fin (𝐔).letters)}
    (hIp : ∀ t, (runTgt ws ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW)) t).length = np)
    (hinχ : inLen ws chiF = np + Y.length) (htχ : ∀ t, (runTgt ws chiF t).length = Y.length + nb)
    (hinb : inLen ws b = nb) (htb : ∀ t, (runTgt ws b t).length = vd.length)
    {fr : List ℕ}
    (hfr : FrontFeeds ws (FeedsTurn (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀) (inPC (𝐓𝐋𝐔) (𝐗) ws)
      (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws hE z))
      (fun w j => ∃ n, (𝐰𝐜)[n]? = some j ∧ (w, n) ∈ 𝐓𝐬))
      (.comp (.tensor ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW))
      ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y)))
      (.comp (.tensor chiF ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program (WordNode.dualWord Y))))
        (.tensor ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Y))
          (.tensor b ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program (WordNode.dualWord Y)))))))
      (compressedBase c p 0) fr)
    {u : ℕ} (hu : u < Y.length) :
    ∃ w, (𝐕) (compressedBase c p 0 + leafCount ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program pW))
      + 2 * u, 0) w 1 ∧ ∃ n, (𝐰𝐜)[n]? = some (fr.getD (Y.length + vd.length + (Y.length - 1 - u)) 0) ∧
        (w,n) ∈ 𝐓𝐬 := by
  subst hws
  obtain ⟨i, vb, l, hpos⟩ := posAtL_of_compressedSub (outPC (𝐓𝐋𝐔) (𝐗) ((𝐂).plusProgram r₀.program)) 1 hp
  have hact : ∀ t, (𝐀) t 1 = 1 := plusAct_unit X (routeTyping X) (concExtra X)
  have hb := hpos.wireBands (T := 𝐓𝐋𝐔) (code := textLabelCode (𝐃)) (act := 𝐀)
    (inProgram := inPC (𝐓𝐋𝐔) (𝐗) ((𝐂).plusProgram r₀.program)) (X := 𝐗) (ws := (𝐂).plusProgram r₀.program)
    (passes := plusPasses ((𝐂).plusProgram r₀.program)) (y := List.ofFn (plusCodes ((𝐂).plusProgram r₀.program) hE z))
  have hp1 : ∀ w ∈ Section14Composite.leafPorts (𝐂) r₀.program Y,
      (portWordAt ((𝐂).plusProgram r₀.program) w).length = 1 := by
    intro w hw
    simp only [Section14Composite.leafPorts, List.mem_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    simp [portWordAt, PlusCatalogue.word_leafAddr (concreteCat X) r₀.program a (hl a ha)]
  have hlenY : (Section14Composite.leafPorts (𝐂) r₀.program Y).length = Y.length := by
    simp [Section14Composite.leafPorts]
  have hldY := length_idPorts_leafPorts (𝐂) r₀.program hld
  have hlY := length_idPorts_leafPorts (𝐂) r₀.program hl
  have hdl : (WordNode.dualWord Y).length = Y.length := by simp [WordNode.dualWord]
  -- the right end of the letter
  have hR := hb.crossWrap_right (𝐂) r₀.program ((𝐂).plusProgram r₀.program) hact hp1 (hIp _)
    (by rw [hlenY]; exact hinχ) (fun t => by rw [hlenY]; exact htχ t) (rotPos_idFree _ _ _) (rotPos_ends _ _ _)
    (by rw [← length_runSrc _ _ 0, (hldY 0).1, hdl, hlenY])
    (by rw [← length_runSrc _ _ 0, (hlY 0).1, hlenY]) (fun t => by rw [(hlY t).2, hlenY]) hinb htb
    (rotPos_idFree _ _ _) (rotPos_ends _ _ _) (by rw [← length_runSrc _ _ 0, (hldY 0).1, hdl, hlenY]) hfr
    (by rw [hlenY]; exact hu)
  rw [hlenY] at hR
  exact hR

local notation "𝐊𝐫" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐖𝐬" => (concreteCat X).plusProgram r₀.program
/-- The turn coordinates of the closed text of the flattened term of `Δ`. -/
local notation "𝐰𝐜𝐃" => wordCoords ((concreteCat X).plusProgram r₀.program) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ((concreteCat X).plusProgram r₀.program))
  (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) (Record.program r₀))))
/-- The letters carrying the turn coordinates of the closed text of the flattened term of `Δ`. -/
local notation "𝐓𝐬𝐃" => turnLetters (𝐗) ((concreteCat X).plusProgram r₀.program) (𝐜𝐮) plusTabTurns
  (flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) (Record.program r₀)))) 0 0
/-- The compressed text of the flattened term of `Δ`. -/
local notation "𝐜𝐑" => flatten (concreteCat X) r₀.program (Δ.term (plusKinds (concreteCat X) (Record.program r₀)))

variable {r₀ : Record}

set_option maxHeartbeats 16000000 in
/-- The cup of each letter carries the same hidden name as the corresponding
right front variable. The port may be nonempty. -/
theorem plusWrapCross_rightNames_on {Δ : 𝔻} {t : ClosedTextOn X (𝐖𝐬) (𝐜𝐑)}
    {dimE : ℕ → ℕ} (h : PieceHyps (𝐂) r₀.program dimE) (leaf : 𝔻 → Bool) (hv : Δ.Valid (𝐊𝐫 r₀))
    (hfront : Δ.front (𝐊𝐫 r₀) = []) (hden : PartsDen (𝐂) r₀.program (Δ.term (𝐊𝐫 r₀)))
    (hp : PlusPairings (𝐂) r₀.program Δ)
    (hone : PlusOneStart X (𝐖𝐬) (𝐜𝐑))
    (hlink : PlusTurnsLinkedOn X r₀ (𝐖𝐬) (𝐜𝐑))
    {port Xs : Word} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝔻} {p : List Step} (hm : (Disc.wrap port Xs chi da, p) ∈ discPrunedFamily leaf Δ)
    (hold : ∀ a ∈ Xs, a.1 ∈ (𝐂).oldNames)
    {up vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature up vd} {pd : List ℕ}
    (hb : CExpr.expandVars (𝐗) (𝐖𝐬) (flatten (𝐂) r₀.program (da.term (𝐊𝐫 r₀))) = some (⟨up, vd, ed⟩, pd))
    {i : ℕ} (hi : i < Xs.length) :
    ∃ mD, ∃ hmD : mD < (𝐰𝐜𝐃).length,
      ((compressedBase (𝐜𝐑) p 0 + leafCount ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program port)) + 2 * i, 0), mD) ∈ 𝐓𝐬𝐃 ∧
      ∀ z : t.Tuple,
        (plusKeyFrontVars X r₀ t.E leaf Δ p).getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0 ∈ 𝐰𝐜𝐃 ∧
        plusHidOn X r₀ t z
          ((plusKeyFrontVars X r₀ t.E leaf Δ p).getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0) =
        plusHidOn X r₀ t z ((𝐰𝐜𝐃)[mD]) := by
  have hsub : (Δ.term (𝐊𝐫 r₀)).sub p = some ((Disc.wrap port Xs chi da).term (𝐊𝐫 r₀)) :=
    (Section14Composite.Disc.family_sub (𝐊𝐫 r₀) Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)).1
  have hcs : compressedSub (𝐜𝐑) p =
      some (flatten (𝐂) r₀.program ((Disc.wrap port Xs chi da).term (𝐊𝐫 r₀))) :=
    compressedSub_flatten hsub
  have hdk := partsDen_at_sub hden hsub
  have hpl : (𝐂).Listed (Xs ++ WordNode.dualWord Xs) :=
    (hdk.1 ((𝐊𝐫 r₀).cup Xs) (by simp [Disc.term, Term.parts])).2.2
  have hlist : (𝐂).Listed Xs := fun a ha => hpl a (List.mem_append_left _ ha)
  have hld : (𝐂).Listed (WordNode.dualWord Xs) := fun a ha => hpl a (List.mem_append_right _ ha)
  have hY : ∀ a ∈ Xs, a ∈ (𝐂).letters ∧ dualLetter a ∈ (𝐂).letters := by
    intro a ha
    refine ⟨hlist a ha, hld _ ?_⟩
    simp only [WordNode.dualWord, List.mem_reverse, List.mem_map]
    exact ⟨a,ha,rfl⟩
  have hvk := (Section14Composite.Disc.family_sub (𝐊𝐫 r₀) Δ hv _
    (mem_family_of_mem_discPruned leaf Δ _ hm)).2
  obtain ⟨e, ps, he⟩ := expandVars_at_disc h hdk hvk
  obtain ⟨wP, wP', Cw, up', vd', eP, cupE, chiE, ed', pd', _, hD, ⟨pP,hP⟩, _, ⟨pχ,hχ⟩, _⟩ :=
    plusCross_expand X (routeTyping X) (concExtra X) (𝐂) r₀.program port Xs chi hY da he
  have hTP := typed_lengths (X := 𝐗) _ 0 ⟨eP, pP, hP⟩
  have hTχ (o' : ℕ) := typed_lengths (X := 𝐗) _ o' ⟨chiE, pχ, hχ⟩
  have hTd (o' : ℕ) := typed_lengths (X := 𝐗) _ o' ⟨ed', pd', hD⟩
  have hvd : vd'.length = vd.length := congrArg (fun y => y.1.2.1.length) (Option.some.inj (hD.symm.trans hb))
  have hlb : (bandLeftW (𝐥𝐨) Xs).length = Xs.length := by simp [bandLeftW]
  have hne : Xs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcsC : compressedSub (𝐜𝐑) (p ++ [Step.compL, Step.tens_r]) =
      some ((𝐂).cupPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program Xs)) := by
    rw [compressedSub_append_bind, hcs]
    simp only [Option.bind_some, Disc.term, flatten, compressedSub]
    rfl
  have hbase : compressedBase (𝐜𝐑) (p ++ [Step.compL, Step.tens_r]) 0 = compressedBase (𝐜𝐑) p 0 + leafCount ((𝐂).idPorts r₀.program (Section14Composite.leafPorts (𝐂) r₀.program port)) := by
    rw [compressedBase_append_of _ _ _ 0 _ hcs]
    simp only [Disc.term, flatten, compressedBase]
  -- the turn of the cup letter
  have hexp := plus_cupPorts_expand X (routeTyping X) (concExtra X) (𝐂) r₀.program Xs hne hlist
  obtain ⟨w1, -⟩ := plusCupPorts_wordCoords X r₀.program Xs hne hlist _ _ hexp i hi
  have g1 := compressedSub_wordCoord hcsC t.hE w1
  have u1 := compressedSub_turnLetter hcsC
    (fun tb o => (plusCupPorts_turnLetters X r₀.program Xs hne hlist i hi tb o).1) 0 0
  simp only [Nat.zero_add] at u1
  obtain ⟨hm1, -⟩ := List.getElem?_eq_some_iff.mp g1
  -- the cup letter is linked to a variable
  have hnc := plusCupPorts_not_colourTurnC X hlist hcsC hi (hold _ (List.getElem_mem hi))
  have u1' := hbase ▸ u1
  have hnc' := hbase ▸ hnc
  obtain ⟨a0, v0, s0, hv0, hs0⟩ := plusTurn_chain_of_linked X t hlink u1' hnc'
  have hpass := concTablesPassC (X := X) (Option.isSome_iff_exists.mpr ⟨_, t.hE⟩)
  refine ⟨_, hm1, u1', ?_⟩
  -- the right end
  intro z
  have hfr := plusKeyFrontVars_feeds_on X r₀ t z h leaf hv hfront hden hp rfl hm
  dsimp only at hfr
  simp only [Disc.term, dualStr_eq] at hcs hfr
  obtain ⟨w, ⟨s1, hs1, ht1⟩, n, hn, hts⟩ := plusWrapCross_rightWire X (hE := t.hE) (r₀ := r₀) rfl z
    hcs hlist hld (np := wP'.length) (nb := up'.length) (vd := vd)
    (fun t' => by rw [(length_runSrc_runTgt_offset _ t' 0).2]; exact hTP.2)
    ((length_runSrc _ _ 0).symm.trans ((hTχ 0).1.trans (by rw [List.length_append, hlb])))
    (fun t' => by rw [(hTχ t').2, List.length_append, hlb])
    ((length_runSrc _ _ 0).symm.trans (hTd 0).1) (fun t' => (hTd t').2.trans hvd)
    hfr hi
  obtain ⟨hnl, fn⟩ := List.getElem?_eq_some_iff.mp hn
  have eF := plusHiddenName_move (hE := t.hE) hpass hone z hm1 hnl hv0 hs0 u1' hts hs1
  have eF' := eq_of_move_one eF ht1
  exact ⟨fn ▸ List.getElem_mem hnl, (congrArg (plusHidOn X r₀ t z) fn.symm).trans (Fin.ext eF')⟩

end SymPlGH.Paper.Section14Record

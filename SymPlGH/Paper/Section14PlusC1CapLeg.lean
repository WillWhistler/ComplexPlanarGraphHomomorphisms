module

public import SymPlGH.Paper.Section14PlusC1CapOrigin
public import SymPlGH.Paper.Section14PlusC1CapRootKeys
public import SymPlGH.Paper.Section14PlusC1CapData
public import SymPlGH.Paper.Section14PlusC1CapComp
public import SymPlGH.Paper.Section14PlusC1CapFoldCost
public import SymPlGH.Paper.Section14PlusCapAddress

/-!
# The letter of `T` carrying a leg of an entry of Rule 1, as a program (Lemma 14.36, Lemma 14.47)

Every leg of an entry of Rule 1 is a reader of the part of a pairing of the disc of the root with seams, at a prefix of
the position of the entry: the origin of its index of the front (`frontVarsAt_legOrigin_pair`) is the reader `i` of
the pairing at the level `c`. The program `capLegP` prints at `((k, x), m)` the letter of `T` of the reader: it reads
the origin (`legOriginP`), the row of the part of that pairing from the rows of the root (`capRootKP`, `capKeyAtKP`),
and the letter of the cap of a closing or of the nested caps of a rotation at the reader (`c1CapAddressP`). At every leg
of every entry the letter printed is a letter of a cap of `T` off the colour, carrying a turn of `T` that witnesses the
coordinate of the leg (`capLegP_result`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB TB)
open SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (wordLens takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
/-- The words of the expansion at an input `((k, x), m)`. -/
local notation "𝐥𝐈" => (legFvRootLensP X H).comp (legFvRootInP X)
/-- The tokens of the symbolic disc of the root at an input `((k, x), m)`. -/
local notation "𝐭𝐈" => (legFvRootToksP X H).comp (legFvRootInP X)
/-- The numbers of the readers of the pairings on the position of the entry. -/
local notation "𝐜𝐋" => capLenP (𝐥𝐈) (𝐭𝐈) (legFvRootPathP X)

variable (keysP : Program (Input D) KeyList (InputBits D) geomKeysBits)

/-- The origin of the leg at an input `((k, x), m)`. -/
def capLegOriginP : Program (𝐉 × ℕ) (Bool × ℕ × ℕ) (prodBitEncoding 𝐈𝐁 NB) legOB :=
  legOriginP (𝐥𝐈) (𝐜𝐋) (𝐭𝐈) (legFvRootPathP X) (legFvRootIdxP X)

/-- The level of the pairing of the origin. -/
def capLegLevelP : Program (𝐉 × ℕ) ℕ (prodBitEncoding 𝐈𝐁 NB) NB :=
  (projectFirst NB NB).comp ((projectSecond BB _).comp (capLegOriginP X H))

/-- The reader of the origin. -/
def capLegReaderP : Program (𝐉 × ℕ) ℕ (prodBitEncoding 𝐈𝐁 NB) NB :=
  (projectSecond NB NB).comp ((projectSecond BB _).comp (capLegOriginP X H))

/-- The path of the part of the pairing of the origin. -/
def capLegPathP : Program (𝐉 × ℕ) (List Step) (prodBitEncoding 𝐈𝐁 NB) stepsBits :=
  appP (takeP (capLegLevelP X H) (legFvRootPathP X)) (constant _ stepsBits pairPartSteps)

/-- The key of the row of the part of the pairing of the origin. -/
def capLegKeyP : Program (𝐉 × ℕ) (List Step × OccKey) (prodBitEncoding 𝐈𝐁 NB) keyB :=
  capKeyAtKP (keysP.comp (legFvRootInP X)) (capLegPathP X H)

/-- Half the number of the readers of the pairing of the origin. -/
def capLegHalfP : Program (𝐉 × ℕ) ℕ (prodBitEncoding 𝐈𝐁 NB) NB :=
  (projectFirst NB NB).comp (naturalDivMod.comp (((𝐜𝐋).comp ((Program.identity _).fanout (capLegLevelP X H))).fanout
    (constant _ NB 2)))

/-- **The letter of `T` of a leg**, as a program on `((k, x), m)`, from the keys `keysP` of the rows of the root. -/
def capLegKP : Program (𝐉 × ℕ) (ℕ × ℕ) (prodBitEncoding 𝐈𝐁 NB) (prodBitEncoding NB NB) :=
  c1CapAddressP (𝐥𝐈) (capKeyGroupP (capLegKeyP X H keysP)) (capKeyPortsP (capLegKeyP X H keysP))
    (capKeyLeafP (capLegKeyP X H keysP)) (capLegHalfP X H) (capLegReaderP X H)

/-- The kinds of the terms over the program of a record. -/
local notation "𝐊𝐤" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The datum letters of the duals of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐋" => plusRunList' X H.concrete (plusSeamCands X)
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))

set_option maxHeartbeats 8000000 in
/-- **At every leg of an entry of Rule 1 the letter printed is a letter of a cap of `T` carrying a turn that witnesses
the coordinate of the leg** (Lemma 14.36, Lemma 14.47), where the keys `keysP` are the rows of the disc of the root. -/
theorem capLegKP_result
    (hkeys : ∀ {x r root}, (H.concrete.pieces.run x).outcome = some (r, root) →
      keysP.run x = (Record.capRows 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) r.rootNode 0).1.map capEncR)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tT : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hΔ : tD.Δ = plusSeamRootDisc X (Cp := Cp) r)
    (Z : plusTextTupleOf tT.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {t : ℕ} (ht : t < (𝐋 x).length) {pt : Word} {lam : Option (Term Letter 𝐀)} {b : Body Letter 𝐀}
    (hδ : ((𝐋 x)[t]'ht).1 = .local pt lam b) :
    ∀ m ∈ c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]],
      C1CapResult X H.concrete x tT tD Z
        (Record.letterMapD' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X)
          (Record.c1Ext 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X)) (extMapAll rotateM closeM detachedM)
          (flatten 𝐂 r.program (tD.Δ.term (plusKinds 𝐂 r.program))))
        ((capLegKP X H keysP).run (((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x), m))
        ((plusKeyFrontVars X r tD.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) ((𝐋 x)[t]'ht).2.1).getD m 0) := by
  intro m hm
  set y : 𝐉 × ℕ := (((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x), m) with hy
  set p := ((𝐋 x)[t]'ht).2.1 with hpdef
  -- the disc of the root
  have hΔ' := plusRunDisc'_at_run X H h
  rw [← plusSeamRootDisc_eq X H h] at hΔ'
  obtain ⟨hP, hv, hf0, hpd, hpp, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hroot : tD.IsRoot' (plusSeamCands X) root := by rw [PlusDiscText.IsRoot', hΔ]; exact hΔ'
  have hE := tD.hE
  rw [hΔ] at hE
  have hfit := plusCapFits X r hP hv hpd hpp hE
  obtain ⟨Δs, hDR, htoks, hlens⟩ := legFvRootData_spec X H h tD hroot
  rw [hΔ] at hDR
  have hin : (legFvRootInP X).run y = x := rfl
  have hpath : (legFvRootPathP X).run y = p := rfl
  -- the entry and its leg
  have hmem := plusListKey_mem_seam X H.concrete x ht
  rw [← plusSeamRootDisc_eq X H h] at hmem
  have hml0 := c1LegPosE_lt_front_local (concreteCat X) r.program _ hδ m hm
  have hlen := legFvRoot_length X H h hE hmem
  have hml : m < (frontVarsAt (plusRunLeaf X) (plusCapV 𝐂 r.program (𝐡𝐝) tD.E)
      (plusSeamRootDisc X (Cp := Cp) r) p).length := by
    unfold plusKeyFrontVars at hlen; rw [hlen]; exact hml0
  have hcap : ∀ q δ', (δ', q) ∈ (plusSeamRootDisc X (Cp := Cp) r).family → LegIsPair δ' → q <+: p →
      (𝐜𝐋).run (y, q.length) = (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q δ').length ∧
        ∀ i < (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q δ').length,
          (capVP (𝐥𝐈) (𝐭𝐈) (legFvRootPathP X)).run ((y, q.length), i) =
            (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q δ').getD i 0 := by
    intro q δ' hq hpair hpre
    obtain ⟨dd, Lw, Y, Rw, a, rfl⟩ := hpair
    have hq' : (Disc.pairing dd Lw Y Rw a, q) ∈ tD.Δ.family := by rw [hΔ]; exact hq
    exact coRootCap_spec X (legFvRootToksP X H) (legFvRootLensP X H) (legFvRootInP X) (legFvRootPathP X) (𝐡𝐝)
      y tD (by rw [hΔ]; exact hDR) htoks hlens hq' (by rw [hpath]; exact hpre)
  obtain ⟨i, q, δ', ho, hfam, hpair, hpre, hcv⟩ := frontVarsAt_legOrigin_pair (plusRunLeaf X) 𝐂 r.program
    (plusCapV 𝐂 r.program (𝐡𝐝) tD.E) Δs (plusSeamRootDisc X (Cp := Cp) r) hDR hfit
    (by rw [dFrontLen_length (𝐊𝐤 r), hf0]; rfl) hmem (fun c => (𝐜𝐋).run (y, c))
    (fun c i => (capVP (𝐥𝐈) (𝐭𝐈) (legFvRootPathP X)).run ((y, c), i)) hcap m hml
  have horig : (capLegOriginP X H).run y = (true, q.length, i) := by
    rw [capLegOriginP, legOriginP_run]
    simp only [Program.comp_run, hin, htoks, hlens, hpath]
    rw [show (legFvRootIdxP X).run y = m from rfl, ho]
    rfl
  have hlev : (capLegLevelP X H).run y = q.length := by
    simp [capLegLevelP, Program.comp_run, horig]
  have hrd : (capLegReaderP X H).run y = i := by
    simp [capLegReaderP, Program.comp_run, horig]
  have hQ : (capLegPathP X H).run y = q ++ pairPartSteps := by
    simp only [capLegPathP, appP_run, takeP_run, hlev, hpath, constant_run]
    rw [← List.prefix_iff_eq_take.mp hpre]
  -- the rows of the root
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
  have hshape := H.concrete.pieces.outcome_tgtShape h
  have hcloseW : ∀ (i a n p : ℕ), r.exprs[i]? = some (ENode.close a n p) → p < r.program.length :=
    fun _ _ _ _ he => hF.covered _ (List.mem_of_getElem? he)
  have hdisc : (Record.partsAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) 𝐊 r r.rootNode).disc =
      some (plusSeamRootDisc X (Cp := Cp) r) := by
    rw [← Record.discAt'_eq, hF.rootEq]; exact hΔ'
  have hw := c1_wrapNode_root H h
  obtain ⟨dd, Lw, Y, Rw, pp, rfl⟩ := hpair
  have hPC := PCap.of_family _ hfam
  obtain ⟨c0, hc0, hcQ0⟩ := (Record.capRows_complete 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) hshape
    r.rootNode 0).1 _ hdisc _ _ hPC
  obtain ⟨c, hc, hcQ, hkey⟩ := capKeyAt_enc _ _ ⟨c0, hc0, hcQ0⟩
  have hkrun : capDecK ((capLegKeyP X H keysP).run y) = c := by
    rw [capLegKeyP, capKeyAtKP_run, hQ, Program.comp_run, hin, hkeys h]
    exact hkey
  obtain ⟨pp', hS, hcov, hT⟩ := (Record.capRows_sound 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) hcloseW
    hshape hF.value.typed hinv.exprLinear r.rootNode 0 hw).1 _ hdisc c hc
  have hppe : pp' = pp := by
    have h1 := PCap.sub (K := 𝐊𝐤 r) hS
    have h2 := PCap.sub (K := 𝐊𝐤 r) hPC
    rw [hcQ, h2] at h1
    simpa using h1.symm
  rw [hppe] at hcov hT
  -- the pairing in the written-out disc
  have hfam' : (Disc.pairing dd Lw Y Rw pp, q) ∈ tD.Δ.family := by rw [hΔ]; exact hfam
  have hpc : compressedSub (flatten 𝐂 r.program (tD.Δ.term (plusKinds 𝐂 r.program))) q =
      some (flatten 𝐂 r.program ((Disc.pairing dd Lw Y Rw pp).term (plusKinds 𝐂 r.program))) :=
    compressedSub_flatten (Disc.family_sub_term (K := plusKinds 𝐂 r.program) tD.Δ _ hfam')
  obtain ⟨hL, -, hsh⟩ := hpp _ hfam dd Lw Y Rw pp rfl
  have hcv' : (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q (Disc.pairing dd Lw Y Rw pp))[i]? =
      some ((plusKeyFrontVars X r tD.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) p).getD m 0) := hcv
  obtain ⟨hfl, hfg, hfn⟩ := capKeyFields_run (capLegKeyP X H keysP) y
  rw [hkrun] at hfl hfg hfn
  have hn : (capLegHalfP X H).run y = (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q (Disc.pairing dd Lw Y Rw pp)).length / 2 := by
    simp only [capLegHalfP, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
      naturalDivMod_run, projectFirst_run, hlev]
    rw [(hcap q _ hfam ⟨dd, Lw, Y, Rw, pp, rfl⟩ hpre).1]
  have hrun := c1CapAddressP_run 𝐂 r.program (𝐥𝐈) (capKeyGroupP (capLegKeyP X H keysP))
    (capKeyPortsP (capLegKeyP X H keysP)) (capKeyLeafP (capLegKeyP X H keysP)) (capLegHalfP X H)
    (capLegReaderP X H) y (by simp only [Program.comp_run, hin, hlens])
  rw [← capLegKP] at hrun
  rw [hrun, hn, hrd, hfl]
  have hQc : c.1 = q ++ [Step.compR, Step.tens_r, Step.tens_l] := hcQ
  cases hg : (capKeyGroupP (capLegKeyP X H keysP)).run y
  · -- a closing
    have h22 := hfn hg
    simp only [Bool.false_eq_true, ite_false]
    unfold CapCov at hcov
    unfold CapT at hT
    rw [h22] at hcov hT
    obtain ⟨w, hwq, hent⟩ := hcov
    obtain ⟨p', hp', hexpr, hleaf⟩ := hT
    rw [hwq] at hexpr
    obtain ⟨rfl⟩ := (CExpr.cap.inj hexpr)
    have hnn : (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q (Disc.pairing dd Lw Y Rw pp)).length / 2 =
        (portWordAt (runWs X Cp r) (𝐂.flatAddr r.program p', true)).length := by
      rw [show (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q (Disc.pairing dd Lw Y Rw pp)).length =
        2 * (portWordAt (runWs X Cp r) (𝐂.flatAddr r.program p', true)).length from
          c1Cap_close_length (concreteCat X) r.program _ hwq]
      omega
    rw [hnn]
    refine c1Cap_close_lookup X H h tT tD Z rotateM closeM detachedM hpc hL hwq ?_ hcv' ?_
    · intro j hj
      obtain ⟨e, he, hep, hek⟩ := hent j hj
      exact ⟨e, he, hep.trans hQc, hek⟩
    · intro j hj
      refine ⟨(portWordAt (runWs X Cp r) (𝐂.flatAddr r.program p', true))[j], hleaf, 𝐂.flatAddr_lt _ p' hp',
        List.getElem?_eq_getElem hj, ?_⟩
      have hold := (PlusCatalogue.portOK_flatAddr hF.oldWords p' hp' true).2 _ (List.getElem_mem hj)
      exact plusCatalogue_isColour_old X (routeBlocks X) (routeBanks X) hold _
  · -- nested caps
    have h22 := hfg hg
    simp only [ite_true]
    unfold CapCov at hcov
    unfold CapT at hT
    rw [h22] at hcov hT
    obtain ⟨hq, hent⟩ := hcov
    obtain ⟨c₁, hps, hall, hsits⟩ := hT
    have hY := pws_listedW 𝐂 r.program hF.wordsListed ((capKeyPortsP (capLegKeyP X H keysP)).run y)
    have hlenV : (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q (Disc.pairing dd Lw Y Rw pp)).length / 2 =
        (𝐂.pws r.program ((capKeyPortsP (capLegKeyP X H keysP)).run y)).length := by
      rw [show (plusCapV 𝐂 r.program (𝐡𝐝) tD.E q (Disc.pairing dd Lw Y Rw pp)).length =
        2 * (𝐂.pws r.program ((capKeyPortsP (capLegKeyP X H keysP)).run y)).length from
          (congrArg List.length ((c1Cap_replace_rot (concreteCat X) r.program _ hsh hq hY).trans
            (c1Cap_plusCapV_eq_rot (concreteCat X) r.program _ rfl hq hY))).trans
            (by rw [List.length_map]; exact length_rotCoords _ _ _ _)]
      omega
    rw [hlenV]
    refine c1Cap_group_lookup X H h tT tD Z rotateM closeM detachedM hpc hL hsh hq ?_ hcv' ?_
    · intro z j hz
      obtain ⟨e, he, hep, hek⟩ := hent z j hz
      exact ⟨e, he, hep.trans hQc, hek⟩
    · intro m' j qp a hcapm ha
      refine ⟨hsits.2.1 _ hcapm, ?_⟩
      rw [hps] at hcapm
      obtain ⟨hw', hok⟩ := c1Cap_ports_bound 𝐂 r.program hF.oldWords hall (c1Cap_mem_capPorts 𝐂 r.program _ hcapm)
      exact ⟨hw', plusCatalogue_isColour_old X (routeBlocks X) (routeBanks X) (hok.2 a (List.mem_of_getElem? ha)) a.2⟩

set_option maxHeartbeats 4000000 in
/-- **The keys of the rows of the disc of the root are a program on the inputs** (Lemma 14.36): at every outcome of
the run, the program prints the rows of the parts of the pairings of the disc with seams of the root, as keys. -/
theorem capRootKeys_exists :
    ∃ keysP : Program (Input D) KeyList (InputBits D) geomKeysBits,
      ∀ {x r root}, (H.concrete.pieces.run x).outcome = some (r, root) →
        keysP.run x = (Record.capRows 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) r.rootNode 0).1.map capEncR := by
  obtain ⟨tp, hdata⟩ := cupData_outcome X H.concrete H.mapCosts
  have hdata' := capData_outcome X H.concrete H.mapCosts
  obtain ⟨Cc, ec, hfit⟩ := capFold_fits 𝐂
    (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X H.concrete) (𝐊.arity + 1) 5)
    (keyBodyAtP (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete) tp))
    (keyTracesAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyChoiceAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyRotItemsP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (rotPathP 𝐂𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
      (discLegCP_run X) (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete))
    (cupCloseP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (keyRotMapItemsP (plusRecP X H.concrete) (discLegsP X H.concrete)) 𝐂𝐏 (plusRecP X H.concrete)
  refine ⟨capRootKP 𝐂 (plusRecP X H.concrete)
    (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X H.concrete) (𝐊.arity + 1) 5)
    (keyBodyAtP (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete) tp))
    (keyTracesAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyChoiceAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyRotItemsP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (rotPathP 𝐂𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
      (discLegCP_run X) (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete))
    (cupCloseP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (keyRotMapItemsP (plusRecP X H.concrete) (discLegsP X H.concrete)) 𝐂𝐏 Cc ec, ?_⟩
  intro x r root h
  obtain ⟨hcl, -, -, -, hinv, -, -, -, hlt, -⟩ := H.concrete.pieces.outcome_spec h
  have hn := below_nodup_outcome X Cp.tagPeriod hinv hcl
  have hd := hdata x r root h
  have hd' := hdata' x r root h
  have hsh := H.concrete.pieces.outcome_tgtShape h
  have hw := c1_wrapNode_root H h
  have hF := runRecordFacts H h
  have hr := plusRecP_run X H.concrete h
  subst hr
  exact capRootKP_run 𝐂 𝐊 (Record.discLeg 𝐂 𝐊 ((plusRecP X H.concrete).run x)) (plusSeamCands X)
    (plusRecP X H.concrete) _ _ _ _ _ _ _ _ _ _ _ 𝐂𝐏 x Cc ec hinv hsh
    (fun _ _ _ _ he => hF.covered _ (List.mem_of_getElem? he)) hF.value.typed hinv.exprLinear hd hd' hlt hw
    (hfit 𝐊 x hinv hn)

set_option maxHeartbeats 4000000 in
/-- **The letter of `T` carrying a leg of an entry of Rule 1 is a program** (Lemma 14.36, Lemma 14.47): at every leg
of every entry of Rule 1 of the list at the root with seams, the letter printed at `((k, x), m)` is a letter of a cap of
`T` off the colour, carrying a turn of `T` that witnesses the coordinate of the leg. -/
theorem capLegP_exists :
    ∃ capLegP : Program (𝐉 × ℕ) (ℕ × ℕ) (prodBitEncoding 𝐈𝐁 NB) (prodBitEncoding NB NB),
      ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
        (tT : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (_hΔ : tD.Δ = plusSeamRootDisc X (Cp := Cp) r)
        (Z : plusTextTupleOf tT.hE → Prop) (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
        {t : ℕ} (ht : t < (𝐋 x).length) {pt : Word} {lam : Option (Term Letter 𝐀)} {b : Body Letter 𝐀}
        (_hδ : ((𝐋 x)[t]'ht).1 = .local pt lam b),
        ∀ m ∈ c1LegPosE (arrBodyItems 𝐂 r.program (plusX X (routeTyping X) (concExtra X)).letterOf b) [[]],
          C1CapResult X H.concrete x tT tD Z
            (Record.letterMapD' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X)
              (Record.c1Ext 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X)) (extMapAll rotateM closeM detachedM)
              (flatten 𝐂 r.program (tD.Δ.term (plusKinds 𝐂 r.program))))
            (capLegP.run (((t, plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋 x)[t]'ht)), x), m))
            ((plusKeyFrontVars X r tD.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r)
              ((𝐋 x)[t]'ht).2.1).getD m 0) := by
  obtain ⟨keysP, hkeys⟩ := capRootKeys_exists X H
  refine ⟨capLegKP X H keysP, ?_⟩
  intro x r root h tT tD hΔ Z rotateM closeM detachedM t ht pt lam b hδ
  exact capLegKP_result X H keysP hkeys h tT tD hΔ Z rotateM closeM detachedM ht hδ

end SymPlGH.Paper.Section14Record

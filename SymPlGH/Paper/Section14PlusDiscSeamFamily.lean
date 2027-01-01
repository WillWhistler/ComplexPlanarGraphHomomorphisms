module

public import SymPlGH.Paper.Section14PlusDiscRunRoots
public import SymPlGH.Paper.Section14PlusDiscFamilyBankRow
public import SymPlGH.Paper.Section14PlusDiscFamilySeamConcrete
public import SymPlGH.Paper.Section14PlusDiscLiftKeys
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamPorts
public import SymPlGH.Paper.Section14PlusNarrowRun
public import SymPlGH.Paper.Section14PlusDiscFamilyStartRotFacts

/-!
# The family of the disc with seams of the root: indices, local tensors and short strings (Lemma 14.36)

At every outcome of the run: the uniform list of the entries at the root with seams (`plusRunEntriesH'_exists`); the
positions of the family of the disc with seams of the root and the index of a row of the list at the root with seams in
that family, as programs (`plusFamilyRowPS_exists`); the local tensor in the port of every disc (C1) of that family, as
one program (`discLamCS_exists`); and the short strings and narrow expansions of those local tensors
(`plusEntry_shortStringsS`, `plusEntry_narrowS`), from those facts at any valid disc whose parts have their shapes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod



open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

variable (S : Section14Concrete X Cp)

variable (S : Section14Concrete X Cp)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

/-! The index in the family of any root. -/

section Index

variable (dsc : Input D → 𝐃𝐱)

/-- Index in the unpruned family of the root `dsc`, with the root first and no station copies. -/
def plusFamilyIndexG (x : Input D) (pos : List Step) : ℕ :=
  ((dsc x).family.map Prod.snd).idxOf pos

theorem plusFamilyIndexG_get {x : Input D} {δ : 𝐃𝐱} {pos : List Step} (h : (δ, pos) ∈ (dsc x).family) :
    (dsc x).family[plusFamilyIndexG X dsc x pos]? = some (δ, pos) := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have hn := nodup_discPrunedFamily (fun _ => false) (dsc x)
  rw [discPrunedFamily_nopr] at hn
  have ht := hn.idxOf_getElem i (by simpa)
  rw [List.getElem_map, e] at ht
  unfold plusFamilyIndexG
  change ((dsc x).family.map Prod.snd).idxOf pos = i at ht
  rw [ht, List.getElem?_eq_getElem hi, e]

theorem plusFamilyIndexG_row {x : Input D} {δ : 𝐃𝐱} {pos : List Step} {ω : 𝐎}
    (h : (δ, pos, ω) ∈ plusRunListG X S dsc x) :
    (dsc x).family[plusFamilyIndexG X dsc x pos]? = some (δ, pos) :=
  plusFamilyIndexG_get X dsc (mem_family_of_mem_discPruned _ _ _ (mem_plusDiscList.mp h).1)

end Index

/-! The disc with seams of the root at the outcomes of the run. -/

local notation "𝐬𝐜" => plusSeamCands X

set_option maxHeartbeats 1000000 in
/-- **Every disc with seams of the root is valid** at every outcome. -/
theorem discAt'_valid_run {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ : 𝐃𝐱}
    (hΔ : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r root = some Δ) : Δ.Valid (plusKinds 𝐂 r.program) := by
  have hΔ₀ := plusRunDisc_at X H h
  obtain ⟨hH, -, hlt, -⟩ := p2_run_facts H h hΔ₀
  exact discAt'_valid hH.value hH.noColour (plusSeamWiresExist X r.program) hlt hΔ

/-- **The disc with seams of the root exists** at every outcome. -/
theorem rootDisc'_run : RootDisc' X H.concrete 𝐬𝐜 := by
  intro x r root h
  obtain ⟨Δ', hΔ', -⟩ := discAt'_root_closed H h
  rw [hΔ']
  rfl

theorem plusRunDisc'_at_run {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r root = some (plusRunDisc' X H.concrete 𝐬𝐜 x) :=
  plusRunDisc'_at X H.concrete 𝐬𝐜 (rootDisc'_run X H) h

/-- **The uniform list of the entries at the root with seams**, on every input. -/
theorem plusRunEntriesH'_exists :
    ∃ p : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))),
      ∀ x, p.run x = (plusRunList' X H.concrete 𝐬𝐜 x).map (plusRunEntry' X H.concrete 𝐬𝐜 x) :=
  plusRunEntries'_exists X H.concrete 𝐬𝐜
    (discStationEntriesH_seams X H (fun _ _ _ h _ hΔ => discAt'_valid_run X H h hΔ) (plusPortBound X + 1)
      (fun _ _ _ h _ hΔ e he => discEntryPort_le' H _ h hΔ e he))
    (rootDisc'_run X H)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- **All positions of the family of the disc with seams of the root**, in family order, as a program. -/
theorem plusFamilyPositionsS_exists :
    ∃ p : Program (Input D) (List (List Step)) (InputBits D) (listBitEncoding stepsBits),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        p.run x = (plusRunDisc' X H.concrete 𝐬𝐜 x).family.map Prod.snd := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X H.concrete 𝐬𝐜 H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  let ep := entriesGP toksP (plusDiscWsP X H.concrete) (constant PB BB true) (plusPortBound X + 1) (constant _ _ [])
  let pos : Program (DiscEntry 𝐏) (List Step) (discEntryBits _) stepsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  refine ⟨(reverseFramedList _).comp ((mapFramedList pos).comp ep), ?_⟩
  intro x r root h
  have hΔ := plusRunDisc'_at_run X H h
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X H.concrete 𝐬𝐜 h hΔ
  have he := entriesGP_run 𝐂 r.program (fun _ => true) toksP (plusDiscWsP X H.concrete) (constant PB BB true)
    (plusPortBound X + 1) (constant _ _ []) (fun _ => constant_run _ _ _ _) x hDR (htoks x r root h Δs hΔs)
    (plusDiscWsP_run X H.concrete h) (fun e he => discEntryPort_le' H _ h hΔ e he)
  have hl : (readCapLeaf (A := SymPlGH.Paper.Section14Composite.Piece 𝐏) (fun _ : Letter => true = true)) =
      (fun _ => false) := by
    funext d
    cases d <;> simp [readCapLeaf]
  rw [Program.comp_run, Program.comp_run, mapFramedList_run, he, hl, discPrunedFamily_nopr, List.map_map,
    List.map_reverse, reverseFramedList_run, List.reverse_reverse]
  rfl

/-- **The index in the family of the disc with seams of the root**, as a program of the input and the position. -/
theorem plusFamilyIndexPS_exists :
    ∃ p : Program (Input D × List Step) ℕ (prodBitEncoding (InputBits D) stepsBits) NB,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ pos, p.run (x, pos) = plusFamilyIndexG X (plusRunDisc' X H.concrete 𝐬𝐜) x pos := by
  obtain ⟨p, hp⟩ := plusFamilyPositionsS_exists X H
  refine ⟨(firstIndexFramedList stepsBits).comp
    ((projectSecond _ _).fanout (p.comp (projectFirst _ _))), ?_⟩
  intro x r root h pos
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, hp x r root h]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The index of a row of the list at the root with seams in the family of the disc with seams of the root**, as a
program of the input and the row. -/
theorem plusFamilyRowPS_exists :
    ∃ p : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList' X H.concrete 𝐬𝐜 x).length),
        (plusRunDisc' X H.concrete 𝐬𝐜 x).family[p.run (x, t)]? =
          some ((plusRunList' X H.concrete 𝐬𝐜 x)[t].1, (plusRunList' X H.concrete 𝐬𝐜 x)[t].2.1) := by
  obtain ⟨idx, hi⟩ := plusFamilyIndexPS_exists X H
  obtain ⟨ep, he⟩ := plusRunEntriesH'_exists X H
  let fst := projectFirst (InputBits D) NB
  let pos : Program (DiscEntry 𝐏 × (𝐎)) (List Step) (prodBitEncoding (discEntryBits _) (finTypeBits _)) stepsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
  refine ⟨idx.comp (fst.fanout (getDP (projectSecond _ _) (((mapFramedList pos).comp ep).comp fst) [])), ?_⟩
  intro x r root h t ht
  simp only [Program.comp_run, Program.fanout_run, fst, projectFirst_run, projectSecond_run,
    getDP_run, mapFramedList_run, he, hi x r root h, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
  exact plusFamilyIndexG_row X H.concrete (plusRunDisc' X H.concrete 𝐬𝐜) (List.getElem_mem ht)

/-! The local tensors in the ports of the family of the disc with seams of the root. -/

set_option maxHeartbeats 8000000 in
/-- **Short words and narrow expansions of the local tensor in the port of a disc (C1) of the family of a valid disc
whose parts have their shapes**: when its expansion has words of length at most `N`, its ports spell short listed
words, its expansion has words of length at most `plusBndN N` at every node, and its strings of identities and the
targets of its parts other than local tensors have at most `N` letters. -/
theorem plusEntry_narrow_at (r : Record) (N : ℕ) {Δ : 𝐃𝐱} (hv : Δ.Valid (plusKinds 𝐂 r.program))
    (hshape : Section14Composite.AtomShapes 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ))
    {t : ℕ} {δ : 𝐃𝐱} {pos : List Step} (hfam : Δ.family[t]? = some (δ, pos))
    {p : Word} {l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)}
    {b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)} (hδ : δ = .local p (some l) b)
    {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ)
    (hexp : CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
      some (⟨u, w, eΛ⟩, pΛ)) (hu : u.length ≤ N) (hw : w.length ≤ N) :
    ((∀ q ∈ cPorts (flatten 𝐂 r.program l),
        (spellCode (catLs 𝐂) (plusBndM X N) (portWordAt (𝐂.plusProgram r.program) q)).isSome) ∧
      Narrow (plusBndN X N) eΛ) ∧
    ((∀ v ∈ l.idents, v.length ≤ N) ∧ (∀ a ∈ l.parts, a.kind ≠ .local → a.tgt.length ≤ N)) := by
  obtain ⟨hsub, hδv⟩ := Disc.family_sub (plusKinds 𝐂 r.program) Δ hv (δ, pos) (List.mem_of_getElem? hfam)
  subst hδ
  obtain ⟨-, hin, -⟩ := hδv
  have hL : 𝐂.WordsListed r.program := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hpart : ∀ a ∈ l.parts, a ∈ (Disc.term (plusKinds 𝐂 r.program) Δ).parts := fun a ha =>
    Term.sub_parts _ _ _ hsub a (by simp [Disc.term, Term.parts, ha])
  have hatoms : ∀ a ∈ l.parts, (a.kind = .local → LocalShape 𝐂 r.program a) ∧ 𝐂.Listed a.tgt := by
    intro a ha
    have hm := hpart a ha
    rw [← parts_atomsAt (Cat := 𝐂) (ws := r.program) _ 0] at hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1, -, -, h4⟩ := hshape.1 q hq
    exact ⟨fun hk => (h1 hk).2.2.2, h4⟩
  have hids : ∀ v ∈ l.idents, 𝐂.Listed v := fun v hv' =>
    hshape.2 v (Term.sub_idents _ _ _ hsub v (by simp [Disc.term, Term.idents, hv']))
  obtain ⟨hlu, hlw⟩ := expand_len (𝐂.plusProgram r.program) (plusX X 𝐑 𝐞𝐱) (flatten 𝐂 r.program l) hexp
  have hM4 : 4 ≤ plusBndM X N := by unfold plusBndM; omega
  have hMc : couponBound (plusDataAt X 𝐑 𝐞𝐱) ≤ plusBndM X N := by unfold plusBndM; omega
  have hb1 : (cxLen (𝐂.plusProgram r.program) (flatten 𝐂 r.program l)).1 + 2 ≤ plusBndM X N := by
    have h := hu; rw [hlu] at h; unfold plusBndM; exact (Nat.add_le_add_right h 2).trans (by omega)
  have hb2 : (cxLen (𝐂.plusProgram r.program) (flatten 𝐂 r.program l)).2 + 2 ≤ plusBndM X N := by
    have h := hw; rw [hlw] at h; unfold plusBndM; exact (Nat.add_le_add_right h 2).trans (by omega)
  have hbnd := cBnd_inPort hM4 hMc l hin hatoms hids hb1 hb2
  have hcn := cNarrow_of_cBnd r.program hL (B := plusBndM X N) (N := plusBndN X N) (by omega)
    (by unfold plusBndN; omega) le_rfl _ hbnd
  have htab : ∀ l u v, l ≠ plusTrLabel X 𝐑 → (plusX X 𝐑 𝐞𝐱).table l u v = none := fun l u v hl => by
    show plusTableT X 𝐑 𝐞𝐱 l u v = none
    simp [plusTableT, hl]
  have htg : ∀ a ∈ l.parts, 𝐂.Listed a.tgt := fun a ha => (hatoms a ha).2
  obtain ⟨h1, h2⟩ := inPort_short X l hin htg hids
  exact ⟨⟨cNarrow_ports _ hcn, narrow_of_cNarrow (catLs 𝐂) (plusBndM X N) (plusTrLabel X 𝐑) (plusX X 𝐑 𝐞𝐱) htab
    (𝐂.plusProgram r.program) (plusBndN X N) (by unfold plusBndN; omega) _ _ _ hexp hcn⟩,
    fun v hv => (h1 v hv).trans (hlu ▸ hu), fun a ha hk => (h2 a ha hk).trans (hlw ▸ hw)⟩

set_option maxHeartbeats 8000000 in
/-- **The disc with seams of the root of an outcome is valid and its parts have their shapes.** -/
theorem discAt'_valid_shapes {x : Input D} {r : Record} {root : ℕ} (hout : (S.pieces.run x).outcome = some (r, root))
    {Δ' : 𝐃𝐱} (hΔ' : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r root = some Δ') :
    Δ'.Valid (plusKinds 𝐂 r.program) ∧ Section14Composite.AtomShapes 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ') := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, hroot, hlt, -, -⟩ := S.pieces.outcome_spec hout
  have hkit := kit_tableValueHyps X (detachedReads X) Cp.tagPeriod S.pieces.scalars
  have hV : ValueHyps 𝐂 (routeTable X (routeTyping X)).alphabet.dim 𝐊 (routeBlocks X).wl S.pieces.scalars
      (Record.discLeg 𝐂 𝐊 r) r :=
    ⟨hkit.1, hkit.2.1 r.program, legsRead_stdLegS _ _, hinv.backward, hinv.exprsBelow, hinv.typed, hinv.exprTyped,
      fun e he t w hE => by
        rw [hkit.2.2 w]
        exact kit_detachedSpells X (detachedReads X) Cp.tagPeriod hplus.covered e he t w hE,
      S.pieces.outcome_rotSides hout⟩
  have hnc : NoColourLegs 𝐂 𝐊 r := noColourLegs_of (hkit.2.1 r.program) hkit.1.dims.wl
    (fun s => (routeStrand_names X (routeTyping X) s).2) hinv.typed
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hΔ, himp⟩ := discAt'_starts_shapes (Cat := 𝐂) (K := 𝐊) (r := r) 𝐬𝐜 hS hΔ'
  have hL : 𝐂.WordsListed r.program := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hF := atomShapes_root 𝐂 𝐊 r hL hV.back hV.below (fun t w m hm hs => by
      have e := (hV.laws.detached r.program t w).1
      rw [hs] at e
      cases e
      exact hV.spells _ hm t w rfl) root
  exact ⟨discAt'_valid hV hnc hS hroot' hΔ', (himp ⟨hF.1.1 Δ hΔ, hF.2.1 Δ hΔ⟩).2⟩

set_option maxHeartbeats 8000000 in
/-- **Short words in the local tensors of the discs with seams at the outcome of the run** (the seam form of
`plusEntry_narrow`). -/
theorem plusEntry_narrowS (N : ℕ) :
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r root = some Δ →
        ∀ (t : ℕ) (δ : 𝐃𝐱) (pos : List Step), Δ.family[t]? = some (δ, pos) →
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            δ = .local p (some l) b →
            ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
              CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                (∀ q ∈ cPorts (flatten 𝐂 r.program l),
                  (spellCode (catLs 𝐂) (plusBndM X N) (portWordAt (𝐂.plusProgram r.program) q)).isSome) ∧
                Narrow (plusBndN X N) eΛ := by
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw
  obtain ⟨hv, hsh⟩ := discAt'_valid_shapes X S hout hΔ
  exact (plusEntry_narrow_at X r N hv hsh hfam hδ eΛ pΛ hexp hu hw).1

set_option maxHeartbeats 8000000 in
/-- **The strings of the local tensors in the ports of the discs with seams are short** at the outcome of the run
(the seam form of `plusEntry_shortStrings`). -/
theorem plusEntry_shortStringsS (N : ℕ) :
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r root = some Δ →
        ∀ (t : ℕ) (δ : 𝐃𝐱) (pos : List Step), Δ.family[t]? = some (δ, pos) →
          ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏))
            (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
            δ = .local p (some l) b →
            ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
              CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                (∀ v ∈ l.idents, v.length ≤ N) ∧ (∀ a ∈ l.parts, a.kind ≠ .local → a.tgt.length ≤ N) := by
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw
  obtain ⟨hv, hsh⟩ := discAt'_valid_shapes X S hout hΔ
  exact (plusEntry_narrow_at X r N hv hsh hfam hδ eΛ pΛ hexp hu hw).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 480000 in
/-- **The compressed local tensor in the port of every disc (C1) of the family of the disc with seams of the root, as
one program** at the discs whose expansions have strings of length at most `N` (Lemma 14.36). -/
theorem discLamCS_exists (hmc : S.pieces.MapCosts)
    (tree : Program (SIn (plusDataAt X 𝐑 𝐞𝐱)) (Option (TD (plusDataAt X 𝐑 𝐞𝐱) × ℕ)) (sinBits _) (detEvalB _))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) (c : SDiscCtx) (m : Letter),
      c.Sound 𝐂 → Backward c.1.program → (𝐊.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree 𝐂 c.1.program (discLegCOf (Cp := Cp) X c.1) i (𝐂.side m) t 2 c.2.2.1).map
          fun v => (tdOf 𝐂 c.1.program v.1, v.2))
    (N : ℕ) :
    ∃ lamC : Program (Input D × ℕ) (CExpr (plusDataAt X 𝐑 𝐞𝐱).R.signature) (prodBitEncoding (InputBits D) NB) compressBits,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r root = some Δ →
          ∀ (t : ℕ) (δ : 𝐃𝐱) (pos : List Step), Δ.family[t]? = some (δ, pos) →
            ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏))
              (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)),
              δ = .local p (some l) b →
              ∀ {u w : List (Fin (plusDataAt X 𝐑 𝐞𝐱).R.letters)} (eΛ : OExpr (plusDataAt X 𝐑 𝐞𝐱).R.signature u w)
                (pΛ : List ℕ),
                CExpr.expandVars (plusDataAt X 𝐑 𝐞𝐱).X (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                  some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                  lamC.run (x, t) = flatten 𝐂 r.program l := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X S 𝐬𝐜 hmc tree htree
  refine ⟨lamGP (toksP.comp (projectFirst _ _)) (projectSecond _ _)
    ((windowsProgram N).comp ((plusDiscWsP X S).comp (projectFirst _ _)))
    ((𝐂𝐏).flatLen.comp ((programP (plusRecP X S)).comp (projectFirst _ _))) N 𝐂.letters, ?_⟩
  intro x r root h Δ hΔ t δ pos hfam p l bb hδ u w eΛ pΛ hexp hu hw
  obtain ⟨hi, hp⟩ := plusEntry_shortStringsS X S N x r root h Δ hΔ t δ pos hfam p l bb hδ eΛ pΛ hexp hu hw
  subst hδ
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X S 𝐬𝐜 h hΔ
  have hr := plusRecP_run X S h
  exact lamGP_run 𝐂 r.program (toksP.comp (projectFirst _ _)) (projectSecond _ _)
    ((windowsProgram N).comp ((plusDiscWsP X S).comp (projectFirst _ _)))
    ((𝐂𝐏).flatLen.comp ((programP (plusRecP X S)).comp (projectFirst _ _))) N (x, t) hDR
    (by rw [Program.comp_run, projectFirst_run]; exact htoks x r root h Δs hΔs)
    (by rw [Program.comp_run, Program.comp_run, projectFirst_run, plusDiscWsP_run X S h, windowsProgram_run])
    (by rw [Program.comp_run, Program.comp_run, projectFirst_run, programP_run, hr, (𝐂𝐏).flatLen_run]; rfl)
    (by rw [projectSecond_run]) hfam hi hp

end SymPlGH.Paper.Section14Record

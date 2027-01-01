module

public import SymPlGH.Paper.Section14PlusWrapFamilyHw
public import SymPlGH.Paper.Section14PlusBandSlotsInputRouteDom
public import SymPlGH.Paper.Section14PlusWrapBandInnerFrontOn
public import SymPlGH.Paper.Section14PlusWrapBandHwFill
public import SymPlGH.Paper.Section14PlusC1EntryFacts
public import SymPlGH.Paper.Section14PlusC1SeamSide
public import SymPlGH.Paper.Section14PlusWrapLettersDec
public import SymPlGH.Paper.Section14PlusWrapCrossFamilyHw
public import SymPlGH.Paper.Section14PlusWrapCrossNilSlots
public import SymPlGH.Paper.Section14PlusWrapCrossPortsBelow
public import SymPlGH.Paper.Section14PlusDiscFamilyStartRotFacts
public import SymPlGH.Paper.Section14DiscP2Run
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsDt

/-!
# The slots of a crossing wrap by the empty string at the entries of the fold (Lemma 14.51 with no letter)

With the front numbers `plusSeamFrZ` (the numbers at the front variables of the keys in the disc with seams of the
root), at an entry of the list of the disc of the root with seams whose disc is a crossing wrap `.wrap p [] χ da` with
the crossings of a crossing wrap (`PlusCrossChiShape`, whose ports are nodes of the program), the slots
`CrossNilSlotsOn` hold at every tuple of the disc of the root naming the labels with its codes in the route domain
(`crossNilSlots_at_rd`), so the facts `PlusWrapCrossNilSlotsAt` of the entry hold (`plusWrapCrossNilSlotsAt_seam`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (isA isB : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) Bool
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) SymPlGH.Record.Direct.CompileProg.BB)
  (c1KeyP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D) (PlusPairKey X)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D)) (pairKeyB X))

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

/-- The discs of the keys. -/
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
/-- The (plusRunStations' X H.concrete (plusSeamCands X)) of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks


variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ (plusRestP X ep)
  (Option (PlusDiscKey X)) (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) r'
  (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length)).extendLab
  (fun x => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x)

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X H.concrete words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X H.concrete) plusPosNameP (plusPosBP X H.concrete)
  (plusOffRP X H.concrete) (plusOffDP X H.concrete) (plusLeafNamesDP X H.concrete Cp₀ finite hcoupon)
  (plusDtH X H.concrete Cp₀ finite hcoupon words x₀ (plusRestP X ep) hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X))) (fun x => (plusDiscList ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x)).length) hKp hM h12 (hidR X (plusHidR X x₀)) (fun x => (plusNkP X ep isA c1KeyP).run x))

/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


variable [NeZero r']
  (Sh : DiscShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count)
  (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ →
      ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable (s₁ : Fin 𝐝)


/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X H.concrete Sh 𝐄𝐆 chooseP out

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X H.concrete words (plusGateDiscVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X H.concrete words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The disc of the node `root` of a record with the seams. -/
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i
/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x


/-- The kinds of the terms over the program of a record. -/
local notation "𝐊𝐤" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))


set_option maxHeartbeats 64000000 in
/-- **The slots of a crossing wrap by the empty string at the data of the root read at a disc text of the outcome.** -/
theorem crossNilSlots_at_rd {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {tT : PlusClosedText X Cp r} (ρ : PlusRootRead X r tT)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (hρ : ρ = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊𝐤 r)))))
    (hfold : ∀ a ∈ k.1.front (𝐊𝐤 r), a.1 ∈ (concreteCat X).oldNames)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃𝐱} (hk : k.1 = .wrap p [] chi da)
    (hfrA : ∀ (k' : PlusDiscKey X) z, frZ r tD.toOn k' z =
      plusFrontVarNumsOn X r tD.toOn (plusHidOn X r tD.toOn) (plusKeyFrontVars X r tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z)
    {zD : ρ.tD.Tuple} (hdom : PlusRouteDomAt (runWs X Cp r) ρ.tD.hE zD) :
    CrossNilSlotsOn X (plusHidOn X) frZ (r₀ := r) ρ.tD k p chi da zD := by
  subst hρ
  obtain ⟨dimE, hP, hv, -, hd, -, -, -⟩ := plusDiscText_root_facts X H h tD hroot
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ₀, hd₀, hf⟩ := discAt'_starts_shapes (concreteCat X) (recordKit X Cp.tagPeriod) r (plusSeamCands X) hS hroot
  have hTF : TermFacts (concreteCat X) r.program (Disc.term (𝐊𝐤 r) tD.Δ) := hf (p2_run_shapes H h hd₀)
  have hk' := termFacts_family (concreteCat X) r.program _ hTF _ (mem_family_of_mem_plusDiscList hkl)
  rw [hk] at hk'
  have hq := crossChiPortsBelow_of_startBlocks X r.program (termFacts_wrap_inv hk').2.2.1.1
  exact crossNilSlotsOn_of X frZ tD.toOn rfl hP hv hd rfl hkl hfold hk hq hdom hfrA

/-- **A fact on the tuples of the closed text of an input with an outcome** holds at every tuple when it holds at every
tuple of its closed text. -/
theorem plusTextNamedOf_of_outcome
    (G : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop) {x : Input D} {r₀ : Record}
    {root₀ : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r₀, root₀))
    (hG : ∀ r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ z, G r t z) :
    ∀ z, plusTextNamedOf X G (plusFoldText X H.concrete x) z := by
  have key : ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), plusFoldText X H.concrete x = o →
      ∀ z, plusTextNamedOf X G o z := by
    rintro (_ | ⟨r, t⟩) ho z
    · rw [plusOutcome_of_text_none X H.concrete ho] at h
      cases h
    · exact hG r t ho z
  exact key _ rfl

set_option maxHeartbeats 64000000 in
/-- **The facts `PlusWrapCrossNilSlotsAt` of an entry of a crossing wrap by the empty string** (the fact `hnil` of the
fold at the crossing wraps by the empty string, Lemma 14.51 with no letter): at an entry `t` of the list of the disc of
the root with seams of an input with an outcome whose disc is a crossing wrap `.wrap p [] χ da` (its ports are nodes
of the program, `crossChiPortsBelow_of_startBlocks`), with the front numbers `plusSeamFrZ`, the slots hold at
every tuple. -/
theorem plusWrapCrossNilSlotsAt_seam {x : Input D} {r₀ : Record} {root₀ : ℕ}
    (h₀ : (H.concrete.pieces.run x).outcome = some (r₀, root₀)) {t : ℕ} (ht : t < (𝐋' x).length) {p : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap p [] chi da)
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    PlusWrapCrossNilSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) p chi da z := by
  unfold PlusWrapCrossNilSlotsAt
  refine plusTextNamedOf_of_outcome X H _ h₀ (fun r tT hx₀ zT => ?_) z
  intro ℓT hlab zD hzD hdD
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hx₀
  have hr : r₀ = r := (Prod.mk.inj (Option.some.inj (h₀.symm.trans h))).1
  subst hr
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hmem : ∀ k ∈ 𝐋' x,
      k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (tD.Δ.term (𝐊𝐤 r₀)))) := by
    intro k hk'
    unfold plusRunList' at hk'
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hk'
  have hfold := (plusSeamListKey_facts X H h (List.getElem_mem ht)).2.2.2
  have hfrA : ∀ (k' : PlusDiscKey X) z', plusSeamFrZ X (Cp := Cp) r₀ tD.toOn k' z' =
      plusFrontVarNumsOn X r₀ tD.toOn (plusHidOn X r₀ tD.toOn) (plusKeyFrontVars X r₀ tD.toOn.E (𝐋𝐟) tD.Δ k'.2.1) z' :=
    fun k' z' => plusSeamFrZ_at_root X H h hroot tD.toOn k' z'
  exact crossNilSlots_at_rd X H (plusSeamFrZ X (Cp := Cp)) s₁ h (rd x r₀ tT) tD hroot hrd
    (hmem _ (List.getElem_mem ht)) hfold hk hfrA hdD

end SymPlGH.Paper.Section14Record

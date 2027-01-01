module

public import SymPlGH.Paper.Section14PlusWrapFamilyHw
public import SymPlGH.Paper.Section14PlusWrapCrossFamilyHw
public import SymPlGH.Paper.Section14PlusWrapCrossNilFold
public import SymPlGH.Paper.Section14PlusWrapCrossNilTop
public import SymPlGH.Paper.Section14PlusKeyTopAt

/-!
# Lemma 14.36 at the table of `D⁺`: the value and the top label at the entries of crossing wraps by the empty string

At an entry of the list of the disc of the root with seams whose disc is a crossing wrap `.wrap p [] χ d` by the empty
string (Lemma 14.51 with no letter; Rule 2 of the proof of Lemma 14.36), at every tuple of the domain the top label of
the entry is that of the entry of the wrapped disc at the position followed by `wrapSteps` and the station of the entry,
and its value is a nonzero multiple of the value there (`plusWrapCrossNil_hval`).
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


/-! ## (14.wrap) at the crossing wraps of the disc of the root with seams -/

/-- The key top label at an entry of the list (the form of the top parts of the fold of Lemma 14.36). -/
local notation "𝐊𝐓" => fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x
  ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)

set_option maxHeartbeats 4000000 in
/-- **The closed text, the labels and the values and top labels at a tuple naming labels**, as
`plusWrapText_of_names`, with the top labels read off the same closed text and labels. -/
theorem plusWrapText_of_names₂ {κ Vf : Type} [Zero Vf]
    (G : (r : Record) → (t : PlusClosedText X Cp r) → plusTextTupleOf t.hE → Prop)
    (Gv : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Vf)
    (Gp : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → 𝐏)
    (x : Input D) {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} {ℓ : PlusTextLabels X (plusFoldText X H.concrete x)}
    (hz : plusFoldDom X H.concrete words x z) (hn : plusFoldNames X H.concrete x z = some ℓ)
    (hG : plusTextNamedOf X G (plusFoldText X H.concrete x) z) :
    ∃ (r : Record) (t : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, t⟩ ∧
      ∃ (zT : plusTextTupleOf t.hE) (ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT ∧
        plusLab (runWs X Cp r) t.hE zT = some ℓT ∧ G r t zT ∧
        (∀ k, plusTextValOf X Gv (plusFoldText X H.concrete x) k ℓ = Gv r t k ℓT) ∧
        ∀ k, plusTextPermOf X Gp (plusFoldText X H.concrete x) k ℓ = Gp r t k ℓT := by
  have key : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝)
      (ℓ : PlusTextLabels X o), plusTextDom X words o z → plusTextNames X o z = some ℓ →
      plusTextNamedOf X G o z →
      ∃ (r : Record) (t : PlusClosedText X Cp r), o = some ⟨r, t⟩ ∧
        ∃ (zT : plusTextTupleOf t.hE) (ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
          plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT ∧
          plusLab (runWs X Cp r) t.hE zT = some ℓT ∧ G r t zT ∧ (∀ k, plusTextValOf X Gv o k ℓ = Gv r t k ℓT) ∧
          ∀ k, plusTextPermOf X Gp o k ℓ = Gp r t k ℓT := by
    rintro (_ | ⟨r, t⟩) z ℓ hz hn hG
    · simp [plusTextNames] at hn
    · exact ⟨r, t, rfl, z, ℓ, hz, hn, hG, fun _ => rfl, fun _ => rfl⟩
  exact key _ z ℓ hz hn hG

set_option maxHeartbeats 16000000 in
/-- **The top label at the key of a crossing wrap by the empty string of the disc of the root with seams** (Lemma 14.51
with no letter): the top label at the key of the wrapped disc at the same lift and station, the gate carrying the label
`1`. -/
theorem plusRootDisc'_crossNil_top {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ' : 𝐃𝐱} (hΔ' : 𝐝𝐀 r root = some Δ')
    (t : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList Δ' (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ'.term (𝐊 r)))))
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝐃𝐱}
    (hk : k.1 = .wrap p [] chi da) (hshape : PlusCrossChiShape (concreteCat X) r.program p chi [])
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab (𝐰𝐬 r) t.hE z = some ℓ)
    (hdom : PlusRouteDomAt (𝐰𝐬 r) t.hE z) :
    (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t k (words := words)).top ℓ =
      (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X) r t
        (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2) (words := words)).top ℓ := by
  obtain ⟨hpc, hv, hfront, hdΔ, -, hsafe, -, -⟩ := plusRootDisc'_facts X H h hΔ'
  have hex := plusRootDisc'_keyData X H h hΔ' (words := words) (fun k' => frZ r t k' z) dfl t hkl
  have hfk : ∀ a ∈ k.1.front (𝐊 r), a.1 ∈ (concreteCat X).oldNames :=
    front_of_mem_readCapPlus (𝐊 r) _ (fun _ h => h) hv hsafe (by rw [hfront]; simp) hkl
  exact plusKeyDiscSumOn_crossNil_top_rd X (plusHidOn X) frZ dfl (words := words) rfl hpc hv hdΔ t.hE
    hkl hfk hex hk hshape hdom hz

set_option maxHeartbeats 16000000 in
/-- **The top label at the key of a crossing wrap by the empty string, at data of the root read through the keys of the
disc of the root with seams**: `plusRootDisc'_crossNil_top` at the closed text of the data. -/
theorem plusRootRead_crossNil_top {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {tT : PlusClosedText X Cp r} (ρ : PlusRootRead X r tT)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' (plusSeamCands X) root)
    (hρ : ρ = plusRootReadRun X (plusSeamCands X)
      (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
      (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root tT tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
      (fun _ _ => textLabelCode 𝐓𝐃 1))
    {k : PlusDiscKey X}
    (hkl : k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))))
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝐃𝐱}
    (hk : k.1 = .wrap p [] chi da) (hshape : PlusCrossChiShape (concreteCat X) r.program p chi [])
    {zD : ρ.tD.Tuple} {ℓ : PlusTextLabOn ρ.tD} (hz : plusLab (runWs X Cp r) ρ.tD.hE zD = some ℓ)
    (hdom : PlusRouteDomAt (runWs X Cp r) ρ.tD.hE zD) :
    plusRootTopOn X frZ dfl r ρ.tD k ℓ (words := words) =
      plusRootTopOn X frZ dfl r ρ.tD (da, k.2.1 ++ wrapSteps, k.2.2.1, k.2.2.2) ℓ (words := words) := by
  subst hρ
  exact plusRootDisc'_crossNil_top X H words frZ dfl h hroot tD.toOn hkl hk hshape hz hdom

set_option maxHeartbeats 16000000 in
/-- **The slots of a crossing wrap by the empty string with the gate fixing the wrapped disc, at the tuples of the
disc of the root** naming the labels of a tuple of the domain read through the keys with their codes in the route
domain, as a condition on the entry: `CrossNilFixSlotsOn`. -/
def PlusWrapCrossNilTopSlotsAt (x : Input D) (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))) (da : 𝐃𝐱) :
    (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop :=
  plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
    plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
    plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
    PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
    CrossNilFixSlotsOn X (plusHidOn X) frZ (r₀ := r) (rd x r tT).tD k p chi da zD) (plusFoldText X H.concrete x)

set_option maxHeartbeats 16000000 in
/-- **The value and the top label at an entry of a crossing wrap by the empty string** (Lemma 14.51 with no letter;
Rule 2 of the fold of Lemma 14.36): at an entry `t` whose disc is a crossing wrap `.wrap p [] χ da`, the station of the
entry being a station of the wrapped disc at the position followed by `wrapSteps`, when the gate fixes the value of
the wrapped disc at the tuples of the disc of the root (`PlusWrapCrossNilTopSlotsAt`), at every
tuple of the domain the top label of the entry is that of the entry of the wrapped disc at that position and the station
of the entry, and its value is a nonzero multiple of the value there. -/
theorem plusWrapCrossNil_hval (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {t : ℕ}
    (ht : t < (𝐋' x).length) {p : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝐃𝐱}
    (hk : ((𝐋' x)[t]).1 = .wrap p [] chi da)
    (hshape : ∀ z, plusFoldDom X H.concrete words x z → ∀ r tT, plusFoldText X H.concrete x = some ⟨r, tT⟩ →
      PlusCrossChiShape (concreteCat X) r.program p chi [])
    (hcl : ((𝐋' x)[t]).2.2 ∈ plusRunStations' X H.concrete (plusSeamCands X) x da (((𝐋' x)[t]).2.1 ++ wrapSteps))
    (hW : ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapCrossNilTopSlotsAt X H frZ s₁ x ((𝐋' x)[t]) p chi da z) :
    ∀ z, plusFoldDom X H.concrete words x z →
      𝐊𝐓 x t z = 𝐊𝐓 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
          ((𝐋' x)[t]).2.2) z ∧
        ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
          𝐕 x t z = a • 𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x (((𝐋' x)[t]).2.1 ++ wrapSteps)
            ((𝐋' x)[t]).2.2) z := by
  intro z hz
  obtain ⟨hlt, hi⟩ := plusWrap_inner_get' X H x ht hk hcl
  rcases hn : plusFoldNames X H.concrete x z with _ | ℓ
  · have h0 : ∀ t', 𝐕 x t' z = 0 := fun t' => by
      unfold plusGateVal
      rw [hn]
    have h1 : ∀ t', 𝐊𝐓 x t' z = 1 := fun t' => by
      show plusKeyTopAt X frZ dfl H.concrete rd x _ z (words := words) = 1
      unfold plusKeyTopAt
      rw [hn]
    exact ⟨by rw [h1, h1], 1, one_ne_zero, by rw [h0, h0, smul_zero]⟩
  rw [plusWrap_gateVal_entry X H words frZ dfl s₁ ht hn, plusWrap_gateVal_entry X H words frZ dfl s₁ hlt hn, hi]
  have hK : ∀ t' (ht' : t' < (𝐋' x).length), 𝐊𝐓 x t' z = plusTextPermOf X (fun r t k ℓ => plusRootTopOn X frZ dfl r
      (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words)) (plusFoldText X H.concrete x) ((𝐋' x)[t']) ℓ := by
    intro t' ht'
    show plusKeyTopAt X frZ dfl H.concrete rd x _ z (words := words) = _
    rw [plusKeyTopAt_of_names X frZ dfl H.concrete rd x _ z hn, List.getD_eq_getElem _ _ ht']
  rw [hK t ht, hK _ hlt, hi]
  have hWz := hW z hz
  unfold PlusWrapCrossNilTopSlotsAt at hWz
  obtain ⟨r, tT, hx₀, zT, ℓT, hinvT, hlab, hG, heq, heqT⟩ :=
    plusWrapText_of_names₂ X H words _ (plusRootReadVal X frZ dfl rd x (words := words))
      (fun r t k ℓ => plusRootTopOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words)) x hz hn hWz
  rw [heq, heq, heqT, heqT]
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r tT hx₀ zT ℓT hinvT hlab
  have hGF := hG ℓT hlab zD hzD hdD
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hx₀
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) h tT
  have hmem : ∀ k ∈ 𝐋' x,
      k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))) := by
    intro k hk'
    unfold plusRunList' at hk'
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hk'
  refine ⟨?_, ?_⟩
  · show plusRootTopOn X frZ dfl r (rd x r tT).tD ((𝐋' x)[t]) ((rd x r tT).relabel ℓT) (words := words) =
      plusRootTopOn X frZ dfl r (rd x r tT).tD
        (da, ((𝐋' x)[t]).2.1 ++ wrapSteps, ((𝐋' x)[t]).2.2.1, ((𝐋' x)[t]).2.2.2)
        ((rd x r tT).relabel ℓT) (words := words)
    exact plusRootRead_crossNil_top X H words frZ dfl s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hk
      (hshape z hz r tT hx₀) hzD hdD
  · show ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      plusRootValOn X frZ dfl r (rd x r tT).tD ((𝐋' x)[t]) ((rd x r tT).relabel ℓT) (words := words) =
      a • plusRootValOn X frZ dfl r (rd x r tT).tD
        (da, ((𝐋' x)[t]).2.1 ++ wrapSteps, ((𝐋' x)[t]).2.2.1, ((𝐋' x)[t]).2.2.2)
        ((rd x r tT).relabel ℓT) (words := words)
    exact plusRootRead_crossNil_val X H words frZ dfl s₁ h (rd x r tT) tD hroot hrd (hmem _ (List.getElem_mem ht)) hk
      (hshape z hz r tT hx₀) hzD hdD hGF

end SymPlGH.Paper.Section14Record

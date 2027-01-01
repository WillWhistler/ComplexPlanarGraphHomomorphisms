module

public import SymPlGH.Paper.Section14PlusTableRootKinds
public import SymPlGH.Paper.Section14PlusC3FamilyC
public import SymPlGH.Paper.Section14PlusC3RootTops
public import SymPlGH.Paper.Section14PlusKeyTopAt
public import SymPlGH.Paper.Section14PlusC3NoBendFront
public import SymPlGH.Paper.Section14PlusTableChoose

/-!
# The top labels of the entries of Rule 3 at the data of the root (Lemma 14.52)

At the data of the root, at the labels named by a tuple of the domain, the top label of the key of a bend of the list
of the disc of the root with seams is `1` (`plusKeyTopAt_bend`) and the top label of the key of a pairing is that of
the key of the disc it pairs (`plusKeyTopAt_pair`), when the tuples of the closed text of the disc name the labels
read through the keys with their codes in the route domain.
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

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

/-- The discs of the keys. -/
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
/-- The stations of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

variable (Δ : Input D → 𝐃𝐱) (leaf : 𝐃𝐱 → Bool) (stations : Input D → 𝐃𝐱 → List Step → List 𝐎)

variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (nk : Input D → List (PlusPairKey X))
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Option (PlusDiscKey X)) (plusGateKeys Δ leaf stations) r'
  (fun x => (plusDiscList (Δ x) leaf (stations x)).length)).extendLab
  (fun x => ((plusCatP X H.concrete x₀ restP).run x).length + (nk x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 hid words H.concrete hK (fun x => (plusCatP X H.concrete x₀ restP).run x) nk

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X H.concrete words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X H.concrete) plusPosNameP (plusPosBP X H.concrete)
  (plusOffRP X H.concrete) (plusOffDP X H.concrete) (plusLeafNamesDP X H.concrete Cp₀ finite hcoupon)
  (plusDtH X H.concrete Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys Δ leaf stations) (fun x => (plusDiscList (Δ x) leaf (stations x)).length) hKp hM h12 hid nk)

/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


variable [NeZero r']
  (Sh : DiscShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count) (st₀ : List 𝐎)
  (nkP : Program (Input D) (List (PlusPairKey X)) (InputBits D) (listBitEncoding (pairKeyB X)))
  (hidP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (textLabelCount 𝐓𝐃))
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding (textLabelCount 𝐓𝐃)))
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

variable (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (s₁ : Fin 𝐝)

variable (hS : PlusRootStarts X H.concrete)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS)

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => ((Δ x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := st₀)

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X H.concrete Sh 𝐄𝐆 chooseP out

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X H.concrete Δ leaf stations 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X H.concrete words (plusGateDiscVal X H.concrete Δ 𝛚₀ 𝐝𝐕 𝐭𝐎)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X H.concrete words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝


variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (convP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D))
    (foldDiscEntryBits Sh.count))
  (s₀z : Fin Sh.count) (Q : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x

/-- The conversion of the entry at `t` of the list of the discs of the root with seams. -/
local notation "𝐄𝐧" x:max t:max ht:max => convP.run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x)

/-- The encoding of the input of a conversion. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

variable (isA isB : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) Bool 𝐈𝐁
    SymPlGH.Record.Direct.CompileProg.BB)
  (convA convB convC : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count) 𝐈𝐁 (foldDiscEntryBits Sh.count))

/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    𝐎)) × Input D)


/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The unit rows of the stations. -/
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The kit of loops of the expansion. -/
local notation "𝐊𝐋" => plusLoopCaps X (routeTyping X) (concExtra X)
/-- The disc of the node `root` of a record with the seams. -/
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i

open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run singleProgram singleProgram_run)

variable (baseP : Program (Input D) ℕ (InputBits D) NB)
  (frontP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) (List (ℕ × 𝐎)) 𝐈𝐁
    (listBitEncoding (prodBitEncoding NB (finTypeBits _))))
  (shC : PlusC3Code → Fin Sh.count)

/-- The conversion of the entries of Rule 3. -/
local notation "𝐂𝐂" => plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding Sh.count) shC).comp (plusC3CodeP X))
  (plusC3LocBaseP X) (plusC3RowsP X ep r' frontP) (plusC3PiecesP X ep baseP r' frontP)


/-- **A label of the group at the labels named by a tuple of the domain** of an input: the input has a closed text,
the tuple is a tuple of `Inv` of it naming labels, and the label is the label at those labels. -/
theorem plusTextPermOf_of_names {κ : Type}
    (G : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → (𝐓𝐃).Perms)
    (x : Input D) {z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝} {ℓ : PlusTextLabels X (plusFoldText X H.concrete x)}
    (hz : plusFoldDom X H.concrete words x z) (hn : plusFoldNames X H.concrete x z = some ℓ) :
    ∃ (r : Record) (t : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, t⟩ ∧
      ∃ (zT : plusTextTupleOf t.hE) (ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT ∧
        plusLab (runWs X Cp r) t.hE zT = some ℓT ∧
        ∀ k, plusTextPermOf X G (plusFoldText X H.concrete x) k ℓ = G r t k ℓT := by
  have key : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝)
      (ℓ : PlusTextLabels X o), plusTextDom X words o z → plusTextNames X o z = some ℓ →
      ∃ (r : Record) (t : PlusClosedText X Cp r), o = some ⟨r, t⟩ ∧
        ∃ (zT : plusTextTupleOf t.hE) (ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
          plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT ∧
          plusLab (runWs X Cp r) t.hE zT = some ℓT ∧ ∀ k, plusTextPermOf X G o k ℓ = G r t k ℓT := by
    rintro (_ | ⟨r, t⟩) z ℓ hz hn
    · simp [plusTextNames] at hn
    · exact ⟨r, t, rfl, z, ℓ, hz, hn, fun _ => rfl⟩
  exact key _ z ℓ hz hn

set_option maxHeartbeats 16000000 in
/-- **The top label of the key of a bend of the list, at the data of the root, is `1`** (Lemma 14.52) at the labels
named by a tuple of the domain. -/
theorem plusKeyTopAt_bend (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Xw : Word}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .bend Xw)
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) (hz : plusFoldDom X H.concrete words x z) :
    plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) z = 1 := by
  obtain ⟨ℓ, hn⟩ := plusFoldNames_of_outcome X H.concrete words h hz
  rw [plusKeyTopAt_of_names X frZ dfl H.concrete rd x _ z hn]
  obtain ⟨r', t', hx, zT, ℓT, hinvT, hlab, heq⟩ := plusTextPermOf_of_names X H words
    (fun r t k ℓ => plusRootTopOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words)) x hz hn
  rw [heq]
  obtain ⟨root', h'⟩ := plusFoldText_outcome X H.concrete hx
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r' t' hx zT ℓT hinvT hlab
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete (rotT := rotT) (rotD := rotD) (s₁ := s₁)
    (hS := hS) h' t'
  have hkl' : (plusRunList' X H.concrete (plusSeamCands X) x)[t] ∈
      plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r' (tD.Δ.term (𝐊 r')))) := by
    have hL : plusRunList' X H.concrete (plusSeamCands X) x =
        plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r' (tD.Δ.term (𝐊 r')))) := by
      unfold plusRunList'
      rw [plusRunDisc'_eq X H.concrete (plusSeamCands X) h' hroot,
        plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h' hroot]
      rfl
    rw [← hL]
    exact List.getElem_mem ht
  show plusRootTopOn X frZ dfl r' (rd x r' t').tD _ ((rd x r' t').relabel ℓT) (words := words) = 1
  revert zD hzD hdD
  rw [hrd]
  intro zD hzD hdD
  exact plusRootDisc'_bend_top X frZ dfl H h' hroot tD.toOn hkl' hk hzD hdD

set_option maxHeartbeats 16000000 in
/-- **The top label of the key of a pairing of the list, at the data of the root, is that of the key of the disc it
pairs** (Lemma 14.52), for a pairing not marked by the readout marker, at the labels named by a tuple of the domain. -/
theorem plusKeyTopAt_pair (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .pairing d Lw Y Rw pp)
    (hlf : plusRunLeaf X (.pairing d Lw Y Rw pp) = false)
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) (hz : plusFoldDom X H.concrete words x z) :
    plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) z =
      plusKeyTopAt X frZ dfl H.concrete rd x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[plusRunIndex' X H.concrete (plusSeamCands X) x
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ [Step.compL])
          ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2]'
          (plusRunList'_pair_inner X H.concrete (plusSeamCands X) x ht hk hlf).1) z := by
  obtain ⟨hi, hki⟩ := plusRunList'_pair_inner X H.concrete (plusSeamCands X) x ht hk hlf
  rw [hki]
  obtain ⟨ℓ, hn⟩ := plusFoldNames_of_outcome X H.concrete words h hz
  rw [plusKeyTopAt_of_names X frZ dfl H.concrete rd x _ z hn, plusKeyTopAt_of_names X frZ dfl H.concrete rd x _ z hn]
  obtain ⟨r', t', hx, zT, ℓT, hinvT, hlab, heq⟩ := plusTextPermOf_of_names X H words
    (fun r t k ℓ => plusRootTopOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words)) x hz hn
  rw [heq, heq]
  obtain ⟨root', h'⟩ := plusFoldText_outcome X H.concrete hx
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r' t' hx zT ℓT hinvT hlab
  obtain ⟨tD, hroot, -, hrd⟩ := plusRootRunOf_eq X H.concrete (rotT := rotT) (rotD := rotD) (s₁ := s₁)
    (hS := hS) h' t'
  have hkl' : (plusRunList' X H.concrete (plusSeamCands X) x)[t] ∈
      plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r' (tD.Δ.term (𝐊 r')))) := by
    have hL : plusRunList' X H.concrete (plusSeamCands X) x =
        plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r' (tD.Δ.term (𝐊 r')))) := by
      unfold plusRunList'
      rw [plusRunDisc'_eq X H.concrete (plusSeamCands X) h' hroot,
        plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h' hroot]
      rfl
    rw [← hL]
    exact List.getElem_mem ht
  show plusRootTopOn X frZ dfl r' (rd x r' t').tD _ ((rd x r' t').relabel ℓT) (words := words) =
    plusRootTopOn X frZ dfl r' (rd x r' t').tD _ ((rd x r' t').relabel ℓT) (words := words)
  revert zD hzD hdD
  rw [hrd]
  intro zD hzD hdD
  exact plusRootDisc'_pair_top X frZ dfl H h' hroot tD.toOn hkl' hk hlf hzD hdD

/-- **No key of the list of the disc of the root with seams has the tag `5`.** -/
theorem plusC3_no5 : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
    ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      discTag ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 ≠ 5 :=
  fun x _ _ _ _ ht => plusRunEntry'_getElem_tag_ne X H.concrete (plusSeamCands X) x ht

/-- **The entries of neither of the first two kinds have a tag at least `3`**, where the first kind is the tags at most
`1` and the second the tag `2`. -/
theorem plusC3_kind_of_tags
    (hisA : ∀ y, isA.run y = decide ((plusC3TagP X).run y ≤ 1))
    (hisB : ∀ y, isB.run y = decide ((plusC3TagP X).run y = 2)) :
    ∀ y, isA.run y = false → isB.run y = false → 3 ≤ (plusC3TagP X).run y := by
  intro y ha hb
  rw [hisA] at ha
  rw [hisB] at hb
  simp only [decide_eq_false_iff_not, not_le] at ha hb
  omega

/-- The pairing index of a key of the list. -/
local notation "𝐢𝐧" x:max t:max ht:max => plusRunIndex' X H.concrete (plusSeamCands X) x
  (((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).2.1 ++ [Step.compL])
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).2.2

set_option maxHeartbeats 16000000 in
/-- **The fact `hTopBend`** of the entries of Rule 3: where the top part of the code of a bend is `1` and the top label
of the key of an entry is read at the data of the root, it is the top label of the key. -/
theorem plusC3_hTopBend (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    (topG : PlusC3Code → List (Fin r') → (𝐓𝐃).Perms)
    (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (𝐓𝐃).Perms)
    (htopGb : topG .bend [] = 1)
    (hkeyTop : ∀ x t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) z,
      keyTop x t z = plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 3 →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → topG .bend [] = keyTop x t z := by
  intro x r root h t ht hg z hz _
  rw [htopGb, hkeyTop x t ht z]
  have hk : ∃ Xw, ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .bend Xw := by
    have hg' : discTag ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = 3 := hg
    generalize ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = δ at hg' ⊢
    cases δ with
    | «local» p lam b => cases lam <;> simp [discTag] at hg'
    | bend Xw => exact ⟨Xw, rfl⟩
    | _ => simp [discTag] at hg'
  obtain ⟨Xw, hk⟩ := hk
  exact (plusKeyTopAt_bend (X := X) (H := H) (words := words) (frZ := frZ) (dfl := dfl) (rotT := rotT) (rotD := rotD)
    (s₁ := s₁) (hS := hS) (hdomR := hdomR) (h := h) (ht := ht) (hk := hk) (z := z) (hz := hz)).symm

set_option maxHeartbeats 16000000 in
/-- **The fact `hTopPair`** of the entries of Rule 3: where the top label of the key of an entry is read at the data
of the root, the top label of the key of a pairing is that of the disc it pairs. -/
theorem plusC3_hTopPair (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (𝐓𝐃).Perms)
    (hkeyTop : ∀ x t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) z,
      keyTop x t z = plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 4 →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → keyTop x t z = keyTop x (𝐢𝐧 x t ht) z := by
  intro x r root h t ht hg z hz _
  have htag : 3 ≤ discTag ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 := by
    rw [← plusC3_tag]; omega
  rcases plusC3_kinds X H h ht htag with ⟨Y, hk⟩ | ⟨d, Lw, Y, Rw, pp, hk, hlf⟩ | ⟨q, d, Y, hk⟩
  · rw [plusC3_tag, hk] at hg; simp [discTag] at hg
  · obtain ⟨hi, -⟩ := plusRunList'_pair_inner X H.concrete (plusSeamCands X) x ht hk hlf
    rw [hkeyTop x t ht z, hkeyTop x _ hi z]
    exact plusKeyTopAt_pair (X := X) (H := H) (words := words) (frZ := frZ) (dfl := dfl) (rotT := rotT) (rotD := rotD)
      (s₁ := s₁) (hS := hS) (hdomR := hdomR) (h := h) (ht := ht) (hk := hk) (hlf := hlf) (z := z) (hz := hz)
  · rw [plusC3_tag, hk] at hg; simp [discTag] at hg

/-- **The choice of the entries of Rule 3**: at a bend the code `bendCode` of the block of its station, `0` at the
other entries (the rows of a pairing being equal). -/
def plusC3ChooseP (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (bendCode : Fin (plusML X (routeTyping X) (concExtra X)).blocks → Fin r') :
    Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r') :=
  ifProgram ((isNatProgram (plusC3TagP X) 3).comp (plusEntryQP X ep e₀))
    ((ofFiniteDomain (finTypeBits 𝐎) (finBitEncoding r') (fun ω : 𝐎 => bendCode ω.2)).comp
      ((plusC3StP X).comp (plusEntryQP X ep e₀)))
    (constant _ _ 0)

set_option maxHeartbeats 4000000 in
/-- **The choice of the entries of Rule 3 at a bend** is the code of the block of its station. -/
theorem plusC3ChooseP_bend (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (bendCode : Fin (plusML X (routeTyping X) (concExtra X)).blocks → Fin r') {x : Input D}
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (hg : (plusC3TagP X).run (𝐈 x t ht) = 3) (zs : List (Fin 𝐝)) :
    (plusC3ChooseP X ep e₀ bendCode).run ((x, t), zs) =
      bendCode ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2 := by
  have hget : (ep.run x).getD t e₀ = plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) := by
    rw [List.getD_eq_getElem _ _ (by rw [he, List.length_map]; exact ht)]
    simp only [he, List.getElem_map]
  simp only [plusC3ChooseP, ifProgram_run, Program.comp_run, plusEntryQP_run, hget, isNatProgram_run]
  rw [show (plusC3TagP X).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])), x) = 3 from hg]
  simp only [decide_true, ite_true, ofFiniteDomain_run]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The fact `hchooseBend`** of the entries of Rule 3: with the choice of the fold by the kind of the entry, the
entries of Rule 1 the tags at most `1` and the wraps the tag `2`, and the choice of Rule 3 at the codes `bendCode` whose
directions are nonzero multiples of the unit rows of the empty port at their blocks, the direction of the choice at a
bend is a nonzero multiple of the unit row of the empty port at the block of its station. -/
theorem plusC3_hchooseBend (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (bendCode : Fin (plusML X (routeTyping X) (concExtra X)).blocks → Fin r')
    (hbendCode : ∀ b, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      dir (bendCode b) = a • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
        ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) (routeLetters X).K.K) [] rfl b)
    (c1B wB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
    (hchoose : chooseP = plusChooseP X ep e₀ isA isB c1B wB (plusC3ChooseP X ep e₀ bendCode))
    (hisA : ∀ y, isA.run y = decide ((plusC3TagP X).run y ≤ 1))
    (hisB : ∀ y, isB.run y = decide ((plusC3TagP X).run y = 2))
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x)) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 3 →
      ∀ z, plusFoldDom X H.concrete words x z → ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
        dir (chooseP.run ((x, t), List.ofFn z)) = a • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
          ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) (routeLetters X).K.K) [] rfl
          ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2 := by
  intro x r root h t ht hg z _
  have hlt : t < (ep.run x).length := by rw [he x r root h, List.length_map]; exact ht
  have hget : (ep.run x)[t] = plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) := by
    simp only [he x r root h, List.getElem_map]
  have hA : isA.run ((t, (ep.run x)[t]), x) = false := by
    rw [hisA, hget]
    simp only [decide_eq_false_iff_not, not_le]
    rw [show (plusC3TagP X).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])), x) = 3 from hg]
    omega
  have hB : isB.run ((t, (ep.run x)[t]), x) = false := by
    rw [hisB, hget]
    simp only [decide_eq_false_iff_not]
    rw [show (plusC3TagP X).run ((t, plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])), x) = 3 from hg]
    omega
  rw [hchoose, plusChooseP_run X ep e₀ isA isB c1B wB _ x t hlt, hA, hB]
  simp only [Bool.false_eq_true, ite_false]
  rw [plusC3ChooseP_bend X H ep e₀ bendCode (he x r root h) t ht hg]
  exact hbendCode _

end SymPlGH.Paper.Section14Record

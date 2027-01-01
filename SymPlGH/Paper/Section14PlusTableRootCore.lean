module

public import SymPlGH.Paper.Section14PlusTableRootPending

/-!
# Lemma 14.36 at the table of `D⁺`: the instance with the facts of the entries of Rule 1 and of the wraps

The instance `plusTable_14_36_at_plus_finalQC7` with the top table of the entries of Rule 1 (`plusC1TopF`, cut past
`HbA` codes) and its law (`plusC1_topA_at_plus`), from the facts of the entries of Rule 1 (`PlusRootC1Facts`) and of
the wraps (`PlusRootWrapFacts`): `plusTable_14_36_rootCore`.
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
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count)
  (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
  (wB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

variable (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
    Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')

variable (frontP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D)
    (List (ℕ × (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)))
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D))
    (listBitEncoding (prodBitEncoding NB (finTypeBits _))))
  (shC : PlusC3Code → Fin Sh.count) (baseD : Program (Input D) ℕ (InputBits D) NB)

variable (s₁ : Fin 𝐝)


/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => (((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X (plusSeamFrZ X (Cp := Cp)) dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X (plusSeamFrZ X (Cp := Cp)) dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X H.concrete Sh 𝐄𝐆 (plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB (plusC3ChooseP X ep e₀ (plusBendCodeP X Cp₀ finite hD))) out

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X H.concrete words (plusGateDiscVal X H.concrete (plusRunDisc' X H.concrete (plusSeamCands X)) 𝛚₀ 𝐝𝐕 𝐭𝐎)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X H.concrete words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝


variable (convP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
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

variable (convA : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count) 𝐈𝐁 (foldDiscEntryBits Sh.count))

/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    𝐎)) × Input D)

variable {N Dn : ℕ} (arrP : Program (Input D × ℕ) (ArrBItems (plusDataAt X (routeTyping X) (concExtra X)).R.letters N Dn)
    (prodBitEncoding (InputBits D) NB) (arrItemsBits (plusDataAt X (routeTyping X) (concExtra X)).R.letters N Dn))
  {nb : ℕ} (bankP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (Fin r' → Fin nb) 𝐈𝐁 (finTypeBits (Fin r' → Fin nb)))
  {Ex : Type} [Fintype Ex] [DecidableEq Ex]
  (exP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) Ex 𝐈𝐁
    (finTypeBits Ex))
  (brep : Fin nb → (plusML X (routeTyping X) (concExtra X)).LMat)
  (itemsF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → List (C1RItem (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature
      (plusTDatum X (routeTyping X) (concExtra X)).Perms (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X (routeTyping X) (concExtra X)).blocks))
  (tailF : ArrCode (plusRD X (routeTyping X) (concExtra X)).letters → Ex → Equiv.Perm (ClassVariant D DL DR C) →
    Fin r' → C1RTail (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature
      (plusTDatum X (routeTyping X) (concExtra X)).Perms (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a))
  (baseP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) ℕ 𝐈𝐁 NB)
  (lP : Program (ℕ × ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)) ℕ
    (prodBitEncoding NB 𝐈𝐁) NB)
  (shA : PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex) → Fin Sh.count)

/-- The letters of the expansion. -/
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The signature with mirrors. -/
local notation "𝐄𝐦" => (plusRD X (routeTyping X) (concExtra X)).withMirrors.signature
/-- The arrangement items of a body. -/
local notation "𝐚" r:max b:max => arrBodyItems (concreteCat X) (Record.program r) 𝐥𝐨 b
/-- The readers. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices. -/
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The lifted datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The entry at `t`. -/
local notation "𝐋𝐭" x:max t:max ht:max => (plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht
/-- The index of the label key of the entry at `t`. -/
local notation "𝐤𝐭" x:max t:max => ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + t
/-- The row of the child `j` at the station `c` of the entry at `t`. -/
local notation "𝐢𝐝𝐱" x:max t:max ht:max lam:max b:max B:max j:max c:max =>
  plusRunIndex' X H.concrete (plusSeamCands X) x ((𝐋𝐭 x t ht).2.1 ++ childArmPos false (Option.isSome lam)
    ((bodyDiscPaths b).getD (Fin.val j) (.bend [], [])).2)
    (c1FrontLifts (𝐓𝐋𝐔).σ (𝐋𝐭 x t ht).2.2.1 B j, c)

/-- The arrangement of the body `b` of a key at the record `r`. -/
local notation "𝐁" r:max b:max => (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).2.2

/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD
/-- A tuple of the table of an input carried to the closed text of the data of the root. -/
local notation "𝐳𝐃" hT:max z:max => plusFoldTupleD X H.concrete rd hT z
/-- The front numbers of the keys. -/
local notation "𝐅𝐙" => plusSeamFrZ X (Cp := Cp)
/-- The pieces of the arrangements. -/
local notation "𝐡𝐰" => arrHw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐥𝐰" => arrLw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)

variable {Bij Cls : Type} [Fintype Bij] [Fintype Cls]
  (shW : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) (Fin Sh.count) 𝐈𝐁
    (finBitEncoding Sh.count))
  (rowsP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) (List (List ℕ)) 𝐈𝐁
    (listBitEncoding (listBitEncoding NB)))
  (aoIdxP : Program (((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) × Bij) ℕ
    (prodBitEncoding 𝐈𝐁 (finTypeBits Bij)) NB)
  (rIdxP : Program (((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) × Cls) ℕ
    (prodBitEncoding 𝐈𝐁 (finTypeBits Cls)) NB)
  (sIdxP : Program (((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) × (Bij × Cls)) ℕ
    (prodBitEncoding 𝐈𝐁 (finTypeBits (Bij × Cls))) NB)

variable (lamTop : Fin nb → (plusTDatum X (routeTyping X) (concExtra X)).Perms)

set_option maxHeartbeats 64000000 in
/-- **Lemma 14.36 (Support) at the table of `D⁺`, at the data of the root**, with the top table of the entries of Rule 1
read off the bank (`plusC1TopF`), from the facts of the entries of Rule 1 and of the wraps. -/
theorem plusTable_14_36_rootCore
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length)
    (hH : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ (((fun x => (plusNkP X ep isA c1KeyP).run x) x).getD i ([], [])).2,
      LabelCongruence 𝛗 (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => (hidR X (plusHidR X x₀)) r t z j))
    (Hb : ℕ) (hout : ∀ s v cs, Hb < cs.length → out s v cs = 0) (hout₀ : ∀ v c, out s₀ v [c] = c)
    (htop' : ∀ x (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) ℓ, plusFoldDom X H.concrete words x z →
      plusFoldNames X H.concrete x z = some ℓ → 𝐝𝐕 x ((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) ℓ ≠ 0 →
      (∀ r root, (H.concrete.pieces.run x).outcome = some (r, root) → Q x (plusRootPos ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x) 𝛚₀) z) →
      (𝐭𝐎 x ℓ ↔ topC (𝐂𝐝 x (plusRootPos ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x) 𝛚₀) z)))
    (hpresD : ∀ x t (ht : t < (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) x).length),
      PreservesRelation 𝛗 (𝐃𝐒 x (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) x)[t]))
    (hcongD' : ∀ x t (ht : t < (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) x).length),
      (∀ j < (entsP.run x).length, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x j z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x j z = c • (plusFoldDirP X Cp₀ finite (r' := r')) (𝐂𝐝 x j z)) ∧
          (∀ r root, (H.concrete.pieces.run x).outcome = some (r, root) → Q x j z)) →
      LabelCongruence 𝛗 (𝐃𝐒 x (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) x)[t]) (𝐂𝐝 x t))
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (𝐋' x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hents : entsP = plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP))
    (hconv : convP = plusKindSelP X isA isB convA (plusWrapConvRP X Sh shW rowsP aoIdxP rIdxP sIdxP) (plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding Sh.count) shC).comp (plusC3CodeP X)) (plusC3LocBaseP X) (plusC3RowsP X ep r' frontP) (plusC3PiecesP X ep baseD r' frontP)))
    (hconvA : convA = plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding Sh.count) shA).comp
      (c1ShapeP X arrP bankP exP)) (c1LocBaseP X) (c1RowsInP X arrP (r := r') ep)
      (c1PcInP X arrP bankP exP ep (plusFoldDirP X Cp₀ finite (r' := r')) (plusFoldTop X (r' := r')) brep itemsF tailF baseP lP))
    (hbase : ∀ y, baseP.run y = (𝐋𝐲).discBase r' y.2)
    (hI : ∀ a e ρ, itemsF (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ a) e ρ = itemsF a e ρ)
    (hT : ∀ a e ρ, tailF (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ a) e ρ = tailF a e ρ)
    (HbA : ℕ)
    (houtA : ∀ s v cs, out (shA s) v cs =
      (plusFoldRepTop X Cp₀ finite hD) (c1Out X (routeTyping X) (concExtra X) (plusFoldDirP X Cp₀ finite (r' := r')) (plusFoldTop X (r' := r')) brep itemsF tailF HbA s v cs) ((plusFoldTopCut X HbA (plusC1TopF X (routeTyping X) (concExtra X) (plusFoldDirP X Cp₀ finite (r' := r')) (plusFoldTop X (r' := r')) lamTop itemsF tailF)) s v cs))
    (hQdef : ∀ x t z, Q x t z ↔ (plusFoldTop X (r' := r')) (𝐂𝐝 x t z) = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z)
    (hlP : ∀ (l : ℕ) (y : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D),
      lP.run (l, y) = (𝐋𝐲).labIdx r' y.2 (𝐤𝐭 y.2 y.1.1) l)
    (hisA : ∀ y, isA.run y = decide ((plusC3TagP X).run y ≤ 1))
    (hclose : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∃ tT : PlusClosedText X Cp r, plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (hlenb : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), isA.run (𝐈 x t ht) = true →
      (∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB (plusC3ChooseP X ep e₀ (plusBendCodeP X Cp₀ finite hD))).run ((x, t), List.ofFn z)) []).length ≤ HbA))
    (hC1 : PlusRootC1Facts X H ep isA c1KeyP words x₀ hK hKp hM h12 s₁ arrP bankP exP brep itemsF tailF lamTop)
    (hrows : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → ∀ (v : ℕ), ∀ p ∈ (rowsP.run (𝐈 x t ht)).getD v [], p < t)
    (hrC : Fintype.card 𝐎 * ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) ^ ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) ≤ r')
    (hwrap : PlusRootWrapFacts X H Cp₀ finite hcoupon ep isA isB c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP Sh entsP topC s₀ e₀ wB out dfl hD s₁ Q shW rowsP aoIdxP rIdxP sIdxP hrC)
    (hisB : ∀ y, isB.run y = decide ((plusC3TagP X).run y = 2))
    (hbaseD : ∀ y, baseD.run y = (𝐋𝐲).discBase r' y)
    (houtC : ∀ s v cs, out (shC s) v cs = plusFoldRepTop X Cp₀ finite hD (plusC3Out s v cs) (plusFoldC3Top X s cs))
    (hdet : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ u t w,
      r.exprs[u]? = some (.detached t w) →
      LiftParts (concreteCat X) r.program (plusX X (routeTyping X) (concExtra X)) (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (fun _ => False) (RouteLiftNat (plusCore X (routeTyping X) (concExtra X)) (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X (routeTyping X) (concExtra X)) (plusTwist X (routeTyping X) (concExtra X)))
        (((concreteCat X).plusFrom r.program ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r) (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD u none) ((textKeysFrom (concreteCat X) r.program ((concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r) (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) 0 [] r.exprs).getD u []) ((Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r) u) ((discKeysFrom (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) (Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r) 0 [] r.exprs).getD u ⟨[], [], []⟩))
    (hpair : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v v', keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v = some v' →
          (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
            ReaderPairOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v v')
    (hβ : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root) v = none →
          ((RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
            ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
              (textLabelCode 𝐓𝐃 1)).isSome)
    (hex : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∃ d : PlusDiscAtDataOn X r tD.toOn, d.Valid (plusHidOn X r tD.toOn) (tD.Δ, [], 𝛚₀))
    (hlinked : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        PlusLinkedAt X tD) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) := by
  have hC1S' := hC1.1
  have hC1N' := hC1.2
  exact plusTable_14_36_at_plus_finalQC7 (hlabP := hlabP) (hH := hH) (Hb := Hb) (hout := hout) (hout₀ := hout₀) (htop' := htop') (hpresD := hpresD) (hcongD' := hcongD') (he := he) (hents := hents) (hconv := hconv) (hconvA := hconvA) (hbase := hbase) (hI := hI) (hT := hT) (HbA := HbA) (houtA := houtA) (hQdef := hQdef) (hlP := hlP) (hisA := hisA) (hclose := hclose) (hlenb := hlenb) (hrows := hrows) (hrC := hrC) (hisB := hisB) (hbaseD := hbaseD) (houtC := houtC) (hdet := hdet) (hpair := hpair) (hβ := hβ) (hex := hex) (hlinked := hlinked)
    (topF := (plusFoldTopCut X HbA (plusC1TopF X (routeTyping X) (concExtra X) (plusFoldDirP X Cp₀ finite (r' := r')) (plusFoldTop X (r' := r')) lamTop itemsF tailF)))
    (hTopA := by
      apply plusC1_topA_at_plus (HbA := HbA) (lamTop := lamTop) (hD := hD) (hpair := hpair) (hβ := hβ) (he := he)
        (hI := hI) (hT := hT) (hQdef := hQdef) (hisA := hisA) (hclose := hclose) (hC1S' := hC1S') (hC1N' := hC1N')
        (hlenb := hlenb))
    (hC1S := by
      intro x r root h t ht p l b hδ
      obtain ⟨h1, h2, h3⟩ := hC1S' x r root h t ht p l b hδ
      refine ⟨h1, h2, ?_⟩
      intro tT hT hex w eΛ₀ eb₀ he₀ Q hQ harr
      obtain ⟨wc, js, codeF, nmF, numOf, c1, c2, c3, c4, c5, c6, c7, -⟩ := h3 tT hT hex eΛ₀ eb₀ he₀ Q hQ harr
      exact ⟨wc, js, codeF, nmF, numOf, c1, c2, c3, c4, c5, c6, c7⟩)
    (hC1N := by
      intro x r root h t ht p b hδ
      obtain ⟨h1, h2, h3, h4, -⟩ := hC1N' x r root h t ht p b hδ
      exact ⟨h1, h2, h3, h4⟩)
    (hWB := hwrap.1) (hW := hwrap.2)

end SymPlGH.Paper.Section14Record

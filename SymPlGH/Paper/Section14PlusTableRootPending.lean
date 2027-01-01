module

public import SymPlGH.Paper.Section14PlusTableFinalQC7
public import SymPlGH.Paper.Section14PlusC1TopA

/-!
# Lemma 14.36 at the table of `D⁺`: the facts of the entries of Rule 1 and of the wraps

At the data of the instance `plusTable_14_36_at_plus_finalQC7`: the facts of the entries of Rule 1 at every input with
an outcome, with the top labels of the local tensors read off the bank (`PlusRootC1Facts`), and the facts of the
choices and the premises of the wraps (`PlusRootWrapFacts`).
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

set_option maxHeartbeats 4000000 in
/-- **The facts of the entries of Rule 1** (Lemma 14.36): at an entry `local p (some l) b` of the list at the root with
seams, its arrangement and its bound, the turns, codes, names and numbers of its local tensor with the items and the
tail of its line, the classes of the bank and the top label of the local tensor read off the bank; at an entry
`local p none b`, the same with the identity as local tensor and the top label `1`. -/
def PlusRootC1Facts : Prop :=
  (∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (p : Word) (l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
        (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))), (𝐋𝐭 x t ht).1 = .local p (some l) b →
      arrP.run (x, t) = itemsClip (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])).1 ∧
      ArrCode.Bnd Dn N (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])) ∧
      ∀ (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
      (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht))
      {w : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
      (eΛ₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature hex.choose.u w)
      (eb₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature w hex.choose.v)
      (he₀ : hex.choose.e = Expr.comp eΛ₀ eb₀) (Q : ℕ → Bool)
      (hQ : ∀ i, Q i = plusColourCoordsOn X r (𝐭𝐃 x r tT) (i + hex.choose.o))
      (harr : arrOf 𝐡𝐰 𝐥𝐰 b (c1PlusBody Q eΛ₀ eb₀) = some (𝐚 r b, [[]])),
      ∃ (wc js : List ℕ) (codeF : Fin r' → Fin (𝐭𝐃 x r tT).ps.length → Fin (textLabelCount 𝐓𝐃))
        (nmF : Fin r' → ℕ → Fin (textLabelCount 𝐓𝐃)) (numOf : Fin r' → ℕ → ∀ a, Fin (𝐫𝐝 a)),
        (∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
          (∀ j : Fin (𝐭𝐃 x r tT).ps.length, (𝐭𝐃 x r tT).ps.get j ≠ i + 1 + hex.choose.o) →
          (∃ y, (𝐓𝐋𝐔).kindAt 1 (𝐭𝐃 x r tT).E (i + 1 + hex.choose.o) = .reader y) →
            ∃ m ∈ js, wc.getD m 0 = i + 1 + hex.choose.o) ∧
        (∀ z, plusFoldDom X H.concrete words x z → ∀ j : Fin (𝐭𝐃 x r tT).ps.length,
          hex.choose.o + 1 ≤ (𝐭𝐃 x r tT).ps.get j → (𝐭𝐃 x r tT).ps.get j < hex.choose.o + 1 + Expr.arity eΛ₀ →
          codeF (𝐋𝐌 x (𝐤𝐭 x t) z) j =
            plusCodes ((concreteCat X).plusProgram r.program) (𝐭𝐃 x r tT).hE (𝐳𝐃 hT z) j) ∧
        (∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ js,
          nmF (𝐋𝐌 x (𝐤𝐭 x t) z) m = plusHidOn X r (𝐭𝐃 x r tT) (𝐳𝐃 hT z) (wc.getD m 0)) ∧
        (∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
          𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z) m = numOf (𝐋𝐌 x (𝐤𝐭 x t) z) m) ∧
        itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1 =
          (fun l => c1ItemsE (M := (plusML X (routeTyping X) (concExtra X))) (S := 𝐄𝐦) (𝐓𝐋𝐔) (𝐚 r b) [[]] (numOf l)) ∧
        tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1 =
          (fun l => c1TailE (R := 𝐓𝐃) (S := 𝐄𝐦) (𝐚 r b) [[]] (numOf l)) ∧
        (∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧ (plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X)) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ hex.choose.u (𝐋𝐭 x t ht).2.2.1 * 1) (𝐋𝐭 x t ht).2.2.1
          (c1KeyLam 𝐡𝐰 𝐥𝐰 b (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀) harr)
          (c1MuLamOf (𝐭𝐃 x r tT).E 𝐡𝐰 𝐥𝐰 b Q harr hex.choose.o (𝐋𝐭 x t ht).2.2.1 codeF (c1NameOfTurns wc js nmF) l) 1 1) =
            a • brep (bankP.run (𝐈 x t ht) l)) ∧
        (∀ l, Expr.top (c1KeyLam 𝐡𝐰 𝐥𝐰 b (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀) harr)
          (c1MuLamOf (𝐭𝐃 x r tT).E 𝐡𝐰 𝐥𝐰 b Q harr hex.choose.o (𝐋𝐭 x t ht).2.2.1 codeF (c1NameOfTurns wc js nmF) l) =
            lamTop (bankP.run (𝐈 x t ht) l))) ∧
  (∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (p : Word)
        (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))), (𝐋𝐭 x t ht).1 = .local p none b →
      arrP.run (x, t) = itemsClip (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])).1 ∧
      ArrCode.Bnd Dn N (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])) ∧
      (∀ (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
      (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht)),
      ∃ numOf : Fin r' → ℕ → ∀ a, Fin (𝐫𝐝 a),
        (∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
          𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z) m = numOf (𝐋𝐌 x (𝐤𝐭 x t) z) m) ∧
        itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1 =
          (fun l => c1ItemsE (M := (plusML X (routeTyping X) (concExtra X))) (S := 𝐄𝐦) (𝐓𝐋𝐔) (𝐚 r b) [[]] (numOf l)) ∧
        tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1 =
          (fun l => c1TailE (R := 𝐓𝐃) (S := 𝐄𝐦) (𝐚 r b) [[]] (numOf l))) ∧
      (∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧ (plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X)) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1 (𝐋𝐭 x t ht).2.2.1 * 1) (𝐋𝐭 x t ht).2.2.1
          (Expr.id (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1) (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms) 1 1) =
            a • brep (bankP.run (𝐈 x t ht) l)) ∧
      (∀ l, lamTop (bankP.run (𝐈 x t ht) l) = 1))

set_option maxHeartbeats 4000000 in
/-- **The facts of the wraps** (Lemma 14.36, Rule 2): the premises of every wrap from the earlier entries, and its
choice `(ω, f)` with the map of the codes, its one row `i` and the line of the wrap as the image of the line at `i`. -/
def PlusRootWrapFacts (hrC : Fintype.card 𝐎 * ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) ^ ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) ≤ r') : Prop :=
  (∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • (plusFoldDirP X Cp₀ finite (r' := r')) (𝐂𝐝 x t' z)) ∧ Q x t' z) →
      PlusWrapGivenPremises (plusFoldDom X H.concrete words x) (fun z => 𝐕 x t z ≠ 0) (𝐑𝐃 x)
        (fun a => aoIdxP.run (𝐈 x t ht, a)) (fun Hc => rIdxP.run (𝐈 x t ht, Hc))
        (fun a Hc => sIdxP.run (𝐈 x t ht, (a, Hc))) (plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t)) ∧
  (∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      ∃ (ω : 𝐎) (f : Fin ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) → Fin ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms)) (i : ℕ)
        (Ω : (plusML X (routeTyping X) (concExtra X)).PRow →ₗ[(routeLetters X).K.K] (plusML X (routeTyping X) (concExtra X)).PRow),
        (plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB (plusC3ChooseP X ep e₀ (plusBendCodeP X Cp₀ finite hD))).run ((x, t), List.ofFn z) = plusWrapChoiceOf hrC ω f ∧
        (∀ cs, out (shW.run (𝐈 x t ht)) ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB (plusC3ChooseP X ep e₀ (plusBendCodeP X Cp₀ finite hD))).run ((x, t), List.ofFn z)) cs =
          plusWrapOutOf hD (plusCodeProj (r' := r') (plusPerms_card_pos X) (Nat.succ_pos (plusDirR X Cp₀ finite (plusPortBound X + 1)))) (plusWrapChoiceMap ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB (plusC3ChooseP X ep e₀ (plusBendCodeP X Cp₀ finite hD))).run ((x, t), List.ofFn z))) cs) ∧
        (rowsP.run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB (plusC3ChooseP X ep e₀ (plusBendCodeP X Cp₀ finite hD))).run ((x, t), List.ofFn z)) [] = [i] ∧ i < t ∧ 𝐕 x i z ≠ 0 ∧
        (∃ a : (routeLetters X).K.K, a ≠ 0 ∧ 𝐕 x t z = a • Ω (𝐕 x i z)) ∧
        ∀ e : Fin ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms), (∃ a : (routeLetters X).K.K, a ≠ 0 ∧ 𝐕 x i z = a • (plusFoldDirP X Cp₀ finite (r' := r')) (Fin.castLE hD e)) →
          plusFoldTop X (Fin.castLE hD e) = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x i z →
          (plusFoldDirP X Cp₀ finite (r' := r')) (Fin.castLE hD (f e)) = lineDir (routeLetters X).K.K (Ω ((plusFoldDirP X Cp₀ finite (r' := r')) (Fin.castLE hD e))) ∧
            plusFoldTop X (Fin.castLE hD (f e)) = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z)

end SymPlGH.Paper.Section14Record

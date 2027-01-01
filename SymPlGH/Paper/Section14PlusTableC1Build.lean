module

public import SymPlGH.Paper.Section14PlusTableRootC1
public import SymPlGH.Paper.Section14PlusTableLayoutFacts
public import SymPlGH.Paper.Section14PlusDiscSeamChildVisit
public import SymPlGH.Paper.Section14PlusHidRootAtom
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14PlusNkP
public import SymPlGH.Paper.Section14PlusRootInputE1Lift
public import SymPlGH.Paper.Section14PlusC1GivenLam

/-!
# Lemma 14.36 at the table of `D⁺`: the premises of the entries of Rule 1 from the facts of their keys

At an entry of Rule 1 of the list of the discs of the root with seams, the premises of its fact `hgiven`
(`PlusC1GivenPremisesL`) from the facts of its key (`SafeC1Facts`) at the local label read at the key with names of the
entry, the codes of the entries at the rows of the children and the children earlier: the index of the local labels
and the members of the local labels and of the direction classes of the children are those of the layout
(`plusC1GivenL_build`).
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

variable (convA convB convC : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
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
  (topP : Fin r' → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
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

set_option maxHeartbeats 4000000 in
/-- **The premises of the fact `hgiven` of an entry of Rule 1 from the facts of its key** (Lemma 14.50, in the proof of
Lemma 14.36): at an entry of Rule 1 of the list at the root with seams, with the facts of the key at the local label
read at the key with names of the entry (`𝐋𝐌` at the label key `|cat| + t`), the codes of the entries at the rows of the
children, and the children earlier, and with the values of the children equal to those of the entries at their rows,
the index of the local label of the entry is its index in the layout and the members there and at the direction
classes of the children are those of the layout. -/
theorem plusC1GivenL_build {x : Input D} {r : Record}
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (hlP : ∀ (l : ℕ) (y : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D),
      lP.run (l, y) = (𝐋𝐲).labIdx r' y.2 (𝐤𝐭 y.2 y.1.1) l)
    (hbase : ∀ y, baseP.run y = (𝐋𝐲).discBase r' y.2)
    {p : Word} {lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p lam b)
    (ha : arrP.run (x, t) = itemsClip (𝐚 r b)) (hb : ArrCode.Bnd Dn N (𝐚 r b, [[]]))
    {u : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)} {Λ' : Expr 𝐄𝐦 u (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1}
    {μΛF : Fin r' → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ'}
    {μΛ : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ'}
    {kk : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {lab : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (𝐁 r b).Local (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {fill : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (𝐁 r b).Filling (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {innerV : Fin (𝐁 r b).holes → Fin (plusML X (routeTyping X) (concExtra X)).blocks →
      (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusML X (routeTyping X) (concExtra X)).PRow}
    {innerTop : Fin (𝐁 r b).holes → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    (F : SafeC1Facts (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦) (plusTwist X (routeTyping X) (concExtra X))
      (𝐡𝐫) (plusAct X (routeTyping X) (concExtra X)) dir topP
      (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] Λ' μΛF
      (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
      (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
      (fun l _ => c1CondOf (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
        (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X))
        (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
        (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) l)
      (plusFoldDom X H.concrete words x) (𝐕 x t) μΛ kk lab fill (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) innerV innerTop
      (fun j c z => 𝐂𝐝 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z)
      (fun j c => 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t))
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X))
        (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋𝐭 x t ht).2.2.1 * 1) (𝐋𝐭 x t ht).2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐈 x t ht) l))
    (hbridge : ∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, plusFoldDom X H.concrete words x z →
      𝐕 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerV j c z) :
    PlusC1GivenPremisesL X H arrP bankP exP dir topP brep itemsF tailF baseP lP x r ht
      (plusFoldDom X H.concrete words x) (𝐕 x t) (𝐑𝐃 x) := by
  have hnk : 𝐤𝐭 x t < ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length +
      ((plusNkP X ep isA c1KeyP).run x).length := by
    rw [plusNkP_run, List.length_mapIdx, he, List.length_map]
    omega
  refine ⟨p, lam, b, hδ, ha, hb, u, Λ', μΛF, μΛ, kk, lab, fill, fun z => 𝐋𝐌 x (𝐤𝐭 x t) z, innerV, innerTop,
    fun j c z => 𝐂𝐝 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z, F, hLm, ?_, ?_, ?_⟩
  · intro l
    rw [hlP, hbase]
    exact plusTable_labIdx_lt (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) (x₀ := x₀) (restP := plusRestP X ep) (Δ := plusRunDisc' X H.concrete (plusSeamCands X)) (leaf := plusRunLeaf X) (stations := plusRunStations' X H.concrete (plusSeamCands X)) (nk := fun x => (plusNkP X ep isA c1KeyP).run x) (x := x) (hi := hnk) (hl := l.isLt) (t := t) ..
  · intro l z
    rw [hlP, plusTable_layout_lab (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) (x₀ := x₀) (restP := plusRestP X ep) (Δ := plusRunDisc' X H.concrete (plusSeamCands X)) (leaf := plusRunLeaf X) (stations := plusRunStations' X H.concrete (plusSeamCands X)) (nk := fun x => (plusNkP X ep isA c1KeyP).run x) (words := words) (hK := hK) (hKS := hKS) (hKp := hKp) (hM := hM) (h12 := h12) (hK1 := hK1) (hid := hidR X (plusHidR X x₀)) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (chooseP := chooseP) (out := out) (frZ := frZ) (dfl := dfl) (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) (st₀ := reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1) (x := x) (hi := hnk) (hl := l.isLt) (z := z) ..]
    exact and_congr_right fun _ => Fin.val_eq_val _ _
  · intro j c hjc κ z
    rw [hbase, plusTable_layout_dir (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) (x₀ := x₀) (restP := plusRestP X ep) (Δ := plusRunDisc' X H.concrete (plusSeamCands X)) (leaf := plusRunLeaf X) (stations := plusRunStations' X H.concrete (plusSeamCands X)) (nk := fun x => (plusNkP X ep isA c1KeyP).run x) (words := words) (hK := hK) (hKS := hKS) (hKp := hKp) (hM := hM) (h12 := h12) (hK1 := hK1) (hid := hidR X (plusHidR X x₀)) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (chooseP := chooseP) (out := out) (frZ := frZ) (dfl := dfl) (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) (st₀ := reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1) (x := x) (i := 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) (hi := by
      show _ < (plusRunList' X H.concrete (plusSeamCands X) x).length + 1
      omega) (κ := κ) (z := z) ..]
    constructor
    · rintro ⟨hd, hv, hc⟩
      exact ⟨hd, by rwa [← hbridge j c hjc z hd], hc⟩
    · rintro ⟨hd, hv, hc⟩
      exact ⟨hd, by rwa [hbridge j c hjc z hd], hc⟩

/-- **The choice at the entries of Rule 1**: the map of the key with names of the entry (the label key `|cat| + t`),
read by the query of the labels. -/
def plusC1ChooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r') :=
  (plusLabQHP X H.concrete x₀ (plusRestP X ep) hK hKp h12 (plusNkLabP X (plusNkP X ep isA c1KeyP))
    (plusHidQP X H.concrete hM (plusNkP X ep isA c1KeyP) (plusHidRootP X H.concrete x₀))).comp
    ((((projectFirst _ _).comp (projectFirst _ _)).fanout
      (natAddP (plusCatLenQP X H.concrete x₀ (plusRestP X ep)) ((projectSecond _ _).comp (projectFirst _ _)))).fanout
      (projectSecond _ _))

/-- **The choice at the entries of Rule 1 is the map of the key with names of the entry** on `Inv`. -/
theorem plusC1ChooseP_read (x : Input D) (t : ℕ) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝)
    (hz : plusFoldDom X H.concrete words x z) :
    (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA)
      (c1KeyP := c1KeyP)).run ((x, t), List.ofFn z) = 𝐋𝐌 x (𝐤𝐭 x t) z := by
  simp only [plusC1ChooseP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, natAddP_run,
    plusCatLenQP, lengthFramedList_run]
  exact plusLabQHP_read X H.concrete x₀ (plusRestP X ep) hK hKp hM h12 (hidR X (plusHidR X x₀)) words
    (fun x => (plusNkP X ep isA c1KeyP).run x) _ _ (plusNkLabP_run X _ _ (fun _ => rfl))
    (plusHidQP_read X H.concrete hM (hidR X (plusHidR X x₀)) words _ _ _ (fun _ => rfl)
      (plusHidRootP_hhid X H.concrete x₀ words)) x _ z hz

set_option maxHeartbeats 4000000 in
/-- **The premises of the fact `hstep` of an entry of Rule 1 from the facts of its key**: with the choice the map of the
key with names of the entry on `Inv`, the directions of the values among the directions and at most `HbA` rows, the
codes at the hole stations are those of the rows of the children (`c1CandRowsP_code_lt'`), which are earlier. -/
theorem plusC1StepL_build {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p lam b)
    (ha : arrP.run (x, t) = itemsClip (𝐚 r b)) (hb : ArrCode.Bnd Dn N (𝐚 r b, [[]]))
    {u : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)} {Λ' : Expr 𝐄𝐦 u (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1}
    {μΛF : Fin r' → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ'}
    {μΛ : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ'}
    {kk : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {lab : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (𝐁 r b).Local (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {fill : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (𝐁 r b).Filling (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {innerV : Fin (𝐁 r b).holes → Fin (plusML X (routeTyping X) (concExtra X)).blocks →
      (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusML X (routeTyping X) (concExtra X)).PRow}
    {innerTop : Fin (𝐁 r b).holes → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    (F : SafeC1Facts (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦) (plusTwist X (routeTyping X) (concExtra X))
      (𝐡𝐫) (plusAct X (routeTyping X) (concExtra X)) dir topP
      (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] Λ' μΛF
      (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
      (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
      (fun l _ => c1CondOf (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
        (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X))
        (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
        (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) l)
      (plusFoldDom X H.concrete words x) (𝐕 x t) μΛ kk lab fill (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) innerV innerTop
      (fun j c z => 𝐂𝐝 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z)
      (fun j c => 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t))
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
      (plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X))
        (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫)
        (leftLift (𝐓𝐋𝐔).σ u (𝐋𝐭 x t ht).2.2.1 * 1) (𝐋𝐭 x t ht).2.2.1 Λ' (μΛF l) 1 1) =
        a • brep (bankP.run (𝐈 x t ht) l))
    (hrange : ∀ z, plusFoldDom X H.concrete words x z → lineDir (routeLetters X).K.K (𝐕 x t z) ∈ Set.range dir)
    (HbA : ℕ)
    (hchoose : ∀ z, plusFoldDom X H.concrete words x z → chooseP.run ((x, t), List.ofFn z) = 𝐋𝐌 x (𝐤𝐭 x t) z)
    (hlenb : ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD (chooseP.run ((x, t), List.ofFn z)) []).length ≤ HbA) :
    PlusC1StepPremises X H arrP bankP exP dir topP brep itemsF tailF x r ht HbA
      (plusFoldDom X H.concrete words x) (𝐕 x t) (fun z => chooseP.run ((x, t), List.ofFn z))
      (fun z => (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD (chooseP.run ((x, t), List.ofFn z)) []).map
        fun p => 𝐂𝐝 x p z) := by
  refine ⟨b, ha, hb, u, Λ', μΛF, μΛ, kk, lab, fill, fun z => 𝐋𝐌 x (𝐤𝐭 x t) z, innerV, innerTop,
    fun j c z => 𝐂𝐝 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z, fun j c => 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t, F, hLm, hrange,
    fun z hz hne => ⟨(hchoose z hz).symm, by simpa only [List.length_map] using hlenb z hz hne, fun j => ?_⟩⟩
  have hlt := F.hvisit z hz hne j
  have ha' : (c1ArrInP X arrP).run (𝐈 x t ht) = itemsClip (𝐚 r b) := by rw [c1ArrInP_run]; exact ha
  exact c1CandRowsP_code_lt' X H ep (c1ArrInP X arrP) h he ht hδ ha' hb j _ hlt
    (chooseP.run ((x, t), List.ofFn z)) (fun p => 𝐂𝐝 x p z) 0

set_option maxHeartbeats 4000000 in
/-- **The facts of the key of an entry of Rule 1**: the values, inner values, inner tops, decoding and condition of
the key, with the codes of the children from the induction over the entries (their directions and top labels) at the
values of the children equal to those of the entries at their rows, and the children earlier where the value does not
vanish (`childRunVisit'`). -/
theorem plusC1Facts_build {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p lam b)
    {u : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)} {Λ' : Expr 𝐄𝐦 u (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1}
    {μΛF : Fin r' → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ'}
    {μΛ : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ'}
    {kk : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {lab : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (𝐁 r b).Local (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {fill : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (𝐁 r b).Filling (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    {innerV : Fin (𝐁 r b).holes → Fin (plusML X (routeTyping X) (concExtra X)).blocks →
      (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusML X (routeTyping X) (concExtra X)).PRow}
    {innerTop : Fin (𝐁 r b).holes → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms}
    (hval : ∀ z, (plusFoldDom X H.concrete words x) z → 𝐕 x t z = rule1Lam (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐫𝐝 𝐡𝐫 (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 Λ' (μΛ z) (kk z)
      (𝐁 r b) (lab z) (c1Vals (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐫𝐝 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐁 r b) (lab z) (fill z)))
    (hinner : C1InnerValsHyp (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] lab fill innerV)
    (htops : C1InnerTopsHyp (M := (plusML X (routeTyping X) (concExtra X))) 𝐓𝐋𝐔 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] lab innerTop)
    (hdec : C1DecodeHyp (M := (plusML X (routeTyping X) (concExtra X))) 𝐓𝐋𝐔 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛ lab (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) μΛF
      (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1))
    (hcond : ∀ z, (plusFoldDom X H.concrete words x) z → (∀ j, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j (c1HoleSts 𝐓𝐋𝐔 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] (lab z) j) < t) →
      (∀ j, innerV j (c1HoleSts 𝐓𝐋𝐔 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] (lab z) j) z ≠ 0) →
      (c1Cond (laws := plusTD_laws X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛ kk lab z ↔
        c1CondOf (plusTD_laws X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
          (𝐋𝐌 x (𝐤𝐭 x t) z)))
    (Q : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Prop)
    (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (ih : ∀ t' < t, ∀ z, (plusFoldDom X H.concrete words x) z → 𝐕 x t' z ≠ 0 →
      (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z)
    (hQtop : ∀ t' z, Q x t' z → topP (𝐂𝐝 x t' z) = keyTop x t' z)
    (hbridge : ∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, (plusFoldDom X H.concrete words x) z →
      𝐕 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerV j c z)
    (htopB : ∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, (plusFoldDom X H.concrete words x) z → innerV j c z ≠ 0 →
      keyTop x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerTop j z) :
    SafeC1Facts (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦) (plusTwist X (routeTyping X) (concExtra X))
      (𝐡𝐫) (plusAct X (routeTyping X) (concExtra X)) dir topP
      (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] Λ' μΛF
      (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
      (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
      (fun l _ => c1CondOf (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
        (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X))
        (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)
        (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) l)
      (plusFoldDom X H.concrete words x) (𝐕 x t) μΛ kk lab fill (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) innerV innerTop
      (fun j c z => 𝐂𝐝 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z)
      (fun j c => 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t) := by
  refine ⟨hval, hinner, htops, ?_, ?_, hdec, ?_, hcond⟩
  · intro z hz j c hok hne
    have hv : 𝐕 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z ≠ 0 := by rwa [hbridge j c hok z hz]
    rw [hQtop _ _ (ih _ hok z hz hv).2, htopB j c hok z hz hne]
  · intro z hz j c hok hne
    rw [← hbridge j c hok z hz] at hne ⊢
    exact (ih _ hok z hz hne).1
  · intro z hz hne j
    exact childRunVisit' X H h ht (by simp only [ChildBody, Bool.false_eq_true, ite_false]; exact ⟨p, hδ⟩) Λ'
      (μΛ z) (kk z) (lab z) _ (by rwa [hval z hz] at hne) j

end SymPlGH.Paper.Section14Record

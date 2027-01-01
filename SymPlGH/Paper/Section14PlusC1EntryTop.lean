module

public import SymPlGH.Paper.Section14PlusTableFinalQC4
public import SymPlGH.Paper.Section14PlusC1EntryFacts
public import SymPlGH.Paper.Section14PlusC1SeamDir
public import SymPlGH.Paper.Section14PlusC1SeamRootRun
public import SymPlGH.Paper.Section14PlusC1DecodeKey
public import SymPlGH.Paper.Section14PlusC1KeyValNoneOn
public import SymPlGH.Paper.Section14PlusC1DecodeNone



/-!
# Lemma 14.36 at the table of `D⁺`: the facts of an entry of Rule 1 with the list of the entry

The facts of an entry of Rule 1 (`plusC1D_entry_some`, `plusC1D_entry_none`), with two more: the list `kk` of the
entry at a tuple of the domain is the top label of the key of the entry read at the data of the root (`g_Δ`), and the
list of `Λ'` at every local label is the list `lamTop` of the member that the bank assigns to it (`g_Λ`): where the
programs of Rule 1 give these lists, `plusC1D_entry_someT` and `plusC1D_entry_noneT`.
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


/-! ## The top label of the labels read with mirrors and with readers replaced -/

section TopLemmas

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation}

/-- **The top label is kept by reading with mirrors and replacing readers.** -/
theorem top_dropMirrorLab_dropLab (Rd : RecordDatum Lp) (Q : ℕ → Bool) {u v : List (Fin Rd.letters)}
    (e : Expr Rd.signature u v) (ℓ : Expr.Labels Rd.Perms Rd.readerCount e) :
    Expr.top (dropReads Q (Rd.toMirrors e)) (dropMirrorLab Rd Q e (dropLab Q e ℓ)) = Expr.top e ℓ := by
  unfold dropMirrorLab
  have key : ∀ (e₂ : Expr Rd.withMirrors.signature u v) (h : Rd.toMirrors (dropReads Q e) = e₂),
      Expr.top e₂ (cast (congrArg (Expr.Labels Rd.withMirrors.Perms Rd.withMirrors.readerCount) h)
        (Rd.labelsToMirrors (dropReads Q e) (dropLab Q e ℓ))) =
      Expr.top (Rd.toMirrors (dropReads Q e)) (Rd.labelsToMirrors (dropReads Q e) (dropLab Q e ℓ)) := by
    intro e₂ h
    subst h
    rfl
  rw [key _ (toMirrors_dropReads Rd Q e)]
  exact (Expr.top_labelsMap (G := Rd.Perms) (readers := Rd.readerCount) Rd.embedIdx Rd.input_embedIdx
    Rd.output_embedIdx _ _).trans (top_dropLab Q e ℓ)

end TopLemmas

set_option maxHeartbeats 4000000 in
/-- **The list of a key of Rule 1 is the top label of its disc**: at labels of the disc `e = comp eΛ₀ eb₀`, the
list at the top of the composite read with mirrors with the colour readers replaced is the top label of `e`. -/
theorem c1KeyTop_plusMu_cast {u w v : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)}
    {eΛ₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature u w}
    {eb₀ : Expr (plusRD X (routeTyping X) (concExtra X)).signature w v} (Q : ℕ → Bool)
    {e : Expr (plusRD X (routeTyping X) (concExtra X)).signature u v} (he : e = Expr.comp eΛ₀ eb₀)
    (ℓ : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms
      (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a) e) :
    (c1PlusMu (eΛ₀ := eΛ₀) (eb₀ := eb₀) Q (cast (congrArg (Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms
      (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)) he) ℓ)).1 = Expr.top e ℓ := by
  subst he
  change Expr.top (dropReads Q ((plusRD X (routeTyping X) (concExtra X)).toMirrors (Expr.comp eΛ₀ eb₀)))
    (dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q (Expr.comp eΛ₀ eb₀) (dropLab Q (Expr.comp eΛ₀ eb₀) ℓ)) = _
  exact top_dropMirrorLab_dropLab (plusRD X (routeTyping X) (concExtra X)) Q _ ℓ

attribute [local irreducible] routeKeyData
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
  (wB cB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')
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
  plusTextValOf X (plusRootReadVal X (plusSeamFrZ X (Cp := Cp)) dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X (plusSeamFrZ X (Cp := Cp)) dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := (reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) 1))

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X H.concrete Sh 𝐄𝐆 (plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB) out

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
/-- The dual datum of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

attribute [local irreducible] plusCore plusTD in
set_option maxHeartbeats 4000000 in
/-- **The facts of an entry of Rule 1 with a local tensor** (Lemma 14.50, in the proof of Lemma 14.36): at an input
with an outcome whose text closes, at an entry `.local p (some l) b` of the list at the root with seams, when the
arrangement program prints the items of `b`, the code of `b` is bounded, the programs of Rule 1 give the local data of
the key at the local label (`hprog`: the turns covering the hidden readers, the codes of the variables, the names at the
listed turns, the numbers of the front at the legs, the items and the last leg, and the bank vectors), and the rows
of the chosen fold are at most `HbA`, the facts of the entry hold with the front numbers `plusSeamFrZ`. -/
theorem plusC1D_entry_someT (HbA : ℕ) (lamTop : Fin nb → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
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
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {l : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p (some l) b)
    (harrP : arrP.run (x, t) = itemsClip (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])).1)
    (hbnd : ArrCode.Bnd Dn N (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])))
    (hclose : ∃ tT : PlusClosedText X Cp r, plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (hprog : ∀ (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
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
            lamTop (bankP.run (𝐈 x t ht) l)))
    (hlenb : ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z)) []).length ≤ HbA) :
∃ (p : Word) (lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))) (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
    ((𝐋𝐭 x t ht).1 = .local p lam b) ∧
    (arrP.run (x, t) = itemsClip (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])).1) ∧
    (ArrCode.Bnd Dn N (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]]))) ∧
    ∃ (u : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (Λ' : Expr 𝐄𝐦 u (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1) (μΛF : Fin r' → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ') (μΛ : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ') (kk : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms) (lab : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (𝐁 r b).Local (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms) (fill : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (𝐁 r b).Filling (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms) (innerV : Fin (𝐁 r b).holes → Fin (plusML X (routeTyping X) (concExtra X)).blocks → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusML X (routeTyping X) (concExtra X)).PRow) (innerTop : Fin (𝐁 r b).holes → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms),
    (∀ z, (plusFoldDom X H.concrete words x) z → 𝐕 x t z = rule1Lam (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐫𝐝 𝐡𝐫 (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 Λ' (μΛ z) (kk z) (𝐁 r b) (lab z) (c1Vals (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐫𝐝 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐁 r b) (lab z) (fill z))) ∧
    (C1InnerValsHyp (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] lab fill innerV) ∧
    (C1InnerTopsHyp (M := (plusML X (routeTyping X) (concExtra X))) 𝐓𝐋𝐔 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] lab innerTop) ∧
    (C1DecodeHyp (M := (plusML X (routeTyping X) (concExtra X))) 𝐓𝐋𝐔 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛ lab (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)) ∧
    (∀ z, (plusFoldDom X H.concrete words x) z → (∀ j, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j (c1HoleSts 𝐓𝐋𝐔 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] (lab z) j) < t) → (∀ j, innerV j (c1HoleSts 𝐓𝐋𝐔 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] (lab z) j) z ≠ 0) → (c1Cond (laws := plusTD_laws X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛ kk lab z ↔ c1CondOf (plusTD_laws X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (𝐋𝐌 x (𝐤𝐭 x t) z))) ∧
    (∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧ (plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X)) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ u (𝐋𝐭 x t ht).2.2.1 * 1) (𝐋𝐭 x t ht).2.2.1 Λ' (μΛF l) 1 1) = a • brep (bankP.run (𝐈 x t ht) l)) ∧
    (∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, (plusFoldDom X H.concrete words x) z → 𝐕 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerV j c z) ∧
    (∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, (plusFoldDom X H.concrete words x) z → innerV j c z ≠ 0 → (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerTop j z) ∧
    (∀ z, plusFoldDom X H.concrete words x z → lineDir (routeLetters X).K.K (𝐕 x t z) ∈ Set.range (plusFoldDirP X Cp₀ finite (r' := r'))) ∧
    (∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z)) []).length ≤ HbA) ∧
    (∀ z, plusFoldDom X H.concrete words x z → kk z = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z) ∧
    (∀ l, Expr.top Λ' (μΛF l) = lamTop (bankP.run (𝐈 x t ht) l)) := by
  obtain ⟨tT, hT⟩ := hclose
  have hmem : (𝐋𝐭 x t ht) ∈ plusRunList' X H.concrete (plusSeamCands X) x := List.getElem_mem ht
  obtain ⟨hP, hv, hpd, hold⟩ := plusSeamListKey_facts X H h hmem
  have hb : ChildBody (𝐋𝐭 x t ht).1 false (some l) b := ⟨p, hδ⟩
  obtain ⟨hlegs, hwords, hpdb, hvb⟩ := plusSeamChildBody_facts X H h ht hb
  have hR := plusRootRunOf_expand X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) hT
  have hrel := plusRootRunOf_rel X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) words hpair hβ hT
  have hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht) :=
    plusKeyValid_seam X H.concrete hR (plusHidOn X r (𝐭𝐃 x r tT)) (plusListKey_mem_seam X H.concrete x ht)
      (𝐋𝐭 x t ht).2.2
  obtain ⟨w, eΛ₀, eb₀, pΛ, pb, -, heb, he₀⟩ := plusKeyC1_split X (plusHidOn X) hex hδ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Bool, ∀ i, Q i = plusColourCoordsOn X r (𝐭𝐃 x r tT) (i + hex.choose.o) :=
    ⟨_, fun _ => rfl⟩
  have harr := plusC1Body_arrOf X r b eΛ₀ heb hlegs hwords Q
  have hfront := plusKeyFront_old X hex hP hv hpd hold
  have hlift := plusSeamListKey_lift X H h hR (plusHidOn X r (𝐭𝐃 x r tT)) hmem hex.choose hex.choose_spec
  obtain ⟨wc, js, codeF, nmF, numOf, hcov, hcode, hnm, hnum, hitems, htail, hLm, hlamS⟩ :=
    hprog tT hT hex eΛ₀ eb₀ he₀ Q hQ harr
  have hfit := plus_bodyFits (Cat := concreteCat X) (ws := r.program) hP b heb hlegs hpdb hvb
  refine ⟨p, some l, b, hδ, harrP, hbnd, hex.choose.u,
    c1KeyLam 𝐡𝐰 𝐥𝐰 b (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀) harr,
    c1MuLamOf (𝐭𝐃 x r tT).E 𝐡𝐰 𝐥𝐰 b Q harr hex.choose.o (𝐋𝐭 x t ht).2.2.1 codeF (c1NameOfTurns wc js nmF),
    fun z => c1KeyMuLam 𝐡𝐰 𝐥𝐰 b _ _ harr
      (c1PlusMu Q (cast (congrArg (Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)) he₀)
        (hex.choose.lab (𝐳𝐃 hT z)))),
    fun z => c1KeyTop _ _
      (c1PlusMu Q (cast (congrArg (Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)) he₀)
        (hex.choose.lab (𝐳𝐃 hT z)))),
    fun z => c1KeyLab 𝐡𝐰 𝐥𝐰 b _ _ harr
      (c1PlusMu Q (cast (congrArg (Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)) he₀)
        (hex.choose.lab (𝐳𝐃 hT z))))
      (frontOfNums hex.choose.v (𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))) (frontOfNums_letters _ _),
    fun z => c1KeyFill 𝐡𝐰 𝐥𝐰 b _ _ harr
      (c1PlusMu Q (cast (congrArg (Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)) he₀)
        (hex.choose.lab (𝐳𝐃 hT z)))),
    fun j c z => plusC1InnerVOn X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
      (𝐋𝐭 x t ht).2.1 (𝐋𝐭 x t ht).2.2.1 (a := (𝐚 r b, [[]])) j c (𝐳𝐃 hT z),
    fun j z => plusC1InnerTopOn X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
      (𝐋𝐭 x t ht).2.1 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (a := (𝐚 r b, [[]])) j (𝐳𝐃 hT z),
    ?hval, ?hinner, ?htops, ?hdec, ?hcond, hLm, ?hbridge, ?htopB, ?hrange, hlenb, ?hkk, ?hlam⟩
  case hval =>
    exact plusC1_hval_seam X H.concrete 𝐅𝐙 dfl rd 𝛚₀ _ hT ht hδ hex eΛ₀ eb₀ he₀ hfront hlegs Q hQ harr hrel _
      (fun _ => by with_unfolding_all rfl) _ (fun _ => frontOfNums_letters _ _) (fun _ => rfl)
  case hinner =>
    exact (plusC1_inner_tops_seam X H.concrete 𝐅𝐙 dfl rd (words := words) hT ht hex eΛ₀ eb₀ he₀ hfit Q hQ harr
      (plusRunLeaf X) (plusCapV (concreteCat X) r.program 𝐡𝐝 (𝐭𝐃 x r tT).E)
      (fun z i a => plusPresNum ((concreteCat X).plusProgram r.program) (𝐭𝐃 x r tT).hE (plusHidOn X r (𝐭𝐃 x r tT)) z i a)
      (fun q => plusKeyFrontVars X r (𝐭𝐃 x r tT).E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) q)
      (fun _ _ => rfl) (plusSeam_hlook_some X H _ h ht hδ) (𝐋𝐭 x t ht).2.2.2
      (fun j c' => plusKeyValid_seam X H.concrete hR (plusHidOn X r (𝐭𝐃 x r tT)) (plusChildKey_mem_seam X H h ht hb j).1 _)
      hrel _ (fun _ => by with_unfolding_all rfl) _ (fun _ => frontOfNums_letters _ _) (fun _ => rfl)).1
  case htops =>
    exact (plusC1_inner_tops_seam X H.concrete 𝐅𝐙 dfl rd (words := words) hT ht hex eΛ₀ eb₀ he₀ hfit Q hQ harr
      (plusRunLeaf X) (plusCapV (concreteCat X) r.program 𝐡𝐝 (𝐭𝐃 x r tT).E)
      (fun z i a => plusPresNum ((concreteCat X).plusProgram r.program) (𝐭𝐃 x r tT).hE (plusHidOn X r (𝐭𝐃 x r tT)) z i a)
      (fun q => plusKeyFrontVars X r (𝐭𝐃 x r tT).E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) q)
      (fun _ _ => rfl) (plusSeam_hlook_some X H _ h ht hδ) (𝐋𝐭 x t ht).2.2.2
      (fun j c' => plusKeyValid_seam X H.concrete hR (plusHidOn X r (𝐭𝐃 x r tT)) (plusChildKey_mem_seam X H h ht hb j).1 _)
      hrel _ (fun _ => by with_unfolding_all rfl) _ (fun _ => frontOfNums_letters _ _) (fun _ => rfl)).2
  case hdec =>
    rw [hitems, htail]
    exact c1DecodeHyp_key X (plusHidOn X) hex eΛ₀ eb₀ he₀ hlift 𝐡𝐰 𝐥𝐰 b Q harr wc js hcov
      (plusFoldDom X H.concrete words x) (fun z => 𝐳𝐃 hT z) (fun z => 𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))
      (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) codeF nmF numOf hcode hnm hnum
  case hcond =>
    rw [hitems, htail]
    exact c1Cond_iff_key X (plusHidOn X) hex eΛ₀ eb₀ he₀ hlift 𝐡𝐰 𝐥𝐰 b Q harr 𝐦 (plusTwist X (routeTyping X) (concExtra X))
      (𝐋𝐭 x t ht).2.2.2 (plusFoldDom X H.concrete words x) (fun z => 𝐳𝐃 hT z)
      (fun z => 𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z)) (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) _ _ _
      (c1DecodeHyp_key X (plusHidOn X) hex eΛ₀ eb₀ he₀ hlift 𝐡𝐰 𝐥𝐰 b Q harr wc js hcov
        (plusFoldDom X H.concrete words x) (fun z => 𝐳𝐃 hT z) (fun z => 𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))
        (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) codeF nmF numOf hcode hnm hnum)
      (fun z => c1KeyTop _ _
        (c1PlusMu Q (cast (congrArg (Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)) he₀)
          (hex.choose.lab (𝐳𝐃 hT z)))))
      (fun _ _ => rfl) (r := 1) (fun j c => 𝐢𝐝𝐱 x t ht (some l) b (𝐁 r b) j c < t)
      (fun j c z => plusC1InnerVOn X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
        (𝐋𝐭 x t ht).2.1 (𝐋𝐭 x t ht).2.2.1 (a := (𝐚 r b, [[]])) j c (𝐳𝐃 hT z)) (fun _ _ _ => 0)
  case hbridge =>
    intro j c hlt z hz
    exact plusGateVal_seam_idx_dom X H.concrete 𝐅𝐙 dfl rd 𝛚₀ _ hT ht (plusChildKey_mem_seam X H h ht hb j).1 hlt hrel
      z hz
  case htopB =>
    intro j c hlt z hz _
    have hm := (plusChildKey_mem_seam X H h ht hb j).1
    obtain ⟨hlt', hidx⟩ := plusRunIndex'_key X H.concrete ht hm hlt
    have hd := (plusFoldDom_seam X H.concrete words hT z).mp hz
    obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
    show plusKeyTopAt X 𝐅𝐙 dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD _ _) z
      (words := words) = _
    rw [List.getD_eq_getElem _ _ hlt', hidx, plusKeyTopAt_seam X 𝐅𝐙 dfl H.concrete rd hT]
    erw [hℓ]
    show _ = (plusLab (runWs X Cp r) (𝐭𝐃 x r tT).hE ((rd x r tT).B.tuple (plusFoldTupleT X H.concrete hT z))).elim 1 _
    rw [hrel _ _ hd hℓ]
    exact plusKeyDiscSumOn_top_station X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) _ _ _ c (𝐋𝐭 x t ht).2.2.2
      (plusKeyValid_seam X H.concrete hR _ hm _) (hrel _ _ hd hℓ)
  case hrange =>
    exact fun z hz => plusDirCanonP_range_of_plusDir X Cp₀ finite _ (plusFoldDirP_range X Cp₀ finite hD)
      (plusGateVal_seam_dir_run X H 𝐅𝐙 dfl rd 𝛚₀ _ Cp₀ finite (plusDir X Cp₀ finite (plusPortBound X + 1))
        (Set.Subset.refl _) h hT hR hrel ht z hz)
  case hkk =>
    intro z hz
    have hd := (plusFoldDom_seam X H.concrete words hT z).mp hz
    obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
    show _ = plusKeyTopAt X 𝐅𝐙 dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t _) z
      (words := words)
    rw [List.getD_eq_getElem _ _ ht, plusKeyTopAt_seam X 𝐅𝐙 dfl H.concrete rd hT]
    erw [hℓ]
    refine Eq.trans ?_ (plusKeyDiscSumOn_top_of X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) hex
      (hrel _ _ hd hℓ)).symm
    exact c1KeyTop_plusMu_cast X Q he₀ _
  case hlam =>
    exact hlamS


set_option maxHeartbeats 4000000 in
/-- **The facts of an entry of Rule 1 without a local tensor** (Lemma 14.50, in the proof of Lemma 14.36): at an input
with an outcome whose text closes, at an entry `.local p none b` of the list at the root with seams, when the
arrangement program prints the items of `b`, the code of `b` is bounded, the programs of Rule 1 give the numbers of the
front at the legs, the items and the last leg (`hprog`), the bank vectors of the identity local tensor are given
(`hLm`), and the rows of the chosen fold are at most `HbA`, the facts of the entry hold with the front numbers
`plusSeamFrZ`, at the identity local tensor with the labels `1`. -/
theorem plusC1D_entry_noneT (HbA : ℕ) (lamTop : Fin nb → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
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
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : Word} {b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    (hδ : (𝐋𝐭 x t ht).1 = .local p none b)
    (harrP : arrP.run (x, t) = itemsClip (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])).1)
    (hbnd : ArrCode.Bnd Dn N (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])))
    (hclose : ∃ tT : PlusClosedText X Cp r, plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (hprog : ∀ (tT : PlusClosedText X Cp r) (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
      (hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht)),
      ∃ numOf : Fin r' → ℕ → ∀ a, Fin (𝐫𝐝 a),
        (∀ z, plusFoldDom X H.concrete words x z → ∀ m ∈ c1LegPosE (𝐚 r b) [[]],
          𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z) m = numOf (𝐋𝐌 x (𝐤𝐭 x t) z) m) ∧
        itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1 =
          (fun l => c1ItemsE (M := (plusML X (routeTyping X) (concExtra X))) (S := 𝐄𝐦) (𝐓𝐋𝐔) (𝐚 r b) [[]] (numOf l)) ∧
        tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1 =
          (fun l => c1TailE (R := 𝐓𝐃) (S := 𝐄𝐦) (𝐚 r b) [[]] (numOf l)))
    (hLm : ∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧ (plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X)) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1 (𝐋𝐭 x t ht).2.2.1 * 1) (𝐋𝐭 x t ht).2.2.1
          (Expr.id (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1) (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms) 1 1) =
            a • brep (bankP.run (𝐈 x t ht) l))
    (hlamN : ∀ l, lamTop (bankP.run (𝐈 x t ht) l) = 1)
    (hlenb : ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z)) []).length ≤ HbA) :
∃ (p : Word) (lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))) (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
    ((𝐋𝐭 x t ht).1 = .local p lam b) ∧
    (arrP.run (x, t) = itemsClip (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]])).1) ∧
    (ArrCode.Bnd Dn N (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ (𝐚 r b, [[]]))) ∧
    ∃ (u : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (Λ' : Expr 𝐄𝐦 u (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1) (μΛF : Fin r' → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ') (μΛ : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ') (kk : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms) (lab : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (𝐁 r b).Local (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms) (fill : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (𝐁 r b).Filling (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms) (innerV : Fin (𝐁 r b).holes → Fin (plusML X (routeTyping X) (concExtra X)).blocks → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusML X (routeTyping X) (concExtra X)).PRow) (innerTop : Fin (𝐁 r b).holes → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms),
    (∀ z, (plusFoldDom X H.concrete words x) z → 𝐕 x t z = rule1Lam (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐫𝐝 𝐡𝐫 (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 Λ' (μΛ z) (kk z) (𝐁 r b) (lab z) (c1Vals (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐫𝐝 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐁 r b) (lab z) (fill z))) ∧
    (C1InnerValsHyp (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] lab fill innerV) ∧
    (C1InnerTopsHyp (M := (plusML X (routeTyping X) (concExtra X))) 𝐓𝐋𝐔 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] lab innerTop) ∧
    (C1DecodeHyp (M := (plusML X (routeTyping X) (concExtra X))) 𝐓𝐋𝐔 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛ lab (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)) ∧
    (∀ z, (plusFoldDom X H.concrete words x) z → (∀ j, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j (c1HoleSts 𝐓𝐋𝐔 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] (lab z) j) < t) → (∀ j, innerV j (c1HoleSts 𝐓𝐋𝐔 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] (lab z) j) z ≠ 0) → (c1Cond (laws := plusTD_laws X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛ kk lab z ↔ c1CondOf (plusTD_laws X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (𝐋𝐌 x (𝐤𝐭 x t) z))) ∧
    (∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧ (plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X)) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ u (𝐋𝐭 x t ht).2.2.1 * 1) (𝐋𝐭 x t ht).2.2.1 Λ' (μΛF l) 1 1) = a • brep (bankP.run (𝐈 x t ht) l)) ∧
    (∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, (plusFoldDom X H.concrete words x) z → 𝐕 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerV j c z) ∧
    (∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, (plusFoldDom X H.concrete words x) z → innerV j c z ≠ 0 → (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerTop j z) ∧
    (∀ z, plusFoldDom X H.concrete words x z → lineDir (routeLetters X).K.K (𝐕 x t z) ∈ Set.range (plusFoldDirP X Cp₀ finite (r' := r'))) ∧
    (∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z)) []).length ≤ HbA) ∧
    (∀ z, plusFoldDom X H.concrete words x z → kk z = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z) ∧
    (∀ l, Expr.top Λ' (μΛF l) = lamTop (bankP.run (𝐈 x t ht) l)) := by
  obtain ⟨tT, hT⟩ := hclose
  have hmem : (𝐋𝐭 x t ht) ∈ plusRunList' X H.concrete (plusSeamCands X) x := List.getElem_mem ht
  obtain ⟨hP, hv, hpd, hold⟩ := plusSeamListKey_facts X H h hmem
  have hb : ChildBody (𝐋𝐭 x t ht).1 false none b := ⟨p, hδ⟩
  obtain ⟨hlegs, hwords, hpdb, hvb⟩ := plusSeamChildBody_facts X H h ht hb
  have hR := plusRootRunOf_expand X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) hT
  have hrel := plusRootRunOf_rel X H.concrete
    (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))))
    (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI))
    (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h)) words hpair hβ hT
  have hex : ∃ d : PlusDiscAtDataOn X r (𝐭𝐃 x r tT), d.Valid (plusHidOn X r (𝐭𝐃 x r tT)) (𝐋𝐭 x t ht) :=
    plusKeyValid_seam X H.concrete hR (plusHidOn X r (𝐭𝐃 x r tT)) (plusListKey_mem_seam X H.concrete x ht)
      (𝐋𝐭 x t ht).2.2
  have heb : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program (b.term (plusKinds (concreteCat X) r.program))) =
        some (⟨hex.choose.u, hex.choose.v, hex.choose.e⟩, hex.choose.ps) := by
    have h1 := hex.choose_spec.1
    have hk : (𝐋𝐭 x t ht).1.term (plusKinds (concreteCat X) r.program) = b.term (plusKinds (concreteCat X) r.program) := by
      rw [hδ]
      rfl
    unfold plusKeyFlat at h1
    rw [hk] at h1
    exact h1
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → Bool, ∀ i, Q i = plusColourCoordsOn X r (𝐭𝐃 x r tT) (i + hex.choose.o) :=
    ⟨_, fun _ => rfl⟩
  have harr : arrOf 𝐡𝐰 𝐥𝐰 b (dropReads Q ((plusRD X (routeTyping X) (concExtra X)).toMirrors hex.choose.e)) =
      some (𝐚 r b, [[]]) :=
    arrOf_dropReads 𝐡𝐰 𝐥𝐰 b _ (plus_arrOf_eq (Cat := concreteCat X) (ws := r.program) b heb hlegs hwords) Q
  have hfront := plusKeyFront_old X hex hP hv hpd hold
  have hlift := plusSeamListKey_lift X H h hR (plusHidOn X r (𝐭𝐃 x r tT)) hmem hex.choose hex.choose_spec
  have hDA := hex.choose_spec.2
  rw [← hlift] at hDA
  obtain ⟨numOf, hnum, hitems, htail⟩ := hprog tT hT hex
  have hfit := plus_bodyFits (Cat := concreteCat X) (ws := r.program) hP b heb hlegs hpdb hvb
  refine ⟨p, none, b, hδ, harrP, hbnd, (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1,
    Expr.id (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1, fun _ => (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms),
    fun _ => (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms),
    fun z => Expr.top (dropReads Q ((plusRD X (routeTyping X) (concExtra X)).toMirrors hex.choose.e))
      (dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
        (hex.choose.lab (𝐳𝐃 hT z)))),
    fun z => c1NoneLab 𝐡𝐰 𝐥𝐰 b _ harr
      (dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
        (hex.choose.lab (𝐳𝐃 hT z))))
      (frontOfNums hex.choose.v (𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))) (frontOfNums_letters _ _),
    fun z => c1NoneFill 𝐡𝐰 𝐥𝐰 b _ harr
      (dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
        (hex.choose.lab (𝐳𝐃 hT z)))),
    fun j c z => plusC1InnerVOnNone X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
      (𝐋𝐭 x t ht).2.1 (𝐋𝐭 x t ht).2.2.1 (a := (𝐚 r b, [[]])) j c (𝐳𝐃 hT z),
    fun j z => plusC1InnerTopOnNone X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
      (𝐋𝐭 x t ht).2.1 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (a := (𝐚 r b, [[]])) j (𝐳𝐃 hT z),
    ?hval, ?hinner, ?htops, ?hdec, ?hcond, hLm, ?hbridge, ?htopB, ?hrange, hlenb, ?hkk, ?hlam⟩
  case hval =>
    exact plusC1_hval_seam_none X H.concrete 𝐅𝐙 dfl rd 𝛚₀ _ hT ht hδ hex hfront Q hQ harr hrel (fun z => dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
        (hex.choose.lab (𝐳𝐃 hT z))))
      (fun _ => rfl) (fun z => frontOfNums hex.choose.v (𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))) (fun _ => frontOfNums_letters _ _) (fun _ => rfl)
  case hinner =>
    exact (plusC1_inner_tops_seam_none X H.concrete 𝐅𝐙 dfl rd (words := words) hT ht hex hfit Q hQ harr
      (plusRunLeaf X) (plusCapV (concreteCat X) r.program 𝐡𝐝 (𝐭𝐃 x r tT).E)
      (fun z i a => plusPresNum ((concreteCat X).plusProgram r.program) (𝐭𝐃 x r tT).hE (plusHidOn X r (𝐭𝐃 x r tT)) z i a)
      (fun q => plusKeyFrontVars X r (𝐭𝐃 x r tT).E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) q)
      (fun _ _ => rfl) (plusSeam_hlook_none X H _ h ht hδ) (𝐋𝐭 x t ht).2.2.2
      (fun j c' => plusKeyValid_seam X H.concrete hR (plusHidOn X r (𝐭𝐃 x r tT)) (plusChildKey_mem_seam X H h ht hb j).1 _)
      hrel (fun z => dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
        (hex.choose.lab (𝐳𝐃 hT z)))) (fun _ => rfl) (fun z => frontOfNums hex.choose.v (𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))) (fun _ => frontOfNums_letters _ _) (fun _ => rfl)).1
  case htops =>
    exact (plusC1_inner_tops_seam_none X H.concrete 𝐅𝐙 dfl rd (words := words) hT ht hex hfit Q hQ harr
      (plusRunLeaf X) (plusCapV (concreteCat X) r.program 𝐡𝐝 (𝐭𝐃 x r tT).E)
      (fun z i a => plusPresNum ((concreteCat X).plusProgram r.program) (𝐭𝐃 x r tT).hE (plusHidOn X r (𝐭𝐃 x r tT)) z i a)
      (fun q => plusKeyFrontVars X r (𝐭𝐃 x r tT).E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) q)
      (fun _ _ => rfl) (plusSeam_hlook_none X H _ h ht hδ) (𝐋𝐭 x t ht).2.2.2
      (fun j c' => plusKeyValid_seam X H.concrete hR (plusHidOn X r (𝐭𝐃 x r tT)) (plusChildKey_mem_seam X H h ht hb j).1 _)
      hrel (fun z => dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
        (hex.choose.lab (𝐳𝐃 hT z)))) (fun _ => rfl) (fun z => frontOfNums hex.choose.v (𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))) (fun _ => frontOfNums_letters _ _) (fun _ => rfl)).2
  case hdec =>
    rw [hitems, htail]
    exact c1DecodeHyp_none 𝐡𝐰 𝐥𝐰 b (plusHidOn X r (𝐭𝐃 x r tT)) Q hDA harr (plusFoldDom X H.concrete words x)
      (fun z => 𝐳𝐃 hT z) (fun z => dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
        (hex.choose.lab (𝐳𝐃 hT z)))) (fun _ _ => rfl) (fun z => 𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))
      (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) numOf hnum
  case hcond =>
    rw [hitems, htail]
    exact c1Cond_iff_none 𝐡𝐰 𝐥𝐰 b (plusHidOn X r (𝐭𝐃 x r tT)) Q hDA harr 𝐦 (plusTwist X (routeTyping X) (concExtra X))
      (𝐋𝐭 x t ht).2.2.2 (plusFoldDom X H.concrete words x) (fun z => 𝐳𝐃 hT z) _ (fun _ _ => rfl)
      (fun z => 𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z)) (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) _ _
      (c1DecodeHyp_none 𝐡𝐰 𝐥𝐰 b (plusHidOn X r (𝐭𝐃 x r tT)) Q hDA harr (plusFoldDom X H.concrete words x)
        (fun z => 𝐳𝐃 hT z) (fun z => dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
        (hex.choose.lab (𝐳𝐃 hT z)))) (fun _ _ => rfl) (fun z => 𝐅𝐙 r (𝐭𝐃 x r tT) (𝐋𝐭 x t ht) (𝐳𝐃 hT z))
        (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) numOf hnum)
      (fun z => Expr.top (dropReads Q ((plusRD X (routeTyping X) (concExtra X)).toMirrors hex.choose.e))
        (dropMirrorLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e (dropLab Q hex.choose.e
          (hex.choose.lab (𝐳𝐃 hT z)))))
      (fun _ _ => rfl) (r := 1) (fun j c => 𝐢𝐝𝐱 x t ht (none : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))) b (𝐁 r b) j c < t)
      (fun j c z => plusC1InnerVOnNone X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) (words := words) r (𝐭𝐃 x r tT) b
        (𝐋𝐭 x t ht).2.1 (𝐋𝐭 x t ht).2.2.1 (a := (𝐚 r b, [[]])) j c (𝐳𝐃 hT z)) (fun _ _ _ => 0)
  case hbridge =>
    intro j c hlt z hz
    exact plusGateVal_seam_idx_dom X H.concrete 𝐅𝐙 dfl rd 𝛚₀ _ hT ht (plusChildKey_mem_seam X H h ht hb j).1 hlt hrel
      z hz
  case htopB =>
    intro j c hlt z hz _
    have hm := (plusChildKey_mem_seam X H h ht hb j).1
    obtain ⟨hlt', hidx⟩ := plusRunIndex'_key X H.concrete ht hm hlt
    have hd := (plusFoldDom_seam X H.concrete words hT z).mp hz
    obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
    show plusKeyTopAt X 𝐅𝐙 dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD _ _) z
      (words := words) = _
    rw [List.getD_eq_getElem _ _ hlt', hidx, plusKeyTopAt_seam X 𝐅𝐙 dfl H.concrete rd hT]
    erw [hℓ]
    show _ = (plusLab (runWs X Cp r) (𝐭𝐃 x r tT).hE ((rd x r tT).B.tuple (plusFoldTupleT X H.concrete hT z))).elim 1 _
    rw [hrel _ _ hd hℓ]
    exact plusKeyDiscSumOn_top_station X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) _ _ _ c (𝐋𝐭 x t ht).2.2.2
      (plusKeyValid_seam X H.concrete hR _ hm _) (hrel _ _ hd hℓ)
  case hrange =>
    exact fun z hz => plusDirCanonP_range_of_plusDir X Cp₀ finite _ (plusFoldDirP_range X Cp₀ finite hD)
      (plusGateVal_seam_dir_run X H 𝐅𝐙 dfl rd 𝛚₀ _ Cp₀ finite (plusDir X Cp₀ finite (plusPortBound X + 1))
        (Set.Subset.refl _) h hT hR hrel ht z hz)
  case hkk =>
    intro z hz
    have hd := (plusFoldDom_seam X H.concrete words hT z).mp hz
    obtain ⟨ℓ, hℓ⟩ := plusLab_isSome (runWs X Cp r) tT.hE words hd
    show _ = plusKeyTopAt X 𝐅𝐙 dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t _) z
      (words := words)
    rw [List.getD_eq_getElem _ _ ht, plusKeyTopAt_seam X 𝐅𝐙 dfl H.concrete rd hT]
    erw [hℓ]
    refine Eq.trans ?_ (plusKeyDiscSumOn_top_of X (plusHidOn X) 𝐅𝐙 dfl (plusColourCoordsOn X) hex
      (hrel _ _ hd hℓ)).symm
    exact top_dropMirrorLab_dropLab (plusRD X (routeTyping X) (concExtra X)) Q hex.choose.e _
  case hlam =>
    exact fun l => (hlamN l).symm


end SymPlGH.Paper.Section14Record

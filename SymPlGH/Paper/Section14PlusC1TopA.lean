module

public import SymPlGH.Paper.Section14PlusC1EntryTop
public import SymPlGH.Paper.Section14PlusTableC1Build
public import SymPlGH.Paper.Section14PlusDiscSeamChildVisitCanon
public import SymPlGH.Paper.Section14PlusFoldShapes
public import SymPlGH.Paper.Section14PlusC1TopF
public import SymPlGH.Paper.Section14PlusC3Programs

/-!
# Lemma 14.36 at the table of `D⁺`: the top table of the entries of Rule 1

The codes of the fold are pairs of a direction part and a top part; at an entry of Rule 1 the top part of its code is
the table `plusC1TopF` (cut past `HbA` codes, `plusFoldTopCut`) at its shape, its local label and the codes of the
candidate keys inside. Its law: at every entry of Rule 1 where the value does not vanish and the earlier codes are
right, the table reads the top label of the key of the entry (`plusC1_topA_at_plus`), from the facts of the entry with
its list (`plusC1D_entry_someT`, `plusC1D_entry_noneT`) and `SafeC1Facts.kk_eq_tab`.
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

attribute [local irreducible] routeKeyData plusCore plusTD
set_option maxHeartbeats 2000000 in
/-- **The law of the top table of the entries of Rule 1** (Lemma 14.36, with Lemma 14.45 (NR3) and Lemma 14.50): with
the lists `lamTop` of the members of the family of local matrices, the table `plusC1TopF` cut past `HbA` codes reads,
at every entry of Rule 1 at an outcome, at a tuple of the domain where the value of the entry does not vanish and where
the earlier codes have the directions of their values and the top labels of their keys, the top label of the key of
the entry: `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`, the lists of the discs of the body read off the codes of the candidate keys
inside. -/
theorem plusC1_topA_at_plus (HbA : ℕ) (lamTop : Fin nb → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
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
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (𝐋' x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hI : ∀ a e ρ, itemsF (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ a) e ρ = itemsF a e ρ)
    (hT : ∀ a e ρ, tailF (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ a) e ρ = tailF a e ρ)
    (hQdef : ∀ x t z, Q x t z ↔ (plusFoldTop X (r' := r')) (𝐂𝐝 x t z) = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z)
    (hisA : ∀ y, isA.run y = decide ((plusC3TagP X).run y ≤ 1))
    (hclose : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∃ tT : PlusClosedText X Cp r, plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (hC1S' : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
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
            lamTop (bankP.run (𝐈 x t ht) l)))
    (hC1N' : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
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
    (hlenb : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), isA.run (𝐈 x t ht) = true →
      (∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z)) []).length ≤ HbA)) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • (plusFoldDirP X Cp₀ finite (r' := r')) (𝐂𝐝 x t' z)) ∧ Q x t' z) →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        (plusFoldTopCut X HbA (plusC1TopF X (routeTyping X) (concExtra X) (plusFoldDirP X Cp₀ finite (r' := r')) (plusFoldTop X (r' := r')) lamTop itemsF tailF)) ((c1ShapeP X arrP bankP exP).run (𝐈 x t ht)) ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z))
          ((((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z)) []).map
            fun p => 𝐂𝐝 x p z) = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z := by
  intro x r root h t ht hA ih z hz hv
  have htg : discTag (𝐋𝐭 x t ht).1 ≤ 1 := by
    have e := hisA (𝐈 x t ht)
    rw [hA] at e
    exact of_decide_eq_true e.symm
  obtain ⟨p, lam, b, hδ⟩ : ∃ p lam b, (𝐋𝐭 x t ht).1 = .local p lam b := by
    revert htg
    generalize (𝐋𝐭 x t ht).1 = δ
    intro htg
    cases δ with
    | «local» p lam b => exact ⟨p, lam, b, rfl⟩
    | _ => simp [discTag] at htg
  cases lam with
  | none =>
    obtain ⟨ha, hbd, hpr, hlm, hlamN⟩ := hC1N' x r root h t ht p b hδ
    obtain ⟨p', lam', b', hδ', ha', hb', u, Λ', μΛF, μΛ, kk, lab, fill, innerV, innerTop, hval, hinner, htops, hdec, hcond, hLm', hbridge, htopB, hrange, hlenb', hkk, hlam⟩ := plusC1D_entry_noneT (HbA := HbA) (lamTop := lamTop) (hD := hD) (hpair := hpair) (hβ := hβ) (h := h)
      (ht := ht) (hδ := hδ) (harrP := ha) (hbnd := hbd) (hclose := hclose x r root h) (hprog := hpr) (hLm := hlm)
      (hlamN := hlamN) (hlenb := hlenb x r root h t ht hA) ..
    have hlt : t < (ep.run x).length := by rw [he x r root h, List.length_map]; exact ht
    have hget : (ep.run x)[t] = plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht) := by
      simp only [he x r root h, List.getElem_map]
    have hch : (plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z) = 𝐋𝐌 x (𝐤𝐭 x t) z := by
      rw [plusChooseP_run X ep e₀ isA isB _ wB cB x t hlt, hget]
      simp only [hA, ↓reduceIte]
      exact plusC1ChooseP_read X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA)
        (c1KeyP := c1KeyP) (words := words) x t z hz
    have F := plusC1Facts_build (h := h) (ht := ht) (hδ := hδ') (hval := hval) (hinner := hinner) (htops := htops)
      (hdec := hdec) (hcond := hcond) (Q := Q) (keyTop := (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words))) (ih := ih)
      (hQtop := fun t' z hq => (hQdef x t' z).mp hq) (hbridge := hbridge) (htopB := htopB) (dir := (plusFoldDirP X Cp₀ finite (r' := r')))
      (topP := plusFoldTop X (r' := r')) (chooseP := (plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB)) ..
    have hs : (c1ShapeP X arrP bankP exP).run (𝐈 x t ht) =
        ((itemsClip (arrCanon (𝐓𝐋𝐔).σ (𝐚 r b', [[]])).1, exP.run (𝐈 x t ht)), bankP.run (𝐈 x t ht),
          (𝐋𝐭 x t ht).2.2.1, (𝐋𝐭 x t ht).2.2.2) := by
      rw [c1ShapeP_run]; rw [ha']; rfl
    have ha'' : (c1ArrInP X arrP).run (𝐈 x t ht) = itemsClip (arrCanon (𝐓𝐋𝐔).σ (𝐚 r b', [[]])).1 := by
      rw [c1ArrInP_run]; exact ha'
    have hlen := hlenb' z hz hv
    rw [plusFoldTopCut_of_le X HbA _ _ _ _ (by rw [List.length_map]; exact hlen), hs,
      plusC1TopF_shape X (routeTyping X) (concExtra X) _ _ lamTop itemsF tailF (𝐚 r b') hb' hI hT, hch, ← hkk z hz]
    refine (F.kk_eq_tab hz hv
      (fun j c => ((((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD (𝐋𝐌 x (𝐤𝐭 x t) z) []).map
        fun p => 𝐂𝐝 x p z).getD (j.val * (plusML X (routeTyping X) (concExtra X)).blocks + c.val) 0)
      (fun j => ?_) (fun l => lamTop (bankP.run (𝐈 x t ht) l)) (hlam (𝐋𝐌 x (𝐤𝐭 x t) z)).symm).symm
    exact c1CandRowsP_code_ltC' X H ep (c1ArrInP X arrP) h (he x r root h) ht hδ' ha'' hb' j _ (F.hvisit z hz hv j)
      (𝐋𝐌 x (𝐤𝐭 x t) z) (fun p => 𝐂𝐝 x p z) 0
  | some l =>
    obtain ⟨ha, hbd, hpr⟩ := hC1S' x r root h t ht p l b hδ
    obtain ⟨p', lam', b', hδ', ha', hb', u, Λ', μΛF, μΛ, kk, lab, fill, innerV, innerTop, hval, hinner, htops, hdec, hcond, hLm', hbridge, htopB, hrange, hlenb', hkk, hlam⟩ := plusC1D_entry_someT (HbA := HbA) (lamTop := lamTop) (hD := hD) (hpair := hpair) (hβ := hβ) (h := h)
      (ht := ht) (hδ := hδ) (harrP := ha) (hbnd := hbd) (hclose := hclose x r root h) (hprog := hpr)
      (hlenb := hlenb x r root h t ht hA) ..
    have hlt : t < (ep.run x).length := by rw [he x r root h, List.length_map]; exact ht
    have hget : (ep.run x)[t] = plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht) := by
      simp only [he x r root h, List.getElem_map]
    have hch : (plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z) = 𝐋𝐌 x (𝐤𝐭 x t) z := by
      rw [plusChooseP_run X ep e₀ isA isB _ wB cB x t hlt, hget]
      simp only [hA, ↓reduceIte]
      exact plusC1ChooseP_read X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA)
        (c1KeyP := c1KeyP) (words := words) x t z hz
    have F := plusC1Facts_build (h := h) (ht := ht) (hδ := hδ') (hval := hval) (hinner := hinner) (htops := htops)
      (hdec := hdec) (hcond := hcond) (Q := Q) (keyTop := (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X (plusSeamFrZ X (Cp := Cp)) dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words))) (ih := ih)
      (hQtop := fun t' z hq => (hQdef x t' z).mp hq) (hbridge := hbridge) (htopB := htopB) (dir := (plusFoldDirP X Cp₀ finite (r' := r')))
      (topP := plusFoldTop X (r' := r')) (chooseP := (plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB)) ..
    have hs : (c1ShapeP X arrP bankP exP).run (𝐈 x t ht) =
        ((itemsClip (arrCanon (𝐓𝐋𝐔).σ (𝐚 r b', [[]])).1, exP.run (𝐈 x t ht)), bankP.run (𝐈 x t ht),
          (𝐋𝐭 x t ht).2.2.1, (𝐋𝐭 x t ht).2.2.2) := by
      rw [c1ShapeP_run]; rw [ha']; rfl
    have ha'' : (c1ArrInP X arrP).run (𝐈 x t ht) = itemsClip (arrCanon (𝐓𝐋𝐔).σ (𝐚 r b', [[]])).1 := by
      rw [c1ArrInP_run]; exact ha'
    have hlen := hlenb' z hz hv
    rw [plusFoldTopCut_of_le X HbA _ _ _ _ (by rw [List.length_map]; exact hlen), hs,
      plusC1TopF_shape X (routeTyping X) (concExtra X) _ _ lamTop itemsF tailF (𝐚 r b') hb' hI hT, hch, ← hkk z hz]
    refine (F.kk_eq_tab hz hv
      (fun j c => ((((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD (𝐋𝐌 x (𝐤𝐭 x t) z) []).map
        fun p => 𝐂𝐝 x p z).getD (j.val * (plusML X (routeTyping X) (concExtra X)).blocks + c.val) 0)
      (fun j => ?_) (fun l => lamTop (bankP.run (𝐈 x t ht) l)) (hlam (𝐋𝐌 x (𝐤𝐭 x t) z)).symm).symm
    exact c1CandRowsP_code_ltC' X H ep (c1ArrInP X arrP) h (he x r root h) ht hδ' ha'' hb' j _ (F.hvisit z hz hv j)
      (𝐋𝐌 x (𝐤𝐭 x t) z) (fun p => 𝐂𝐝 x p z) 0

end SymPlGH.Paper.Section14Record

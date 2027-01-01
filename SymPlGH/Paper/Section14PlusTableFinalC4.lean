module

public import SymPlGH.Paper.Section14PlusTableFinalC3
public import SymPlGH.Paper.Section14PlusTablePairCode
public import SymPlGH.Paper.Section14PlusDirectionsPlusCong

/-!
# Lemma 14.36 at the table of `D⁺`: the instance with the directions of the codes

The instance `plusTable_14_36_at_plus_finalC3` with the codes of the fold laid out by the directions of the expansion (Lemma 14.56) extended by the zero row and the top labels (`plusFoldDir`, `plusFoldTop`,
`plusFoldRepTop`): `plusTable_14_36_at_plus_finalC4`.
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
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ →
      ∀ a, Fin ((plusRD X (routeTyping X) (concExtra X)).readerCount a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))


/-- The number of the top labels is positive. -/
theorem plusPerms_card_pos : 0 < Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms :=
  Fintype.card_pos_iff.mpr ⟨1⟩

/-- **The direction of a code of the fold**: the directions of the expansion at ports of at most
`plusPortBound + 1` letters (Lemma 14.56), extended by the zero row, at the layout `plusCodeDir`. -/
def plusFoldDir {r' : ℕ} : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow :=
  plusCodeDir (plusPerms_card_pos X) (Nat.succ_pos _)
    (plusDirsSucc (plusDir X Cp₀ finite (plusPortBound X + 1)))

/-- **The top part of a code of the fold**, at the layout `plusCodeTop` by the enumeration of the top labels. -/
def plusFoldTop {r' : ℕ} : Fin r' → (plusTDatum X (routeTyping X) (concExtra X)).Perms :=
  plusCodeTop (plusPerms_card_pos X) (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm

/-- **The code of the fold with the direction of `k` and the top label `g`.** -/
def plusFoldRepTop {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
    (k : Fin r') (g : (plusTDatum X (routeTyping X) (concExtra X)).Perms) : Fin r' :=
  plusCodeRepTop hD (plusPerms_card_pos X) (Nat.succ_pos _) k
    (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms g)

/-- The code with the direction of `k` has the direction of `k`. -/
theorem plusFoldRepTop_dir {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
    (k : Fin r') (g : (plusTDatum X (routeTyping X) (concExtra X)).Perms) :
    plusFoldDir X Cp₀ finite (plusFoldRepTop X Cp₀ finite hD k g) = plusFoldDir X Cp₀ finite k :=
  plusCode_hrep hD _ _ _ k _

/-- The code with the top label `g` has the top part `g`. -/
theorem plusFoldRepTop_top {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
    (k : Fin r') (g : (plusTDatum X (routeTyping X) (concExtra X)).Perms) :
    plusFoldTop X (plusFoldRepTop X Cp₀ finite hD k g) = g := by
  unfold plusFoldTop plusFoldRepTop
  rw [plusCode_htopPart hD]
  exact Equiv.symm_apply_apply _ _

/-- **The directions of the expansion are directions of codes of the fold.** -/
theorem plusFoldDir_range {r' : ℕ}
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r') :
    Set.range (plusDir X Cp₀ finite (plusPortBound X + 1)) ⊆ Set.range (plusFoldDir X Cp₀ finite (r' := r')) :=
  plusCodeDir_range_succ _ hD _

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

set_option maxHeartbeats 4000000 in
/-- **Lemma 14.36 (Support) at the table of `D⁺`, at the data of the root**: the instance with the root gate
(`plusTable_14_36_at_plus_gateH`) with the entries printed by `entsP` followed by the entry of the gate, the codes of
the entries as the map of the directions, the query of the labels from the keys with names printed by `(plusNkP X ep isA c1KeyP)` and the
names of the runs printed by `(plusHidRootP X H.concrete x₀)`, no equality tests, and the values and the top label of the keys read at the data
of the root read through the keys of the disc of the root with seams (`plusRootRunOf`) at the closed text of every input (the key of the root `((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], (1, c₀))`), whose bridge names every
tuple; at the list of the discs of the root with seams, the entries the conversion of its entries at the inputs with
an outcome (the zero entries elsewhere), the conversion chosen by the kind of the disc among three conversions, the first that of the entries of Rule 1, every conversion given by its pieces. -/
theorem plusTable_14_36_at_plus_finalC4
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) * Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((fun x => (plusNkP X ep isA c1KeyP).run x) x).length)
    (hH : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ (((fun x => (plusNkP X ep isA c1KeyP).run x) x).getD i ([], [])).2,
      LabelCongruence 𝛗 (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => (hidR X (plusHidR X x₀)) r t z j))
    (Hb : ℕ) (hout : ∀ s v cs, Hb < cs.length → out s v cs = 0) (hout₀ : ∀ v c, out s₀ v [c] = c)
    (htop : ∀ x (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) ℓ, plusFoldDom X H.concrete words x z →
      plusFoldNames X H.concrete x z = some ℓ → 𝐝𝐕 x ((plusRunDisc' X H.concrete (plusSeamCands X)) x, [], 𝛚₀) ℓ ≠ 0 →
      (𝐭𝐎 x ℓ ↔ topC (𝐂𝐝 x (plusRootPos ((plusRunDisc' X H.concrete (plusSeamCands X)) x) (plusRunLeaf X) ((plusRunStations' X H.concrete (plusSeamCands X)) x) 𝛚₀) z)))
    (hpresD : ∀ x t (ht : t < (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) x).length),
      PreservesRelation 𝛗 (𝐃𝐒 x (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) x)[t]))
    (hcongD : ∀ x t (ht : t < (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) x).length),
      LabelCongruence 𝛗 (𝐃𝐒 x (plusGateKeys (plusRunDisc' X H.concrete (plusSeamCands X)) (plusRunLeaf X) (plusRunStations' X H.concrete (plusSeamCands X)) x)[t]) (𝐂𝐝 x t))
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (𝐋' x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hents : entsP = plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP))
    (hconv : convP = plusKindSelP X isA isB convA convB convC)
    (hconvA : convA = plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding Sh.count) shA).comp
      (c1ShapeP X arrP bankP exP)) (c1LocBaseP X) (c1RowsInP X arrP (r := r') ep)
      (c1PcInP X arrP bankP exP ep (plusFoldDir X Cp₀ finite (r' := r')) (plusFoldTop X (r' := r')) brep itemsF tailF baseP lP))
    (hbase : ∀ y, baseP.run y = (𝐋𝐲).discBase r' y.2)
    (HbA : ℕ)
    (topF : PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex) → Fin r' →
      List (Fin r') → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (houtA : ∀ s v cs, out (shA s) v cs =
      (plusFoldRepTop X Cp₀ finite hD) (c1Out X (routeTyping X) (concExtra X) (plusFoldDir X Cp₀ finite (r' := r')) (plusFoldTop X (r' := r')) brep itemsF tailF HbA s v cs) (topF s v cs))
    (hQdef : ∀ x t z, Q x t z ↔ (plusFoldTop X (r' := r')) (𝐂𝐝 x t z) = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z)
    (hTopA : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        topF ((c1ShapeP X arrP bankP exP).run (𝐈 x t ht)) ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z))
          ((((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z)) []).map
            fun p => 𝐂𝐝 x p z) = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z)
    (hlP : ∀ (l : ℕ) (y : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D),
      lP.run (l, y) = (𝐋𝐲).labIdx r' y.2 (𝐤𝐭 y.2 y.1.1) l)
    (hC1D : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = true →
  ∃ (p : Word) (lam : Option (Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))) (b : Body Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))),
    ((𝐋𝐭 x t ht).1 = .local p lam b) ∧
    (arrP.run (x, t) = itemsClip (𝐚 r b)) ∧
    (ArrCode.Bnd Dn N (𝐚 r b, [[]])) ∧
    ∃ (u : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (Λ' : Expr 𝐄𝐦 u (decodeArr 𝐄𝐦 (𝐚 r b) [[]]).1) (μΛF : Fin r' → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ') (μΛ : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝) Λ') (kk : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms) (lab : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (𝐁 r b).Local (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms) (fill : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (𝐁 r b).Filling (𝐫𝐝) (plusTDatum X (routeTyping X) (concExtra X)).Perms) (innerV : Fin (𝐁 r b).holes → Fin (plusML X (routeTyping X) (concExtra X)).blocks → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusML X (routeTyping X) (concExtra X)).PRow) (innerTop : Fin (𝐁 r b).holes → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → (plusTDatum X (routeTyping X) (concExtra X)).Perms),
    (∀ z, (plusFoldDom X H.concrete words x) z → 𝐕 x t z = rule1Lam (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐫𝐝 𝐡𝐫 (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 Λ' (μΛ z) (kk z) (𝐁 r b) (lab z) (c1Vals (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐫𝐝 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐁 r b) (lab z) (fill z))) ∧
    (C1InnerValsHyp (plusMLs X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] lab fill innerV) ∧
    (C1InnerTopsHyp (M := (plusML X (routeTyping X) (concExtra X))) 𝐓𝐋𝐔 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] lab innerTop) ∧
    (C1DecodeHyp (M := (plusML X (routeTyping X) (concExtra X))) 𝐓𝐋𝐔 𝐡𝐫 (plusFoldDom X H.concrete words x) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛ lab (fun z => 𝐋𝐌 x (𝐤𝐭 x t) z) μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1)) ∧
    (∀ z, (plusFoldDom X H.concrete words x) z → (∀ j, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j (c1HoleSts 𝐓𝐋𝐔 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] (lab z) j) < t) → (∀ j, innerV j (c1HoleSts 𝐓𝐋𝐔 𝐡𝐫 (𝐋𝐭 x t ht).2.2.1 (𝐋𝐭 x t ht).2.2.2 (𝐚 r b) [[]] (lab z) j) z ≠ 0) → (c1Cond (laws := plusTD_laws X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛ kk lab z ↔ c1CondOf (plusTD_laws X (routeTyping X) (concExtra X)) 𝐓𝐋𝐔 𝐦 (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X)) (𝐋𝐭 x t ht).2.2.1 (𝐚 r b) [[]] Λ' μΛF (itemsF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (tailF (𝐚 r b, [[]]) (exP.run (𝐈 x t ht)) (𝐋𝐭 x t ht).2.2.1) (𝐋𝐌 x (𝐤𝐭 x t) z))) ∧
    (∀ l, ∃ a : (routeLetters X).K.K, a ≠ 0 ∧ (plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X)) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ u (𝐋𝐭 x t ht).2.2.1 * 1) (𝐋𝐭 x t ht).2.2.1 Λ' (μΛF l) 1 1) = a • brep (bankP.run (𝐈 x t ht) l)) ∧
    (∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, (plusFoldDom X H.concrete words x) z → 𝐕 x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerV j c z) ∧
    (∀ j c, 𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c < t → ∀ z, (plusFoldDom X H.concrete words x) z → innerV j c z ≠ 0 → (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x (𝐢𝐝𝐱 x t ht lam b (𝐁 r b) j c) z = innerTop j z) ∧
    (∀ z, plusFoldDom X H.concrete words x z → lineDir (routeLetters X).K.K (𝐕 x t z) ∈ Set.range (plusFoldDir X Cp₀ finite (r' := r'))) ∧
    (∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD ((plusChooseP X ep e₀ isA isB (plusC1ChooseP X H (x₀ := x₀) (hK := hK) (hKp := hKp) (hM := hM) (h12 := h12) (ep := ep) (isA := isA) (c1KeyP := c1KeyP)) wB cB).run ((x, t), List.ofFn z)) []).length ≤ HbA))
    (hsomeB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → ∃ pcs, (convB.run (𝐈 x t ht)).2.2.2 = some pcs)
    (hrowB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → ∀ (v : ℕ), ∀ p ∈ (convB.run (𝐈 x t ht)).row v, p < t)
    (hgivenB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • (plusFoldDir X Cp₀ finite (r' := r')) (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ pcs, (convB.run (𝐈 x t ht)).2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X H.concrete words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X H.concrete words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hcodeDB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • (plusFoldDir X Cp₀ finite (r' := r')) (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t z = c • (plusFoldDir X Cp₀ finite (r' := r')) (𝐂𝐝 x t z)) ∧ Q x t z)
    (hsomeC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → ∃ pcs, (convC.run (𝐈 x t ht)).2.2.2 = some pcs)
    (hrowC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → ∀ (v : ℕ), ∀ p ∈ (convC.run (𝐈 x t ht)).row v, p < t)
    (hgivenC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • (plusFoldDir X Cp₀ finite (r' := r')) (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ pcs, (convC.run (𝐈 x t ht)).2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X H.concrete words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X H.concrete words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hcodeDC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • (plusFoldDir X Cp₀ finite (r' := r')) (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t z = c • (plusFoldDir X Cp₀ finite (r' := r')) (𝐂𝐝 x t z)) ∧ Q x t z)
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
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) :=
  plusTable_14_36_at_plus_finalC3 (hlabP := hlabP) (hH := hH) (Hb := Hb) (htop := htop) (hpresD := hpresD) (hcongD := hcongD) (he := he) (hents := hents) (hconv := hconv) (hconvA := hconvA) (hbase := hbase) (HbA := HbA) (houtA := houtA) (hQdef := hQdef) (hTopA := hTopA) (hlP := hlP) (hC1D := hC1D) (hsomeB := hsomeB) (hrowB := hrowB) (hgivenB := hgivenB) (hcodeDB := hcodeDB) (hsomeC := hsomeC) (hrowC := hrowC) (hgivenC := hgivenC) (hcodeDC := hcodeDC) (hdet := hdet) (hpair := hpair) (hβ := hβ) (hex := hex) (hlinked := hlinked) (hout := hout) (hout₀ := hout₀) (dir := (plusFoldDir X Cp₀ finite (r' := r'))) (topP := (plusFoldTop X (r' := r')))
    (repTop := plusFoldRepTop X Cp₀ finite hD) (hrep := plusFoldRepTop_dir X Cp₀ finite hD)
    (htopPart := plusFoldRepTop_top X Cp₀ finite hD) ..

end SymPlGH.Paper.Section14Record

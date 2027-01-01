module

public import SymPlGH.Paper.Section14PlusWrapFamilyKeys

/-!
# Lemma 14.36 at the table of `D⁺`: the sets of the classes of a wrap by the forward matching

At a wrap whose station of the wrapped disc is the image of the station `ω` of the entry, a station of the offset `ς`,
under the matching of the node of its key (the occurrence with its side bit set: the wrapping string is the dual of the
word of its node), the set where the class of that image is `𝓗` is the set of the key `(a, ς, ω, 𝓗)` of the second
part at the node (`plusWrap_hsF`, by `StringReach.reach_spec`); with it the premises of the pieces hold at the index
programs (`plusWrap_givenPremises_atF`).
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



open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run appP appP_run)

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The bijections of the strings read on the global slots. -/
local notation "𝐆𝐋" => plusGL X 𝐡𝐦 𝐡𝐟
/-- The lists of the twisted product. -/
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul
/-- The input of a conversion. -/
local notation "𝐈𝐧" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The offsets. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
/-- The visible classes of `D⁺`. -/
local notation "𝐯𝐜" => plusVisibleClasses X (routeTyping X) (concExtra X)
/-- The visible classes, and none. -/
local notation "𝐊𝐜" => Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes)
/-- The diagram of a record. -/
local notation "𝐃𝐠" r:max => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The code of a bijection of the strings. -/
local notation "𝐜𝐆" => plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)


/-- **The place of the key `(a, ς, ω, 𝓗)` among the keys of a node** of the second part. -/
def plusWrapKeyIdxF (ah : 𝐆𝐋 × Fin (𝐯𝐜).classes) (sw : 𝐎𝐟 × 𝐎) : ℕ :=
  (Fintype.equivFin (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) (ah.1, sw.1, sw.2, some ah.2)).val

/-- The program of the indices of the sets of the classes by the forward matching, at the offsets printed by `offP`. -/
local notation "𝐬𝐏" offP:max => plusWrapSIdxP X (r' := r') (plusWrapNLabP X H ep isA c1KeyP x₀)
  (Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜)) offP (fun p => plusWrapKeyIdxF X Cp₀ finite hcoupon p.1 p.2)

set_option maxHeartbeats 4000000 in
/-- **The index of the set of the class `𝓗` at `a`** is that of the key `(a, ς, ω, 𝓗)` of the node `Y` of the
key of the entry, `ς` the offset printed by `offP` and `ω` the station of the entry. -/
theorem plusWrapSIdxP_eqF (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o)) (a : 𝐆𝐋)
    (Hc : Fin (𝐯𝐜).classes) :
    (𝐬𝐏 offP).run (𝐈 x t ht, (a, Hc)) = (𝐋𝐲).clsIdx r' x (Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) +
      plusWrapKeyIdxF X Cp₀ finite hcoupon (a, Hc) (offP.run (𝐈 x t ht),
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)) := by
  rw [plusWrapSIdxP_run]
  simp only [PlusFoldLayout.clsIdx, PlusFoldLayout.clsBase, PlusFoldLayout.extendLab, List.length_range,
    plusWrapNLabP_run]
  rw [show (𝐈 x t ht).1.2.1.2.2.2.2 = some (Yn, o) from hkey, Option.getD_some]
  rfl

set_option maxHeartbeats 4000000 in
/-- The place of the key `(a, ς, ω, 𝓗)` of a node of the diagram lies among the keys of the second part. -/
theorem plusWrap_keyIdx_ltF {x : Input D} {Yn : ℕ} (hYn : Yn < ((plusNodesDP X H.concrete).run x).length)
    (ah : 𝐆𝐋 × Fin (𝐯𝐜).classes) (sw : 𝐎𝐟 × 𝐎) :
    Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) + plusWrapKeyIdxF X Cp₀ finite hcoupon ah sw < ((𝐋𝐲).clsKeys x).length := by
  have hk : plusWrapKeyIdxF X Cp₀ finite hcoupon ah sw < Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := Fin.isLt _
  simp only [PlusFoldLayout.extendLab, plusFoldLy, plusClsKeys, List.length_ofFn]
  calc Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) + plusWrapKeyIdxF X Cp₀ finite hcoupon ah sw
      < Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) + Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := by omega
    _ = (Yn + 1) * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := by ring
    _ ≤ ((plusNodesDP X H.concrete).run x).length * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) :=
        Nat.mul_le_mul_right _ hYn

set_option maxHeartbeats 4000000 in
/-- **The index of the set of a class comes before the set `R` of the entry** (the bound `hbs`). -/
theorem plusWrap_sIdx_ltF (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o))
    (hYn : Yn < ((plusNodesDP X H.concrete).run x).length) (a : 𝐆𝐋) (Hc : Fin (𝐯𝐜).classes) :
    (𝐬𝐏 offP).run (𝐈 x t ht, (a, Hc)) < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t := by
  rw [plusWrapSIdxP_eqF X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') offP ht hkey]
  have hi := plusWrap_keyIdx_ltF X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') hYn (a, Hc)
    (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)
  unfold PlusFoldLayout.clsIdx plusDiscIdx PlusFoldLayout.discBase
  omega


/-- The data of the strings of an input. -/
local notation "𝐅" x:max => plusFAt X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)
/-- The matchings of the nodes of the strings of an input. -/
local notation "𝐌𝐭" x:max => plusMAt X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)

set_option maxHeartbeats 8000000 in
/-- **The set of the class `𝓗` at `a_o = a`, by the forward matching** (the premise `hs`): at an entry `t` whose key is
at the node `Y` of the diagram, when the station `ω` of the entry is a station of the offset `ς` printed by `offP`, the
member `plusWrapSIdxP` at `(a, 𝓗)` (keys `(a, ς, ω, 𝓗)`) is, at the tuples with `a_o z = a`, the set of the tuples of
the domain at which the class of the image of `ω` under the matching of `Y` is `𝓗`. -/
theorem plusWrap_hsF (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o))
    (hYn : Yn < ((plusNodesDP X H.concrete).run x).length)
    (ao : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐆𝐋)
    (hst : (𝐅 x).station (offP.run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)
    (a : 𝐆𝐋) (Hc : Fin (𝐯𝐜).classes) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) (hz : ao z = a) :
    𝐑𝐃 x ((𝐬𝐏 offP).run (𝐈 x t ht, (a, Hc))) z ↔ plusFoldDom X H.concrete words x z ∧
      plusWrapCls X ((𝐌𝐭 x).m Yn (ao z) z (offP.run (𝐈 x t ht))
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) = Hc := by
  have hi := plusWrap_keyIdx_ltF X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') hYn (a, Hc)
    (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)
  rw [plusWrapSIdxP_eqF X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') offP ht hkey,
    congrFun ((𝐋𝐲).layoutRel_cls r' x hi) z]
  have hlt : plusWrapKeyIdxF X Cp₀ finite hcoupon (a, Hc)
      (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) <
      Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := Fin.isLt _
  have hpos : 0 < Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := by omega
  have hk : ((𝐋𝐲).clsKeys x)[Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) + plusWrapKeyIdxF X Cp₀ finite hcoupon (a, Hc)
      (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)]'hi =
      (Yn, (a, offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2, some Hc)) := by
    simp only [PlusFoldLayout.extendLab, plusFoldLy, plusClsKeys, List.getElem_ofFn]
    refine Prod.ext ?_ ?_
    · show (Yn * _ + _) / _ = Yn
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
    · show (Fintype.equivFin _).symm _ = _
      rw [Equiv.symm_apply_eq]
      refine Fin.ext ?_
      show (Yn * _ + _) % _ = plusWrapKeyIdxF X Cp₀ finite hcoupon (a, Hc)
        (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hk]
  subst hz
  show (𝐅 x).station (offP.run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 ∧
      (𝐅 x).stringSet (plusFoldDom X H.concrete words x) Yn (ao z) (offP.run (𝐈 x t ht))
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 (some Hc) z ↔ _
  unfold StringReach.stringSet
  rw [StringReach.reach_spec (𝐌𝐭 x) Yn (ao z) z _ _ hst, plusFAt_cls_eq_plusWrapCls, Option.some_inj]
  exact ⟨fun h => h.2, fun h => ⟨hst, h⟩⟩

/-- The class of the image of the station of the entry `t` under the matching of the node `Y` at `a_o`. -/
local notation "𝐜𝐥" x:max t:max ht:max Yn:max o:max offP:max z:max => plusWrapCls X
  ((𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
    ((offP).run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)

set_option maxHeartbeats 8000000 in
/-- **The premises of the pieces of a wrap at the index programs, by the forward matching** (the premise `hWB` of
`plusWrapR_hgivenB` at an entry): as `plusWrap_givenPremises_at`, with the station of the wrapped disc the image of the
station `ω` of the entry, a station of the offset printed by `offP`, under the matching of the node `Y` of the key at
`a_o`, of class `cl z`, and the sets of the classes at the keys `(a, ς, ω, 𝓗)` of the node. -/
theorem plusWrap_givenPremises_atF (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟))
    (baseP : Program (Input D) ℕ (InputBits D) NB) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hbase : baseP.run x = (𝐋𝐲).discBase r' x)
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {p Yw : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Yw chi d)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o))
    (hY : Yn < (𝐃𝐠 r).nNodes) (ho : o ∈ (𝐃𝐠 r).path Yn)
    (hst : (𝐅 x).station (offP.run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)
    (hcl : ∀ z, plusFoldDom X H.concrete words x z →
      plusClassRep X (routeTyping X) (concExtra X) (𝐜𝐥 x t ht Yn o offP z) ∈
        plusRunStations' X H.concrete (plusSeamCands X) x d
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps))
    (hw : ∀ z, plusFoldDom X H.concrete words x z → (𝐕 x t z ≠ 0 ↔
      𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x
        (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps)
        (plusClassRep X (routeTyping X) (concExtra X) (𝐜𝐥 x t ht Yn o offP z))) z ≠ 0)) :
    PlusWrapGivenPremises (plusFoldDom X H.concrete words x) (fun z => 𝐕 x t z ≠ 0) (𝐑𝐃 x)
      (fun g => (plusWrapAoIdxP X H x₀ 𝐜𝐆).run (𝐈 x t ht, g))
      (fun Hc => (plusWrapRIdxP X ep (r' := r') (plusClassRep X (routeTyping X) (concExtra X)) baseP).run
        (𝐈 x t ht, Hc))
      (fun g Hc => (𝐬𝐏 offP).run (𝐈 x t ht, (g, Hc)))
      (plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) := by
  obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X H.concrete h
  have hYn : Yn < ((plusNodesDP X H.concrete).run x).length := by
    rw [plusNodesDP_at X H.concrete x _ (plusFoldText_eq X H.concrete h hE), List.length_map]
    exact hY
  have hr : (fun Hc => (plusWrapRIdxP X ep (r' := r') (plusClassRep X (routeTyping X) (concExtra X)) baseP).run
      (𝐈 x t ht, Hc)) = fun Hc => plusWrapRIdx X H (r' := r') x ((𝐋𝐲).discBase r' x) t
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 (plusClassRep X (routeTyping X) (concExtra X) Hc) := by
    funext Hc
    rw [plusWrapRIdxP_at X H ep _ baseP x t ht he, hbase]
  rw [hr]
  exact plusWrapGivenPremises_of_classes X H Cp₀ finite hcoupon ep isA c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP
    Sh entsP topC s₀ chooseP out frZ dfl s₁ ht hk (plusClassRep X (routeTyping X) (concExtra X)) _ _
    (fun g => plusWrap_aoIdx_lt X H Cp₀ finite hcoupon ep isA c1KeyP x₀ hK hKS x t ht he g)
    (fun g Hc => plusWrap_sIdx_ltF X H Cp₀ finite hcoupon ep isA c1KeyP x₀ offP ht hkey hYn g Hc)
    (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x)) (fun z => 𝐜𝐥 x t ht Yn o offP z)
    (fun g z => plusWrap_hao X H Cp₀ finite hcoupon ep isA c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP Sh entsP topC
      s₀ chooseP out frZ dfl s₁ h ht he hkey hY ho g z)
    hcl hw
    (fun g Hc z hz => plusWrap_hsF X H Cp₀ finite hcoupon ep isA c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP Sh entsP
      topC s₀ chooseP out frZ dfl s₁ offP ht hkey hYn _ hst g Hc z hz)


/-! ## The sets of the classes by the side of the occurrence -/

/-- The program of the indices of the sets of the classes by the inverse matching (the keys `(a, ς, rep 𝓗, cls ω)`). -/
local notation "𝐬𝐏𝐃" offP:max => plusWrapSIdxP X (r' := r') (plusWrapNLabP X H ep isA c1KeyP x₀)
  (Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜)) offP (fun p => plusWrapKeyIdx X Cp₀ finite hcoupon p.1 p.2)

/-- **The indices of the sets of the classes of a wrap by the side of its occurrence**: the keys `(a, ς, ω, 𝓗)` of the
forward matching at the offset printed by `offT` where `bitP` prints `true`, the keys `(a, ς, rep 𝓗, cls ω)` of the
inverse matching at the offset printed by `offF` otherwise. -/
def plusWrapSIdxBP (bitP : Program 𝐈𝐧 Bool 𝐈𝐁 BB) (offT offF : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) :
    Program (𝐈𝐧 × (𝐆𝐋 × Fin (𝐯𝐜).classes)) ℕ (prodBitEncoding 𝐈𝐁 (finTypeBits (𝐆𝐋 × Fin (𝐯𝐜).classes))) NB :=
  ifProgram (bitP.comp (projectFirst _ _)) (𝐬𝐏 offT) (𝐬𝐏𝐃 offF)

theorem plusWrapSIdxBP_run (bitP : Program 𝐈𝐧 Bool 𝐈𝐁 BB) (offT offF : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) (i : 𝐈𝐧)
    (g : 𝐆𝐋) (Hc : Fin (𝐯𝐜).classes) :
    (plusWrapSIdxBP X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') bitP offT offF).run (i, (g, Hc)) =
      if bitP.run i then (𝐬𝐏 offT).run (i, (g, Hc)) else (𝐬𝐏𝐃 offF).run (i, (g, Hc)) := by
  rw [plusWrapSIdxBP, ifProgram_run]
  rfl

set_option maxHeartbeats 8000000 in
/-- **The premises of the pieces of a wrap at the index programs, by the side of its occurrence**: from
`plusWrap_givenPremises_atF` where `bitP` prints `true` and from `plusWrap_givenPremises_at` otherwise. -/
theorem plusWrap_givenPremises_bit (bitP : Program 𝐈𝐧 Bool 𝐈𝐁 BB) (offT offF : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟))
    (baseP : Program (Input D) ℕ (InputBits D) NB) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (hT : bitP.run (𝐈 x t ht) = true →
      PlusWrapGivenPremises (plusFoldDom X H.concrete words x) (fun z => 𝐕 x t z ≠ 0) (𝐑𝐃 x)
        (fun g => (plusWrapAoIdxP X H x₀ 𝐜𝐆).run (𝐈 x t ht, g))
        (fun Hc => (plusWrapRIdxP X ep (r' := r') (plusClassRep X (routeTyping X) (concExtra X)) baseP).run
          (𝐈 x t ht, Hc))
        (fun g Hc => (𝐬𝐏 offT).run (𝐈 x t ht, (g, Hc)))
        (plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t))
    (hF : bitP.run (𝐈 x t ht) = false →
      PlusWrapGivenPremises (plusFoldDom X H.concrete words x) (fun z => 𝐕 x t z ≠ 0) (𝐑𝐃 x)
        (fun g => (plusWrapAoIdxP X H x₀ 𝐜𝐆).run (𝐈 x t ht, g))
        (fun Hc => (plusWrapRIdxP X ep (r' := r') (plusClassRep X (routeTyping X) (concExtra X)) baseP).run
          (𝐈 x t ht, Hc))
        (fun g Hc => (𝐬𝐏𝐃 offF).run (𝐈 x t ht, (g, Hc)))
        (plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t)) :
    PlusWrapGivenPremises (plusFoldDom X H.concrete words x) (fun z => 𝐕 x t z ≠ 0) (𝐑𝐃 x)
      (fun g => (plusWrapAoIdxP X H x₀ 𝐜𝐆).run (𝐈 x t ht, g))
      (fun Hc => (plusWrapRIdxP X ep (r' := r') (plusClassRep X (routeTyping X) (concExtra X)) baseP).run
        (𝐈 x t ht, Hc))
      (fun g Hc => (plusWrapSIdxBP X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') bitP offT offF).run
        (𝐈 x t ht, (g, Hc)))
      (plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) := by
  simp only [plusWrapSIdxBP_run]
  cases hb : bitP.run (𝐈 x t ht)
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hF hb
  · simpa only [↓reduceIte] using hT hb

end SymPlGH.Paper.Section14Record

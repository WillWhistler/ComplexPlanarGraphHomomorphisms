module

public import SymPlGH.Paper.Section14PlusWrapStageKeyed
public import SymPlGH.Paper.Section14PlusWrapBandCrossRun

/-!
# Lemma 14.36 at the table of `D⁺`: (14.wrap) at the entries of the wraps, by their kind

Every wrap of the disc of the root with seams is a band or a crossing wrap (`plusRunList'_getElem_wrapKind`). At an
entry of a wrap by a string with a key, (14.wrap) at the image of the station under the inverse matching or the
matching of the node of the key holds from the slots of the band or of the crossing wrap at that image
(`plusWrap_hwAt_keyed`); at a wrap by the empty string it holds at the station of the entry from the slots of the
crossing wrap by the empty string (`plusWrap_hwAt_nil`).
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



/-- The data of the strings of an input. -/
local notation "𝐅" x:max => plusFAt X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)
/-- The matchings of the nodes of the strings of an input. -/
local notation "𝐌𝐭" x:max => plusMAt X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)
/-- The letters of the expansion. -/
local notation "𝐥𝐗" => plusLo X (routeTyping X) (concExtra X)
/-- The line letters of the nodes. -/
local notation "𝐥𝐭" => plusLineLetterOf X H.concrete (plusOldLetter X)

/-- The station of the wrapped disc along the node of the key: the inverse matching at the offset `π_{Y_n} ρ`. -/
local notation "𝐜𝐅" x:max t:max ht:max Yn:max o:max z:max =>
  ((𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
    ((plusWrapOffP X H.concrete).run (𝐈 x t ht))).symm ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2
/-- The station of the wrapped disc along the dual of the node of the key: the matching at the offset `ρ`. -/
local notation "𝐜𝐓" x:max t:max ht:max Yn:max o:max z:max =>
  (𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
    ((plusWrapRhoP X).run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2


set_option maxHeartbeats 8000000 in
/-- The station of an entry of a wrap by the empty string is a station of the wrapped disc at the position of the
wrap followed by `wrapSteps`. -/
theorem plusWrap_own_mem {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d) :
    ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 ∈
      plusRunStations' X H.concrete (plusSeamCands X) x d
        (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) := by
  show _ ∈ reachedAt _ _ (pathOffset (plusRunStepLift' X H.concrete (plusSeamCands X) x)
    (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps))
  rw [plusWrap_innerOffset X H.concrete h ht hk, List.map_nil, wordPerm_nil, one_mul]
  exact (mem_reachedAt _ _).mpr ⟨rfl, plusRunList'_reached X H.concrete ht⟩

set_option maxHeartbeats 8000000 in
/-- The image of the station of an entry under the inverse matching of the node of its key, along the node, is a
station of the wrapped disc at the position of the wrap followed by `wrapSteps`. -/
theorem plusWrap_cF_mem {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Yw : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Yw chi d) (hne : Yw ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o))
    (hb : (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    𝐜𝐅 x t ht Yn o z ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
      (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) := by
  have hn := (plusWrap_hnode_at X H h ht hk hne hkey).1 hb
  have hq := plusWrap_hω X H.concrete Cp₀ finite hcoupon words ht hkey
    (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
  rw [plusFAt_station] at hq
  have he' : plusRunStations' X H.concrete (plusSeamCands X) x d
      (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) =
      reachedAt (𝐓𝐋𝐔) (plusML X (routeTyping X) (concExtra X)) ((plusWrapOffP X H.concrete).run (𝐈 x t ht)) := by
    rw [plusWrapOffP_inner X H.concrete h ht hk hkey hn]
    rfl
  rw [he']
  exact (mem_reachedAt _ _).mpr hq

set_option maxHeartbeats 8000000 in
/-- The image of the station of an entry under the matching of the node of its key, along the dual of the node, is a
station of the wrapped disc at the position of the wrap followed by `wrapSteps`. -/
theorem plusWrap_cT_mem {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Yw : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Yw chi d) (hne : Yw ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o))
    (hb : (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    𝐜𝐓 x t ht Yn o z ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
      (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) := by
  have hn := (plusWrap_hnode_at X H h ht hk hne hkey).2 hb
  have hq := plusWrap_hω_dual X H.concrete Cp₀ finite hcoupon words ht hkey
    (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
  rw [plusFAt_station] at hq
  have he' : plusRunStations' X H.concrete (plusSeamCands X) x d
      (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) =
      reachedAt (𝐓𝐋𝐔) (plusML X (routeTyping X) (concExtra X)) ((plusWrapOffRP X H.concrete).run (𝐈 x t ht)) := by
    rw [plusWrapOffRP_inner X H.concrete h ht hk hkey hn]
    rfl
  rw [he']
  exact (mem_reachedAt _ _).mpr hq

set_option maxHeartbeats 8000000 in
/-- At a closed text of an input with an outcome the record of the text is that of the outcome. -/
theorem plusFoldText_record {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {r' : Record} {tT : PlusClosedText X Cp r'}
    (hx : plusFoldText X H.concrete x = some ⟨r', tT⟩) : r' = r := by
  obtain ⟨root', h'⟩ := plusFoldText_outcome X H.concrete hx
  rw [h] at h'
  exact (Prod.mk.inj (Option.some.inj h')).1.symm

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at an entry of a wrap by a string with a key, at a station map `cl`**: from the slots of the band at
`cl z` when the wrap is a band, and from the slots of the crossing wrap at `cl z` when it is a crossing wrap. -/
theorem plusWrap_hwAt_of_kind (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Yw : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Yw chi d) (hne : Yw ≠ [])
    (cl : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐎)
    (hcl : ∀ z, plusFoldDom X H.concrete words x z →
      cl z ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
        (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps))
    (hband : p = [] → chi = .ident Yw → ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapBandSlotsAt X H frZ s₁ x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) Yw d (cl z) z)
    (hcross : PlusCrossChiShape (concreteCat X) r.program p chi Yw → ∀ (x₀ : Letter) (Xs : List Letter),
      Yw = x₀ :: Xs → ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapCrossBandSlotsAt X H frZ s₁ x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) p chi d x₀ Xs
        (cl z) z) :
    PlusWrapHwAt X H words frZ dfl s₁ x t ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 cl := by
  rcases plusRunList'_getElem_wrapKind X H.concrete (plusSeamCands X) h t ht hk with ⟨hp, hchi⟩ | hsh
  · subst hp hchi
    exact plusWrapBand_hw_fold X H words frZ dfl s₁ hdomR ht hne hk cl hcl (hband rfl rfl)
  · exact plusWrapCross_hw_fold X H words frZ dfl s₁ hdomR ht hk
      (fun z _ r' tT hx => by rw [plusFoldText_record X H h hx]; exact hsh) cl hcl (hcross hsh)
      (fun hY => absurd hY hne)

set_option maxHeartbeats 16000000 in
/-- **(14.wrap) at an entry of a wrap by the empty string, at the station of the entry**: from the slots of the
crossing wrap by the empty string when it is a crossing wrap, and from (14.wrap) itself at a band by the empty
string. -/
theorem plusWrap_hwAt_nil (hdomR : PlusWrapDomLink X H words s₁) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d)
    (hband : p = [] → chi = .ident [] →
      PlusWrapHwAt X H words frZ dfl s₁ x t ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1
        (fun _ => ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2))
    (hnil : PlusCrossChiShape (concreteCat X) r.program p chi [] → ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapCrossNilSlotsAt X H frZ s₁ x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) p chi d z) :
    PlusWrapHwAt X H words frZ dfl s₁ x t ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1
      (fun _ => ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) := by
  rcases plusRunList'_getElem_wrapKind X H.concrete (plusSeamCands X) h t ht hk with ⟨hp, hchi⟩ | hsh
  · exact hband hp hchi
  · exact plusWrapCross_hw_fold X H words frZ dfl s₁ hdomR ht hk
      (fun z _ r' tT hx => by rw [plusFoldText_record X H h hx]; exact hsh) _
      (fun z _ => plusWrap_own_mem X H h ht hk) (fun _ _ hY => absurd hY (List.cons_ne_nil _ _).symm)
      (fun _ => ⟨fun _ _ => rfl, hnil hsh⟩)

end SymPlGH.Paper.Section14Record

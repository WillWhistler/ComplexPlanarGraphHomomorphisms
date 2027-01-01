module

public import SymPlGH.Paper.Section14PlusWrapStageTabC
public import SymPlGH.Paper.Section14PlusKeyTerminalRows
public import SymPlGH.Paper.Section14PlusWrapCrossTopFold
public import SymPlGH.Paper.Section14PlusWrapCupLift

/-!
# Lemma 14.36 at the table of `D⁺`: the branch of the bands of the choice at the bands

At an entry of a wrap by a band with a key, the table of the band is the effect of the selected word of the band
(`plusWrap_bandTabSelC`), the state at the inside of the data of its letters from the station of the entry is a station
of the wrapped disc (`plusWrap_labels_mem`), and the top of the wrap is that of the wrapped disc there
(`plusWrapBand_top`). So the branch of the bands of the choice acts at the bands as soon as the value of the wrap is a
nonzero multiple of the composite of the maps of the letters at the value of the wrapped disc, with the closure of the
directions (`plusWrap_bandParts_identC`).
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



/-- The inner entry of a wrap at a station. -/
local notation "𝐢𝐧" x:max t:max ω:max => plusRunIndex' X H.concrete (plusSeamCands X) x
  (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ω

set_option maxHeartbeats 64000000 in
/-- **The facts of the branch of the bands at the bands with a key** (Rule 2 of the proof of Lemma 14.36 along a band):
at every entry of a wrap by a band with a key, the table, the station, the station at the inside and the top of the
premise `hparts` of `plusWrap_bandBranch` hold with the selected word of the band, from the factorisation of the value
of the wrap and the closure of the directions at the right end numbers read off the front numbers of the closed text
at front variables carrying the turns of the letters of the occurrence. -/
theorem plusWrap_bandParts_identC (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (insideP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Equiv.Perm (ClassVariant D DL DR C))
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finTypeBits (Equiv.Perm (ClassVariant D DL DR C))))
    (hdomR : PlusWrapDomLink X H words s₁)
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hfac : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
      ∀ (Yw : List Letter) (d : 𝐃𝐱), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d →
      Yw ≠ [] →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      ∀ tR : SymPlGH.Evaluation.Odd.Record.TSel (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a),
        tR.letters = Yw.map (fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y)) →
        ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
          ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
        plusTextNamedOf X (fun r tT zT => ∃ fv : List ℕ, PlusWrapRightCarriers X (Cp := Cp) r Yw d Yn o fv ∧
          tR = frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
            (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
              (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
          (plusFoldText X H.concrete x) z →
        (∀ g, (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm g = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Yw tR) (insideP.run ((x, t), List.ofFn z))) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)) z →
          ∃ a : (routeLetters X).K.K, a ≠ 0 ∧ 𝐕 x t z = a • linComp (threadMaps (plusWrapLetterNextR X)
            (fun b o => plusWrapLetterMapTR X (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm b o g) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Yw tR) (insideP.run ((x, t), List.ofFn z))) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) (𝐕 x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Yw tR) (insideP.run ((x, t), List.ofFn z))) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)) z)) ∧
        ∀ g, (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm g = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Yw tR) (insideP.run ((x, t), List.ofFn z))) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)) z → ∀ j < (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Yw tR) (insideP.run ((x, t), List.ofFn z))).length,
          lineDir (routeLetters X).K.K (linComp ((threadMaps (plusWrapLetterNextR X)
            (fun b o => plusWrapLetterMapTR X (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm b o g) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Yw tR) (insideP.run ((x, t), List.ofFn z))) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2).drop j) (𝐕 x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) (plusWrapSel X Yw tR) (insideP.run ((x, t), List.ofFn z))) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)) z)) ∈ Set.range (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1)))) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
      ∀ (Yw : List Letter) (d : 𝐃𝐱), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d →
      Yw ≠ [] →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      ∃ (bs : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters × ℕ)) (st : 𝐎),
        (plusWrapBandTabP X H.concrete Cp₀ finite hcoupon ep e₀ (plusWrapBandUpd X (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1))) (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm)).run ((x, t), List.ofFn z) =
          WrapEffect.ofList (plusWrapOuter X) (plusWrapReadB X) (plusWrapBandUpd X (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1))) (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm) bs ∧
        (plusWrapStationP X ep e₀).run ((x, t), List.ofFn z) = st ∧
        (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))) st) ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ∧
        (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x t z = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))) st)) z ∧
        (∀ g, (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm g = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))) st)) z →
          ∃ a : (routeLetters X).K.K, a ≠ 0 ∧ 𝐕 x t z = a • linComp (threadMaps (plusWrapLetterNextR X)
            (fun b o => plusWrapLetterMapTR X (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm b o g) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))) st) (𝐕 x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))) st)) z)) ∧
        ∀ g, (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm g = (fun (x : Input D) (t : ℕ) z => plusKeyTopAt X frZ dfl H.concrete rd x ((plusRunList' X H.concrete (plusSeamCands X) x).getD t ((.bend [], [], 𝛚₀) : PlusDiscKey X)) z (words := words)) x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))) st)) z → ∀ j < (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))).length,
          lineDir (routeLetters X).K.K (linComp ((threadMaps (plusWrapLetterNextR X)
            (fun b o => plusWrapLetterMapTR X (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm b o g) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))) st).drop j) (𝐕 x (𝐢𝐧 x t (threadNext (plusWrapLetterNextR X) (WrapEffect.labels (plusWrapOuter X) (plusWrapReadB X) bs (insideP.run ((x, t), List.ofFn z))) st)) z)) ∈ Set.range (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1))) := by
  intro x r root h t ht ha hb Yw d hk hne z hz hv
  obtain ⟨Yn, o, hkey, -, -⟩ := plusWrap_entryKey X H h ht hk hne
  obtain ⟨tR, hR, htab, hC⟩ := plusWrap_bandTabSelC X H Cp₀ finite hcoupon ep words (plusWrapCupLift X H) e₀
    (plusWrapBandUpd X (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1))) (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm) h ht (he x r root h) hk hne hkey z hz
  have hold := plusWrapEntry_string_old X H h ht hk
  have hst : (plusWrapStationP X ep e₀).run ((x, t), List.ofFn z) = ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 := by
    rw [plusWrapStationP_run, plusWrapEntry_getD X H ep e₀ (he x r root h) ht]
    rfl
  have hmem := plusWrap_labels_mem X H h ht hk hold hR (insideP.run ((x, t), List.ofFn z))
  refine ⟨(plusWrapSel X Yw tR), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2, htab, hst, hmem,
    plusWrapBand_top X H words frZ dfl s₁ hdomR ht hk hmem z hz, hfac x r root h t ht ha hb Yw d hk hne z hz hv tR hR Yn o hkey hC⟩

end SymPlGH.Paper.Section14Record

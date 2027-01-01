module

public import SymPlGH.Paper.Section14PlusWrapStageWB
public import SymPlGH.Paper.Section14PlusWrapBandHwSeam

/-!
# Lemma 14.36 at the table of `D⁺`: the slots of the bands at the front numbers of the root with seams

At the front numbers of the root with seams (`plusSeamFrZ`) the slots of a band at a station `ω'` hold as soon as the
right lift and the station of the wrapped disc, read off the numbers of the right letters of the band, are `ω'`
(`plusWrapBandSlotsAt_of_lift_seam_at`). At the image of the station of the entry under the inverse matching of the
node of the key along the node, or under its matching along the dual, this gives the slots of the bands of
`plusWrap_hWB` (`plusWrap_hbandF_seam`, `plusWrap_hbandT_seam`).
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



set_option maxHeartbeats 16000000 in
/-- **The slots of the bands with a key at the image of the station along the node**, at the front numbers of the
root with seams: from the right lift and the station of the wrapped disc read off the numbers of the right letters. -/
theorem plusWrap_hbandF_seam
    (hliftF : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        ∀ (vd : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters))
          (ed : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] vd) (pd : List ℕ)
          (lab : (rd x r tT).tD.Tuple → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms
            (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (plusBandX X (routeTyping X) (concExtra X) Yw ed))
          (W : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (oq : ℕ),
          CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
              (flatten (concreteCat X) r.program (d.term (plusKinds (concreteCat X) r.program))) =
            some (⟨[], vd, ed⟩, pd) →
          DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Yw ed) lab 1 (rd x r tT).tD.E
              (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 W oq (leftLift (𝐓𝐋𝐔).σ W 1) →
          bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1 = (𝐜𝐅 x t ht Yn o z).1 ∧
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2 = (𝐜𝐅 x t ht Yn o z).2)
        (plusFoldText X H.concrete x) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapBandSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) Yw d
        (𝐜𝐅 x t ht Yn o z) z :=
  fun x r root h t ht Yw d hk hne Yn o hkey hs z hz =>
    plusWrapBandSlotsAt_of_lift_seam_at X H s₁ ht hk (plusWrapEntry_string_old X H h ht hk) _ z
      (hliftF x r root h t ht Yw d hk hne Yn o hkey hs z hz)

set_option maxHeartbeats 16000000 in
/-- **The slots of the bands with a key at the image of the station along the dual of the node**, at the front numbers
of the root with seams. -/
theorem plusWrap_hbandT_seam
    (hliftT : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        ∀ (vd : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters))
          (ed : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] vd) (pd : List ℕ)
          (lab : (rd x r tT).tD.Tuple → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms
            (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (plusBandX X (routeTyping X) (concExtra X) Yw ed))
          (W : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (oq : ℕ),
          CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
              (flatten (concreteCat X) r.program (d.term (plusKinds (concreteCat X) r.program))) =
            some (⟨[], vd, ed⟩, pd) →
          DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Yw ed) lab 1 (rd x r tT).tD.E
              (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 W oq (leftLift (𝐓𝐋𝐔).σ W 1) →
          bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1 = (𝐜𝐓 x t ht Yn o z).1 ∧
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2 = (𝐜𝐓 x t ht Yn o z).2)
        (plusFoldText X H.concrete x) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapBandSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) Yw d
        (𝐜𝐓 x t ht Yn o z) z :=
  fun x r root h t ht Yw d hk hne Yn o hkey hs z hz =>
    plusWrapBandSlotsAt_of_lift_seam_at X H s₁ ht hk (plusWrapEntry_string_old X H h ht hk) _ z
      (hliftT x r root h t ht Yw d hk hne Yn o hkey hs z hz)


set_option maxHeartbeats 16000000 in
/-- **The right lift and the station of the wrapped disc of a band along the node, at the front numbers of the root
with seams**, from the same equation at the front numbers of the closed text and the transport of the numbers of the
right letters from the text to the data of the root. -/
theorem plusWrap_liftF_of_text
    (hst : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∃ fv : List ℕ,
        PlusFrontVarsKinds X r tT ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
          (((Disc.wrap [] Yw (.ident Yw) d).front (plusKinds (concreteCat X) r.program)).map
            (plusX X (routeTyping X) (concExtra X)).letterOf) fv ∧
        𝐜𝐅 x t ht Yn o z =
          (bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m)))) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1,
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X)) (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
            ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
            ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2))
        (plusFoldText X H.concrete x) z)
    (htrans : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (tT : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, tT⟩ →
      ∀ (zT : plusTextTupleOf tT.hE) (fv : List ℕ),
      PlusFrontVarsKinds X r tT ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
        (((Disc.wrap [] Yw (.ident Yw) d).front (plusKinds (concreteCat X) r.program)).map
          (plusX X (routeTyping X) (concExtra X)).letterOf) fv →
      ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃), plusLab (runWs X Cp r) tT.hE zT = some ℓT →
      ∀ zD : (rd x r tT).tD.Tuple, plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
      PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
      ∀ (vd : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters))
        (ed : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] vd) (pd : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (d.term (plusKinds (concreteCat X) r.program))) =
        some (⟨[], vd, ed⟩, pd) →
      frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
          (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
            (Yw.length + vd.length + (Yw.length - 1 - m))) =
        frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m)))) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        ∀ (vd : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters))
          (ed : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] vd) (pd : List ℕ)
          (lab : (rd x r tT).tD.Tuple → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms
            (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (plusBandX X (routeTyping X) (concExtra X) Yw ed))
          (W : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (oq : ℕ),
          CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
              (flatten (concreteCat X) r.program (d.term (plusKinds (concreteCat X) r.program))) =
            some (⟨[], vd, ed⟩, pd) →
          DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Yw ed) lab 1 (rd x r tT).tD.E
              (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 W oq (leftLift (𝐓𝐋𝐔).σ W 1) →
          bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1 = (𝐜𝐅 x t ht Yn o z).1 ∧
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2 = (𝐜𝐅 x t ht Yn o z).2)
        (plusFoldText X H.concrete x) z := by
  intro x r root h t ht Yw d hk hne Yn o hkey hs z hz
  refine plusTextNamedOf_mono_of X _ _ (plusFoldText X H.concrete x) (fun r' tT hx zT hG => ?_) z
    (hst x r root h t ht Yw d hk hne Yn o hkey hs z hz)
  obtain rfl := plusFoldText_record X H h hx
  obtain ⟨fv, hfv, heq⟩ := hG
  intro ℓT hl zD hzD hdD vd ed pd lab W oq he _
  rw [htrans x r' root h t ht Yw d hk hne tT hx zT fv hfv ℓT hl zD hzD hdD vd ed pd he, heq]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 16000000 in
/-- **The right lift and the station of the wrapped disc of a band along the dual of the node, at the front numbers of
the root with seams**, from the same equation at the front numbers of the closed text and the transport of the numbers
of the right letters. -/
theorem plusWrap_liftT_of_text
    (hst : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∃ fv : List ℕ,
        PlusFrontVarsKinds X r tT ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
          (((Disc.wrap [] Yw (.ident Yw) d).front (plusKinds (concreteCat X) r.program)).map
            (plusX X (routeTyping X) (concExtra X)).letterOf) fv ∧
        𝐜𝐓 x t ht Yn o z =
          (bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m)))) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1,
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X)) (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m))))
            ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
            ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2))
        (plusFoldText X H.concrete x) z)
    (htrans : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (tT : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, tT⟩ →
      ∀ (zT : plusTextTupleOf tT.hE) (fv : List ℕ),
      PlusFrontVarsKinds X r tT ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
        (((Disc.wrap [] Yw (.ident Yw) d).front (plusKinds (concreteCat X) r.program)).map
          (plusX X (routeTyping X) (concExtra X)).letterOf) fv →
      ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃), plusLab (runWs X Cp r) tT.hE zT = some ℓT →
      ∀ zD : (rd x r tT).tD.Tuple, plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
      PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
      ∀ (vd : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters))
        (ed : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] vd) (pd : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
          (flatten (concreteCat X) r.program (d.term (plusKinds (concreteCat X) r.program))) =
        some (⟨[], vd, ed⟩, pd) →
      frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
          (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
            (Yw.length + vd.length + (Yw.length - 1 - m))) =
        frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusFrontVarNums X r tT (plusRouteHid X r tT) fv zT
                (Yw.length + (d.front (plusKinds (concreteCat X) r.program)).length + (Yw.length - 1 - m)))) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (Yw : List Letter) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Yw (.ident Yw) d → Yw ≠ [] →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ), (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        ∀ (vd : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters))
          (ed : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] vd) (pd : List ℕ)
          (lab : (rd x r tT).tD.Tuple → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms
            (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (plusBandX X (routeTyping X) (concExtra X) Yw ed))
          (W : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (oq : ℕ),
          CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
              (flatten (concreteCat X) r.program (d.term (plusKinds (concreteCat X) r.program))) =
            some (⟨[], vd, ed⟩, pd) →
          DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Yw ed) lab 1 (rd x r tT).tD.E
              (plusRootLab (runWs X Cp r) (rd x r tT).tD.hE (plusHidOn X r (rd x r tT).tD))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 W oq (leftLift (𝐓𝐋𝐔).σ W 1) →
          bandInLift (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1 = (𝐜𝐓 x t ht Yn o z).1 ∧
          bandInStation (𝐓𝐋𝐔) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a)
            (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
              (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (M := plusML X (routeTyping X) (concExtra X))
            (frontOfNums (Yw.map fun y => plusLo X (routeTyping X) (concExtra X) (dualLetter y))
              (fun m => plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) zD
                (Yw.length + vd.length + (Yw.length - 1 - m))))
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.1
              ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2 = (𝐜𝐓 x t ht Yn o z).2)
        (plusFoldText X H.concrete x) z := by
  intro x r root h t ht Yw d hk hne Yn o hkey hs z hz
  refine plusTextNamedOf_mono_of X _ _ (plusFoldText X H.concrete x) (fun r' tT hx zT hG => ?_) z
    (hst x r root h t ht Yw d hk hne Yn o hkey hs z hz)
  obtain rfl := plusFoldText_record X H h hx
  obtain ⟨fv, hfv, heq⟩ := hG
  intro ℓT hl zD hzD hdD vd ed pd lab W oq he _
  rw [htrans x r' root h t ht Yw d hk hne tT hx zT fv hfv ℓT hl zD hzD hdD vd ed pd he, heq]
  exact ⟨rfl, rfl⟩

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusWrapFamilyIndexP
public import SymPlGH.Paper.Section14PlusWrapAoCode
public import SymPlGH.Paper.Section14PlusWrapClassSet

/-!
# Lemma 14.36 at the table of `D⁺`: the members of the pieces of a wrap at the keys

The pieces of Rule 2 at an entry of a wrap name three members: `{a_o = a}`, the set `R` of the wrapped disc at the
representative of a visible class `𝓗`, and the set where the class of the image of the station is `𝓗`. Here they are
read at the keys of the fold:

* `plusWrap_hao`: the member `plusWrapAoIdxP` at `a` is `{a_o = a}` on the domain, `a_o` the list of the occurrence of
  the key of the entry (`plusWrapAoOf`), through the key of `a_o` in the catalogue (`plusRestP`) and
  `plusKeyLab_aoKey_eq_codeG_iff`;
* `plusWrap_hs`: at `a_o = a` the member `plusWrapSIdxP` at `(a, 𝓗)` is the set where the class `plusWrapCls` of the
  image of the station of the entry under the inverse matching of the node of the key is `𝓗`, through the key
  `(a, ς, rep 𝓗, cls ω)` of the second part (`StringReach.stringSet_dual_iff`);
* `plusWrapGivenPremises_of_classes`: the premises of the pieces with the members of the wrapped disc at the
  representatives of the classes;
* `plusWrap_hWB`: the premises `hWB` of `plusWrapR_hgivenB` at the index programs, from the key of the entry, the
  matching at the station and (14.wrap) at the representative of the class of the image.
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

/-! ## The premises of the pieces at the representatives of the classes -/

set_option maxHeartbeats 4000000 in
/-- **The premises of the pieces of a wrap at the representatives of the classes**: as
`plusWrapGivenPremises_of_keys`, with a class `cl z` of the image of the station and the member of the wrapped disc
at the representative `rep 𝓗` of each class: when the representative of `cl z` is a station of the wrapped disc at the
position of the wrap followed by `wrapSteps`, and the value of the entry does not vanish exactly when that of the
entry of the wrapped disc at the representative of `cl z` does not, the premises hold with the members
`plusWrapRIdx` at the representatives. -/
theorem plusWrapGivenPremises_of_classes {Bij Cls : Type} [Fintype Bij] [Fintype Cls] {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d)
    (rep : Cls → 𝐎) (aoIdx : Bij → ℕ) (sIdx : Bij → Cls → ℕ)
    (hba : ∀ a, aoIdx a < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t)
    (hbs : ∀ a Hc, sIdx a Hc < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t)
    (ao : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Bij) (cl : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Cls)
    (hao : ∀ a z, 𝐑𝐃 x (aoIdx a) z ↔ plusFoldDom X H.concrete words x z ∧ ao z = a)
    (hcl : ∀ z, plusFoldDom X H.concrete words x z → rep (cl z) ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
      (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps))
    (hw : ∀ z, plusFoldDom X H.concrete words x z → (𝐕 x t z ≠ 0 ↔
      𝐕 x (plusRunIndex' X H.concrete (plusSeamCands X) x
        (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) (rep (cl z))) z ≠ 0))
    (hs : ∀ a Hc z, ao z = a → (𝐑𝐃 x (sIdx a Hc) z ↔ plusFoldDom X H.concrete words x z ∧ cl z = Hc)) :
    PlusWrapGivenPremises (plusFoldDom X H.concrete words x) (fun z => 𝐕 x t z ≠ 0) (𝐑𝐃 x) aoIdx
      (fun Hc => plusWrapRIdx X H (r' := r') x ((𝐋𝐲).discBase r' x) t
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 (rep Hc)) sIdx
      (plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) := by
  have hB : 0 < (𝐋𝐲).discBase r' x := by
    unfold PlusFoldLayout.discBase PlusFoldLayout.clsBase
    omega
  have hdom : ∀ ω' z, 𝐑𝐃 x (plusWrapRIdx X H (r' := r') x ((𝐋𝐲).discBase r' x) t
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ω') z → plusFoldDom X H.concrete words x z := by
    intro ω' z hj
    unfold plusWrapRIdx at hj
    split_ifs at hj with hlt
    · have hlen : plusRunIndex' X H.concrete (plusSeamCands X) x
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ω' <
          (plusRunList' X H.concrete (plusSeamCands X) x).length := lt_trans hlt ht
      exact ((plusWrap_rel_disc X H _ _ _ _ _ _ words _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen z).mp hj).1
    · rwa [PlusFoldLayout.layoutRel_zero] at hj
  refine ⟨hba, fun Hc => plusWrapRIdx_lt X H x hB t _ (rep Hc), hbs, ao, cl,
    fun Hc z => 𝐑𝐃 x (plusWrapRIdx X H (r' := r') x ((𝐋𝐲).discBase r' x) t
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 (rep Hc)) z, fun z hz => ?_, hao,
    fun Hc z => ⟨fun h => ⟨hdom (rep Hc) z h, h⟩, fun h => h.2⟩, hs⟩
  have hlt := plusWrap_inner_lt' X H x ht hk (hcl z hz)
  obtain ⟨hi, -⟩ := plusWrap_inner_get' X H x ht hk (hcl z hz)
  beta_reduce
  unfold plusWrapRIdx
  simp only [hlt, ↓reduceIte]
  rw [plusWrap_rel_disc X H _ _ _ _ _ _ words _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi z, hw z hz]
  exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

/-! ## The rows at the stations of the wrapped disc -/

/-- **The row of a wrap at a choice coding a station of the wrapped disc** is the one entry of the wrapped disc at
that station, earlier than the wrap (the row of the premise `hstep` of `plusWrap_hWC_of_step`). -/
theorem plusWrapRowsP_inner (wst : Fin r' → 𝐎) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d) (v : Fin r')
    (hv : wst v ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
      (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps)) :
    ((plusWrapRowsP X ep wst).run (𝐈 x t ht)).getD v [] =
        [plusRunIndex' X H.concrete (plusSeamCands X) x
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) (wst v)] ∧
      plusRunIndex' X H.concrete (plusSeamCands X) x
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) (wst v) < t := by
  have hlt := plusWrap_inner_lt' X H x ht hk hv
  rw [plusWrapRowsP_at X H ep wst x t ht he v]
  exact ⟨by simp only [hlt, ↓reduceIte], hlt⟩

/-! ## The member `{a_o = a}` -/

set_option maxHeartbeats 4000000 in
/-- **The list of an occurrence is a bijection of the strings** at the points of `Inv` of a closed record of the run
(Lemma 14.47: it is a product of the transitions, which are members of the group at the points of `Inv`). -/
theorem plusWrapOcc_mem {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    {z : Fin (plusTextArity X (some ⟨r, t⟩)) → Fin 𝐝} (hz : plusTextDom X words (some ⟨r, t⟩) z) (Y : ℕ) (a : Occ) :
    plusOccValue X Cp r Y a (List.ofFn (plusCodes (runWs X Cp r) t.hE z)) ∈ plusG X 𝐡𝐦 𝐡𝐟 := by
  refine aOcc_mem (plusG X 𝐡𝐦 𝐡𝐟) (plusLv X r t.hE z) (fun Y' k => ?_) a.1 Y a.2
  rw [← plusLvG_trV X H.concrete 𝐡𝐦 𝐡𝐟 r t.hE words h hz Y' k]
  by_cases hv : Y' < (concreteCat X).n0 r.program ∧
      k < (Record.descR (concreteCat X) (recordKit X Cp.tagPeriod) r Y').length
  · rw [trV_rd _ hv.1 hv.2]
    exact (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z _).2
  · rw [trV_rd_of_not _ hv]
    exact (plusG X 𝐡𝐦 𝐡𝐟).one_mem

/-- **The bijection `a_o` at the occurrence `(Y, a)`** at a closed text: the list of the occurrence at the codes of the
tuple, when it is a bijection of the strings (at the points of `Inv`, `plusWrapOcc_mem`); the unit otherwise and
without a closed text. -/
def plusWrapAoOf (Y : ℕ) (a : Occ) :
    (o : Option (Σ r : Record, PlusClosedText X Cp r)) → (Fin (plusTextArity X o) → Fin 𝐝) → 𝐆𝐋
  | some ⟨r, t⟩, z =>
      if hm : 𝐋𝐇 (plusOccValue X Cp r Y a (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) ∈ 𝐆𝐋 then ⟨_, hm⟩ else 1
  | none, _ => 1

set_option maxHeartbeats 4000000 in
/-- **The map of the key of `a_o` at the code of `g` is the set where `a_o` is `g`**, at a closed text of a closed
record of the run, for a catalogue with the key of `a_o` at the place `i`. -/
theorem plusWrapAo_lab_iff {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠 r).nNodes)
    (ha : a ∈ (𝐃𝐠 r).path Y) (cat : List (PlusLabKey X)) (i : ℕ) (hcat : cat.getD i [] = aoKey (Sl := 𝐒𝐥) (Y, a))
    (o : Option (Σ r : Record, PlusClosedText X Cp r)) {t : PlusClosedText X Cp r} (ho : o = some ⟨r, t⟩) (g : 𝐆𝐋)
    (z : Fin (plusTextArity X o) → Fin 𝐝) :
    (plusTextDom X words o z ∧ ((plusTextLab X hK words cat o i z : Fin r') : ℕ) = (𝐜𝐆 g : ℕ)) ↔
      plusTextDom X words o z ∧ plusWrapAoOf X Cp₀ finite hcoupon Y a o z = g := by
  subst ho
  refine and_congr_right fun hz => ?_
  have hm : 𝐋𝐇 (plusOccValue X Cp r Y a (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) ∈ 𝐆𝐋 :=
    Subgroup.mem_map_of_mem _ (plusWrapOcc_mem X H Cp₀ finite hcoupon words h t hz Y a)
  have hk : (aoKey (Sl := 𝐒𝐥) (Y, a)).length ≤ K := by
    have e : (aoKey (Sl := 𝐒𝐥) (Y, a)).length = (plusSlotsL X).length := by simp [aoKey, discSlotsL, plusSlotsL]
    omega
  show ((plusKeyLab X r t.hE words hK (cat.getD i []) z : ℕ) = _) ↔
    (if hm' : 𝐋𝐇 (plusOccValue X Cp r Y a (List.ofFn (plusCodes (runWs X Cp r) t.hE z))) ∈ 𝐆𝐋 then
      (⟨_, hm'⟩ : 𝐆𝐋) else 1) = g
  rw [dite_eq_left_of_eq_true (eq_true hm), hcat, Fin.val_inj]
  exact plusKeyLab_aoKey_eq_codeG_iff X r t.hE words 𝐡𝐦 𝐡𝐟 hK (plusCodeG_bound X hK hKS) hY ha hk hz _ g rfl


/-- The place of the key of `a_o` of the entry `t` in the catalogue: after the keys of the names and the slots. -/
local notation "𝐢𝐚" x:max t:max => ((plusCatNSP X H.concrete x₀).run x).length + t

set_option maxHeartbeats 4000000 in
/-- **The index of the member `{a_o = a}` is that of the label `code a` of the key of `a_o` of the entry.** -/
theorem plusWrapAoIdxP_eq (x : Input D) (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (g : 𝐆𝐋) :
    (plusWrapAoIdxP X H x₀ 𝐜𝐆).run (𝐈 x t ht, g) = (𝐋𝐲).labIdx r' x (𝐢𝐚 x t) (𝐜𝐆 g) := by
  rw [plusWrapAoIdxP_run]
  simp only [PlusFoldLayout.labIdx, Nat.mul_zero, Nat.zero_add]

set_option maxHeartbeats 4000000 in
/-- The key of `a_o` of the entry `t` lies among the label keys of the catalogue. -/
theorem plusWrap_ia_lt (x : Input D) (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x)) :
    𝐢𝐚 x t < ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length := by
  rw [plusCatP, appP_run, List.length_append, plusRestP_run, he, List.length_map, List.length_map]
  omega

set_option maxHeartbeats 4000000 in
/-- **The index of the member `{a_o = a}` comes before the set `R` of the entry** (the bound `hba`). -/
theorem plusWrap_aoIdx_lt (x : Input D) (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (g : 𝐆𝐋) :
    (plusWrapAoIdxP X H x₀ 𝐜𝐆).run (𝐈 x t ht, g) < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t := by
  have hic := plusWrap_ia_lt X H ep x₀ x t ht he
  have hi : 𝐢𝐚 x t < ((𝐋𝐲).labKeys x).length := by
    simp only [PlusFoldLayout.extendLab, List.length_range]
    omega
  rw [plusWrapAoIdxP_eq (hK := hK) (hKS := hKS)]
  have hl : ((𝐜𝐆 g : Fin r') : ℕ) < r' := (𝐜𝐆 g).isLt
  have h1 : (𝐋𝐲).labIdx r' x (𝐢𝐚 x t) (𝐜𝐆 g) < (𝐋𝐲).clsBase r' x := by
    simp only [PlusFoldLayout.labIdx, PlusFoldLayout.clsBase, Nat.mul_zero, Nat.zero_add]
    have : (𝐢𝐚 x t) * r' + (𝐜𝐆 g : ℕ) < ((𝐋𝐲).labKeys x).length * r' := by
      calc (𝐢𝐚 x t) * r' + (𝐜𝐆 g : ℕ) < (𝐢𝐚 x t) * r' + r' := by omega
        _ = ((𝐢𝐚 x t) + 1) * r' := by ring
        _ ≤ ((𝐋𝐲).labKeys x).length * r' := Nat.mul_le_mul_right _ hi
    beta_reduce at this ⊢
    omega
  have h2 : (𝐋𝐲).clsBase r' x ≤ (𝐋𝐲).discBase r' x := by unfold PlusFoldLayout.discBase; omega
  unfold plusDiscIdx
  exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_add_right _ _))

set_option maxHeartbeats 4000000 in
/-- **The member `{a_o = a}` at the key of `a_o` of the entry** (the premise `hao`): at an entry `t` of a closed
record of the run whose key is the occurrence `(Y, a)` of a node on its path, the member `plusWrapAoIdxP` at `g` is the
set of the tuples of the domain at which `a_o` (the list of the occurrence, `plusWrapAoOf`) is `g`. -/
theorem plusWrap_hao {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {Y : ℕ} {a : Occ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Y, a))
    (hY : Y < (𝐃𝐠 r).nNodes) (ha : a ∈ (𝐃𝐠 r).path Y) (g : 𝐆𝐋) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    𝐑𝐃 x ((plusWrapAoIdxP X H x₀ 𝐜𝐆).run (𝐈 x t ht, g)) z ↔
      plusFoldDom X H.concrete words x z ∧ plusWrapAoOf X Cp₀ finite hcoupon Y a (plusFoldText X H.concrete x) z = g := by
  obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X H.concrete h
  have hic := plusWrap_ia_lt X H ep x₀ x t ht he
  have hi : 𝐢𝐚 x t < ((𝐋𝐲).labKeys x).length := by
    simp only [PlusFoldLayout.extendLab, List.length_range]
    omega
  have hget : ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).getD (𝐢𝐚 x t) [] = aoKey (Sl := 𝐒𝐥) (Y, a) := by
    rw [plusCatP, appP_run, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, plusRestP_run, he,
      List.map_map, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map]
    simp only [Function.comp_apply, hkey, Option.map_some, Option.getD_some]
  rw [plusWrapAoIdxP_eq (hK := hK) (hKS := hKS), congrFun ((𝐋𝐲).layoutRel_lab r' (NeZero.pos r') x hi (𝐜𝐆 g).isLt) z]
  simp only [PlusFoldLayout.extendLab, List.getElem_range]
  rw [congrFun (plusLabMapH_lt X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK
    (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x) x hic) z]
  exact plusWrapAo_lab_iff X H Cp₀ finite hcoupon words hK hKS h hY ha _ _ hget (plusFoldText X H.concrete x)
    (plusFoldText_eq X H.concrete h hE) g z

/-! ## The sets of the classes -/

/-- **Every pair of a lift and a block has a visible class of `D⁺`.** -/
theorem plusWrapClassOf_isSome (p : 𝐎) : ((𝐯𝐜).classOf p.1 p.2).isSome := rfl

/-- **The visible class of a pair of a lift and a block.** -/
def plusWrapCls (p : 𝐎) : Fin (𝐯𝐜).classes := ((𝐯𝐜).classOf p.1 p.2).get (plusWrapClassOf_isSome X p)

/-- The class of a pair at the data of the strings of an input is its visible class. -/
theorem plusFAt_cls_eq_plusWrapCls (x : Input D) (o : Option (Σ r : Record, PlusClosedText X Cp r)) (p : 𝐎) :
    (plusFAt X H.concrete Cp₀ finite hcoupon words x o).cls p = some (plusWrapCls X p) := by
  rw [plusFAt_cls]
  exact (Option.some_get _).symm

/-- **The place of the key `(a, ς, rep 𝓗, cls ω)` among the keys of a node** of the second part. -/
def plusWrapKeyIdx (ah : 𝐆𝐋 × Fin (𝐯𝐜).classes) (sw : 𝐎𝐟 × 𝐎) : ℕ :=
  (Fintype.equivFin (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) (ah.1, sw.1, (plusRefSR X Cp₀ finite hcoupon).rep sw.1 (some ah.2),
    (plusRefSR X Cp₀ finite hcoupon).cls sw.2)).val

/-- **The number of the label keys of the first part**, as a program: the catalogue and the keys with names. -/
def plusWrapNLabP : Program (Input D) ℕ (InputBits D) NB :=
  natAddP (lengthProgram (plusCatP X H.concrete x₀ (plusRestP X ep))) (lengthProgram (plusNkP X ep isA c1KeyP))

theorem plusWrapNLabP_run (x : Input D) :
    (plusWrapNLabP X H ep isA c1KeyP x₀).run x =
      ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).length + ((plusNkP X ep isA c1KeyP).run x).length := by
  simp only [plusWrapNLabP, natAddP_run, lengthProgram_run]

/-- The program of the indices of the sets of the classes, at the offsets printed by `offP`. -/
local notation "𝐬𝐏" offP:max => plusWrapSIdxP X (r' := r') (plusWrapNLabP X H ep isA c1KeyP x₀)
  (Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜)) offP (fun p => plusWrapKeyIdx X Cp₀ finite hcoupon p.1 p.2)

set_option maxHeartbeats 4000000 in
/-- **The index of the set of the class `𝓗` at `a`** is that of the key `(a, ς, rep 𝓗, cls ω)` of the node `Y` of the
key of the entry, `ς` the offset printed by `offP` and `ω` the station of the entry. -/
theorem plusWrapSIdxP_eq (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o)) (a : 𝐆𝐋)
    (Hc : Fin (𝐯𝐜).classes) :
    (𝐬𝐏 offP).run (𝐈 x t ht, (a, Hc)) = (𝐋𝐲).clsIdx r' x (Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) +
      plusWrapKeyIdx X Cp₀ finite hcoupon (a, Hc) (offP.run (𝐈 x t ht),
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)) := by
  rw [plusWrapSIdxP_run]
  simp only [PlusFoldLayout.clsIdx, PlusFoldLayout.clsBase, PlusFoldLayout.extendLab, List.length_range,
    plusWrapNLabP_run]
  rw [show (𝐈 x t ht).1.2.1.2.2.2.2 = some (Yn, o) from hkey, Option.getD_some]
  rfl

set_option maxHeartbeats 4000000 in
/-- The place of the key `(a, ς, rep 𝓗, cls ω)` of a node of the diagram lies among the keys of the second part. -/
theorem plusWrap_keyIdx_lt {x : Input D} {Yn : ℕ} (hYn : Yn < ((plusNodesDP X H.concrete).run x).length)
    (ah : 𝐆𝐋 × Fin (𝐯𝐜).classes) (sw : 𝐎𝐟 × 𝐎) :
    Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) + plusWrapKeyIdx X Cp₀ finite hcoupon ah sw < ((𝐋𝐲).clsKeys x).length := by
  have hk : plusWrapKeyIdx X Cp₀ finite hcoupon ah sw < Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := Fin.isLt _
  simp only [PlusFoldLayout.extendLab, plusFoldLy, plusClsKeys, List.length_ofFn]
  calc Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) + plusWrapKeyIdx X Cp₀ finite hcoupon ah sw
      < Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) + Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := by omega
    _ = (Yn + 1) * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := by ring
    _ ≤ ((plusNodesDP X H.concrete).run x).length * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) :=
        Nat.mul_le_mul_right _ hYn

set_option maxHeartbeats 4000000 in
/-- **The index of the set of a class comes before the set `R` of the entry** (the bound `hbs`). -/
theorem plusWrap_sIdx_lt (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o))
    (hYn : Yn < ((plusNodesDP X H.concrete).run x).length) (a : 𝐆𝐋) (Hc : Fin (𝐯𝐜).classes) :
    (𝐬𝐏 offP).run (𝐈 x t ht, (a, Hc)) < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t := by
  rw [plusWrapSIdxP_eq X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') offP ht hkey]
  have hi := plusWrap_keyIdx_lt X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') hYn (a, Hc)
    (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)
  unfold PlusFoldLayout.clsIdx plusDiscIdx PlusFoldLayout.discBase
  omega


/-- The data of the strings of an input. -/
local notation "𝐅" x:max => plusFAt X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)
/-- The matchings of the nodes of the strings of an input. -/
local notation "𝐌𝐭" x:max => plusMAt X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)

set_option maxHeartbeats 8000000 in
/-- **The set of the class `𝓗` at `a_o = a`** (the premise `hs`): at an entry `t` whose key is at the node `Y` of the
diagram, when at every tuple of the domain the station `ω` of the entry is carried back by the matching of `Y` at the
offset `ς` printed by `offP` to a station of `ς`, the member `plusWrapSIdxP` at `(a, 𝓗)` is, at the tuples with
`a_o z = a`, the set of the tuples of the domain at which the class of that station is `𝓗`. -/
theorem plusWrap_hs (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟)) {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o))
    (hYn : Yn < ((plusNodesDP X H.concrete).run x).length)
    (ao : (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → 𝐆𝐋)
    (hω : ∀ z, plusFoldDom X H.concrete words x z →
      (𝐅 x).station (offP.run (𝐈 x t ht))
        (((𝐌𝐭 x).m Yn (ao z) z (offP.run (𝐈 x t ht))).symm ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2))
    (a : 𝐆𝐋) (Hc : Fin (𝐯𝐜).classes) (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) (hz : ao z = a) :
    𝐑𝐃 x ((𝐬𝐏 offP).run (𝐈 x t ht, (a, Hc))) z ↔ plusFoldDom X H.concrete words x z ∧
      plusWrapCls X (((𝐌𝐭 x).m Yn (ao z) z (offP.run (𝐈 x t ht))).symm
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) = Hc := by
  have hi := plusWrap_keyIdx_lt X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') hYn (a, Hc)
    (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)
  rw [plusWrapSIdxP_eq X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r') offP ht hkey,
    congrFun ((𝐋𝐲).layoutRel_cls r' x hi) z]
  have hlt : plusWrapKeyIdx X Cp₀ finite hcoupon (a, Hc)
      (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) <
      Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := Fin.isLt _
  have hpos : 0 < Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) := by omega
  have hk : ((𝐋𝐲).clsKeys x)[Yn * Fintype.card (𝐆𝐋 × 𝐎𝐟 × 𝐎 × 𝐊𝐜) + plusWrapKeyIdx X Cp₀ finite hcoupon (a, Hc)
      (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)]'hi =
      (Yn, (a, offP.run (𝐈 x t ht), (plusRefSR X Cp₀ finite hcoupon).rep (offP.run (𝐈 x t ht)) (some Hc),
        (plusRefSR X Cp₀ finite hcoupon).cls ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)) := by
    simp only [PlusFoldLayout.extendLab, plusFoldLy, plusClsKeys, List.getElem_ofFn]
    refine Prod.ext ?_ ?_
    · show (Yn * _ + _) / _ = Yn
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
    · show (Fintype.equivFin _).symm _ = _
      rw [Equiv.symm_apply_eq]
      refine Fin.ext ?_
      show (Yn * _ + _) % _ = plusWrapKeyIdx X Cp₀ finite hcoupon (a, Hc)
        (offP.run (𝐈 x t ht), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hk]
  subst hz
  show (𝐅 x).station (offP.run (𝐈 x t ht)) ((plusRefSR X Cp₀ finite hcoupon).rep (offP.run (𝐈 x t ht)) (some Hc)) ∧
      (𝐅 x).stringSet (plusFoldDom X H.concrete words x) Yn (ao z) (offP.run (𝐈 x t ht))
        ((plusRefSR X Cp₀ finite hcoupon).rep (offP.run (𝐈 x t ht)) (some Hc))
        ((plusRefSR X Cp₀ finite hcoupon).cls ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) z ↔ _
  rw [← plusFAt_rep X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x),
    ← plusFAt_cls X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)]
  have hrep : (𝐅 x).cls ((𝐅 x).rep (offP.run (𝐈 x t ht)) (some Hc)) = some Hc := by
    rw [plusFAt_rep, plusFAt_cls]
    exact plusClassOf_rep X (routeTyping X) (concExtra X) Hc
  constructor
  · rintro ⟨hs, hss⟩
    have hd : plusFoldDom X H.concrete words x z := hss.1
    have hc := ((StringReach.stringSet_dual_iff (𝐌𝐭 x) (plusFoldDom X H.concrete words x) Yn (ao z)
      (offP.run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 (some Hc) z (hω z hd)
      ⟨hs, hrep⟩).mp hss).2
    rw [plusFAt_cls_eq_plusWrapCls] at hc
    exact ⟨hd, Option.some_injective _ hc⟩
  · rintro ⟨hd, hc⟩
    have hc' : (𝐅 x).cls (((𝐌𝐭 x).m Yn (ao z) z (offP.run (𝐈 x t ht))).symm
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) = some Hc := by
      rw [plusFAt_cls_eq_plusWrapCls, hc]
    have hs := (𝐌𝐭 x).rep (offP.run (𝐈 x t ht)) _ (hω z hd)
    rw [hc'] at hs
    exact ⟨hs.1, (StringReach.stringSet_dual_iff (𝐌𝐭 x) (plusFoldDom X H.concrete words x) Yn (ao z)
      (offP.run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 (some Hc) z (hω z hd)
      hs).mpr ⟨hd, hc'⟩⟩


/-- The class of the image of the station of the entry `t` under the inverse matching of the node `Y` at `a_o`. -/
local notation "𝐜𝐥" x:max t:max ht:max Yn:max o:max offP:max z:max => plusWrapCls X
  (((𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
    ((offP).run (𝐈 x t ht))).symm ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)

set_option maxHeartbeats 8000000 in
/-- **The premises of the pieces of a wrap at the index programs** (the premise `hWB` of `plusWrapR_hgivenB` at an
entry): at an entry `t` of a closed record of the run that is a wrap of `d`, whose key is the occurrence `(Y, o)` of a
node on its path, let the station `ω` of the entry be carried back by the matching of `Y` at `a_o` and the offset
printed by `offP` to a station of the offset, of class `cl z`, at every tuple of the domain. When the representative
of `cl z` is a station of `d` at the position of the wrap followed by `wrapSteps` and (14.wrap) holds there, the
premises hold at the members printed by `plusWrapAoIdxP` (codes of the bijections), `plusWrapRIdxP` (the
representatives of the classes, at the base printed by `baseP`) and `plusWrapSIdxP` (the keys of the node). -/
theorem plusWrap_givenPremises_at (offP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟))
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
    (hω : ∀ z, plusFoldDom X H.concrete words x z →
      (𝐅 x).station (offP.run (𝐈 x t ht))
        (((𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
          (offP.run (𝐈 x t ht))).symm ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2))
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
    (fun g Hc => plusWrap_sIdx_lt X H Cp₀ finite hcoupon ep isA c1KeyP x₀ offP ht hkey hYn g Hc)
    (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x)) (fun z => 𝐜𝐥 x t ht Yn o offP z)
    (fun g z => plusWrap_hao X H Cp₀ finite hcoupon ep isA c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP Sh entsP topC
      s₀ chooseP out frZ dfl s₁ h ht he hkey hY ho g z)
    hcl hw
    (fun g Hc z hz => plusWrap_hs X H Cp₀ finite hcoupon ep isA c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP Sh entsP
      topC s₀ chooseP out frZ dfl s₁ offP ht hkey hYn _ hω g Hc z hz)

end SymPlGH.Paper.Section14Record

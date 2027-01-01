module

public import SymPlGH.Paper.Section14PlusWrapStageIdx
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeFirst

/-!
# Lemma 14.36 at the table of `D⁺`: the premises of the pieces of a wrap by the empty string

A wrap by the empty string has no occurrence, and its entry carries no key (`plusWrap_entryKey_nil`). Its set `R` is
the set `R` of the wrapped disc at the station of the entry: with `a_o` the unit and the class of the station, the
premises of the pieces of Rule 2 hold at the index programs by the key of the entry (`plusWrap_givenPremises_nil`),
from (14.wrap) at the station of the entry moved to the representative of its visible class.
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


open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run appP appP_run)

set_option maxHeartbeats 8000000 in
/-- **A wrap by the empty string carries no key**: the keys of the disc with seams of the root are those of the
entries with a string that is not empty, one entry at each position. -/
theorem plusWrap_entryKey_nil {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d) :
    (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = none := by
  have hΔ := plusRunDisc'_at_run X H h
  have hm : (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1,
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1) ∈
      discPrunedFamily (plusRunLeaf X) (plusRunDisc' X H.concrete (plusSeamCands X) x) :=
    (mem_plusDiscList.mp (List.getElem_mem ht)).1
  have hS : (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1).str = some [] := by rw [hk]; rfl
  obtain ⟨k₀, hm0⟩ := Record.wrapEs'_pruned_cover (o := 0) (concreteCat X) (recordKit X Cp.tagPeriod) r
    (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X) hΔ (plusRunLeaf X) hm hS
  show discKeyAt (plusRunWrapKeys' X H.concrete (plusSeamCands X) x)
    ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 = none
  simp only [plusRunWrapKeys', h, discKeyAt, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  intro y hy hpos
  obtain ⟨⟨p', w, k'⟩, hx, hne, hh⟩ := (Record.mem_wrapKeys' (concreteCat X) (recordKit X Cp.tagPeriod) r
    (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)).mp hy
  have hp' : p' = ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 := by
    rw [← hpos, ← hh]
  have heq := List.inj_on_of_nodup_map (Record.wrapEs'_nodup (concreteCat X) (recordKit X Cp.tagPeriod) r
    (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X) hΔ) hx hm0 hp'
  simp only [Prod.mk.injEq] at heq
  exact hne heq.2.1

/-- **The label of the empty key is `0`**, at every closed text and every tuple. -/
theorem plusTextLab_nil (cat : List (PlusLabKey X)) (i : ℕ) (hc : cat.getD i [] = [])
    (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝) :
    ((plusTextLab X hK words cat o i z : Fin r') : ℕ) = 0 := by
  rcases o with _ | ⟨r, t⟩
  · rfl
  · show ((plusKeyLab X r t.hE words hK (cat.getD i []) z : Fin r') : ℕ) = 0
    rw [hc]
    unfold plusKeyLab
    split_ifs with hl
    swap
    · exact absurd (Nat.zero_le K) hl
    have key : ∀ f : Fin 0 → Fin 𝐝, ((Fintype.equivFin (Fin 0 → Fin 𝐝) f : Fin _) : ℕ) = 0 := fun f => by
      have h1 := (Fintype.equivFin (Fin 0 → Fin 𝐝) f).isLt
      simp only [Fintype.card_fun, Fintype.card_fin, pow_zero] at h1
      omega
    exact key _

/-- The place of the key of `a_o` of the entry `t` in the catalogue: after the keys of the names and the slots. -/
local notation "𝐢𝐚" x:max t:max => ((plusCatNSP X H.concrete x₀).run x).length + t

set_option maxHeartbeats 8000000 in
/-- **The members of the empty label key of an entry without a key**: at an entry `t` that carries no key, the member of the label key of the entry at the code `v` is the domain for `v = 0` and empty
otherwise. -/
theorem plusWrap_nilLab_rel {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = none)
    (v : ℕ) (hv : v < r') (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) :
    𝐑𝐃 x (1 + (𝐢𝐚 x t) * r' + v) z ↔ plusFoldDom X H.concrete words x z ∧ v = 0 := by
  have hic := plusWrap_ia_lt X H ep x₀ x t ht he
  have hi : 𝐢𝐚 x t < ((𝐋𝐲).labKeys x).length := by
    simp only [PlusFoldLayout.extendLab, List.length_range]
    omega
  have hget : ((plusCatP X H.concrete x₀ (plusRestP X ep)).run x).getD (𝐢𝐚 x t) [] = [] := by
    rw [plusCatP, appP_run, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, plusRestP_run, he,
      List.map_map, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map]
    simp only [Function.comp_apply, hkey, Option.map_none, Option.getD_none]
  have hidx : 1 + (𝐢𝐚 x t) * r' + v = (𝐋𝐲).labIdx r' x (𝐢𝐚 x t) v := by
    simp only [PlusFoldLayout.labIdx, Nat.mul_zero, Nat.zero_add]
  rw [hidx, congrFun ((𝐋𝐲).layoutRel_lab r' (NeZero.pos r') x hi hv) z]
  simp only [PlusFoldLayout.extendLab, List.getElem_range]
  rw [congrFun (plusLabMapH_lt X hKp hM h12 (hidR X (plusHidR X x₀)) words H.concrete hK
    (fun x => (plusCatP X H.concrete x₀ (plusRestP X ep)).run x) (fun x => (plusNkP X ep isA c1KeyP).run x) x hic) z]
  unfold plusLabMap
  rw [plusTextLab_nil X words hK _ _ hget]
  exact and_congr_right fun _ => eq_comm

set_option maxHeartbeats 8000000 in
/-- The members of the label key of the entry `t` come before the set `R` of the entry. -/
theorem plusWrap_nilLab_lt {x : Input D} {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (v : ℕ) (hv : v < r') :
    1 + (𝐢𝐚 x t) * r' + v < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t := by
  have hic := plusWrap_ia_lt X H ep x₀ x t ht he
  have hi : 𝐢𝐚 x t < ((𝐋𝐲).labKeys x).length := by
    simp only [PlusFoldLayout.extendLab, List.length_range]
    omega
  have h1 : 1 + (𝐢𝐚 x t) * r' + v < (𝐋𝐲).clsBase r' x := by
    simp only [PlusFoldLayout.clsBase]
    have : (𝐢𝐚 x t) * r' + v < ((𝐋𝐲).labKeys x).length * r' := by
      calc (𝐢𝐚 x t) * r' + v < (𝐢𝐚 x t) * r' + r' := by omega
        _ = ((𝐢𝐚 x t) + 1) * r' := by ring
        _ ≤ ((𝐋𝐲).labKeys x).length * r' := Nat.mul_le_mul_right _ hi
    beta_reduce at this ⊢
    omega
  have h2 : (𝐋𝐲).clsBase r' x ≤ (𝐋𝐲).discBase r' x := by unfold PlusFoldLayout.discBase; omega
  unfold plusDiscIdx
  exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_add_right _ _))

set_option maxHeartbeats 16000000 in
/-- **The premises of the pieces of a wrap by the empty string at the index programs by the key of the entry** (the
premise `hWB` of `plusWrapR_hgivenB` at such an entry): at an entry `t` of a closed record of the run that is a wrap of
`d` by the empty string, when (14.wrap) holds at the station of the entry, the premises hold with `a_o` the unit,
the class of the station of the entry and the members of the wrapped disc at the representatives of the classes. -/
theorem plusWrap_givenPremises_nil (baseP : Program (Input D) ℕ (InputBits D) NB)
    (hfr : ∀ (r₀ : Record) {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
      (t : ClosedTextOn X ws c) (δ : 𝐃𝐱) (p : List Step) (ρ : Equiv.Perm (ClassVariant D DL DR C))
      (c₁ c₂ : Fin (plusML X (routeTyping X) (concExtra X)).blocks),
      frZ r₀ t (δ, p, (ρ, c₁)) = frZ r₀ t (δ, p, (ρ, c₂)))
    (hr2 : 2 ≤ r') {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hbase : baseP.run x = (𝐋𝐲).discBase r' x)
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : 𝐃𝐱} (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d)
    (hwa : PlusWrapHwAt X H words frZ dfl s₁ x t ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1
      (fun _ => ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2)) :
    PlusWrapGivenPremises (plusFoldDom X H.concrete words x) (fun z => 𝐕 x t z ≠ 0) (𝐑𝐃 x)
      (fun g => (plusWrapAoIdxWP X H Cp₀ finite hcoupon x₀ hK hKS).run (𝐈 x t ht, g))
      (fun Hc => (plusWrapRIdxP X ep (r' := r') (plusClassRep X (routeTyping X) (concExtra X)) baseP).run
        (𝐈 x t ht, Hc))
      (fun g Hc => (plusWrapSIdxWP X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r')).run (𝐈 x t ht, (g, Hc)))
      (plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) := by
  have hkey := plusWrap_entryKey_nil X H h ht hk
  have hks : ((𝐈 x t ht).1.2.1.2.2.2.2).isSome = false := by
    rw [show (𝐈 x t ht).1.2.1.2.2.2.2 = none from hkey]
    rfl
  have h1 : ((1 : Fin r') : ℕ) = 1 := Nat.mod_eq_of_lt (show 1 < r' by omega)
  have hst : (plusRunEntry' X H.concrete (plusSeamCands X) x ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).2 =
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 := rfl
  have hr : (fun Hc => (plusWrapRIdxP X ep (r' := r') (plusClassRep X (routeTyping X) (concExtra X)) baseP).run
      (𝐈 x t ht, Hc)) = fun Hc => plusWrapRIdx X H (r' := r') x ((𝐋𝐲).discBase r' x) t
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 (plusClassRep X (routeTyping X) (concExtra X) Hc) := by
    funext Hc
    rw [plusWrapRIdxP_at X H ep _ baseP x t ht he, hbase]
  rw [hr]
  have hmem : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 ∈
      plusRunStations' X H.concrete (plusSeamCands X) x d
        (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) := by
    show _ ∈ reachedAt _ _ (pathOffset (plusRunStepLift' X H.concrete (plusSeamCands X) x)
      (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps))
    rw [plusWrap_innerOffset X H.concrete h ht hk, List.map_nil, wordPerm_nil, one_mul]
    exact (mem_reachedAt _ _).mpr ⟨rfl, plusRunList'_reached X H.concrete ht⟩
  have hao : ∀ (g : 𝐆𝐋) z, 𝐑𝐃 x ((plusWrapAoIdxWP X H Cp₀ finite hcoupon x₀ hK hKS).run (𝐈 x t ht, g)) z ↔
      plusFoldDom X H.concrete words x z ∧ (1 : 𝐆𝐋) = g := by
    intro g z
    rw [plusWrapAoIdxWP_run, hks]
    simp only [Bool.false_eq_true, ↓reduceIte, plusWrapAoIdxP_run]
    rw [plusWrap_nilLab_rel X H Cp₀ finite hcoupon ep isA c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP Sh entsP topC
      s₀ chooseP out frZ dfl s₁ ht he hkey _ (Fin.isLt _) z]
    refine and_congr_right fun _ => ?_
    by_cases hg : g = 1
    · simp [hg]
    · simp only [hg, ↓reduceIte, h1]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h.symm hg⟩
  have hs : ∀ (g : 𝐆𝐋) (Hc : Fin (𝐯𝐜).classes) z, (1 : 𝐆𝐋) = g →
      (𝐑𝐃 x ((plusWrapSIdxWP X H Cp₀ finite hcoupon ep isA c1KeyP x₀ (r' := r')).run (𝐈 x t ht, (g, Hc))) z ↔
        plusFoldDom X H.concrete words x z ∧
          plusWrapCls X ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 = Hc) := by
    intro g Hc z _
    rw [plusWrapSIdxWP_run, hks]
    simp only [Bool.false_eq_true, ↓reduceIte, plusWrapSIdxNilP_run, hst]
    rw [plusWrap_nilLab_rel X H Cp₀ finite hcoupon ep isA c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP Sh entsP topC
      s₀ chooseP out frZ dfl s₁ ht he hkey _ (by split_ifs <;> omega) z]
    refine and_congr_right fun _ => ?_
    by_cases hc : Hc = plusWrapCls X ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h.symm hc⟩
  refine plusWrapGivenPremises_of_classes X H Cp₀ finite hcoupon ep isA c1KeyP words x₀ hK hK1 hKS hKp hM h12 labP
    Sh entsP topC s₀ chooseP out frZ dfl s₁ ht hk (plusClassRep X (routeTyping X) (concExtra X)) _ _
    (fun g => ?_) (fun g Hc => ?_) (fun _ => (1 : 𝐆𝐋))
    (fun _ => plusWrapCls X ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) hao
    (fun z _ => plusWrap_rep_mem X H hmem)
    (plusWrap_hw_rep X H words frZ dfl s₁ hfr ht hk _ (fun z _ => hmem) hwa) hs
  · rw [plusWrapAoIdxWP_run, hks]
    simp only [Bool.false_eq_true, ↓reduceIte, plusWrapAoIdxP_run]
    exact plusWrap_nilLab_lt X H Cp₀ finite hcoupon ep isA c1KeyP x₀ ht he _ (Fin.isLt _)
  · rw [plusWrapSIdxWP_run, hks]
    simp only [Bool.false_eq_true, ↓reduceIte, plusWrapSIdxNilP_run, hst]
    exact plusWrap_nilLab_lt X H Cp₀ finite hcoupon ep isA c1KeyP x₀ ht he _ (by split_ifs <;> omega)

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusWrapStageChoiceO

/-!
# Lemma 14.36 at the table of `D⁺`: the branch of the wraps by the key and the port of the entry

The branch of the wraps of the choice of the fold reads the key and the port of the entry
(`plusWrapKindDispatchKP`): the wraps by the empty string carry no key and take the branch of the wraps by the empty
string (the station of the entry with the identity of the codes), the other bands take the branch of the bands and the
other crossing wraps the branch of the crossing wraps by a nonempty string. The actions of the choices follow from
those of the three branches (`plusWrap_hact_of_branchesKO`, `plusWrap_nilActPKO`).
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


/-- The inner entry of a wrap at a station: the index of the entry of the wrapped disc at the position of the wrap
followed by `wrapSteps` and the station. -/
local notation "𝐢𝐧" x:max t:max ω:max => plusRunIndex' X H.concrete (plusSeamCands X) x
  (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ω


open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)

/-- **The branch of the wraps by the key and the port of the entry**: the branch `nilB` of the wraps by the empty string
where the entry carries no key, else the branch `bandB` of the bands where the port is empty and the branch `consB` of
the crossing wraps by a nonempty string where it is not. -/
def plusWrapKindDispatchKP (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (bandB consB nilB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finBitEncoding r')) :
    Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finBitEncoding r') :=
  ifProgram ((plusWrapHasKeyP X).comp (plusEntryQP X ep e₀))
    (ifProgram ((plusWrapIsBandP X).comp (plusEntryQP X ep e₀)) bandB consB) nilB

/-- **The branch at a query is that of the key and the port of its entry.** -/
theorem plusWrapKindDispatchKP_run (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (bandB consB nilB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finBitEncoding r')) (x : Input D) (t : ℕ) (zs : List (Fin 𝐝)) :
    (plusWrapKindDispatchKP X ep e₀ bandB consB nilB).run ((x, t), zs) =
      if (((ep.run x).getD t e₀).1.2.2.2.2).isSome then
        (if ((ep.run x).getD t e₀).1.2.1 = [] then bandB.run ((x, t), zs) else consB.run ((x, t), zs))
      else nilB.run ((x, t), zs) := by
  simp only [plusWrapKindDispatchKP, ifProgram_run, Program.comp_run, plusEntryQP_run, plusWrapIsBandP_run,
    plusWrapHasKeyP_run, decide_eq_true_eq]
  rfl

set_option maxHeartbeats 8000000 in
/-- **At the entry of a wrap by the empty string the branch is that of the wraps by the empty string.** -/
theorem plusWrapKindDispatchKP_at_nil (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (bandB consB nilB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finBitEncoding r')) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {p : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d) (zs : List (Fin 𝐝)) :
    (plusWrapKindDispatchKP X ep e₀ bandB consB nilB).run ((x, t), zs) = nilB.run ((x, t), zs) := by
  rw [plusWrapKindDispatchKP_run, plusWrapEntry_getD X H ep e₀ hep ht, plusWrap_entryKey_nil X H h ht hk]
  rfl

set_option maxHeartbeats 8000000 in
/-- **At the entry of a band with a key the branch is that of the bands.** -/
theorem plusWrapKindDispatchKP_at_band (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (bandB consB nilB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finBitEncoding r')) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Y chi d) (hY : Y ≠ [])
    (zs : List (Fin 𝐝)) :
    (plusWrapKindDispatchKP X ep e₀ bandB consB nilB).run ((x, t), zs) = bandB.run ((x, t), zs) := by
  obtain ⟨Yn, o, hkey, -, -⟩ := plusWrap_entryKey X H h ht hk hY
  rw [plusWrapKindDispatchKP_run, plusWrapEntry_getD X H ep e₀ hep ht, hkey, plusWrapEntry_port X H ht hk]
  rfl

set_option maxHeartbeats 8000000 in
/-- **At the entry of a crossing wrap by a nonempty string the branch is that of the crossing wraps.** -/
theorem plusWrapKindDispatchKP_at_cons (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (bandB consB nilB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finBitEncoding r')) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (hep : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝐃𝐱}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d) (hp : p ≠ []) (hY : Y ≠ [])
    (zs : List (Fin 𝐝)) :
    (plusWrapKindDispatchKP X ep e₀ bandB consB nilB).run ((x, t), zs) = consB.run ((x, t), zs) := by
  obtain ⟨Yn, o, hkey, -, -⟩ := plusWrap_entryKey X H h ht hk hY
  rw [plusWrapKindDispatchKP_run, plusWrapEntry_getD X H ep e₀ hep ht, hkey, plusWrapEntry_port X H ht hk]
  simp only [Option.isSome_some, hp, ↓reduceIte]

set_option maxHeartbeats 16000000 in
/-- **The actions of the choices at the wraps from the three branches of the kind of the entry**: with the branch of
the wraps chosen by the kind of the entry, the hypothesis `hact` of `plusWrap_hW_of_actsO` holds at the choice of the
fold from the same facts at the band branch for the entries with the empty port, at the branch of the crossing wraps
by a nonempty string for those with a port and a nonempty string, and at the branch of the crossing wraps by the empty
string for those with a port and the empty string. -/
theorem plusWrap_hact_of_branchesKO (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (c1B cB bandB consB nilB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finBitEncoding r'))
    {nD : ℕ} (hn : nD ≤ r')
    (topPart : Fin r' → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (hrC : Fintype.card (𝐎) * nD ^ nD ≤ r')
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hband : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
      ∀ (Y : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
        (d : 𝐃𝐱), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap [] Y chi d → Y ≠ [] →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      ∃ (ω : 𝐎) (f : Fin nD → Fin nD),
        (bandB).run ((x, t), List.ofFn z) = plusWrapChoiceOf hrC ω f ∧
        ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ∧
        WrapCodeAct hn dir topPart (routeLetters X).K.K f (𝐕 x t z) (𝐕 x (𝐢𝐧 x t ω) z) (keyTop x t z)
          (keyTop x (𝐢𝐧 x t ω) z))
    (hcons : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
      ∀ (p Y : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
        (d : 𝐃𝐱), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d → p ≠ [] → Y ≠ [] →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      ∃ (ω : 𝐎) (f : Fin nD → Fin nD),
        (consB).run ((x, t), List.ofFn z) = plusWrapChoiceOf hrC ω f ∧
        ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ∧
        WrapCodeAct hn dir topPart (routeLetters X).K.K f (𝐕 x t z) (𝐕 x (𝐢𝐧 x t ω) z) (keyTop x t z)
          (keyTop x (𝐢𝐧 x t ω) z))
    (hnil : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
      ∀ (p : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
        (d : 𝐃𝐱), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      ∃ (ω : 𝐎) (f : Fin nD → Fin nD),
        (nilB).run ((x, t), List.ofFn z) = plusWrapChoiceOf hrC ω f ∧
        ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ∧
        WrapCodeAct hn dir topPart (routeLetters X).K.K f (𝐕 x t z) (𝐕 x (𝐢𝐧 x t ω) z) (keyTop x t z)
          (keyTop x (𝐢𝐧 x t ω) z)) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
      ∀ (p Y : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
        (d : 𝐃𝐱), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      ∃ (ω : 𝐎) (f : Fin nD → Fin nD),
        (plusChooseP X ep e₀ isA isB c1B (plusWrapKindDispatchKP X ep e₀ bandB consB nilB) cB).run ((x, t), List.ofFn z) = plusWrapChoiceOf hrC ω f ∧
        ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ∧
        WrapCodeAct hn dir topPart (routeLetters X).K.K f (𝐕 x t z) (𝐕 x (𝐢𝐧 x t ω) z) (keyTop x t z)
          (keyTop x (𝐢𝐧 x t ω) z) := by
  intro x r root h t ht ha hb p Y chi d hk z hz hv
  have hlen : t < (ep.run x).length := by rw [he x r root h, List.length_map]; exact ht
  have hget : (ep.run x)[t]'hlen = plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]) := by
    simp only [he x r root h, List.getElem_map]
  have hc : (plusChooseP X ep e₀ isA isB c1B (plusWrapKindDispatchKP X ep e₀ bandB consB nilB) cB).run ((x, t), List.ofFn z) =
      (plusWrapKindDispatchKP X ep e₀ bandB consB nilB).run ((x, t), List.ofFn z) :=
    plusChooseP_run_wrap X ep e₀ isA isB c1B _ cB x t hlen _ (by rw [hget]; exact ha) (by rw [hget]; exact hb)
  rw [hc]
  cases Y with
  | nil =>
      rw [plusWrapKindDispatchKP_at_nil X H ep e₀ bandB consB nilB h (he x r root h) ht hk]
      exact hnil x r root h t ht ha hb p chi d hk z hz hv
  | cons y Ys =>
      by_cases hp : p = []
      · subst hp
        rw [plusWrapKindDispatchKP_at_band X H ep e₀ bandB consB nilB h (he x r root h) ht hk (List.cons_ne_nil _ _)]
        exact hband x r root h t ht ha hb (y :: Ys) chi d hk (List.cons_ne_nil _ _) z hz hv
      · rw [plusWrapKindDispatchKP_at_cons X H ep e₀ bandB consB nilB h (he x r root h) ht hk hp (List.cons_ne_nil _ _)]
        exact hcons x r root h t ht ha hb p (y :: Ys) chi d hk hp (List.cons_ne_nil _ _) z hz hv

set_option maxHeartbeats 16000000 in
/-- **The branch of the wraps by the empty string acts at the canonical directions** (Lemma 14.51 with no
letter): with the choice of the station of the entry and the identity of the codes (`plusWrapNilChooseP`), at the
codes of the fold at the canonical directions (`plusFoldDirP`, `plusFoldTop`), when at every such entry and tuple of
the domain with a nonzero value the top of the wrap is that of the wrapped disc at the station of the entry and the
value of the wrap is a nonzero multiple of the value there, the facts of the branch of `plusWrap_hact_of_branchesKO`
hold. -/
theorem plusWrap_nilActPKO (e₀ : DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)
    (hD : (plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms ≤ r')
    (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (hrC : Fintype.card (𝐎) * ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
      Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) ^
        ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
          Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) ≤ r')
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hval : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
      ∀ (p : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
        (d : 𝐃𝐱), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      keyTop x t z = keyTop x (𝐢𝐧 x t ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) z ∧
        ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
          𝐕 x t z = a • 𝐕 x (𝐢𝐧 x t ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true →
      ∀ (p : List Letter) (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))))
        (d : 𝐃𝐱), ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p [] chi d →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
      ∃ (ω : 𝐎) (f : Fin ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
          Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms) → Fin ((plusDirR X Cp₀ finite (plusPortBound X + 1) + 1) *
          Fintype.card (plusTDatum X (routeTyping X) (concExtra X)).Perms)),
        (plusWrapNilChooseP X ep e₀ hrC id).run ((x, t), List.ofFn z) = plusWrapChoiceOf hrC ω f ∧
        ω ∈ plusRunStations' X H.concrete (plusSeamCands X) x d
          (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 ++ wrapSteps) ∧
        WrapCodeAct hD (plusFoldDirP X Cp₀ finite (r' := r')) (plusFoldTop X (r' := r')) (routeLetters X).K.K f
          (𝐕 x t z) (𝐕 x (𝐢𝐧 x t ω) z) (keyTop x t z) (keyTop x (𝐢𝐧 x t ω) z) := by
  intro x r root h t ht ha hb p chi d hk z hz hv
  obtain ⟨hkt, hrow⟩ := hval x r root h t ht ha hb p chi d hk z hz hv
  refine ⟨((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2, id, ?_, plusWrap_own_mem X H h ht hk, ?_⟩
  · rw [plusWrapNilChooseP_run, plusWrapEntry_getD X H ep e₀ (he x r root h) ht]
    rfl
  · have hl : ∀ j, lineDir (routeLetters X).K.K (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1)) j) =
        plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1)) j := by
      intro j
      unfold plusDirsSucc
      split
      · exact plusDirCanonP_lineDir X Cp₀ finite _ _
      · exact lineDir_zero
    exact plusWrapNil_codeAct hD (plusPerms_card_pos X) (Nat.succ_pos _)
      (plusDirsSucc (plusDirCanonP X Cp₀ finite (plusPortBound X + 1)))
      (Fintype.equivFin (plusTDatum X (routeTyping X) (concExtra X)).Perms).symm hl hkt hrow

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusTableRootKinds
public import SymPlGH.Paper.Section14PlusC3RootLink
public import SymPlGH.Paper.Section14PlusDiscSeamKinds

/-!
# Lemma 14.36 at the table of `D⁺`: the conversion of the entries of Rule 3

At the list of the discs of the root with seams, the entries of Rule 3 (a bend, tag 3; a pairing of old letters not
capped, tag 4; a wire of the port bent into the front, tag 5) are converted by the shape code of Rule 3
(`plusC3CodeP`), no members of choices, the rows of Rule 3 (`plusC3RowsP`) and the pieces of Rule 3 (`plusC3PiecesP`).
The facts of these entries (`plusC3_hsome`, `plusC3_hrow`, `plusC3_hgiven`, `plusC3_hcode`) hold at the bends and
the pairings from the values of their keys at the data of the root (Lemma 14.52), the direction of a bend being the
unit row of the empty port at its station and the code of a pairing that of the disc it pairs.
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

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

/-- The discs of the keys. -/
local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
/-- The stations of the keys. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

variable (Δ : Input D → 𝐃𝐱) (leaf : 𝐃𝐱 → Bool) (stations : Input D → 𝐃𝐱 → List Step → List 𝐎)

variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (nk : Input D → List (PlusPairKey X))
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := H.concrete) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Option (PlusDiscKey X)) (plusGateKeys Δ leaf stations) r'
  (fun x => (plusDiscList (Δ x) leaf (stations x)).length)).extendLab
  (fun x => ((plusCatP X H.concrete x₀ restP).run x).length + (nk x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 hid words H.concrete hK (fun x => (plusCatP X H.concrete x₀ restP).run x) nk

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X H.concrete words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X H.concrete) plusPosNameP (plusPosBP X H.concrete)
  (plusOffRP X H.concrete) (plusOffDP X H.concrete) (plusLeafNamesDP X H.concrete Cp₀ finite hcoupon)
  (plusDtH X H.concrete Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys Δ leaf stations) (fun x => (plusDiscList (Δ x) leaf (stations x)).length) hKp hM h12 hid nk)

/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


variable [NeZero r']
  (Sh : DiscShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count) (st₀ : List 𝐎)
  (nkP : Program (Input D) (List (PlusPairKey X)) (InputBits D) (listBitEncoding (pairKeyB X)))
  (hidP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin (textLabelCount 𝐓𝐃))
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding (textLabelCount 𝐓𝐃)))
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

variable (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (s₁ : Fin 𝐝)

variable (hS : PlusRootStarts X H.concrete)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS)

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => ((Δ x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X H.concrete x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X H.concrete x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := st₀)

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X H.concrete Sh 𝐄𝐆 chooseP out

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X H.concrete Δ leaf stations 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X H.concrete words (plusGateDiscVal X H.concrete Δ 𝛚₀ 𝐝𝐕 𝐭𝐎)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X H.concrete words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝


variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (convP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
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

variable (isA isB : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) Bool 𝐈𝐁
    SymPlGH.Record.Direct.CompileProg.BB)
  (convA convB convC : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count) 𝐈𝐁 (foldDiscEntryBits Sh.count))

/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    𝐎)) × Input D)


/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The program of the expansion of a record. -/
local notation "𝐰𝐬" r₀ => (concreteCat X).plusProgram (Record.program r₀)
/-- The readout marker of the pairings. -/
local notation "𝐋𝐟" => readCapLeaf (fun a : Letter => a.1 ∈ (concreteCat X).oldNames)
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The unit rows of the stations. -/
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The kit of loops of the expansion. -/
local notation "𝐊𝐋" => plusLoopCaps X (routeTyping X) (concExtra X)
/-- The disc of the node `root` of a record with the seams. -/
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i

open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run singleProgram singleProgram_run)

variable (baseP : Program (Input D) ℕ (InputBits D) NB)
  (frontP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D) (List (ℕ × 𝐎)) 𝐈𝐁
    (listBitEncoding (prodBitEncoding NB (finTypeBits _))))
  (shC : PlusC3Code → Fin Sh.count)

/-- The conversion of the entries of Rule 3. -/
local notation "𝐂𝐂" => plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding Sh.count) shC).comp (plusC3CodeP X))
  (plusC3LocBaseP X) (plusC3RowsP X ep r' frontP) (plusC3PiecesP X ep baseP r' frontP)

/-- **The tag of the entry of a key of the list** is the tag of its disc. -/
theorem plusC3_tag (x : Input D) (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) :
    (plusC3TagP X).run (𝐈 x t ht) = discTag ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 := rfl

/-- **The position of the entry of a key of the list** is the position of the key. -/
theorem plusC3_pos (x : Input D) (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) :
    (plusC3PosP X).run (𝐈 x t ht) = ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 := rfl

/-- **The station of the entry of a key of the list** is the station of the key. -/
theorem plusC3_st (x : Input D) (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) :
    (plusC3StP X).run (𝐈 x t ht) = ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2 := rfl

set_option maxHeartbeats 4000000 in
/-- **The keys of Rule 3 of the list**: at an outcome, a key of the list whose tag is at least `3` is a bend, a pairing
not marked by the readout marker, or a wire of the port bent into the front. -/
theorem plusC3_kinds {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (htag : 3 ≤ discTag ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1) :
    (∃ Y, ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .bend Y) ∨
      (∃ d L Y R pp, ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .pairing d L Y R pp ∧
        plusRunLeaf X (.pairing d L Y R pp) = false) ∨
      (∃ q d Y, ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .bendFront q d Y) := by
  rcases plusRunList'_kind X H h ht with ⟨p, b, hk⟩ | ⟨p, l, b, hk⟩ | ⟨p, Y, chi, d, hk⟩ | ⟨Y, hk⟩ |
    ⟨d, L, Y, R, pp, hk, -, hl⟩ | ⟨q, d, Y, hk⟩
  · rw [hk] at htag; simp [discTag] at htag
  · rw [hk] at htag; simp [discTag] at htag
  · rw [hk] at htag; simp [discTag] at htag
  · exact Or.inl ⟨Y, hk⟩
  · exact Or.inr (Or.inl ⟨d, L, Y, R, pp, hk, by rw [← hk]; exact hl⟩)
  · exact Or.inr (Or.inr ⟨q, d, Y, hk⟩)

theorem plusC3_discTag_le {W' A' : Type} (δ : Disc W' A') : discTag δ ≤ 5 := by
  cases δ with
  | «local» p lam b => cases lam <;> simp [discTag]
  | _ => simp [discTag]

set_option maxHeartbeats 4000000 in
/-- **The field `hsome` of the entries of Rule 3**: the pieces of an entry of tag `3`, `4` or `5` are given. -/
theorem plusC3_hsome (x : Input D) (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (htag : 3 ≤ (plusC3TagP X).run (𝐈 x t ht)) : ∃ pcs, ((𝐂𝐂).run (𝐈 x t ht)).2.2.2 = some pcs := by
  have h5 : (plusC3TagP X).run (𝐈 x t ht) ≤ 5 := by
    rw [plusC3_tag]; exact plusC3_discTag_le _
  rw [plusConvP_run]
  generalize hg : (plusC3TagP X).run (𝐈 x t ht) = g at htag h5
  interval_cases g <;> simp [plusC3PiecesP, hg]

/-- The list of the pairing index of a key of the list. -/
local notation "𝐢𝐧" x:max t:max ht:max => plusRunIndex' X H.concrete (plusSeamCands X) x
  (((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).2.1 ++ [Step.compL])
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht).2.2

set_option maxHeartbeats 4000000 in
/-- **The rows of an entry of a bend** are empty. -/
theorem plusC3_row_bend (x : Input D) (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (htag : (plusC3TagP X).run (𝐈 x t ht) = 3) (v : ℕ) : ((𝐂𝐂).run (𝐈 x t ht)).row v = [] := by
  rw [plusConvP_run]
  simp [FoldDiscEntry.row, plusC3RowsP, htag]

set_option maxHeartbeats 4000000 in
/-- **The rows of an entry of a pairing**: at every choice `v < r'` the disc inside at the same station. -/
theorem plusC3_row_pair {x : Input D}
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (htag : (plusC3TagP X).run (𝐈 x t ht) = 4) {v : ℕ} (hv : v < r') :
    ((𝐂𝐂).run (𝐈 x t ht)).row v = [𝐢𝐧 x t ht] := by
  have hr : ∀ w : ℕ, (plusC3RowP X ep (projectSecond NB 𝐈𝐁) [Step.compL]
      ((plusC3StP X).comp (projectSecond _ _))).run (w, 𝐈 x t ht) = 𝐢𝐧 x t ht := by
    intro w
    rw [plusC3RowP_run' ep H.concrete (plusSeamCands X) _ _ _ _ he]
    rfl
  rw [plusConvP_run]
  simp only [FoldDiscEntry.row, plusC3RowsP, ifProgram_run, isNatProgram_run, htag, decide_true, ite_true,
    mapWithProgram_run, constant_run, singleProgram_run, hr]
  rw [List.getD_eq_getElem _ _ (by simpa using hv)]
  simp

set_option maxHeartbeats 4000000 in
/-- **The pieces of an entry of a pairing** name the set `R` of the disc inside at the same station. -/
theorem plusC3_pieces_pair {x : Input D}
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hbase : ∀ y, baseP.run y = (𝐋𝐲).discBase r' y)
    (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (htag : (plusC3TagP X).run (𝐈 x t ht) = 4) :
    ((𝐂𝐂).run (𝐈 x t ht)).2.2.2 = some (plusC3PairPieces 𝐋𝐲 (r := r') x (𝐢𝐧 x t ht)) := by
  have hi : (plusC3IdxP X ep baseP r' (Program.identity _) [Step.compL] (plusC3StP X)).run (𝐈 x t ht) =
      (𝐋𝐲).discIdx r' x (𝐢𝐧 x t ht) := by
    rw [plusC3IdxP, natAddP_run, natMulP_run,
      plusC3RowP_run' ep H.concrete (plusSeamCands X) _ _ _ _ he]
    simp only [PlusFoldLayout.discIdx, hbase, Program.comp_run, projectSecond_run, Program.identity_run,
      constant_run]
    rfl
  rw [plusConvP_run]
  simp [plusC3PiecesP, htag, plusC3PairPieces, hi]

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a bend of the list of the disc of the root, at the data of the root** (Lemma 14.52) at
the labels named by a tuple of `Inv`: a nonzero multiple of the unit row of the empty port at the block of the key. -/
theorem plusRootRead_bend_val
    (hfrR : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    {x : Input D} {r : Record} {t : PlusClosedText X Cp r} (hx : plusFoldText X H.concrete x = some ⟨r, t⟩)
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {k : PlusDiscKey X}
    (hkl : k ∈ plusRunList' X H.concrete (plusSeamCands X) x) {Xw : Word} (hk : k.1 = .bend Xw)
    (zT : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃))
    (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT)
    (hl : plusLab (runWs X Cp r) t.hE zT = some ℓ) :
    ∃ κ : (routeLetters X).K.K, κ ≠ 0 ∧ plusRootReadVal X frZ dfl rd x r t k ℓ (words := words) =
      κ • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
        (routeLetters X).K.K) [] rfl k.2.2.2 := by
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r t hx zT ℓ hinv hl
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X H.concrete (rotT := rotT) (rotD := rotD) (s₁ := s₁)
    (hS := hS) h t
  have hfr := hfrR x r root h tD.Δ hroot tD.toOn
  have hkl' : k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))) := by
    unfold plusRunList' at hkl
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X H.concrete (plusSeamCands X) h hroot] at hkl
  show ∃ κ : (routeLetters X).K.K, κ ≠ 0 ∧
    plusRootValOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words) = _
  revert zD hzD hdD
  rw [hrd]
  intro zD hzD hdD
  exact plusRootDisc'_bend_val X frZ dfl H h hroot tD.toOn hfr hone hkl' hk hzD hdD

set_option maxHeartbeats 16000000 in
/-- **The field `hgiven` of the entries of Rule 3** (Lemma 14.36, Lemma 14.52): at a bend the value of the key does
not vanish on the domain, at a pairing it is a nonzero multiple of that of the disc inside, with the pieces of the
conversion of Rule 3. -/
theorem plusC3_hgiven (hfrR : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    (hΔe : Δ = plusRunDisc' X H.concrete (plusSeamCands X)) (hleafe : leaf = plusRunLeaf X)
    (hstate : stations = plusRunStations' X H.concrete (plusSeamCands X))
    (hbase : ∀ y, baseP.run y = (𝐋𝐲).discBase r' y)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (htag : 3 ≤ (plusC3TagP X).run (𝐈 x t ht)) (hno5 : (plusC3TagP X).run (𝐈 x t ht) ≠ 5)
    (pcs : List FramePiece) (hp : ((𝐂𝐂).run (𝐈 x t ht)).2.2.2 = some pcs) :
    (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
      ∀ z, (plusFoldDom X H.concrete words x z ∧ 𝐕 x t z ≠ 0) ↔
        plusFoldDom X H.concrete words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z := by
  rw [plusC3_tag] at htag hno5
  rcases plusC3_kinds X H h ht htag with ⟨Y, hk⟩ | ⟨d, Lw, Y, Rw, pp, hk, hlf⟩ | ⟨q, d, Y, hk⟩
  · have hg : (plusC3TagP X).run (𝐈 x t ht) = 3 := by rw [plusC3_tag, hk]; rfl
    rw [plusConvP_run] at hp
    simp only [plusC3PiecesP, ifProgram_run, isNatProgram_run, hg, decide_true, ite_true, constant_run,
      Option.some.injEq] at hp
    subst hp
    exact plusC3_hgiven_bend_root X H.concrete Cp₀ finite hcoupon words x₀ restP hK hK1 hKS Δ leaf stations hKp hM h12
      hid nk labP Sh entsP topC s₀ st₀ chooseP out frZ dfl rotT rotD s₁ hS H rfl hfrR hdomR hΔe hleafe hstate h ht hk
  · have hg : (plusC3TagP X).run (𝐈 x t ht) = 4 := by rw [plusC3_tag, hk]; rfl
    rw [plusC3_pieces_pair (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP) (frontP := frontP) (shC := shC) (he := he) (hbase := hbase)
      (t := t) (ht := ht) (htag := hg), Option.some.injEq] at hp
    subst hp
    exact plusC3_hgiven_pair_root X H.concrete Cp₀ finite hcoupon words x₀ restP hK hK1 hKS Δ leaf stations hKp hM h12
      hid nk labP Sh entsP topC s₀ st₀ chooseP out frZ dfl rotT rotD s₁ hS H rfl hfrR hdomR hΔe hleafe hstate h ht hk hlf
  · rw [hk] at hno5; exact absurd rfl hno5

set_option maxHeartbeats 4000000 in
/-- **The rows of an entry of a pairing** name at most the disc inside at the same station. -/
theorem plusC3_row_pair_sub {x : Input D}
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (htag : (plusC3TagP X).run (𝐈 x t ht) = 4) (v : ℕ) : ∀ p ∈ ((𝐂𝐂).run (𝐈 x t ht)).row v, p = 𝐢𝐧 x t ht := by
  have hr : ∀ w : ℕ, (plusC3RowP X ep (projectSecond NB 𝐈𝐁) [Step.compL]
      ((plusC3StP X).comp (projectSecond _ _))).run (w, 𝐈 x t ht) = 𝐢𝐧 x t ht := by
    intro w
    rw [plusC3RowP_run' ep H.concrete (plusSeamCands X) _ _ _ _ he]
    rfl
  rw [plusConvP_run]
  simp only [FoldDiscEntry.row, plusC3RowsP, ifProgram_run, isNatProgram_run, htag, decide_true, ite_true,
    mapWithProgram_run, constant_run, singleProgram_run, hr]
  intro p hp
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hp
  cases hv : (List.range r')[v]? <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **The field `hrow` of the entries of Rule 3**: the rows of a bend or a pairing name earlier keys. -/
theorem plusC3_hrow {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (he : ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map
      (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (htag : 3 ≤ (plusC3TagP X).run (𝐈 x t ht)) (hno5 : (plusC3TagP X).run (𝐈 x t ht) ≠ 5) (v : ℕ) :
    ∀ p ∈ ((𝐂𝐂).run (𝐈 x t ht)).row v, p < t := by
  rw [plusC3_tag] at htag hno5
  rcases plusC3_kinds X H h ht htag with ⟨Y, hk⟩ | ⟨d, Lw, Y, Rw, pp, hk, hlf⟩ | ⟨q, d, Y, hk⟩
  · have hg : (plusC3TagP X).run (𝐈 x t ht) = 3 := by rw [plusC3_tag, hk]; rfl
    rw [plusC3_row_bend (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP) (frontP := frontP) (shC := shC) (x := x) (t := t) (ht := ht)
      (htag := hg) (v := v)]
    intro p hp; cases hp
  · have hg : (plusC3TagP X).run (𝐈 x t ht) = 4 := by rw [plusC3_tag, hk]; rfl
    intro p hp
    rw [plusC3_row_pair_sub (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP) (frontP := frontP) (shC := shC) (he := he) (t := t) (ht := ht)
      (htag := hg) (v := v) p hp]
    exact plusC3_pair_inner_lt' H.concrete (plusSeamCands X) x ht hk hlf
  · rw [hk] at hno5; exact absurd rfl hno5

set_option maxHeartbeats 32000000 in
/-- **The field `hcode` of the entries of Rule 3** (Lemma 14.36, Lemma 14.52): on the domain, where the value of the
key of an entry of a bend or a pairing does not vanish, it is a nonzero multiple of the direction of its code and the
top part of its code is the top label of the key; at a bend the direction of the choice is the unit row of the empty
port at the station, at a pairing the code is that of the disc inside. -/
theorem plusC3_hcode (hfrR : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    (hΔe : Δ = plusRunDisc' X H.concrete (plusSeamCands X)) (hleafe : leaf = plusRunLeaf X)
    (hstate : stations = plusRunStations' X H.concrete (plusSeamCands X))
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hents : entsP = plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP))
    (hconv : convP = plusKindSelP X isA isB convA convB (𝐂𝐂))
    (topG : PlusC3Code → List (Fin r') → (𝐓𝐃).Perms) (repTop : Fin r' → (𝐓𝐃).Perms → Fin r')
    (topPart : Fin r' → (𝐓𝐃).Perms) (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (𝐓𝐃).Perms)
    (houtC : ∀ s v cs, out (shC s) v cs = repTop (plusC3Out s v cs) (topG s cs))
    (hrep : ∀ k g, dir (repTop k g) = dir k) (htopPart : ∀ k g, topPart (repTop k g) = g)
    (hQdef : ∀ x t z, Q x t z ↔ topPart (𝐂𝐝 x t z) = keyTop x t z)
    (htopGh : ∀ cs, topG .head cs = topPart (cs.getD 0 0))
    (hchooseBend : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 3 →
      ∀ z, plusFoldDom X H.concrete words x z → ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
        dir (chooseP.run ((x, t), List.ofFn z)) = a • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
          ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) (routeLetters X).K.K) [] rfl
          ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2)
    (hTopBend : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 3 →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → topG .bend [] = keyTop x t z)
    (hTopPair : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 4 →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → keyTop x t z = keyTop x (𝐢𝐧 x t ht) z)
    {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (t : ℕ) (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    (ha : isA.run (𝐈 x t ht) = false) (hb : isB.run (𝐈 x t ht) = false)
    (htag : 3 ≤ (plusC3TagP X).run (𝐈 x t ht)) (hno5 : (plusC3TagP X).run (𝐈 x t ht) ≠ 5)
    (ih : ∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
      (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z)
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) (hz : plusFoldDom X H.concrete words x z) (hv : 𝐕 x t z ≠ 0) :
    (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z)) ∧ Q x t z := by
  have hrow := plusC3_hrow (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP) (frontP := frontP) (shC := shC) (h := h) (he := he x r root h) (t := t)
    (ht := ht) (htag := htag) (hno5 := hno5)
  have hcode : 𝐂𝐝 x t z = repTop (plusC3Out ((plusC3CodeP X).run (𝐈 x t ht)) (chooseP.run ((x, t), List.ofFn z))
        ((((𝐂𝐂).run (𝐈 x t ht)).row (chooseP.run ((x, t), List.ofFn z))).map fun p => 𝐂𝐝 x p z))
      (topG ((plusC3CodeP X).run (𝐈 x t ht))
        ((((𝐂𝐂).run (𝐈 x t ht)).row (chooseP.run ((x, t), List.ofFn z))).map fun p => 𝐂𝐝 x p z)) := by
    have hlen : ((plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP)).run x).length =
        (plusRunList' X H.concrete (plusSeamCands X) x).length :=
      plusRunFoldP_length' X H.concrete (plusSeamCands X) s₀z _ (fun x r root h => by
        rw [plusEntsP_run, List.length_mapIdx, he x r root h, List.length_map]) x
    have hlt : t < (entsP.run x).length := by rw [hents, hlen]; exact ht
    have hget : (entsP.run x)[t] = (𝐂𝐂).run (𝐈 x t ht) := by
      subst hents hconv
      simp only [plusRunFoldP_some X H.concrete s₀z _ h, plusEntsP_run, List.getElem_mapIdx, he x r root h,
        List.getElem_map, plusKindSelP_run, ha, hb, Bool.false_eq_true, ite_false]
    have hGt : t < ((plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP)
        (topC := topC) (s₀ := s₀) (st₀ := st₀)).run x).length := by
      rw [plusEntsGP, SymPlGH.Evaluation.Odd.Record.EvenProg.appP_run, List.length_append]
      omega
    have hG : ((plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP)
        (topC := topC) (s₀ := s₀) (st₀ := st₀)).run x)[t] = (entsP.run x)[t] := by
      simp only [plusEntsGP, SymPlGH.Evaluation.Odd.Record.EvenProg.appP_run]
      exact List.getElem_append_left hlt
    unfold plusDirCodes
    rw [codeList_step Sh _ chooseP out x (List.ofFn z) hGt (by rw [hG, hget]; exact hrow _)]
    simp only [hG, hget, plusConvP_run, Program.comp_run, ofFiniteDomain_run, houtC, FoldDiscEntry.row]
  -- the values of the keys at the labels named by `z`
  obtain ⟨ℓ, hn⟩ := plusFoldNames_of_outcome X H.concrete words h hz
  have hL : plusDiscList (Δ x) leaf (stations x) = plusRunList' X H.concrete (plusSeamCands X) x := by
    subst hΔe hleafe hstate; rfl
  have hV : ∀ i (hi : i < (plusRunList' X H.concrete (plusSeamCands X) x).length), 𝐕 x i z =
      𝐝𝐕 x ((plusRunList' X H.concrete (plusSeamCands X) x)[i]) ℓ := by
    intro i hi
    rw [plusGateVal_of_names X H.concrete Δ leaf stations 𝛚₀ 𝐝𝐕 𝐭𝐎 x (by rw [hL]; exact hi) hn]
    congr 2
  obtain ⟨r', t', hx, zT, ℓT, hinvT, hlab, heq⟩ :=
    plusTextValOf_of_names X H.concrete words (plusRootReadVal X frZ dfl rd x (words := words)) x hz hn
  obtain ⟨root', h'⟩ := plusFoldText_outcome X H.concrete hx
  rw [plusC3_tag] at htag hno5
  rcases plusC3_kinds X H h ht htag with ⟨Y, hk⟩ | ⟨d, Lw, Y, Rw, pp, hk, hlf⟩ | ⟨q, d, Y, hk⟩
  · have hg : (plusC3TagP X).run (𝐈 x t ht) = 3 := by rw [plusC3_tag, hk]; rfl
    have hsh : (plusC3CodeP X).run (𝐈 x t ht) = .bend := by simp [plusC3CodeP, hg]
    rw [hsh, plusC3_row_bend (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP) (frontP := frontP) (shC := shC) (x := x) (t := t) (ht := ht) (htag := hg)] at hcode
    simp only [List.map_nil, plusC3Out, ite_true] at hcode
    obtain ⟨κ, hκ, hval⟩ := plusRootRead_bend_val (X := X) (H := H) (words := words) (frZ := frZ) (dfl := dfl)
      (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS) (hfrR := hfrR) (hdomR := hdomR) (hx := hx) (h := h')
      (hkl := List.getElem_mem ht) (hk := hk) (zT := zT) (ℓ := ℓT) (hinv := hinvT) (hl := hlab)
    obtain ⟨a, ha0, hdir⟩ := hchooseBend x r root h t ht hg z hz
    refine ⟨⟨κ * a⁻¹, mul_ne_zero hκ (inv_ne_zero ha0), ?_⟩, ?_⟩
    · rw [hV t ht]
      dsimp only
      rw [heq, hval, hcode, hrep, hdir, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
    · rw [hQdef, hcode, htopPart]
      exact hTopBend x r root h t ht hg z hz hv
  · have hg : (plusC3TagP X).run (𝐈 x t ht) = 4 := by rw [plusC3_tag, hk]; rfl
    have hsh : (plusC3CodeP X).run (𝐈 x t ht) = .head := by simp [plusC3CodeP, hg]
    have hin := plusC3_pair_inner_lt' H.concrete (plusSeamCands X) x ht hk hlf
    rw [hsh, plusC3_row_pair (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP) (frontP := frontP) (shC := shC) (he := he x r root h)
      (t := t) (ht := ht) (htag := hg) (hv := (chooseP.run ((x, t), List.ofFn z)).isLt)] at hcode
    simp only [List.map_cons, List.map_nil, plusC3Out, List.length_singleton, ite_true, List.getD_cons_zero,
      htopGh] at hcode
    obtain ⟨hi, hki⟩ := plusRunList'_pair_inner X H.concrete (plusSeamCands X) x ht hk hlf
    obtain ⟨c, hc, hval⟩ := plusRootRead_pair_smul X H.concrete (words := words) (frZ := frZ) (dfl := dfl)
      (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS) H rfl hfrR hdomR hx h' (List.getElem_mem ht) hk hlf zT ℓT
      hinvT hlab
    have hVt : 𝐕 x t z = c • 𝐕 x (𝐢𝐧 x t ht) z := by
      rw [hV t ht, hV _ hi, hki]
      dsimp only
      rw [heq, heq, hval]
    have hv' : 𝐕 x (𝐢𝐧 x t ht) z ≠ 0 := fun h0 => hv (by rw [hVt, h0, smul_zero])
    obtain ⟨⟨c', hc', hval'⟩, hQ'⟩ := ih _ hin z hz hv'
    refine ⟨⟨c * c', mul_ne_zero hc hc', ?_⟩, ?_⟩
    · rw [hVt, hval', hcode, hrep, smul_smul]
    · rw [hQdef, hcode, htopPart, hTopPair x r root h t ht hg z hz hv]
      exact (hQdef _ _ _).mp hQ'
  · rw [hk] at hno5; exact absurd rfl hno5

/-! ## The facts of the family of Rule 3 in the form of the instance -/

/-- **The field `hsome` of the family of Rule 3.** -/
theorem plusC3_familyC_hsome (hkind : ∀ y, isA.run y = false → isB.run y = false → 3 ≤ (plusC3TagP X).run y) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → ∃ pcs, ((𝐂𝐂).run (𝐈 x t ht)).2.2.2 = some pcs :=
  fun x _ _ _ t ht ha hb => plusC3_hsome (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP) (frontP := frontP) (shC := shC) x t ht (hkind _ ha hb)

/-- **The field `hrow` of the family of Rule 3.** -/
theorem plusC3_familyC_hrow (hkind : ∀ y, isA.run y = false → isB.run y = false → 3 ≤ (plusC3TagP X).run y)
    (hno5 : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
        discTag ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 ≠ 5) (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x)) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → ∀ (v : ℕ), ∀ p ∈ ((𝐂𝐂).run (𝐈 x t ht)).row v, p < t :=
  fun x r root h t ht ha hb v => plusC3_hrow (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP) (frontP := frontP) (shC := shC) (h := h) (he := he x r root h) (t := t) (ht := ht)
    (htag := hkind _ ha hb) (hno5 := by rw [plusC3_tag]; exact hno5 x r root h t ht) v

set_option maxHeartbeats 16000000 in
/-- **The field `hgiven` of the family of Rule 3.** -/
theorem plusC3_familyC_hgiven (hfrR : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    (hΔe : Δ = plusRunDisc' X H.concrete (plusSeamCands X)) (hleafe : leaf = plusRunLeaf X)
    (hstate : stations = plusRunStations' X H.concrete (plusSeamCands X))
    (hbase : ∀ y, baseP.run y = (𝐋𝐲).discBase r' y) (hkind : ∀ y, isA.run y = false → isB.run y = false → 3 ≤ (plusC3TagP X).run y)
    (hno5 : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
        discTag ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 ≠ 5) (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x)) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z →
        𝐕 x t' z ≠ 0 → (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) →
      ∀ pcs, ((𝐂𝐂).run (𝐈 x t ht)).2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X H.concrete words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X H.concrete words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z :=
  fun x r root h t ht ha hb _ pcs hp => plusC3_hgiven X H Cp₀ finite hcoupon words x₀ restP hK hK1 hKS Δ leaf stations
    hKp hM h12 hid nk labP Sh entsP topC s₀ st₀ chooseP out frZ dfl rotT rotD s₁ hS ep baseP frontP shC hfrR hdomR hΔe
    hleafe hstate hbase h (he x r root h) t ht (hkind _ ha hb) (by rw [plusC3_tag]; exact hno5 x r root h t ht) pcs hp

set_option maxHeartbeats 16000000 in
/-- **The field `hcodeD` of the family of Rule 3**, in the strong induction form. -/
theorem plusC3_familyC_hcode (hfrR : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    (hΔe : Δ = plusRunDisc' X H.concrete (plusSeamCands X)) (hleafe : leaf = plusRunLeaf X)
    (hstate : stations = plusRunStations' X H.concrete (plusSeamCands X))
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (plusRunList' X H.concrete (plusSeamCands X) x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hents : entsP = plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP))
    (hconv : convP = plusKindSelP X isA isB convA convB (𝐂𝐂))
    (topG : PlusC3Code → List (Fin r') → (𝐓𝐃).Perms) (repTop : Fin r' → (𝐓𝐃).Perms → Fin r')
    (topPart : Fin r' → (𝐓𝐃).Perms) (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (𝐓𝐃).Perms)
    (houtC : ∀ s v cs, out (shC s) v cs = repTop (plusC3Out s v cs) (topG s cs))
    (hrep : ∀ k g, dir (repTop k g) = dir k) (htopPart : ∀ k g, topPart (repTop k g) = g)
    (hQdef : ∀ x t z, Q x t z ↔ topPart (𝐂𝐝 x t z) = keyTop x t z)
    (htopGh : ∀ cs, topG .head cs = topPart (cs.getD 0 0))
    (hchooseBend : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 3 →
      ∀ z, plusFoldDom X H.concrete words x z → ∃ a : (routeLetters X).K.K, a ≠ 0 ∧
        dir (chooseP.run ((x, t), List.ofFn z)) = a • (𝐌𝐋).mrow (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim [])
          ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim []) (routeLetters X).K.K) [] rfl
          ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2.2)
    (hTopBend : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 3 →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → topG .bend [] = keyTop x t z)
    (hTopPair : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), (plusC3TagP X).run (𝐈 x t ht) = 4 →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 → keyTop x t z = keyTop x (𝐢𝐧 x t ht) z) (hkind : ∀ y, isA.run y = false → isB.run y = false → 3 ≤ (plusC3TagP X).run y)
    (hno5 : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
        discTag ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 ≠ 5) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z →
        𝐕 x t' z ≠ 0 → (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z)) ∧ Q x t z :=
  fun x r root h t ht ha hb ih z hz hv => plusC3_hcode (X := X) (H := H) (Sh := Sh) (ep := ep) (baseP := baseP)
    (frontP := frontP) (shC := shC) (hfrR := hfrR) (hdomR := hdomR) (hΔe := hΔe) (hleafe := hleafe)
    (hstate := hstate) (he := he) (hents := hents) (hconv := hconv) (topG := topG) (repTop := repTop)
    (topPart := topPart) (keyTop := keyTop) (houtC := houtC) (hrep := hrep) (htopPart := htopPart) (hQdef := hQdef)
    (htopGh := htopGh) (hchooseBend := hchooseBend) (hTopBend := hTopBend) (hTopPair := hTopPair) (h := h) (t := t)
    (ht := ht) (ha := ha) (hb := hb) (htag := hkind _ ha hb) (hno5 := by rw [plusC3_tag]; exact hno5 x r root h t ht)
    (ih := ih) (z := z) (hz := hz) (hv := hv)

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusTableRootKindsQ
public import SymPlGH.Paper.Section14PlusC1GivenPremises
public import SymPlGH.Paper.Section14PlusC1GivenLam
public import SymPlGH.Paper.Section14PlusC1GivenLamCanon
public import SymPlGH.Paper.Section14PlusC1GivenPremisesCanon

/-!
# Lemma 14.36 at the table of `D⁺`: the conversion of the entries of Rule 1 at the canonical codes

The instance `plusTable_14_36_at_plus_rootKindsQ` with the conversion of the entries of the first kind those of Rule 1:
the shape of the key (`c1ShapeP`), no members of choices, the rows of the candidate keys (`c1RowsInP`) and the pieces of
the shape (`c1PcInP`); at them the facts of the entry from the premises of `c1PcInP_given'` with a local tensor or none
with the codes of the arrangements of the entries canonical (`arrCanon`; `plusTable_14_36_at_plus_rootC1Q`).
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

set_option maxHeartbeats 4000000 in
/-- **Lemma 14.36 (Support) at the table of `D⁺`, at the data of the root**: the instance with the root gate
(`plusTable_14_36_at_plus_gateH`) with the entries printed by `entsP` followed by the entry of the gate, the codes of
the entries as the map of the directions, the query of the labels from the keys with names printed by `nkP` and the
names of the runs printed by `hidP`, no equality tests, and the values and the top label of the keys read at the data
of the root read through the keys of the disc of the root with seams (`plusRootRunOf`) at the closed text of every input (the key of the root `(Δ x, [], (1, c₀))`), whose bridge names every
tuple; at the list of the discs of the root with seams, the entries the conversion of its entries at the inputs with
an outcome (the zero entries elsewhere), the conversion chosen by the kind of the disc among three conversions, the first that of the entries of Rule 1, every conversion given by its pieces. -/
theorem plusTable_14_36_at_plus_rootC1Q
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X H.concrete x₀ restP).run x).length + (nk x).length)
    (hH : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ ((nk x).getD i ([], [])).2,
      LabelCongruence 𝛗 (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => hid r t z j))
    (hnk : ∀ x, nkP.run x = nk x)
    (hhid : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      ∀ j, hidP.run ((x, j), List.ofFn z) = hid r t z j)
    (Hb : ℕ) (hout : ∀ s v cs, Hb < cs.length → out s v cs = 0) (hout₀ : ∀ v c, out s₀ v [c] = c)
    (htop' : ∀ x (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐝) ℓ, plusFoldDom X H.concrete words x z →
      plusFoldNames X H.concrete x z = some ℓ → 𝐝𝐕 x (Δ x, [], 𝛚₀) ℓ ≠ 0 →
      (∀ r root, (H.concrete.pieces.run x).outcome = some (r, root) → Q x (plusRootPos (Δ x) leaf (stations x) 𝛚₀) z) →
      (𝐭𝐎 x ℓ ↔ topC (𝐂𝐝 x (plusRootPos (Δ x) leaf (stations x) 𝛚₀) z)))
    (hpresD : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      PreservesRelation 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]))
    (hcongD' : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      (∀ j < (entsP.run x).length, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x j z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x j z = c • dir (𝐂𝐝 x j z)) ∧
          (∀ r root, (H.concrete.pieces.run x).outcome = some (r, root) → Q x j z)) →
      LabelCongruence 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]) (𝐂𝐝 x t))
    (hΔe : Δ = plusRunDisc' X H.concrete (plusSeamCands X)) (hleafe : leaf = plusRunLeaf X)
    (hstate : stations = plusRunStations' X H.concrete (plusSeamCands X))
    (hst₀e : st₀ = reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X)))
      (plusML X (routeTyping X) (concExtra X)) 1)
    (he : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ep.run x = (𝐋' x).map (plusRunEntry' X H.concrete (plusSeamCands X) x))
    (hents : entsP = plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP))
    (hconv : convP = plusKindSelP X isA isB convA convB convC)
    (hconvA : convA = plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding Sh.count) shA).comp
      (c1ShapeP X arrP bankP exP)) (c1LocBaseP X) (c1RowsInP X arrP (r := r') ep)
      (c1PcInP X arrP bankP exP ep dir topP brep itemsF tailF baseP lP))
    (hbase : ∀ y, baseP.run y = (𝐋𝐲).discBase r' y.2)
    (hI : ∀ a e ρ, itemsF (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ a) e ρ = itemsF a e ρ)
    (hT : ∀ a e ρ, tailF (arrCanon (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).σ a) e ρ = tailF a e ρ)
    (hC1 : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → PlusC1GivenPremisesLC X H arrP bankP exP dir topP brep itemsF tailF baseP lP x r ht
        (plusFoldDom X H.concrete words x) (𝐕 x t) (𝐑𝐃 x))
    (HbA : ℕ) (repTop : Fin r' → (plusTDatum X (routeTyping X) (concExtra X)).Perms → Fin r')
    (topPart : Fin r' → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (topF : PlusC1Code X (routeTyping X) (concExtra X) (N := N) (Dn := Dn) (r := r') (nb := nb) (Ex := Ex) → Fin r' →
      List (Fin r') → (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (keyTop : (x : Input D) → ℕ → (Fin (plusFoldArity X H.concrete x) → Fin 𝐝) →
      (plusTDatum X (routeTyping X) (concExtra X)).Perms)
    (hrep : ∀ k g, dir (repTop k g) = dir k) (htopPart : ∀ k g, topPart (repTop k g) = g)
    (houtA : ∀ s v cs, out (shA s) v cs =
      repTop (c1Out X (routeTyping X) (concExtra X) dir topP brep itemsF tailF HbA s v cs) (topF s v cs))
    (hQdef : ∀ x t z, Q x t z ↔ topPart (𝐂𝐝 x t z) = keyTop x t z)
    (hTopA : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) →
      ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        topF ((c1ShapeP X arrP bankP exP).run (𝐈 x t ht)) (chooseP.run ((x, t), List.ofFn z))
          ((((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD (chooseP.run ((x, t), List.ofFn z)) []).map
            fun p => 𝐂𝐝 x p z) = keyTop x t z)
    (hC1s : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → PlusC1StepPremisesC X H arrP bankP exP dir topP brep itemsF tailF x r ht HbA
        (plusFoldDom X H.concrete words x) (𝐕 x t) (fun z => chooseP.run ((x, t), List.ofFn z))
        (fun z => (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD (chooseP.run ((x, t), List.ofFn z)) []).map
          fun p => 𝐂𝐝 x p z))
    (hsomeB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → ∃ pcs, (convB.run (𝐈 x t ht)).2.2.2 = some pcs)
    (hrowB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → ∀ (v : ℕ), ∀ p ∈ (convB.run (𝐈 x t ht)).row v, p < t)
    (hgivenB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ pcs, (convB.run (𝐈 x t ht)).2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X H.concrete words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X H.concrete words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hcodeDB : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = true → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z)) ∧ Q x t z)
    (hsomeC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → ∃ pcs, (convC.run (𝐈 x t ht)).2.2.2 = some pcs)
    (hrowC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → ∀ (v : ℕ), ∀ p ∈ (convC.run (𝐈 x t ht)).row v, p < t)
    (hgivenC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ pcs, (convC.run (𝐈 x t ht)).2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X H.concrete words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X H.concrete words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hcodeDC : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length),
      isA.run (𝐈 x t ht) = false → isB.run (𝐈 x t ht) = false → (∀ t' < t, ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t' z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ z, plusFoldDom X H.concrete words x z → 𝐕 x t z ≠ 0 →
        (∃ c : (routeLetters X).K.K, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z)) ∧ Q x t z)
    (hE1 : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        (plusRunBridge' (plusSeamCands X) (rotT r) (rotD r) root t tD
          (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)).E1 words)
    (hpair : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v v', keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v = some v' →
          (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
            ReaderPairOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v v')
    (hβ : ∀ x r t, plusFoldText X H.concrete x = some ⟨r, t⟩ → ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v = none →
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
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) := by
  subst hconvA
  refine plusTable_14_36_at_plus_rootKindsQ X H.concrete Cp₀ finite hcoupon words x₀ restP hK hK1 hKS Δ leaf stations hKp
    hM h12 hid nk labP Sh dir entsP topC s₀ st₀ nkP hidP chooseP out frZ dfl rotT rotD s₁ hS ep convP s₀z Q isA isB _
    convB convC hlabP hH hnk hhid Hb hout hout₀ htop' hpresD hcongD' hΔe hleafe hstate hst₀e he hents hconv ?_ ?_ ?_
    ?_ hsomeB hrowB hgivenB hcodeDB hsomeC hrowC hgivenC hcodeDC hE1 hpair hβ hex hlinked
  · intro x r root h t ht _
    rw [plusConvP_run, c1PcInP_run]
    exact ⟨_, rfl⟩
  · intro x r root h t ht _ v p hp
    rw [plusConvP_run] at hp
    exact c1RowsInP_hrow X arrP ep _ v p hp
  · intro x r root h t ht ha ih pcs hp
    rw [plusConvP_run] at hp
    obtain ⟨pcs', hp', hb, hiff⟩ := plusC1Given_of_premisesLC X H arrP bankP exP ep dir topP brep itemsF tailF baseP lP h
      (he x r root h) ht hI hT (hC1 x r root h t ht ha ih)
    rw [hp'] at hp
    cases hp
    rw [hbase] at hb
    exact ⟨hb, hiff⟩
  · intro x r root h t ht ha ih z hz hv
    have hcode : 𝐂𝐝 x t z = repTop (c1Out X (routeTyping X) (concExtra X) dir topP brep itemsF tailF HbA
        ((c1ShapeP X arrP bankP exP).run (𝐈 x t ht)) (chooseP.run ((x, t), List.ofFn z))
        ((((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD (chooseP.run ((x, t), List.ofFn z)) []).map
          fun p => 𝐂𝐝 x p z))
        (topF ((c1ShapeP X arrP bankP exP).run (𝐈 x t ht)) (chooseP.run ((x, t), List.ofFn z))
          ((((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD (chooseP.run ((x, t), List.ofFn z)) []).map
            fun p => 𝐂𝐝 x p z)) := by
      have hlen : ((plusRunFoldP X H.concrete s₀z (plusEntsP X ep convP)).run x).length =
          (plusRunList' X H.concrete (plusSeamCands X) x).length :=
        plusRunFoldP_length' X H.concrete (plusSeamCands X) s₀z _ (fun x r root h => by
          rw [plusEntsP_run, List.length_mapIdx, he x r root h, List.length_map]) x
      have hlt : t < (entsP.run x).length := by rw [hents, hlen]; exact ht
      have hget : (entsP.run x)[t] = (plusConvP X ((ofFiniteDomain (finTypeBits _) (finBitEncoding Sh.count) shA).comp
          (c1ShapeP X arrP bankP exP)) (c1LocBaseP X) (c1RowsInP X arrP (r := r') ep)
          (c1PcInP X arrP bankP exP ep dir topP brep itemsF tailF baseP lP)).run (𝐈 x t ht) := by
        subst hents hconv
        simp only [plusRunFoldP_some X H.concrete s₀z _ h, plusEntsP_run, List.getElem_mapIdx, he x r root h,
          List.getElem_map, plusKindSelP_run, ha, ite_true]
      have hGt : t < ((plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP)
          (topC := topC) (s₀ := s₀) (st₀ := st₀)).run x).length := by
        rw [plusEntsGP, SymPlGH.Evaluation.Odd.Record.EvenProg.appP_run, List.length_append]
        omega
      have hG : ((plusEntsGP X H.concrete Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP)
          (topC := topC) (s₀ := s₀) (st₀ := st₀)).run x)[t] = (entsP.run x)[t] := by
        simp only [plusEntsGP, SymPlGH.Evaluation.Odd.Record.EvenProg.appP_run]
        exact List.getElem_append_left hlt
      unfold plusDirCodes
      rw [codeList_step Sh _ chooseP out x (List.ofFn z) hGt (by
        rw [hG, hget, plusConvP_run]
        exact c1RowsInP_hrow X arrP ep _ _)]
      simp only [hG, hget, plusConvP_run, Program.comp_run, ofFiniteDomain_run, houtA, FoldDiscEntry.row]
    obtain ⟨a, ha0, hval⟩ := plusC1Step_of_premisesC X H arrP bankP exP dir topP brep itemsF tailF ht HbA hI hT
      (hC1s x r root h t ht ha ih) hz hv
    refine ⟨⟨a, ha0, by rw [hval, hcode, hrep]⟩, ?_⟩
    rw [hQdef, hcode, htopPart]
    exact hTopA x r root h t ht ha ih z hz hv

end SymPlGH.Paper.Section14Record

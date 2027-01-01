module

public import SymPlGH.Paper.Section14PlusTableRootRun
public import SymPlGH.Paper.Section14PlusC3GateVals
public import SymPlGH.Paper.Section14PlusFoldEntries
public import SymPlGH.Paper.Section14PlusDiscSeamRowsIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyRowZero

/-!
# Lemma 14.36 at the table of `D⁺`: the entries of the disc of the root with seams

The instance `plusTable_14_36_at_plus_rootRun` at the list of the discs of the root with seams (`plusRunList'`), the
entries of the fold the conversion of the entries of that list by a program (`plusEntsP`) with the zero entries
without an outcome (`plusRunFoldP`): the facts of the entries read off the conversion at the inputs with an outcome
(`plusTable_14_36_at_plus_rootEntriesQ`), the top label of the root gate and the congruence of the codes on the sets
of the keys needed only where the facts of the entries read off the induction hold.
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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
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
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Option (PlusDiscKey X)) (plusGateKeys Δ leaf stations) r'
  (fun x => (plusDiscList (Δ x) leaf (stations x)).length)).extendLab
  (fun x => ((plusCatP X S x₀ restP).run x).length + (nk x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 hid words S hK (fun x => (plusCatP X S x₀ restP).run x) nk

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X S words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
  (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon)
  (plusDtH X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (PlusDiscKey X))
    (plusGateKeys Δ leaf stations) (fun x => (plusDiscList (Δ x) leaf (stations x)).length) hKp hM h12 hid nk)

/-- The station of the root. -/
local notation "𝛚₀" => (((1 : Equiv.Perm (ClassVariant D DL DR C)),
  (plusML X (routeTyping X) (concExtra X)).readingBlock) : 𝐎)


variable [NeZero r'] {Kf : Type} [Field Kf] [Module Kf (plusML X (routeTyping X) (concExtra X)).PRow]
  (Sh : DiscShapes Kf (plusML X (routeTyping X) (concExtra X)).PRow r')
  (dir : Fin r' → (plusML X (routeTyping X) (concExtra X)).PRow)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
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

variable (hS : PlusRootStarts X S)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X S (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS)

/-- The key of the root at an input. -/
local notation "𝐤𝐲" => fun x : Input D => ((Δ x, [], 𝛚₀) : PlusDiscKey X)

/-- The values of the keys, read at the data of the root. -/
local notation "𝐝𝐕" => fun (x : Input D) (k : PlusDiscKey X) =>
  plusTextValOf X (plusRootReadVal X frZ dfl rd x (words := words)) (plusFoldText X S x) k

/-- The top label of the root is `1`, read at the data of the root. -/
local notation "𝐭𝐎" => fun x : Input D =>
  plusTextTopOf X (plusRootReadTop X frZ dfl rd 𝐤𝐲 x (words := words)) (plusFoldText X S x)

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X S Cp₀ finite hcoupon (ω₀ := 𝛚₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀)
  (st₀ := st₀)

/-- The codes of the entries. -/
local notation "𝐂𝐝" => plusDirCodes X S Sh 𝐄𝐆 chooseP out

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X S Δ leaf stations 𝛚₀ 𝐝𝐕 𝐭𝐎

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X S words (plusGateDiscVal X S Δ 𝛚₀ 𝐝𝐕 𝐭𝐎)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X S words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 𝐂𝐝


/-- **A closed text that is not there names no labels.** -/
theorem plusTextNames_of_none' : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r))
    (z : Fin (plusTextArity X o) → Fin 𝐝), o = none → plusTextNames X o z = none
  | none, _, _ => rfl
  | some _, _, h => absurd h (Option.some_ne_none _)

variable (ep : Program (Input D) (List (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (convP : Program ((ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D)
    (FoldDiscEntry Sh.count)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D))
    (foldDiscEntryBits Sh.count))
  (s₀z : Fin Sh.count) (Q : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop)

/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X S (plusSeamCands X) x

/-- The conversion of the entry at `t` of the list of the discs of the root with seams. -/
local notation "𝐄𝐧" x:max t:max ht:max => convP.run ((t, plusRunEntry' X S (plusSeamCands X) x
  ((plusRunList' X S (plusSeamCands X) x)[t]'ht)), x)

set_option maxHeartbeats 4000000 in
/-- **Lemma 14.36 (Support) at the table of `D⁺`, at the data of the root**: the instance with the root gate
(`plusTable_14_36_at_plus_gateH`) with the entries printed by `entsP` followed by the entry of the gate, the codes of
the entries as the map of the directions, the query of the labels from the keys with names printed by `nkP` and the
names of the runs printed by `hidP`, no equality tests, and the values and the top label of the keys read at the data
of the root read through the keys of the disc of the root with seams (`plusRootRunOf`) at the closed text of every input (the key of the root `(Δ x, [], (1, c₀))`), whose bridge names every
tuple; at the list of the discs of the root with seams, the entries the conversion of its entries at the inputs with
an outcome (the zero entries elsewhere), every conversion given by its pieces. -/
theorem plusTable_14_36_at_plus_rootEntriesQ
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hH : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ ((nk x).getD i ([], [])).2,
      LabelCongruence 𝛗 (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => hid r t z j))
    (hnk : ∀ x, nkP.run x = nk x)
    (hhid : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      ∀ j, hidP.run ((x, j), List.ofFn z) = hid r t z j)
    (H : ℕ) (hout : ∀ s v cs, H < cs.length → out s v cs = 0) (hout₀ : ∀ v c, out s₀ v [c] = c)
    (htop' : ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldDom X S words x z →
      plusFoldNames X S x z = some ℓ → 𝐝𝐕 x (Δ x, [], 𝛚₀) ℓ ≠ 0 →
      (∀ r root, (S.pieces.run x).outcome = some (r, root) → Q x (plusRootPos (Δ x) leaf (stations x) 𝛚₀) z) →
      (𝐭𝐎 x ℓ ↔ topC (𝐂𝐝 x (plusRootPos (Δ x) leaf (stations x) 𝛚₀) z)))
    (hpresD : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      PreservesRelation 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]))
    (hcongD' : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      (∀ j < (entsP.run x).length, ∀ z, plusFoldDom X S words x z → 𝐕 x j z ≠ 0 →
        (∃ c : Kf, c ≠ 0 ∧ 𝐕 x j z = c • dir (𝐂𝐝 x j z)) ∧
          (∀ r root, (S.pieces.run x).outcome = some (r, root) → Q x j z)) →
      LabelCongruence 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]) (𝐂𝐝 x t))
    (hΔe : Δ = plusRunDisc' X S (plusSeamCands X)) (hleafe : leaf = plusRunLeaf X)
    (hstate : stations = plusRunStations' X S (plusSeamCands X))
    (hst₀e : st₀ = reachedAt (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X)))
      (plusML X (routeTyping X) (concExtra X)) 1)
    (he : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ep.run x = (𝐋' x).map (plusRunEntry' X S (plusSeamCands X) x))
    (hents : entsP = plusRunFoldP X S s₀z (plusEntsP X ep convP))
    (hsomeC : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (𝐋' x).length), ∃ pcs, (𝐄𝐧 x t ht).2.2.2 = some pcs)
    (hrowC : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (𝐋' x).length), ∀ (v : ℕ), ∀ p ∈ (𝐄𝐧 x t ht).row v, p < t)
    (hcodeDC : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ t, t < (𝐋' x).length →
      (∀ t' < t, ∀ z, plusFoldDom X S words x z → 𝐕 x t' z ≠ 0 → (∃ c : Kf, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) →
      ∀ z, plusFoldDom X S words x z → 𝐕 x t z ≠ 0 → (∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z)) ∧ Q x t z)
    (hgivenC : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ t (ht : t < (𝐋' x).length),
      (∀ t' < t, ∀ z, plusFoldDom X S words x z → 𝐕 x t' z ≠ 0 → (∃ c : Kf, c ≠ 0 ∧ 𝐕 x t' z = c • dir (𝐂𝐝 x t' z)) ∧ Q x t' z) → ∀ pcs, (𝐄𝐧 x t ht).2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X S words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hE1 : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ root, (S.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        (plusRunBridge' (plusSeamCands X) (rotT r) (rotD r) root t tD
          (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)).E1 words)
    (hpair : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ root, (S.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v v', keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v = some v' →
          (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
            ReaderPairOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v v')
    (hβ : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ root, (S.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v = none →
          ((RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
            ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
              (textLabelCode 𝐓𝐃 1)).isSome)
    (hex : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ root, (S.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∃ d : PlusDiscAtDataOn X r tD.toOn, d.Valid (plusHidOn X r tD.toOn) (tD.Δ, [], 𝛚₀))
    (hlinked : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ root, (S.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        PlusLinkedAt X tD) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) := by
  have hlen : ∀ x, (entsP.run x).length = (𝐋' x).length := by
    intro x
    subst hents
    exact plusRunFoldP_length' X S (plusSeamCands X) s₀z _ (fun x r root h => by
      rw [plusEntsP_run, List.length_mapIdx, he x r root h, List.length_map]) x
  have hget : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (entsP.run x).length), (entsP.run x)[t] = 𝐄𝐧 x t (by rwa [hlen] at ht) := by
    intro x r root h t ht
    subst hents
    simp only [plusRunFoldP_some X S s₀z _ h, plusEntsP_run, List.getElem_mapIdx, he x r root h, List.getElem_map]
  have hzero : ∀ x, (S.pieces.run x).outcome = none →
      ∀ t (ht : t < (entsP.run x).length), (entsP.run x)[t] = FoldDiscEntry.zero s₀z := by
    intro x h t ht
    subst hents
    exact FoldDiscEntry.get_zero (plusRunFoldP_none' X S (plusSeamCands X) s₀z _ h) ht
  have hV0 : ∀ x, (S.pieces.run x).outcome = none → ∀ t z, 𝐕 x t z = 0 := by
    intro x h t z
    have hx : plusFoldText X S x = none := by simp [plusFoldText, h]
    unfold plusGateVal
    rw [show plusFoldNames X S x z = none from plusTextNames_of_none' X (plusFoldText X S x) z hx]
  have hcodeQ : ∀ x, ∀ t < (entsP.run x).length, ∀ z, plusFoldDom X S words x z → 𝐕 x t z ≠ 0 →
      (∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z)) ∧ (∀ r root, (S.pieces.run x).outcome = some (r, root) →
        Q x t z) := by
    intro x t ht z hz hv
    rcases ho : (S.pieces.run x).outcome with _ | ⟨r, root⟩
    · exact (hv (hV0 x ho t z)).elim
    · revert z
      revert ht
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht z hz hv
        have h := hcodeDC x r root ho t (by rwa [hlen] at ht)
          (fun t' ht' z hz hv => ⟨(ih t' ht' (lt_trans ht' ht) z hz hv).1,
            (ih t' ht' (lt_trans ht' ht) z hz hv).2 r root rfl⟩) z hz hv
        refine ⟨h.1, fun r' root' ho' => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at ho'
        obtain ⟨rfl, rfl⟩ := ho'
        exact h.2
  have hcodeAll : ∀ x, ∀ t < (entsP.run x).length, ∀ z, plusFoldDom X S words x z → 𝐕 x t z ≠ 0 →
      ∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z = c • dir (𝐂𝐝 x t z) := fun x t ht z hz hv => (hcodeQ x t ht z hz hv).1
  have hmem0 : ∀ x, 𝛚₀ ∈ stations x (Δ x) [] := by
    intro x
    rw [hstate, hΔe]
    exact mem_plusStations_root (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusML X (routeTyping X) (concExtra X)) _ _
  have hrootlt : ∀ x, plusRootPos (Δ x) leaf (stations x) 𝛚₀ < (entsP.run x).length := by
    intro x
    have e : (plusDiscList (Δ x) leaf (stations x)).length = (𝐋' x).length := by
      rw [hΔe, hleafe, hstate]
      rfl
    rw [hlen x, ← e]
    exact plusRootPos_lt (Δ x) leaf (stations x) (hmem0 x)
  have hVroot : ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldNames X S x z = some ℓ →
      𝐝𝐕 x (Δ x, [], 𝛚₀) ℓ ≠ 0 → 𝐕 x (plusRootPos (Δ x) leaf (stations x) 𝛚₀) z ≠ 0 := by
    intro x z ℓ hn hv
    rw [plusGateVal_of_names X (S := S) (Δ := Δ) (leaf := leaf) (stations := stations) (ω₀ := 𝛚₀) (discVal := 𝐝𝐕)
      (topOk := 𝐭𝐎) x (plusRootPos_lt (Δ x) leaf (stations x) (hmem0 x)) hn,
      plusDiscList_rootPos (Δ x) leaf (stations x) (hmem0 x)]
    exact hv
  refine plusTable_14_36_at_plus_rootRun X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS
    Δ leaf stations hKp hM h12 hid nk labP Sh dir entsP topC s₀ st₀ nkP hidP
    chooseP out frZ dfl rotT rotD s₁ hS hlabP hH
    (fun x => by rw [hstate, hΔe, hst₀e]; exact plusRunStations'_root X S (plusSeamCands X) x)
    (by rw [hst₀e]; exact plusRunStations_base X) (fun x => by rw [hlen x, hΔe, hleafe, hstate]; rfl) hnk hhid H
    hout hout₀
    ?hrow ?hsome hcodeAll ?hgiven
    (fun x z ℓ hz hn hv => htop' x z ℓ hz hn hv
      (fun r root ho => (hcodeQ x _ (hrootlt x) z hz (hVroot x z ℓ hn hv)).2 r root ho))
    hpresD (fun x t ht => hcongD' x t ht (hcodeQ x))
    (fun x r root h tD hroot => by rw [hΔe]; exact plusRunDisc'_eq X S (plusSeamCands X) h hroot) hE1 hpair hβ hex hlinked
  case hrow =>
    intro x t ht v p hp
    rcases ho : (S.pieces.run x).outcome with _ | ⟨r, root⟩
    · exact FoldDiscEntry.zero_hrow (hzero x ho t ht) v p hp
    · rw [hget x r root ho t ht] at hp
      exact hrowC x r root ho t _ v p hp
  case hsome =>
    intro x t ht
    rcases ho : (S.pieces.run x).outcome with _ | ⟨r, root⟩
    · exact ⟨[], by rw [hzero x ho t ht]; rfl⟩
    · rw [hget x r root ho t ht]
      exact hsomeC x r root ho t _
  case hgiven =>
    intro x t ht pcs hp
    rcases ho : (S.pieces.run x).outcome with _ | ⟨r, root⟩
    · exact FoldDiscEntry.zero_hgiven (hzero x ho t ht) hp (hV0 x ho t)
    · rw [hget x r root ho t ht] at hp
      exact hgivenC x r root ho t _ (fun t' ht' z hz hv => ⟨hcodeAll x t' (lt_trans ht' ht) z hz hv,
        (hcodeQ x t' (lt_trans ht' ht) z hz hv).2 r root ho⟩) pcs hp

end SymPlGH.Paper.Section14Record

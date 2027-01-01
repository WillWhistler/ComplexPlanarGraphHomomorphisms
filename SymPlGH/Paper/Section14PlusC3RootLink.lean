module

public import SymPlGH.Paper.Section14PlusTableRootRun
public import SymPlGH.Paper.Section14PlusC3RootDiscVals
public import SymPlGH.Paper.Section14PlusC3GateSeam
public import SymPlGH.Paper.Section14PlusC3GateVals
public import SymPlGH.Paper.Section14PlusDirectionsPlusQuery
public import SymPlGH.Paper.Section14PlusTableRead

/-!
# The entries of Rule 3 of the fold of Lemma 14.36 at the data of the root read through the keys of the disc of the root

At the data of the root of every closed text (`plusRootRunOf`), the value of a key of the list of the disc of the root
with seams at the labels named by a tuple of the domain is the value of the disc of the key at the closed text of the
disc of the root, at the labels read through the keys (`plusRootRunOf_eq`, `plusTextValOf_of_names`). Where a tuple of
that closed text names those labels with its codes in the route domain, the value of the key of a bend does not vanish
(`plusRootRead_bend_ne_zero`) and the value of the key of a pairing not marked by the readout marker is a nonzero
multiple of that of the disc it pairs (`plusRootRead_pair_smul`) (Lemma 14.52). So the facts `hgiven` of Rule 3 hold at
the keys of bends and of pairings of the list (`plusC3_hgiven_bend_root`, `plusC3_hgiven_pair_root`).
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


variable [NeZero r'] (Sh : DiscShapes (routeLetters X).K.K (plusML X (routeTyping X) (concExtra X)).PRow r')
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
/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The kit of loops of the expansion. -/
local notation "𝐊𝐋" => plusLoopCaps X (routeTyping X) (concExtra X)
/-- The disc of the node `root` of a record with the seams. -/
local notation "𝐝𝐀" => fun (r₀ : Record) (i : ℕ) => Record.discAt' (concreteCat X)
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r₀) (plusSeamCands X) (recordKit X Cp.tagPeriod) r₀ i

/-- **The value at the labels named by a tuple of the domain** of an input: the input has a closed text, the tuple is
a tuple of `Inv` of it naming labels, and the value is the value at those labels. -/
theorem plusTextValOf_of_names {κ Vf : Type} [Zero Vf]
    (G : (r : Record) → (t : PlusClosedText X Cp r) → κ → (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Vf)
    (x : Input D) {z : Fin (plusFoldArity X S x) → Fin 𝐝} {ℓ : PlusTextLabels X (plusFoldText X S x)}
    (hz : plusFoldDom X S words x z) (hn : plusFoldNames X S x z = some ℓ) :
    ∃ (r : Record) (t : PlusClosedText X Cp r), plusFoldText X S x = some ⟨r, t⟩ ∧
      ∃ (zT : plusTextTupleOf t.hE) (ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT ∧
        plusLab (runWs X Cp r) t.hE zT = some ℓT ∧ ∀ k, plusTextValOf X G (plusFoldText X S x) k ℓ = G r t k ℓT := by
  have key : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝)
      (ℓ : PlusTextLabels X o), plusTextDom X words o z → plusTextNames X o z = some ℓ →
      ∃ (r : Record) (t : PlusClosedText X Cp r), o = some ⟨r, t⟩ ∧
        ∃ (zT : plusTextTupleOf t.hE) (ℓT : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
          plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT ∧
          plusLab (runWs X Cp r) t.hE zT = some ℓT ∧ ∀ k, plusTextValOf X G o k ℓ = G r t k ℓT := by
    rintro (_ | ⟨r, t⟩) z ℓ hz hn
    · simp [plusTextNames] at hn
    · exact ⟨r, t, rfl, z, ℓ, hz, hn, fun _ => rfl⟩
  exact key _ z ℓ hz hn

set_option maxHeartbeats 4000000 in
/-- **The data of the root at an input with an outcome** is read through the keys of a closed disc of the root with
seams with one start, at the slots of the code of `1` at the variables of the disc with no key of the expansion. -/
theorem plusRootRunOf_eq {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (t : PlusClosedText X Cp r) :
    ∃ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root ∧
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) ∧
      rd x r t = plusRootReadRun X (plusSeamCands X) (rotT r) (rotD r) root t tD
        (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
        (fun _ _ => textLabelCode 𝐓𝐃 1) := by
  have he : ∃ root, (S.pieces.run x).outcome = some (r, root) := ⟨root, h⟩
  have hc : he.choose = root := by
    exact (Prod.mk.inj (Option.some.inj (h.symm.trans he.choose_spec))).2.symm
  rw [← hc]
  obtain ⟨hroot, hstart, -, -⟩ := (hS x r he.choose he.choose_spec).choose_spec
  refine ⟨_, hroot, hstart, ?_⟩
  unfold plusRootRunOf
  simp only [he, ↓reduceDIte]

set_option maxHeartbeats 4000000 in
/-- **The tuple of the disc of the root at a tuple of `Inv` naming labels names the labels read through the keys**, at
the data of the root (the field `rel` of its facts), where the keyed variables have the same kind index or
corresponding readers and the code of `1` has blocks at the variables with no key. -/
theorem plusRootRunOf_keyRel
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
    {x : Input D} {r : Record} {t : PlusClosedText X Cp r} (hx : plusFoldText X S x = some ⟨r, t⟩)
    (zT : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃))
    (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT)
    (hl : plusLab (runWs X Cp r) t.hE zT = some ℓ) :
    plusLab (runWs X Cp r) (rd x r t).tD.hE ((rd x r t).B.tuple zT) = some ((rd x r t).relabel ℓ) := by
  obtain ⟨root, h⟩ := plusFoldText_outcome X S hx
  obtain ⟨tD, hroot, hstart, hrd⟩ := plusRootRunOf_eq X S (rotT := rotT) (rotD := rotD) (s₁ := s₁)
    (hS := hS) h t
  have hfc : ∀ (z : plusTextTupleOf t.hE) (ℓ' : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusLab (runWs X Cp r) t.hE z = some ℓ' → ∀ v : Fin tD.ps.length,
      keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r)
        (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v = none →
        (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
          (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt 1
            tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
            (textLabelCode 𝐓𝐃 1) =
          some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE)
            (plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) v) := by
    intro z ℓ' _ v hv
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hβ x r t hx root h tD hroot hstart v hv)
    exact hb.trans (congrArg some ((chosenBlock_of_some (fun v =>
      (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
        (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
        ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt 1
          tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex)
      (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁ rfl hb).symm.trans
      (blocksOf_chosenTuple _ (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁ v).symm))
  have key := keyBridgeL_hrel (hT := t.hE) (hD := tD.hE)
    (keysT := Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r)
    (keysD := Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root)
    (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) (fun _ => True)
    (fun _ _ => textLabelCode 𝐓𝐃 1) (hpair x r t hx root h tD hroot hstart) hfc words zT ℓ hinv hl
  rw [hrd]
  exact key

set_option maxHeartbeats 4000000 in
/-- **The tuples of the disc of the root name the labels read through the keys with their codes in the route domain**
where the tuples of the disc of the root at the tuples of `Inv` have their codes in the route domain (the witness of
the facts of the values at the data of the root is the tuple of the bridge). -/
theorem plusRootRunOf_dom_of_tuple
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
    (hRD : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE ((rd x r t).B.tuple zT)) :
    ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD :=
  fun x r t hx zT ℓ hinv hl => ⟨_, plusRootRunOf_keyRel X S (words := words) (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS) hpair hβ hx zT ℓ hinv hl, hRD x r t hx zT ℓ hinv hl⟩

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a bend of the list of the disc of the root, at the data of the root, does not vanish**
(Lemma 14.52, Rule 3 of the fold of Lemma 14.36) at the labels named by a tuple of `Inv`: where the front numbers are
read at the front variables of the keys and a tuple of the closed text of the disc names the labels read through the
keys with its codes in the route domain. -/
theorem plusRootRead_bend_ne_zero {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (hSH : S = H.concrete)
    (hfrR : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    {x : Input D} {r : Record} {t : PlusClosedText X Cp r} (hx : plusFoldText X S x = some ⟨r, t⟩) {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {k : PlusDiscKey X}
    (hkl : k ∈ plusRunList' X S (plusSeamCands X) x) {Xw : Word} (hk : k.1 = .bend Xw)
    (zT : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃))
    (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT)
    (hl : plusLab (runWs X Cp r) t.hE zT = some ℓ) :
    plusRootReadVal X frZ dfl rd x r t k ℓ (words := words) ≠ 0 := by
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r t hx zT ℓ hinv hl
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X S (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS) h t
  have hfr := hfrR x r root h tD.Δ hroot tD.toOn
  have h₂ : (H.concrete.pieces.run x).outcome = some (r, root) := hSH ▸ h
  have hkl' : k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))) := by
    unfold plusRunList' at hkl
    rwa [plusRunDisc'_eq X S (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X S (plusSeamCands X) h hroot] at hkl
  show plusRootValOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words) ≠ 0
  revert zD hzD hdD
  rw [hrd]
  intro zD hzD hdD
  exact plusRootDisc'_bend_ne_zero X frZ dfl H h₂ hroot tD.toOn hfr hone hkl' hk hzD hdD

set_option maxHeartbeats 16000000 in
/-- **The value of the key of a pairing of the list of the disc of the root, at the data of the root, is a nonzero
multiple of the value of the key of the disc it pairs** (Lemma 14.52, Rule 3 of the fold of Lemma 14.36), for a pairing
not marked by the readout marker, at the labels named by a tuple of `Inv`: where the front numbers are read at the
front variables of the keys and a tuple of the closed text of the disc names the labels read through the keys with its
codes in the route domain. -/
theorem plusRootRead_pair_smul {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (hSH : S = H.concrete)
    (hfrR : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    {x : Input D} {r : Record} {t : PlusClosedText X Cp r} (hx : plusFoldText X S x = some ⟨r, t⟩) {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {k : PlusDiscKey X}
    (hkl : k ∈ plusRunList' X S (plusSeamCands X) x)
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : k.1 = .pairing da Lw Y Rw pp) (hlf : (𝐋𝐟) (.pairing da Lw Y Rw pp) = false)
    (zT : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃))
    (hinv : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT)
    (hl : plusLab (runWs X Cp r) t.hE zT = some ℓ) :
    ∃ c : (routeLetters X).K.K, c ≠ 0 ∧ plusRootReadVal X frZ dfl rd x r t k ℓ (words := words) =
      c • plusRootReadVal X frZ dfl rd x r t (da, k.2.1 ++ [Step.compL], k.2.2) ℓ (words := words) := by
  obtain ⟨zD, hzD, hdD⟩ := hdomR x r t hx zT ℓ hinv hl
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X S (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS) h t
  have hfr := hfrR x r root h tD.Δ hroot tD.toOn
  have h₂ : (H.concrete.pieces.run x).outcome = some (r, root) := hSH ▸ h
  have hkl' : k ∈ plusDiscList tD.Δ (𝐋𝐟) (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (tD.Δ.term (𝐊 r)))) := by
    unfold plusRunList' at hkl
    rwa [plusRunDisc'_eq X S (plusSeamCands X) h hroot,
      plusRunStations'_eq_of_outcome X S (plusSeamCands X) h hroot] at hkl
  show ∃ c : (routeLetters X).K.K, c ≠ 0 ∧
    plusRootValOn X frZ dfl r (rd x r t).tD k ((rd x r t).relabel ℓ) (words := words) =
      c • plusRootValOn X frZ dfl r (rd x r t).tD (da, k.2.1 ++ [Step.compL], k.2.2) ((rd x r t).relabel ℓ)
        (words := words)
  revert zD hzD hdD
  rw [hrd]
  intro zD hzD hdD
  exact plusRootDisc'_pair_smul X frZ dfl H h₂ hroot tD.toOn hfr hone hkl' hk hlf hzD hdD

set_option maxHeartbeats 16000000 in
/-- **Every tuple of the domain of an input with an outcome names labels.** -/
theorem plusFoldNames_of_outcome {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {z : Fin (plusFoldArity X S x) → Fin 𝐝} (hz : plusFoldDom X S words x z) :
    ∃ ℓ, plusFoldNames X S x z = some ℓ := by
  have hs : (plusFoldText X S x).isSome = true := by rw [plusFoldText_isSome X S x, h]; rfl
  obtain ⟨⟨r', t'⟩, hx⟩ := Option.isSome_iff_exists.mp hs
  exact plusFoldNames_of_dom X S hx hz

set_option maxHeartbeats 16000000 in
/-- **The fact `hgiven` of Rule 3 at the key of a bend of the list of the disc of the root with seams** (Lemma 14.36,
Lemma 14.52), with the values of the keys read at the data of the root: on the domain the value of the key does not
vanish. -/
theorem plusC3_hgiven_bend_root {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (hSH : S = H.concrete)
    (hfrR : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    (hΔe : Δ = plusRunDisc' X S (plusSeamCands X)) (hleafe : leaf = plusRunLeaf X)
    (hstate : stations = plusRunStations' X S (plusSeamCands X))
    {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X S (plusSeamCands X) x).length) {Xw : Word}
    (hk : ((plusRunList' X S (plusSeamCands X) x)[t]).1 = .bend Xw) :
    (∀ pc ∈ plusC3BendPieces, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
      ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
        plusFoldDom X S words x z ∧ ∃ pc ∈ plusC3BendPieces, ∀ j ∈ pc.2, 𝐑𝐃 x j z := by
  subst hΔe hleafe hstate
  refine plusC3_hgiven_bend_of_vals X S Cp₀ finite hcoupon (words := words) (x₀ := x₀) (restP := restP) (hK := hK)
    (hK1 := hK1) (hKS := hKS) (Δ := plusRunDisc' X S (plusSeamCands X)) (leaf := plusRunLeaf X)
    (stations := plusRunStations' X S (plusSeamCands X)) (ω₀ := 𝛚₀) (hKp := hKp) (hM := hM) (h12 := h12) (hid := hid)
    (nk := nk) (dirMap := 𝐂𝐝) (discVal := 𝐝𝐕) (topOk := _) x ht (fun z hz => plusFoldNames_of_outcome X S words h hz)
    fun z ℓ hz hn => ?_
  obtain ⟨r', t', hx, zT, ℓT, hinvT, hlab, heq⟩ :=
    plusTextValOf_of_names X S words (plusRootReadVal X frZ dfl rd x (words := words)) x hz hn
  obtain ⟨root', h'⟩ := plusFoldText_outcome X S hx
  rw [heq]
  exact plusRootRead_bend_ne_zero X S (words := words) (frZ := frZ) (dfl := dfl) (rotT := rotT) (rotD := rotD)
    (s₁ := s₁) (hS := hS) H hSH hfrR hdomR hx h'
    (List.getElem_mem ht) hk zT ℓT hinvT hlab

set_option maxHeartbeats 16000000 in
/-- **The fact `hgiven` of Rule 3 at the key of a pairing of the list of the disc of the root with seams** not marked
by the readout marker (Lemma 14.36, Lemma 14.52), with the values of the keys read at the data of the root and the
pieces of the set of the disc it pairs. -/
theorem plusC3_hgiven_pair_root {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (hSH : S = H.concrete)
    (hfrR : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ Δ', 𝐝𝐀 r root = some Δ' →
      ∀ (tc : ClosedTextOn X (𝐰𝐬 r) (flatten (concreteCat X) r.program (Δ'.term (𝐊 r)))) k' z,
        frZ r tc k' z = plusFrontVarNumsOn X r tc (plusHidOn X r tc) (plusKeyFrontVars X r tc.E (𝐋𝐟) Δ' k'.2.1) z)
    (hdomR : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ (zT : plusTextTupleOf t.hE)
      (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT →
      plusLab (runWs X Cp r) t.hE zT = some ℓ →
        ∃ zD : (rd x r t).tD.Tuple, plusLab (runWs X Cp r) (rd x r t).tD.hE zD = some ((rd x r t).relabel ℓ) ∧
          PlusRouteDomAt (runWs X Cp r) (rd x r t).tD.hE zD)
    (hΔe : Δ = plusRunDisc' X S (plusSeamCands X)) (hleafe : leaf = plusRunLeaf X)
    (hstate : stations = plusRunStations' X S (plusSeamCands X))
    {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X S (plusSeamCands X) x).length)
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {Lw Y Rw : Word}
    {pp : Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))}
    (hk : ((plusRunList' X S (plusSeamCands X) x)[t]).1 = .pairing d Lw Y Rw pp)
    (hlf : plusRunLeaf X (.pairing d Lw Y Rw pp) = false) :
    (∀ pc ∈ plusC3PairPieces 𝐋𝐲 (r := r') x (plusRunIndex' X S (plusSeamCands X) x
          (((plusRunList' X S (plusSeamCands X) x)[t]).2.1 ++ [Step.compL]) ((plusRunList' X S (plusSeamCands X) x)[t]).2.2),
        pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
      ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
        plusFoldDom X S words x z ∧ ∃ pc ∈ plusC3PairPieces 𝐋𝐲 (r := r') x (plusRunIndex' X S (plusSeamCands X) x
          (((plusRunList' X S (plusSeamCands X) x)[t]).2.1 ++ [Step.compL]) ((plusRunList' X S (plusSeamCands X) x)[t]).2.2),
          ∀ j ∈ pc.2, 𝐑𝐃 x j z := by
  subst hΔe hleafe hstate
  refine plusC3_hgiven_pair_seam X S Cp₀ finite hcoupon (words := words) (x₀ := x₀) (restP := restP) (hK := hK)
    (hK1 := hK1) (hKS := hKS) (cands := plusSeamCands X) (ω₀ := 𝛚₀) (hKp := hKp) (hM := hM) (h12 := h12) (hid := hid)
    (nk := nk) (dirMap := 𝐂𝐝) (Kf := (routeLetters X).K.K) (discVal := 𝐝𝐕) (topOk := _) x ht hk hlf
    (fun z hz => plusFoldNames_of_outcome X S words h hz) fun z ℓ hz hn => ?_
  obtain ⟨r', t', hx, zT, ℓT, hinvT, hlab, heq⟩ :=
    plusTextValOf_of_names X S words (plusRootReadVal X frZ dfl rd x (words := words)) x hz hn
  obtain ⟨root', h'⟩ := plusFoldText_outcome X S hx
  rw [heq, heq]
  exact plusRootRead_pair_smul X S (words := words) (frZ := frZ) (dfl := dfl) (rotT := rotT) (rotD := rotD)
    (s₁ := s₁) (hS := hS) H hSH hfrR hdomR hx h'
    (List.getElem_mem ht) hk hlf zT ℓT hinvT hlab

end SymPlGH.Paper.Section14Record

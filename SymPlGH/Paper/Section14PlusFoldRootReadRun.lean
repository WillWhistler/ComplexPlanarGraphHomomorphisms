module

public import SymPlGH.Paper.Section14PlusDiscFamilyLabRoot
public import SymPlGH.Paper.Section14PlusTextDiscHrel

/-!
# The data of the root read through the keys of the disc with seams (proof of Lemma 14.36)

The data of the root (`PlusRootRead`) of the closed text `t` of the expansion of a record at the closed text `tD` of
the disc of its node `root` with seams, along the bridge read through the keys (`plusRunBridge'`), with the labels of
`tD` at the labels of `t` read through the keys (`keyRelabel`): `plusRootReadRun`. Its facts `PlusRootRead.LabFacts`
(`plusRootReadRun_labFacts`): `E1` of the bridge, and the labels from the pairs of the keys and the codes of the slots
`fill z` at the variables of `tD` with no key of `t`; with the chosen blocks of those codes (`keyFill`):
`plusRootReadRun_labFacts_keyFill`.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable
attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-! ## A disc at the position `[]` is the whole expression -/


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMat (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The readers are at most the labels. -/
local notation "𝐡𝐥𝐞" => plusReaders_le X (routeTyping X) (concExtra X)
/-- The record of a closed expression in the labelled frame. -/
local notation "𝐭𝐰" => twRecord (𝐓𝐃) (𝐥𝐰) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫))


/-- The keys of the expansion of a record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r
/-- The keys of the disc of the node `root` of the family with seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))

set_option maxHeartbeats 1000000 in
/-- **The data of the root read through the keys of the disc of the node `root` with seams**: the closed text of the
disc, the bridge read through the keys, and the labels read through the keys with the codes `fc` at the variables of
the disc with no key of the expansion. -/
def plusRootReadRun (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop)
    (fc : (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Fin tD.ps.length → Fin (textLabelCount 𝐓𝐃)) :
    PlusRootRead X r t where
  c := flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))
  tD := tD.toOn
  B := plusRunBridge' cands rotT rotD root t tD fill ok
  relabel := keyRelabel 𝐤𝐓 𝐤𝐃 fc

variable {words : List GroupWordNode}
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (𝐔).signature} → (t : ClosedTextOn X ws c) → PlusDiscKey X →
    t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))

set_option maxHeartbeats 4000000 in
/-- **The facts of the data of the root read through the keys**: `E1` of the bridge, the keyed pairs with the same kind
index or of corresponding readers, the codes `fc` of the slots `fill z`; and the facts of the key at the disc. -/
theorem plusRootReadRun_labFacts (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop)
    (fc : (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Fin tD.ps.length → Fin (textLabelCount 𝐓𝐃))
    (h1 : (plusRunBridge' cands rotT rotD root t tD fill ok).E1 words)
    (hpair : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨ ReaderPairOK t.hE tD.hE 𝐤𝐓 𝐤𝐃 v v')
    (hfc : ∀ (z : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusLab (runWs X Cp r) t.hE z = some ℓ → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none →
        (𝐂𝐋).kindBlocks (textLabelCode 𝐓𝐃)
          ((𝐓𝐋𝐔).liftKindAt 1 tD.E
            (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
            (fc ℓ v) =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v))
    (k : PlusDiscKey X) (hex : ∃ d : PlusDiscAtDataOn X r tD.toOn, d.Valid (plusHidOn X r tD.toOn) k)
    (hk : k.2.1 = []) (hω : k.2.2 = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock))
    (hread : ∀ (o : ℕ) (a : Fin (𝐔).letters),
      (o, CExpr.read a) ∈
        leavesFrom (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) 0 →
      plusSm X (routeTyping X) (concExtra X) a = false)
    (hsel : ∀ (o : ℕ) (ls : List (Fin (𝐔).letters)),
      (o, CExpr.select ls) ∈
        leavesFrom (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) 0 →
      ∀ a ∈ ls, plusSm X (routeTyping X) (concExtra X) a = false)
    (hlinked : ∀ (m : ℕ) (hm : m < (wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
        (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r))
        (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length),
      plusColourCoordsOn X r tD.toOn ((wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
        (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r))
        (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))))[m]) = false →
        (plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r)
          (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) m).isSome) :
    (plusRootReadRun X cands rotT rotD root t tD fill ok fc).LabFacts words k where
  e1 := h1
  rel := keyBridgeL_hrel fill ok fc hpair hfc words
  ex := hex
  key := hk
  station := hω
  read := hread
  sel := hsel
  linked := hlinked

set_option maxHeartbeats 4000000 in
/-- **The facts of the data of the root read through the keys with the chosen blocks** (`keyFill`) of codes `fc` with
blocks at the variables of the disc with no key of the expansion. -/
theorem plusRootReadRun_labFacts_keyFill (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (ok : plusTextTupleOf t.hE → Prop)
    (fc : (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Fin tD.ps.length → Fin (textLabelCount 𝐓𝐃))
    (s₀ : Fin 𝐝)
    (h1 : (plusRunBridge' cands rotT rotD root t tD (keyFill t.hE tD.hE fc s₀) ok).E1 words)
    (hpair : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨ ReaderPairOK t.hE tD.hE 𝐤𝐓 𝐤𝐃 v v')
    (hβ : ∀ (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) (v : Fin tD.ps.length),
      keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none →
      ((𝐂𝐋).kindBlocks (textLabelCode 𝐓𝐃)
        ((𝐓𝐋𝐔).liftKindAt 1 tD.E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
          (fc ℓ v)).isSome)
    (k : PlusDiscKey X) (hex : ∃ d : PlusDiscAtDataOn X r tD.toOn, d.Valid (plusHidOn X r tD.toOn) k)
    (hk : k.2.1 = []) (hω : k.2.2 = ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock))
    (hread : ∀ (o : ℕ) (a : Fin (𝐔).letters),
      (o, CExpr.read a) ∈
        leavesFrom (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) 0 →
      plusSm X (routeTyping X) (concExtra X) a = false)
    (hsel : ∀ (o : ℕ) (ls : List (Fin (𝐔).letters)),
      (o, CExpr.select ls) ∈
        leavesFrom (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) 0 →
      ∀ a ∈ ls, plusSm X (routeTyping X) (concExtra X) a = false)
    (hlinked : ∀ (m : ℕ) (hm : m < (wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
        (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r))
        (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program)))).length),
      plusColourCoordsOn X r tD.toOn ((wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
        (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r))
        (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))))[m]) = false →
        (plusChainAt X (routeTyping X) (concExtra X) (runWs X Cp r)
          (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) m).isSome) :
    (plusRootReadRun X cands rotT rotD root t tD (keyFill t.hE tD.hE fc s₀) ok fc).LabFacts words k :=
  plusRootReadRun_labFacts X cands rotT rotD root t tD _ ok fc h1 hpair (keyFill_decodes fc s₀ hβ) k hex
    hk hω hread hsel hlinked

end SymPlGH.Paper.Section14Record

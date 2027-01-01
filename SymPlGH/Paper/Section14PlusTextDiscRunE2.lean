module

public import SymPlGH.Paper.Section14PlusTextDiscKeysE2
public import SymPlGH.Paper.Section14PlusTextDiscLifts

/-!
# E2 for the bridge from the expansion of a record to the disc of its root (Lemma 14.36)

`plusRunBridge_e2`: **E2 for the bridge read through the keys of a record** (`plusRunBridge`), from E1, variables
with the same key of the same width, the permutations of the slots and of the codes at the keyed variables moving the
blocks and their codes together and fixing the code of `1`, the conditions on the slots at the positions of the disc
that read no position of the expansion, and the names forced by the run, determined by the blocks at the variables
with a key of the disc. `plusRunBridgeL_e2`: the same for the permutations of the lifts (`plusRunBridgeL`), where the
permutation of the codes is the identity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))

/-- The compressed expansion of the run. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)

set_option maxHeartbeats 1000000 in
/-- **E2 for the bridge from the expansion of a record to the disc of its root**, read through the keys: from E1,
variables with the same key of the same width, the permutations `perm` and `permC` moving the blocks and
their codes together and `permC` fixing the code of `1`, the conditions on the slots `fill z`, and the names forced by
the run. -/
theorem plusRunBridge_e2 (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (perm : Fin (plusTextArityOf tD.hE) → Equiv.Perm (Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))
    (permC : Fin tD.ps.length → Equiv.Perm (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (words : List GroupWordNode)
    (h1 : (plusRunBridge rotT rotD root t tD perm permC fill ok).E1 words)
    (hwidth : ∀ v v', keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
      plusVarWidth tD.hE v = plusVarWidth t.hE v')
    (hcompat : ∀ (v : Fin tD.ps.length) (v' : Fin t.ps.length) (hv : keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v')
      (c : Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
      (b : Fin (plusVarWidth t.hE v') → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth),
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        ((𝐓𝐋𝐔).liftKindAt 1 t.E (CExpr.selectOf (𝐗) (runWs X Cp r) t.hE v')).kindIndex c = some b →
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (𝐗) (runWs X Cp r) tD.hE v)).kindIndex (permC v c) =
          some (fun i => perm (finSigmaFinEquiv ⟨v, i⟩) (b (Fin.cast (hwidth v v' hv) i))))
    (hfill : ∀ (z : plusTextTupleOf t.hE)
      (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      PlusNames (runWs X Cp r) t.hE z cz → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (𝐗) (runWs X Cp r) tD.hE v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth
              (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) tD.E
              (CExpr.selectOf (𝐗) (runWs X Cp r) tD.hE)) (fill z) v))
    (hfix : ∀ v v', keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
      permC v (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) =
        textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1)
    (hdet : ∀ z z' : plusTextTupleOf t.hE, ok z → ok z' →
      (∀ (v : Fin tD.ps.length) (v' : Fin t.ps.length), keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
        ∀ i : Fin (plusVarWidth t.hE v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) →
      ∀ v' : Fin t.ps.length, (∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v ≠ some v') →
        ∀ i : Fin (plusVarWidth t.hE v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) :
    (plusRunBridge rotT rotD root t tD perm permC fill ok).E2 words :=
  PlusTextBridge.keyBridge_e2 (PlusTextBridge.invSupport_of_e1 _ h1)
    (PlusTextBridge.keyBridge_forced_of_named hwidth (fun z hz => ((h1.suppIff z).mp hz).2.1) hdet) hwidth hcompat
    hfill hfix

set_option maxHeartbeats 1000000 in
/-- **E2 for the bridge from the expansion of a record to the disc of its root with the permutations of the lifts**
(`plusRunBridgeL`): from E1, variables with the same key of the same width, the permutations of the slots moving the
blocks with their codes, the conditions on the slots `fill z`, and the names forced by the run. -/
theorem plusRunBridgeL_e2 (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop)
    (words : List GroupWordNode)
    (h1 : (plusRunBridgeL rotT rotD root t tD fill ok).E1 words)
    (hwidth : ∀ v v', keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
      plusVarWidth tD.hE v = plusVarWidth t.hE v')
    (hcompat : ∀ (v : Fin tD.ps.length) (v' : Fin t.ps.length) (hv : keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v')
      (c : Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
      (b : Fin (plusVarWidth t.hE v') → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth),
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        ((𝐓𝐋𝐔).liftKindAt 1 t.E (CExpr.selectOf (𝐗) (runWs X Cp r) t.hE v')).kindIndex c = some b →
      (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
        ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (𝐗) (runWs X Cp r) tD.hE v)).kindIndex c =
          some (fun i => keySlotPerm t.hE tD.hE
            (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
            (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) (finSigmaFinEquiv ⟨v, i⟩)
            (b (Fin.cast (hwidth v v' hv) i))))
    (hfill : ∀ (z : plusTextTupleOf t.hE)
      (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      PlusNames (runWs X Cp r) t.hE z cz → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (𝐗) (runWs X Cp r) tD.hE v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf ((𝐓𝐋𝐔).textWidth
              (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) tD.E
              (CExpr.selectOf (𝐗) (runWs X Cp r) tD.hE)) (fill z) v))
    (hdet : ∀ z z' : plusTextTupleOf t.hE, ok z → ok z' →
      (∀ (v : Fin tD.ps.length) (v' : Fin t.ps.length), keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v = some v' →
        ∀ i : Fin (plusVarWidth t.hE v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) →
      ∀ v' : Fin t.ps.length, (∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps)
        (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
        (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) v ≠ some v') →
        ∀ i : Fin (plusVarWidth t.hE v'), z (finSigmaFinEquiv ⟨v', i⟩) = z' (finSigmaFinEquiv ⟨v', i⟩)) :
    (plusRunBridgeL rotT rotD root t tD fill ok).E2 words :=
  plusRunBridge_e2 rotT rotD root t tD _ _ fill ok words h1 hwidth hcompat hfill (fun _ _ _ => rfl) hdet

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusTextDiscRootData
public import SymPlGH.Paper.Section14PlusRotFill

/-!
# The labels of the disc at the labels of the expansion (proof of Lemma 14.36)

Along the bridge read through the keys with the permutations of the lifts (`keyBridgeL`), the labels named by the
tuple of `D` at a tuple of `T` naming the labels `ℓ` are a function of `ℓ` (`keyRelabel`): at a keyed variable the
label of `T` read there (the permutation of the codes is the identity), at a variable of `D` with no key of `T` a code
`fc ℓ v` read from the slots `fill z` (`keyBridgeL_plusLab_relabel`). The slots of the chosen blocks (`keyFill`) decode
to any codes with blocks (`keyFill_decodes`), in particular to the code of `1` at the variables of list kind
(`keyFill_one_decodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

/-- The codes of the labels of the expansion. -/
local notation "𝐂𝐨" => Fin (textLabelCount (plusTDatum X R ex))

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}

/-! ## The labels of `D` as a function of the labels of `T` -/

/-- **The labels of `D` at the labels `ℓ` of `T`**: at a variable of `D` with the key of a variable of `T` the label of
`ℓ` there, at a variable of `D` with no key of `T` the code `fc ℓ v`. -/
def keyRelabel (keysT keysD : List PlusVarKey) (fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨)
    (ℓ : Fin psT.length → 𝐂𝐨) : Fin psD.length → 𝐂𝐨 :=
  fun v => match keyVarMap (psT := psT) keysT keysD v with
    | some v' => ℓ v'
    | none => fc ℓ v

theorem keyRelabel_of_some {fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨} {ℓ : Fin psT.length → 𝐂𝐨}
    {v : Fin psD.length} {v' : Fin psT.length} (hv : keyVarMap (psT := psT) keysT keysD v = some v') :
    keyRelabel (X := X) (R := R) (ex := ex) keysT keysD fc ℓ v = ℓ v' := by
  unfold keyRelabel
  rw [hv]

theorem keyRelabel_of_none {fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨} {ℓ : Fin psT.length → 𝐂𝐨}
    {v : Fin psD.length} (hv : keyVarMap (psT := psT) keysT keysD v = none) :
    keyRelabel (X := X) (R := R) (ex := ex) keysT keysD fc ℓ v = fc ℓ v := by
  unfold keyRelabel
  rw [hv]

set_option maxHeartbeats 1000000 in
/-- **The labels named by the tuple of `D` are the labels `keyRelabel ℓ`** at a tuple of `T` naming the labels `ℓ`,
when a keyed pair has the same kind index or is a pair of corresponding readers and the block of `fill z` at every
variable of `D` with no key of `T` decodes to the code `fc ℓ v`. -/
theorem keyBridgeL_plusLab_relabel (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨)
    (hpair : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v')
    (hfc : ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), plusLab wsT hT z = some ℓ →
      ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (fc ℓ v) =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hD) (fill z) v))
    {z : plusTextTupleOf hT} {ℓ : Fin psT.length → 𝐂𝐨} (hz : plusLab wsT hT z = some ℓ) :
    plusLab wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) = some (keyRelabel keysT keysD fc ℓ) := by
  have hn : PlusNames wsT hT z ℓ := (plusLab_eq_some_iff wsT hT z ℓ).mp hz
  refine (plusLab_eq_some_iff wsD hD _ _).mpr fun v => ?_
  cases hv : keyVarMap (psT := psT) keysT keysD v with
  | some v' =>
      rw [keyRelabel_of_some hv]
      have h1 := keyBridgeL_compat_pair hv (hpair v v' hv) (ℓ v') _ (hn v')
      refine h1.trans (congrArg some (funext fun i => ?_))
      exact (PlusTextBridge.keyBridge_tuple_blocks z hv (plusVarWidth_of_pair (hpair v v' hv)) i).symm
  | none =>
      rw [keyRelabel_of_none hv]
      exact (hfc z ℓ hz v hv).trans (congrArg some (funext fun i =>
        (PlusTextBridge.keyBridge_tuple_blocks_none z hv i).symm))

/-- **The field `hrel` of the support read at the root** for the bridge read through the keys. -/
theorem keyBridgeL_hrel (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨)
    (hpair : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v')
    (hfc : ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), plusLab wsT hT z = some ℓ →
      ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (fc ℓ v) =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hD) (fill z) v))
    (words : List GroupWordNode) :
    ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨),
      plusInv (le_refl _) (plusX X R ex) wsT hT words z → plusLab wsT hT z = some ℓ →
        plusLab wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) = some (keyRelabel keysT keysD fc ℓ) :=
  fun _ _ _ hz => keyBridgeL_plusLab_relabel fill ok fc hpair hfc hz

/-- **The slots `fill z` decode at the variables of `D` with no key of `T`** (the field `hfill` of E1 and E2) when they
decode to the codes `fc ℓ`. -/
theorem keyFill_hfill_of_fc (fill : plusTextTupleOf hT → plusTextTupleOf hD)
    (fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨)
    (hfc : ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), plusLab wsT hT z = some ℓ →
      ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (fc ℓ v) =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hD) (fill z) v)) :
    ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → 𝐂𝐨), PlusNames wsT hT z cz →
      ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hD) (fill z) v) :=
  fun z cz hn v hv => ⟨fc cz v, hfc z cz ((plusLab_eq_some_iff wsT hT z cz).mpr hn) v hv⟩

/-- **The labels are carried by the bridge read through the keys** (E2, the labels), when a keyed pair has the same
kind index or is a pair of corresponding readers and the slots `fill z` decode at the variables of `D` with no key of
`T`. -/
theorem keyBridgeL_labMaps (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (hpair : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v')
    (hfill : ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → 𝐂𝐨), PlusNames wsT hT z cz →
      ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        ∃ c, (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hD) (fill z) v)) :
    (keyBridgeL hT hD keysT keysD fill ok).LabMaps :=
  PlusTextBridge.keyBridge_lab (fun v v' hv => plusVarWidth_of_pair (hpair v v' hv))
    (fun v v' hv c b h => keyBridgeL_compat_pair hv (hpair v v' hv) c b h) hfill

/-! ## The slots of the chosen blocks -/

variable (hD) in
/-- The blocks of the codes at the variables of `D`. -/
def keyFillBlocks : (v : Fin psD.length) → 𝐂𝐨 → Option (Fin (plusVarWidth hD v) → Fin (plusTDatum X R ex).slotWidth) :=
  fun v c => (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
    ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex c

variable (hT hD) in
/-- **The slots of `D` at a tuple of `T` with the chosen blocks**: at every variable of `D` the block of the code
`fc ℓ v` for the labels `ℓ` named by the tuple, where the kind has one. -/
def keyFill (fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨) (s₀ : Fin (plusTDatum X R ex).slotWidth) :
    plusTextTupleOf hT → plusTextTupleOf hD :=
  fun z => chosenTuple (keyFillBlocks hD) (fun v => (plusLab wsT hT z).map fun ℓ => fc ℓ v) s₀

set_option maxHeartbeats 1000000 in
/-- **The chosen blocks decode to the codes `fc ℓ`** at the variables with no key of `T`, where those codes have
blocks. -/
theorem keyFill_decodes (fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨)
    (s₀ : Fin (plusTDatum X R ex).slotWidth)
    (hβ : ∀ (ℓ : Fin psT.length → 𝐂𝐨) (v : Fin psD.length), keyVarMap (psT := psT) keysT keysD v = none →
      ((𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
        ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (fc ℓ v)).isSome) :
    ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), plusLab wsT hT z = some ℓ →
      ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (fc ℓ v) =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hD) (keyFill hT hD fc s₀ z) v) := by
  intro z ℓ hz v hv
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hβ ℓ v hv)
  have hb' : keyFillBlocks hD v (fc ℓ v) = some b := hb
  have hc : ((plusLab wsT hT z).map fun ℓ => fc ℓ v) = some (fc ℓ v) := by rw [hz]; rfl
  refine hb.trans (congrArg some ?_)
  exact ((chosenBlock_of_some (keyFillBlocks hD) (fun v => (plusLab wsT hT z).map fun ℓ => fc ℓ v) s₀ hc hb').symm.trans
    (blocksOf_chosenTuple (keyFillBlocks hD) (fun v => (plusLab wsT hT z).map fun ℓ => fc ℓ v) s₀ v).symm)

/-- **The chosen blocks of the code of `1` decode to it** at the variables with no key of `T` of list kind. -/
theorem keyFill_one_decodes (s₀ : Fin (plusTDatum X R ex).slotWidth)
    (hperm : ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
      Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex = .perm) :
    ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), plusLab wsT hT z = some ℓ →
      ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex
            (textLabelCode (plusTDatum X R ex) 1) =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hD)
              (keyFill hT hD (fun _ _ => textLabelCode (plusTDatum X R ex) 1) s₀ z) v) :=
  keyFill_decodes (fun _ _ => textLabelCode (plusTDatum X R ex) 1) s₀ fun _ v hv =>
    kindBlocks_perm_one (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex) (textLabelCode (plusTDatum X R ex))
      (hperm v hv)

end Plus

section Run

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

/-- The keys of the expansion of a record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r
/-- The keys of the disc of the node `root` of the family with seams. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD root

set_option maxHeartbeats 1000000 in
/-- **The labels are carried by the bridge from the closed text of the expansion to the closed text of the disc of the
node `root` with seams** (E2, the labels), from the keyed pairs with the same kind index or of corresponding readers
and the slots `fill z` decoding at the variables of the disc with no key of the expansion. -/
theorem plusRunBridge'_labMaps (cands : Bool → List Letter)
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop)
    (hpair : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨ ReaderPairOK t.hE tD.hE 𝐤𝐓 𝐤𝐃 v v')
    (hfill : ∀ (z : plusTextTupleOf t.hE)
      (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
      PlusNames (runWs X Cp r) t.hE z cz → ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none →
        ∃ c, (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex c =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v)) :
    (plusRunBridge' cands rotT rotD root t tD fill ok).LabMaps :=
  keyBridgeL_labMaps fill ok hpair hfill

end Run

end SymPlGH.Paper.Section14Record

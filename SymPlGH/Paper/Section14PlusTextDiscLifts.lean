module

public import SymPlGH.Paper.Section14PlusPartialSim

/-!
# The bridge read through the keys at the lifts of the keyed variables (Lemma 14.36, with Lemma 14.55)

A keyed pair of readers of the two closed texts may sit at different lifts. The slot read at a gap of lift `l'` is
the slot read at a gap of lift `l` moved by the copy permutation of `l'⁻¹ l` (Lemma 14.55, (NR4), `names_N4`), and the
index of the slot is the same at both lifts. So:

* `keySlotPerm`: at a position of `D` in the block of a reader whose key is that of a reader of `T`, the copy
  permutation `plusTau` of the difference of the lifts of their nodes (`coordLift` at the root lift `1`), read on the
  global slots; the identity at the other positions;
* `keyCodePerm`: the codes of the keyed variables are not moved (the code of a reader is the index of its slot);
* `plusRunBridgeL`: the bridge from the closed text of the expansion to the closed text of the disc of the root read
  through the keys, with these permutations;
* `plusRunBridgeL_tuple_reader`: at a reader position read off `T`, the tuple of `D` is the slot of `T` moved by the
  copy permutation of the difference of the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations

attribute [local instance] Classical.propDecidable

section Bridge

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

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}

/-- **The permutation of the slots at a position of `D`**: in the block of a reader of `D` whose key is that of a
variable of `T`, the copy permutation of the difference of the lifts of their nodes at the root lift, read on the
global slots; the identity elsewhere. -/
def keySlotPerm (_hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (k : Fin (plusTextArityOf hD)) : Equiv.Perm (Fin (plusTDatum X R ex).slotWidth) :=
  match keyVarMap (psT := psT) keysT keysD (finSigmaFinEquiv.symm k).1 with
  | some v' =>
      if (Expr.coordCoupon ED (psD.get (finSigmaFinEquiv.symm k).1)).isNone then
        (Fintype.equivFin (Σ s, Fin ((plusTDatum X R ex).slots s))).permCongr
          (plusTau X R ex ((coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get (finSigmaFinEquiv.symm k).1))⁻¹ *
            coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v')))
      else 1
  | none => 1

/-- **The permutation of the codes of a keyed variable of `D`**: none (the code of a reader is the index of its slot,
which the lifts keep). -/
def keyCodePerm (psD : List ℕ) (_v : Fin psD.length) : Equiv.Perm (Fin (textLabelCount (plusTDatum X R ex))) := 1

/-- The bridge read through the keys with the permutations of the lifts of the keyed variables. -/
def keyBridgeL (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop) : PlusTextBridge hT hD :=
  keyBridge hT hD keysT keysD (keySlotPerm hT hD keysT keysD) (keyCodePerm (X := X) (R := R) (ex := ex) psD) fill ok

/-- **At a reader position read off `T`** the tuple of `D` is the slot of `T` moved by the copy permutation of the
difference of the lifts of the two nodes. -/
theorem keyBridgeL_tuple_reader (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop) (z : plusTextTupleOf hT)
    {k : Fin (plusTextArityOf hD)} {j : Fin (plusTextArityOf hT)}
    (hk : (keyBridgeL hT hD keysT keysD fill ok).ι k = some j) :
    (keyBridgeL hT hD keysT keysD fill ok).tuple z k = keySlotPerm hT hD keysT keysD k (z j) :=
  (keyBridgeL hT hD keysT keysD fill ok).tuple_of_some z hk

end Bridge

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

/-- **The bridge from the closed text of the expansion of a record to the closed text of the disc of its node `root`**
read through the keys, with the permutations of the lifts of the keyed variables (`keySlotPerm`, `keyCodePerm`). -/
def plusRunBridgeL (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop) : PlusTextBridge t.hE tD.hE :=
  keyBridgeL t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
    (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) fill ok

end Run

end SymPlGH.Paper.Section14Record

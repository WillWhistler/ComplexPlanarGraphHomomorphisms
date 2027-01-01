module

public import SymPlGH.Paper.Section14PlusKeyGraph
public import SymPlGH.Paper.Section14PlusKeyInnerHoles
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKinds

/-! # Reading the prescribed numbers of a front on another text -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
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

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth
/-- The completion of prescribed labels of the expansion. -/
local notation "𝐟𝐢𝐥𝐥" => SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex))
  (plusRD_readerCount_pos X R ex) (plusAct X R ex)

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}

variable {wsD : WordProgram} {cD : CExpr (plusRD X R ex).signature} {ED : Expr (plusRD X R ex).signature [] []}
  {psD : List ℕ} (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD))
local notation "𝒵𝐃" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) ED
  (CExpr.selectOf (plusX X R ex) wsD hD) j) → Fin (plusTDatum X R ex).slotWidth

/-- Each typed reader in the front uses the prescribed number at its coordinate.
Consequently the four-tuple graph laws for those prescriptions give the
decorations of the whole reader layer, at the lift of the front. -/
theorem plusDecOp_readsLabN_pull {S : CouponSignature (plusRD X R ex).letters}
    (hid : 𝒵𝐃 → ℕ → Fin (textLabelCount (plusTDatum X R ex))) (pull : 𝒵 → 𝒵𝐃)
    (hr : ∀ j, j < Expr.arity ED → ∀ a l, (𝐓𝐋𝐔).kindAt 1 ED j = .reader ((𝐓𝐋𝐔).lo l a) →
      CommOn4 (ReaderCodes4 (plusTDatum X R ex) op ((𝐓𝐋𝐔).lo l a))
        (fun z => (plusPresNum wsD hD hid (pull z) j a).val)
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words))
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (ls : List (Fin (plusRD X R ex).letters)) (fv : List ℕ)
    (hfv : FrontKinds (𝐓𝐋𝐔) ED 1 ρ ls fv) :
    PlusDecOp ws hE words op ρ (readsOn (S := S) ls)
      (fun z => readsLabN (𝐓𝐋𝐔) S (plusAct X R ex) ρ ls
        (numsAt (fun i a => plusPresNum wsD hD hid (pull z) i a) fv)) := by
  induction ls generalizing fv with
  | nil => exact fun _ _ => rfl
  | cons a w ih =>
    refine ⟨⟨fun _ _ => rfl, hr (fv.getD 0 0) hfv.1 a _ hfv.2.1⟩, ?_, fun _ _ => rfl⟩
    change PlusDecOp ws hE words op ρ (readsOn (S := S) w)
      (fun z => readsLabN (𝐓𝐋𝐔) S (plusAct X R ex) ρ w
        (fun k => numsAt (fun i b => plusPresNum wsD hD hid (pull z) i b) fv (k + 1)))
    simp only [numsAt_shift, List.drop_one]
    exact ih fv.tail hfv.2.2

end SymPlGH.Paper.Section14Record

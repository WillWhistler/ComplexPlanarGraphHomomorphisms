module

public import SymPlGH.Paper.Section14PlusLiftFacts

/-!
# The coupons and the lifts at the keyed local tensors of the closed texts of a record (proof of Lemma 14.36)

At the closed text of the expansion of a record and the closed text of the disc of its root node of the family with
seams, at every keyed pair whose variable of the disc carries a coupon `k`, the variable of the expansion carries `k`
too, and the two lifts at the root lift agree or `k` is natural at every lift (`coupon_lift_run`), under the hypotheses
of the values of the discs and the step at the detached trees. On the supports of the two texts the label of a coupon
natural at every lift is the list `1`, which gives the field `lift` of `KeyRootOK'` (`keyRoot_lift_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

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

local notation "𝐂𝐚𝐭" => concreteCat X
local notation "𝐊𝐢𝐭" => recordKit X Cp.tagPeriod
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
  (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐋𝐍" => RouteLiftNat (plusCore X (routeTyping X) (concExtra X)) (plusTD X (routeTyping X) (concExtra X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
  (plusTD_laws X (routeTyping X) (concExtra X)) (plusTwist X (routeTyping X) (concExtra X))
local notation "𝐥𝐓" => (concreteCat X).stdLegS r.program (Record.fwdOut (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r)
local notation "𝐥𝐃" => Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
  (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐞𝐓" => fun j => ((concreteCat X).plusFrom r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD j none
local notation "𝐞𝐊" => fun j => (textKeysFrom (concreteCat X) r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
  (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) 0 [] r.exprs).getD j []
local notation "𝐩𝐃" => Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) cands r
local notation "𝐞𝐃" => fun j => (discKeysFrom (concreteCat X) r.program 𝐥𝐃 (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) 𝐫𝐃 (Record.partsEnv' (concreteCat X) (recordKit X Cp.tagPeriod) cands r) 0 []
    r.exprs).getD j ⟨[], [], []⟩

set_option maxHeartbeats 8000000 in
/-- **The coupons and the lifts at the keyed local tensors of the closed texts of a record**: at a keyed pair whose
variable of the disc carries the coupon `k`, the variable of the expansion carries `k`, and the lifts of the two at the
root lift agree or `k` is natural at every lift, under the hypotheses of the values of the discs, where the wires of the
seams exist, with the step at the detached trees. -/
theorem coupon_lift_run (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) (hrootN : root = r.rootNode)
    (hB : r.ExprsBackward) (hNT : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps (concreteCat X) dimE (recordKit X Cp.tagPeriod) wk m 𝐥𝐃 r)
    (hnc : NoColourLegs (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (hrot : RotLaws (concreteCat X) dimE (recordKit X Cp.tagPeriod))
    (hS : SeamWiresExist (concreteCat X) r.program cands)
    (hdet : ∀ u t w, r.exprs[u]? = some (.detached t w) →
      LiftParts 𝐂𝐚𝐭 r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False) 𝐋𝐍
        ((𝐞𝐓) u) ((𝐞𝐊) u) (𝐩𝐃 u) ((𝐞𝐃) u)) :
    ∀ (v : Fin tD.ps.length) (v' : Fin t.ps.length) (k : Fin (plusRD X (routeTyping X) (concExtra X)).signature.coupons),
      keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' → Expr.coordCoupon tD.E (tD.ps.get v) = some k →
        Expr.coordCoupon t.E (t.ps.get v') = some k ∧
          (coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v) = coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v') ∨ (𝐋𝐍) k) :=
  coupon_lift_instance cands root t tD hroot hrootN hB hNT H
    (fun j => wordsOK_all 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands (𝐓𝐋𝐔).σ H hnc hrot hS j)
    (fun u f hu _ => discKeys_below 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands hB u f hu)
    (fun p => cupBlocks_listed 𝐂𝐚𝐭 r.program (fun ps => H.pieces.pws ps) p _)
    (fun j da h => tgtsListed_partsEnv' 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands H hnc hrot hS j da h)
    (fun j x hx => noRot_textKeys 𝐂𝐚𝐭 𝐊𝐢𝐭 r 𝐥𝐓 j x hx)
    (fun j Δ h m s m₀ hk => noOcc_trans_discKeys 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands j Δ h m j s m₀ hk)
    hdet

set_option maxHeartbeats 8000000 in
/-- **The field `lift` of `KeyRootOK'` at the closed texts of a record**: at a keyed pair sitting at a coupon of the
disc, the two lifts agree, or the label there is the list `1` on the supports of the two texts. -/
theorem keyRoot_lift_run (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) (hrootN : root = r.rootNode)
    (hB : r.ExprsBackward) (hNT : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps (concreteCat X) dimE (recordKit X Cp.tagPeriod) wk m 𝐥𝐃 r)
    (hnc : NoColourLegs (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (hrot : RotLaws (concreteCat X) dimE (recordKit X Cp.tagPeriod))
    (hS : SeamWiresExist (concreteCat X) r.program cands)
    (hdet : ∀ u t w, r.exprs[u]? = some (.detached t w) →
      LiftParts 𝐂𝐚𝐭 r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False) 𝐋𝐍
        ((𝐞𝐓) u) ((𝐞𝐊) u) (𝐩𝐃 u) ((𝐞𝐃) u)) :
    ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' → (Expr.coordCoupon tD.E (tD.ps.get v)).isSome →
      coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v) = coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v') ∨
        ((∀ (z : plusTextTupleOf t.hE)
            (cz : Fin t.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
            plusLiftedTable (runWs X Cp r) t.hE z ≠ 0 → PlusNames (runWs X Cp r) t.hE z cz →
              cz v' = textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1) ∧
          (∀ (y : plusTextTupleOf tD.hE)
            (cz' : Fin tD.ps.length → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))),
            plusLiftedTable (runWs X Cp r) tD.hE y ≠ 0 → PlusNames (runWs X Cp r) tD.hE y cz' →
              cz' v = textLabelCode (plusTDatum X (routeTyping X) (concExtra X)) 1)) := by
  intro v v' hv hc
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨hkT, hl | hn⟩ := coupon_lift_run cands root t tD hroot hrootN hB hNT H hnc hrot hS hdet v v' k hv hk
  · exact Or.inl hl
  · exact Or.inr ⟨fun z cz hz hn' => plusNames_eq_one_of_liftNat t.hE z cz hz hn' v' hkT hn,
      fun y cz' hy hn' => plusNames_eq_one_of_liftNat tD.hE y cz' hy hn' v hk hn⟩

end SymPlGH.Paper.Section14Record

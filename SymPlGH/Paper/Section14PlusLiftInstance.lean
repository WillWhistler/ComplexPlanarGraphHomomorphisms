module

public import SymPlGH.Paper.Section14PlusLiftRootLift
public import SymPlGH.Paper.Section14PlusRootSimFacts
public import SymPlGH.Paper.Section14PlusRootSimRotKeys
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts

/-!
# The coupons and the lifts at the keyed local tensors of the closed texts of a record (proof of Lemma 14.36)

At the closed text of the expansion of a record and the closed text of the disc of its root node of the family with
seams, at every keyed pair whose variable of the disc carries a coupon `k`, the variable of the expansion carries `k`
too, and the two lifts at the root lift agree or `k` is natural at every lift (`coupon_lift_instance`); this is a fact
about the keys and the positions only.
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
root lift agree or `k` is natural at every lift, under the facts of the family at its nodes. -/
theorem coupon_lift_instance (cands : Bool → List Letter) {r : Record} (root : ℕ) (t : PlusClosedText X Cp r)
    (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root) (hrootN : root = r.rootNode)
    (hB : r.ExprsBackward) (hNT : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps (concreteCat X) dimE (recordKit X Cp.tagPeriod) wk m 𝐥𝐃 r)
    (hwords : ∀ j, WordsOK 𝐂𝐚𝐭 r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ ((𝐞𝐓) j) (𝐩𝐃 j))
    (hKD : ∀ u f, u < f → (r.below f u).Nodup → ∀ key ∈ ((𝐞𝐃) u).all, key.node ∈ r.below f u)
    (hblocks : ∀ p, ∀ Xw ∈ cupBlocks 𝐂𝐚𝐭 r.program p (Record.gapPlan 𝐂𝐚𝐭 𝐊𝐢𝐭 r),
      𝐂𝐚𝐭.Listed Xw ∧ 𝐂𝐚𝐭.Listed (WordNode.dualWord Xw))
    (hTL : ∀ j da, (𝐩𝐃 j).disc = some da → TgtsListed 𝐂𝐚𝐭 (Disc.term (plusKinds 𝐂𝐚𝐭 r.program) da))
    (hTrot : ∀ j x, (𝐞𝐓) j = some x → ∀ key ∈ (𝐞𝐊) j, ∀ a b c, key ≠ .rot a b c)
    (hDtrans : ∀ j Δ, (𝐩𝐃 j).disc = some Δ → ∀ (m : ℕ) (s : Bool) (m₀ : ℕ),
      ((𝐞𝐃) j).disc[m]? = some (.trans j s m₀) →
        (CExpr.cocc (flatten 𝐂𝐚𝐭 r.program (Disc.term (plusKinds 𝐂𝐚𝐭 r.program) Δ)))[m]? ≠ some true)
    (hdet : ∀ u t w, r.exprs[u]? = some (.detached t w) →
      LiftParts 𝐂𝐚𝐭 r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False) 𝐋𝐍
        ((𝐞𝐓) u) ((𝐞𝐊) u) (𝐩𝐃 u) ((𝐞𝐃) u)) :
    ∀ (v : Fin tD.ps.length) (v' : Fin t.ps.length) (k : Fin (plusRD X (routeTyping X) (concExtra X)).signature.coupons),
      keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' → Expr.coordCoupon tD.E (tD.ps.get v) = some k →
        Expr.coordCoupon t.E (t.ps.get v') = some k ∧
          (coordLift (𝐓𝐋𝐔).σ 1 tD.E (tD.ps.get v) = coordLift (𝐓𝐋𝐔).σ 1 t.E (t.ps.get v') ∨ (𝐋𝐍) k) := by
  intro v v' k hv hk
  have hroot' : tD.IsRoot' cands r.rootNode := hrootN ▸ hroot
  have hrotT := rotTextKeys_count (Cat := 𝐂𝐚𝐭) (ws := r.program) (K := 𝐊𝐢𝐭) (leg := 𝐥𝐓) (legs := r.exprLegs 𝐊𝐢𝐭)
  have hrotD := rotDiscKeysS_ok' 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands
  have hcount := partsCount_from 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands 𝐥𝐓 (plusX X (routeTyping X) (concExtra X)) _ _ hrotT hrotD
  have hL := liftParts_below 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False) 𝐋𝐍 hB
    (fun i e he hne j o a => runLeg_eq_discLeg_of_ne he hne j o a) hwords hcount hKD (fun ps => H.pieces.pws ps)
    (fun a => plusWord_hmate X (routeTyping X) (concExtra X) a) hblocks hTL hTrot hDtrans hdet
  -- the expansion at the root node
  cases hox : (𝐞𝐓) r.rootNode with
  | none =>
      have hc : runText X Cp r = .identity ((concreteCat X).emptyAddr r.program, false) := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [show ((PlusCatalogue.plusFrom (concreteCat X) r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none) = none from hox]
        rfl
      have h0 : t.ps.length = 0 := by
        rw [plusVarCount_expandVars _ _ _ t.hE, hc]; rfl
      exact absurd v'.isLt (by omega)
  | some x =>
      have hu : r.rootNode < r.exprs.length := by
        by_contra hn
        have : (𝐞𝐓) r.rootNode = none := List.getD_eq_default _ _ (by rw [plusFrom_length]; simp; omega)
        rw [hox] at this; cases this
      have hLP := hL r.rootNode (r.exprs.length + 1) (by omega) hNT
      have hR := hLP.1 x tD.Δ hox hroot'
      have hx : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program) x =
          some (⟨[], [], t.E⟩, t.ps) := by
        have h := t.hE
        simp only [runText, runWs, Record.plusWith, Record.plusWithG] at h
        rw [show ((PlusCatalogue.plusFrom (concreteCat X) r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none) = some x from hox] at h
        exact h
      have hcT := (hcount r.rootNode).1 x hox
      have hlT : t.ps.length = (𝐤𝐓).length := by
        rw [plusVarCount_expandVars _ _ _ hx]; exact hcT
      unfold keyVarMap at hv
      cases hkv : (𝐤𝐃)[v.val]? with
      | none => rw [hkv] at hv; cases hv
      | some key =>
          rw [hkv] at hv
          simp only at hv
          split_ifs at hv with hlt
          obtain rfl := Option.some.inj hv
          have hkT : (𝐤𝐓)[(𝐤𝐓).idxOf key]? = some key := by
            rw [List.getElem?_eq_getElem (by omega)]
            exact congrArg some (List.getElem_idxOf (by omega))
          have hkv' : (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r 𝐫𝐃 r.rootNode)[v.val]? =
              some key := by rw [← hrootN]; exact hkv
          exact coupon_of_ctxLiftRel hx tD.hE hR v ⟨_, hlt⟩ key hkv' hkT k hk

end SymPlGH.Paper.Section14Record

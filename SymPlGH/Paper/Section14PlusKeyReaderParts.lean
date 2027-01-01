module

public import SymPlGH.Paper.Section14PlusKeyReaderCtx
public import SymPlGH.Paper.Section14PlusRootVar4
public import SymPlGH.Paper.Section14PlusLiftInstance
public import SymPlGH.Paper.Section14PlusReadLiftNodes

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

local notation "𝐬𝐥" => Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
variable {op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥}

set_option maxHeartbeats 3000000 in
/-- The final reader premise at a closed text only uses the root instance of the context induction. -/
theorem keyReaderCopy4_of_readParts (cands : Bool → List Letter) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hroot : tD.IsRoot' cands root)
    (hrootN : root = r.rootNode)
    (hread : ReadParts 𝐂𝐚𝐭 r.program (plusX X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).σ (fun _ => False)
      ((𝐞𝐓) r.rootNode) ((𝐞𝐊) r.rootNode) (𝐩𝐃 r.rootNode) ((𝐞𝐃) r.rootNode)) :
    KeyReaderCopy4 t.hE tD.hE 𝐤𝐓 𝐤𝐃 op := by
  subst root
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
      intro v v'
      exact absurd v'.isLt (by omega)
  | some x =>
      have hrotT := rotTextKeys_count (Cat := 𝐂𝐚𝐭) (ws := r.program) (K := 𝐊𝐢𝐭) (leg := 𝐥𝐓) (legs := r.exprLegs 𝐊𝐢𝐭)
      have hrotD := rotDiscKeysS_ok' 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands
      have hcount := partsCount_from 𝐂𝐚𝐭 𝐊𝐢𝐭 r cands 𝐥𝐓 (plusX X (routeTyping X) (concExtra X)) _ _ hrotT hrotD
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
      apply keyReaderCopy4_of_ctx t.hE tD.hE hlT
      have he : runText X Cp r = x := by
        show ((PlusCatalogue.plusFrom (concreteCat X) r.program _ (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none).getD _ = _
        rw [show ((PlusCatalogue.plusFrom (concreteCat X) r.program 𝐥𝐓 (recordKit X Cp.tagPeriod)
          (r.exprLegs (recordKit X Cp.tagPeriod)) 0 [] r.exprs).getD r.rootNode none) = some x from hox]
        rfl
      rw [he]
      exact hread.1 x tD.Δ hox hroot

end SymPlGH.Paper.Section14Record

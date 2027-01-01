module
public import SymPlGH.Paper.Section14PlusGateRoot

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable
variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝐊" r₀:max => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐏𝐃" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)

theorem plusCross_gate_untwisted {r : Record} {ws : WordProgram}
    {port Y : Word} {chi : Term Letter (Section14Composite.Piece (𝐏𝐃))}
    (hshape : PlusCrossChiShape (𝐂) r.program port chi Y)
    {wP wP' Lw Rd Cw up : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature wP wP'}
    {cupE : Expr (𝐔).signature [] Cw}
    {chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)}
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (hP : CExpr.expandVars (𝐗) ws ((𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program port)) =
      some (⟨_, _, eP⟩, []))
    (hC : CExpr.expandVars (𝐗) ws ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Y)) =
      some (⟨_, _, cupE⟩, []))
    (hχ : ∃ pχ, CExpr.expandVars (𝐗) ws (flatten (𝐂) r.program chi) = some (⟨_, _, chiE⟩, pχ))
    (Q : ℕ → Bool) :
    Expr.Untwisted (𝐓𝐋𝐔).σ (wrapYGate (cbPartP X Q eP) (cbPartC X Q eP cupE) (idsE Rd)
      (cbPartX X Q eP cupE chiE) h₁) := by
  obtain ⟨pχ, hx⟩ := hχ
  have hp := plusX_expandVars_untwisted X (routeTyping X) (concExtra X) ws
    ((𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program port))
    (gate_forced_ids (𝐂) r.program (Section14Composite.leafPorts (𝐂) r.program port))
    (u := wP) (v := wP') (e := eP) (ps := []) hP
  have hc := plusX_expandVars_untwisted X (routeTyping X) (concExtra X) ws
    ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Y))
    (gate_forced_cups (𝐂) r.program (Section14Composite.leafPorts (𝐂) r.program Y))
    (u := []) (v := Cw) (e := cupE) (ps := []) hC
  have hx' := plusX_expandVars_untwisted X (routeTyping X) (concExtra X) ws
    (flatten (𝐂) r.program chi) (gate_forced_chi (𝐂) r.program hshape)
    (u := wP' ++ Lw) (v := Lw ++ up) (e := chiE) (ps := pχ) hx
  exact wrapGate_untwisted_map (𝐓𝐋𝐔) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx eP cupE chiE h₁ hp hc hx'
    (fun i => Q (i + 2)) (fun i => Q (i + (2 + Expr.arity eP))) (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE)))

end SymPlGH.Paper.Section14Record

module
public import SymPlGH.Paper.Section14PlusGateForced
public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyOn
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTop

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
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

theorem plusCross_wrapGateOne {r : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (hws : ws = (𝐂).plusProgram r.program)
    {hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)} (z : t.Tuple)
    {p : List Step} {port Y : Word} {chi : Term Letter (Section14Composite.Piece (𝐏𝐃))}
    {da : Disc Letter (Section14Composite.Piece (𝐏𝐃))}
    (hp : compressedSub c p = some (flatten (𝐂) r.program ((Disc.wrap port Y chi da).term (𝐊 r))))
    (hshape : PlusCrossChiShape (𝐂) r.program port chi Y)
    {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature wP wP'}
    {cupE : Expr (𝐔).signature [] Cw} {IL : Expr (𝐔).signature Lw Lw} {IR : Expr (𝐔).signature Rd Rd}
    {chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)} {ed : Expr (𝐔).signature up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE IL IR chiE ed h₁)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : Equiv.Perm 𝐕}
    (ha : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE IL IR chiE ed h₁) lab 1 t.E (plusRootLab ws t.hE hid) p W o ρ) :
    WrapGateOne (lab z) := by
  subst hws
  let iP := (𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program port)
  let cups := (𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Y)
  let Yd := dualStr (𝐊 r) Y
  let idR := (𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program Yd)
  let idL := (𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program Y)
  let b := flatten (𝐂) r.program (da.term (𝐊 r))
  change compressedSub c p = some (.comp (.tensor iP cups)
    (.comp (.tensor (flatten (𝐂) r.program chi) idR) (.tensor idL (.tensor b idR)))) at hp
  exact wrapGateOne_of_forced (P := 𝐏𝐃) (𝐓𝐋𝐔).σ (textLabelCode (𝐓𝐃))
    (plusRD_readerCount_pos X (routeTyping X) (concExtra X)) (𝐚𝐜𝐭) (𝐗) ((𝐂).plusProgram r.program)
    (plusAct_unit X (routeTyping X) (concExtra X)) z _ 0 (plusRootPres _ t.hE hid z) t.hE hp rfl
    (plusRootLab_topData hid z)
    ⟨gate_forced_ids _ _ _, gate_forced_cups _ _ _⟩ ⟨gate_forced_chi _ _ hshape, gate_forced_ids _ _ _⟩ ha

theorem plusCrossLabM_gateOne {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (Q : ℕ → Bool)
    (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁))
    (h : WrapGateOne μ) : WrapGateOne (plusCrossLabM X Q eP cupE chiE ed h₁ μ) := by
  unfold plusCrossLabM
  apply WrapGateOne.map
  · apply WrapGateOne.map
    · exact h
    · exact labOne_dropLab _ _
    · exact labOne_dropLab _ _
    · exact labOne_dropLab _ _
    · exact fun _ hi => hi
  · exact labOne_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
  · exact labOne_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
  · exact labOne_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _
  · exact labOne_idsLabCast (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _

end SymPlGH.Paper.Section14Record

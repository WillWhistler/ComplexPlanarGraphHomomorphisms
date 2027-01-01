module
public import SymPlGH.Paper.Section14PlusGateRoot
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveAtOn
public import SymPlGH.Paper.Section14PlusWrapPosition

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

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
open EvenProg (yseg)

/-- The two top slots used in the crossing-key calculation. The labels are the
actual restriction of the root completion, followed by the chosen reader drop
and mirror map. The compressed text and the flattened disc need only agree on
the closed expansion and the positions of its variables. -/
theorem plusKey_cross_top_slots_on {r : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X} {hid : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)}
    (hws : ws = (𝐂).plusProgram r.program)
    {Δ : Disc Letter (Section14Composite.Piece (𝐏𝐃))}
    {leaf : Disc Letter (Section14Composite.Piece (𝐏𝐃)) → Bool}
    (hv : Δ.Valid (𝐊 r))
    (hR : CExpr.expandVars (𝐗) ws (flatten (𝐂) r.program (Δ.term (𝐊 r))) = some (⟨[], [], t.E⟩, t.ps))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r (Δ.term (𝐊 r)))))
    {port Y : Word} {chi : Term Letter (Section14Composite.Piece (𝐏𝐃))}
    {da : Disc Letter (Section14Composite.Piece (𝐏𝐃))}
    (hk : k.1 = .wrap port Y chi da)
    (hshape : PlusCrossChiShape (𝐂) r.program port chi Y)
    {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature wP wP'}
    {cupE : Expr (𝐔).signature [] Cw}
    {chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)} {ed : Expr (𝐔).signature up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : Equiv.Perm 𝐕}
    (ha : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)
      lab 1 t.E (plusRootLab ws t.hE hid) k.2.1 W o ρ)
    (z : t.Tuple) (Q : ℕ → Bool) :
    let μ := plusCrossLabM X Q eP cupE chiE ed h₁ (lab z)
    Expr.top (Expr.tensor (cbPartP X Q eP) (cbPartC X Q eP cupE)) μ.2.1 = 1 ∧
    Expr.top (cbPartX X Q eP cupE chiE) (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 = 1 := by
  subst hws
  let root := flatten (𝐂) r.program (Δ.term (𝐊 r))
  have hs := (Disc.family_sub (𝐊 r) Δ hv _ (mem_family_of_mem_plusDiscList hmem)).1
  change (Δ.term (𝐊 r)).sub k.2.1 = some (k.1.term (𝐊 r)) at hs
  rw [hk] at hs
  have hp := compressedSub_flatten (Cat := 𝐂) (ws := r.program) hs
  let iP := (𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program port)
  let cups := (𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Y)
  let Yd := dualStr (𝐊 r) Y
  let idR := (𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program Yd)
  let idL := (𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program Y)
  let b := flatten (𝐂) r.program (da.term (𝐊 r))
  change compressedSub root k.2.1 = some (.comp (.tensor iP cups)
    (.comp (.tensor (flatten (𝐂) r.program chi) idR) (.tensor idL (.tensor b idR)))) at hp
  have hn : nVars c = nVars root :=
    (CExpr.length_varKinds (𝐗) _ _ t.hE).trans (CExpr.length_varKinds (𝐗) _ _ hR).symm
  have hy := plusRootLab_topData (hE := t.hE) hid z
  unfold yseg at hy
  rw [hn] at hy
  have hg := wrapGateOne_of_forced (P := 𝐏𝐃) (𝐓𝐋𝐔).σ (textLabelCode (𝐓𝐃))
    (plusRD_readerCount_pos X (routeTyping X) (concExtra X)) (𝐚𝐜𝐭) (𝐗) ((𝐂).plusProgram r.program)
    (plusAct_unit X (routeTyping X) (concExtra X)) z _ 0 (plusRootPres _ t.hE hid z) hR hp rfl hy
    ⟨gate_forced_ids _ _ _, gate_forced_cups _ _ _⟩ ⟨gate_forced_chi _ _ hshape, gate_forced_ids _ _ _⟩ ha
  have hm := plusCrossLabM_gateOne X Q eP cupE chiE ed h₁ (lab z) hg
  exact ⟨hm.1.top, LabOne.top hm.2.2.1⟩


end SymPlGH.Paper.Section14Record

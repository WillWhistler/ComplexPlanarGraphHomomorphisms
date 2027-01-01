module

public import SymPlGH.Paper.Section14PlusRotFacDefs
public import SymPlGH.Paper.Section14PlusRotSlotsG
public import SymPlGH.Paper.Section14PlusRotDiag
public import SymPlGH.Paper.Section14PlusRotVals

/-! # Slots on the rotation band from the gate and its cup readers -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)

open SymPlGH.Complexity.TM2ThreadedListFold
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The read cups of the letters with mirrors. -/
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
variable
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))

local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐒𝐃" => fun Xs ed ρ tRr μ => bandStageData (laws := 𝐥𝐰)
  (mat := 𝐦𝐌) (A := 𝐀) (𝐓𝐋𝐔) (𝐚𝐜𝐭) (𝐫𝐝) (𝐑𝐂) ((𝐔).toMirrors ed) Xs ρ tRr (plusBandLab Xs ed μ)
local notation "𝐋𝐰" Y => bandLeftW (𝐥𝐨) Y
local notation "𝐑𝐝" Y => bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Y
local notation "𝐘𝐍" Y => wrapYE (Expr.id (S := (𝐔).signature) []) (bandCupE (𝐫𝐜) Y) (idsE (𝐋𝐰 Y)) (idsE (𝐑𝐝 Y))
local notation "𝐄" => dropReads (fun i => (𝐜𝐪 r₀)
  (i + cbOffD X (Rd := 𝐑𝐝 Xs) (Expr.id []) (bandCupE (𝐫𝐜) Xs) chiE + o)) ed
local notation "𝐭𝐋" => frontOfNums (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z)
local notation "𝐭𝐗" => frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))
local notation "𝐭𝐑" => frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
  (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))

open SymPlGH.Paper.StepsDiscs.GateValue

set_option maxHeartbeats 9000000 in
theorem plusRotNil_slotsAux {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hpair : PlusPairings (concreteCat X) r₀.program Δ)
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hone : PlusOneStart X ws c) (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {q' : ℕ × Bool} {da : 𝐃} {Xs : List Letter}
    (hk : k.1 = .wrap [] Xs (rotChi (concreteCat X) r₀.program none none q') da)
    (hYp : (concreteCat X).pws r₀.program [q'] = Xs)
    (hq : GateChiBound (concreteCat X) r₀.program (rotChi (concreteCat X) r₀.program none none q'))
    (hfr : ∀ (k' : PlusDiscKey X) (z' : t.Tuple), frZ r₀ t k' z' =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k'.2.1) z')
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z) :
  ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
    (chiE : Expr (𝐔).signature ([] ++ (𝐋𝐰 Xs)) ((𝐋𝐰 Xs) ++ []))
    (h₁ : ([] ++ (𝐋𝐰 Xs)) ++ (𝐑𝐝 Xs) = [] ++ bandCupW (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Xs)
    (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) ((𝐘𝐍 Xs) chiE ed h₁)) (W : List (Fin (𝐔).letters)) (o : ℕ),
    CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
        (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
    Expr.IdOnly chiE →
    (∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (rotChi (concreteCat X) r₀.program none none q')) =
        some (⟨_,_,chiE⟩,pχ)) →
    DiscAt (𝐓𝐋𝐔).σ ((𝐘𝐍 Xs) chiE ed h₁) lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o
        (leftLift (𝐓𝐋𝐔).σ W 1) →
    ∀ μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs (𝐄))),
      (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) k.2.2.1
        ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs (𝐄))) μ →
      plusBandInner Xs (𝐄) μ = wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o))
        (Expr.id []) (bandCupE (𝐫𝐜) Xs) chiE ed h₁ (lab z)) →
      HEq (plusBandLab Xs (𝐄) μ).2.1.2.2 ((𝐔).labelsToMirrors (bandCupE (𝐫𝐜) Xs) (lab z).2.1.2.2) →
      BandCupsTop (plusBandRC X (routeTyping X) (concExtra X)) Xs (plusBandLab Xs (𝐄) μ).2.1.2.2 →
      PlusBandSlots X (routeTyping X) (concExtra X) ((𝐔).toMirrors (𝐄)) Xs k.2.2.1 (frZ r₀ t k z)
        (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m))) k.2.2.2
        (plusBandLab Xs (𝐄) μ) := by
  intro vd ed pd chiE h₁ lab W o hD _ hχ hdisc μ _ hinner hcups htop
  have hdiag := plusRotNil_slotDiag X frZ t hws h hv hfront hd hpair hc hmem hfold hone hlink hk hYp hq hfr
    hdom vd ed pd chiE h₁ lab W o hD hχ hdisc μ hinner
  have hvals := plusRotNil_cupVals X frZ t hws h hv hfront hd hpair hc hmem hfold hone hlink hk hfr hdom
    ed pd chiE h₁ lab W o hD hdisc (plusBandLab Xs (𝐄) μ).2.1.2.2 hcups
  have hlines : ∀ y ∈ Xs, ∀ l, (𝐌).isLine ((𝐓𝐋𝐔).lo l (𝐥𝐨 (dualLetter y))) := by
    subst hws hc
    obtain ⟨-, hofront⟩ := plusKey_discAt_lift_front_on X rfl (plusHidOn X r₀ t) h hv hd t.hE hmem hfold hdisc
    intro y hy l
    exact plusLifted_isLine_old X (routeTyping X) (concExtra X) l _
      (hofront _ (List.mem_append_right _ (List.mem_append_right _ (by
        rw [bandRightW_eq_reverse, List.mem_reverse]
        exact List.mem_map_of_mem (f := fun x => 𝐥𝐨 (dualLetter x)) hy))))
  exact plusBandSlots_of_gateSlotDiag X (routeTyping X) (concExtra X) _ Xs _ _ _ _ _
    (plusBandChain_of_lines X (routeTyping X) (concExtra X) Xs _ _ _ hlines) htop hdiag hvals


end SymPlGH.Paper.Section14Record

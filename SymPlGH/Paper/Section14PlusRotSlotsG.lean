module

public import SymPlGH.Paper.Section14PlusWrapCrossFacSlots
public import SymPlGH.Paper.Section14PlusBandFacMatch
public import SymPlGH.Paper.Section14PlusWrapRotNilVal

/-! # The two ends of a letter after deleting the two identity sides -/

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

attribute [local irreducible] routeKeyData plusCore plusTD

set_option maxHeartbeats 9000000 in
theorem plusRotNil_slotDiag {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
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
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z)
    (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ)
    (chiE : Expr (𝐔).signature ([] ++ (𝐋𝐰 Xs)) ((𝐋𝐰 Xs) ++ []))
    (h₁ : ([] ++ (𝐋𝐰 Xs)) ++ (𝐑𝐝 Xs) = [] ++ bandCupW (𝐥𝐨) (fun x => 𝐥𝐨 (dualLetter x)) Xs)
    (lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) ((𝐘𝐍 Xs) chiE ed h₁)) (W : List (Fin (𝐔).letters)) (o : ℕ)
    (hD : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
        (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (hχ : ∃ pχ, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (rotChi (concreteCat X) r₀.program none none q')) =
        some (⟨_,_,chiE⟩,pχ))
    (hdisc : DiscAt (𝐓𝐋𝐔).σ ((𝐘𝐍 Xs) chiE ed h₁) lab 1 t.E (plusRootLab ws t.hE (plusHidOn X r₀ t)) k.2.1 W o
        (leftLift (𝐓𝐋𝐔).σ W 1)) :
    ∀ (μ : Expr.Labels 𝐏 (𝐫𝐝) ((𝐔).toMirrors (plusBandX X (routeTyping X) (concExtra X) Xs (𝐄)))),
      plusBandInner Xs (𝐄) μ = wrapYInner (plusCrossLabM X (fun i => (𝐜𝐪 r₀) (i + o))
        (Expr.id []) (bandCupE (𝐫𝐜) Xs) chiE ed h₁ (lab z)) →
     GateSlotDiag (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
       (Expr.top ((𝐔).toMirrors (𝐄)) (plusBandInner Xs (𝐄) μ)) vd
       (frontOfNums (Xs.map (𝐥𝐨)) (frZ r₀ t k z)) (𝐭𝐑) k.2.2.1 := by
  intro μ hinner
  rw [hinner]
  have hs : PlusCrossChiShape (concreteCat X) r₀.program []
      (rotChi (concreteCat X) r₀.program none none q') Xs := Or.inr ⟨none, none, q', rfl, rfl, hYp⟩
  have hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    apply hfold
    rw [hk]
    exact List.mem_append_left _ ha
  have hfrz := hfr k z
  subst hws hc
  have hR : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r₀.program)
      (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) = some (⟨[], [], t.E⟩, t.ps) := t.hE
  obtain ⟨hρ, -⟩ := plusKey_discAt_lift_front_on X rfl (plusHidOn X r₀ t) h hv hd hR hmem hfold hdisc
  have hD' := hρ ▸ hdisc
  have hfk := plusFrontKinds_keys_on X r₀ h leaf hv hfront hd hpair hR hmem
  have hF := plusKeyFrontVars_feeds_on X r₀ t z h leaf hv hfront hd hpair rfl (mem_plusDiscList.mp hmem).1
  obtain ⟨δ, pa, ω⟩ := k
  dsimp only at hk hfrz hD' hρ hfold hmem hfk hF ⊢
  subst hk
  have hfam := mem_family_of_mem_plusDiscList hmem
  obtain ⟨hsub, hvk⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ hfam
  have hp : compressedSub (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) pa =
      some (plusKeyFlat X r₀ (Disc.wrap [] Xs (rotChi (concreteCat X) r₀.program none none q') da, pa, ω)) := compressedSub_flatten hsub
  -- the front of the wrapped disc
  have hs' : (Δ.term (𝐊 r₀)).sub (pa ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
    rw [sub_path hsub]; simp [Disc.term, Term.sub, wrapSteps]
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h (partsDen_at_sub hd hs') hvk.1
  have hvd : vd = (da.front (𝐊 r₀)).map (𝐥𝐨) :=
    congrArg (fun y => y.1.2.1) (Option.some.inj (hD.symm.trans h₀))
  have hw : ((Disc.wrap [] Xs (rotChi (concreteCat X) r₀.program none none q') da).front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf =
      bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs) := by
    rw [hvd, bandRightW_eq_reverse]
    simp [Disc.front, dualStr_eq, WordNode.dualWord, bandLeftW, List.map_reverse]
    constructor
  have hfk' : FrontKinds (𝐓𝐋𝐔) t.E 1 ω.1
      (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs))
      (plusKeyFrontVars X r₀ t.E leaf Δ pa) := hw ▸ hfk
  have hl : (concreteCat X).Listed Xs := fun a ha =>
    mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))
  exact plusCross_gate_slotDiag_rd X (hE := t.hE) hone hdom rfl hp hl hs hq hD' hχ hF hfk' hlink hold (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) r₀.program ((concreteCat X).plusProgram r₀.program) (flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀))) (i + o))
    (frZ r₀ t (Disc.wrap [] Xs (rotChi (concreteCat X) r₀.program none none q') da, pa, ω) z)
    (fun m => frZ r₀ t (Disc.wrap [] Xs (rotChi (concreteCat X) r₀.program none none q') da, pa, ω) z
      (Xs.length + vd.length + (Xs.length - 1 - m)))
    (fun i y _ => by rw [hfrz]; rfl) (fun i y _ => by rw [hfrz]; rfl)


end SymPlGH.Paper.Section14Record

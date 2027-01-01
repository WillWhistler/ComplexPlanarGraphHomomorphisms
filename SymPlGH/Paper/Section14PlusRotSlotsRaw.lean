module

public import SymPlGH.Paper.Section14PlusRotSlotsAux
public import SymPlGH.Paper.Section14PlusRotStageOne
public import SymPlGH.Paper.Section14PlusWrapRawMatchRd

/-! # The two slot hypotheses of factorisation at an empty-port rotation -/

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

set_option maxHeartbeats 8000000 in
theorem plusRotNil_slotsRaw {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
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
    (bs : List (PlusWrapRawR X))
    (hraw : ∀ (vd : List (Fin (𝐔).letters)) (ed : Expr (𝐔).signature [] vd) (pd : List ℕ),
      CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
          (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd) →
      bs = plusCrossLabels X vd Xs (𝐭𝐑)) :
    PlusRotNilSlotsOn X (plusHidOn X) frZ r₀ t k da Xs q' z
        (threadNext (plusWrapLetterNextR X) bs k.2.2).1 (threadNext (plusWrapLetterNextR X) bs k.2.2).2 ∧
      PlusRotNilRawOn X (plusHidOn X) frZ r₀ t k da Xs q' z bs := by
  let : Nonempty (Fin (𝐌).blocks) := ⟨k.2.2.2⟩
  have hold : ∀ a ∈ Xs, a.1 ∈ (concreteCat X).oldNames := by
    intro a ha
    apply hfold
    rw [hk]
    exact List.mem_append_left _ ha
  have hs := plusRotNil_slotsAux X frZ t hws h hv hfront hd hpair hc hmem hfold hone hlink hk hYp hq hfr hdom
  have hr : PlusRotNilRawOn X (plusHidOn X) frZ r₀ t k da Xs q' z bs := by
    intro vd ed pd chiE h₁ lab W o he hId hχ hdisc μ hμ hinner hcups htop
    have hslots := hs vd ed pd chiE h₁ lab W o he hId hχ hdisc μ hμ hinner hcups htop
    have hstage := plusRotNil_stageOne_of_disc X (t := t) hv hc hmem hk z hdisc μ hμ hcups
    rw [hraw vd ed pd he]
    have hgates := plusBandSlots_gates X (routeTyping X) (concExtra X) _ Xs _ _ _ _ _ hslots hstage
    refine plusWrapLabels_matches X vd Xs _ _ _ hold ?_ (frontOfNums_map_forall₂ _ Xs _) hgates
    rw [frontOfNums_length, bandLeftW, List.length_map]
  
  refine ⟨?_, hr⟩
  intro vd ed pd chiE h₁ lab W o he hId hχ hdisc μ hμ hinner hcups htop
  refine ⟨hs vd ed pd chiE h₁ lab W o he hId hχ hdisc μ hμ hinner hcups htop, ?_⟩
  have hR := hr vd ed pd chiE h₁ lab W o he hId hχ hdisc μ hμ hinner hcups htop
  have hRl := frontOfNums_length_eq (Xs.map fun x => 𝐥𝐨 (dualLetter x))
    (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))
  rw [List.length_map] at hRl
  have hLl := frontOfNums_length_eq (bandLeftW (𝐥𝐨) Xs) (frZ r₀ t k z)
  rw [bandLeftW, List.length_map] at hLl
  have hn := plusBand_next_of_matches X bs vd Xs _ _ _ hR hLl hRl
    (bandStageData_length _ _ Xs _ _ _ hRl) k.2.2
  rw [hn]
  refine ⟨rfl, rfl, ?_⟩
  have hm : (Disc.wrap [] Xs (rotChi (concreteCat X) r₀.program none none q') da, k.2.1) ∈
      discPrunedFamily leaf Δ := by
    rw [← hk]
    exact (mem_plusDiscList.mp hmem).1
  have hl := plusCross_inner_length_on X r₀ hws h hv hd hm he
  rw [hfr, hfr]
  exact plusCross_inner_front_on X r₀ t (plusHidOn X r₀ t) hm vd hl.le z


end SymPlGH.Paper.Section14Record

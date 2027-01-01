module

public import SymPlGH.Paper.Section14PlusKeyGateSlotLift
public import SymPlGH.Paper.Section14PlusKeyInnerValsOn
public import SymPlGH.Paper.Section14PlusWrapCrossConsTop
public import SymPlGH.Paper.Section14PlusFoldRootRead
public import SymPlGH.Paper.Section14PlusFacTargets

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
open SymPlGH.Paper.StepsDiscs.GateValue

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

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)


local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

set_option maxHeartbeats 4000000 in
/-- Reading the top of the inner key agrees with taking the inner labels of the gate, for any station. -/
theorem plusCross_fac_inner_top {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    {t : ClosedTextOn X ws c} {k : PlusDiscKey X} {da : 𝐃}
    {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} {eP : Expr (𝐔).signature wP wP'}
    {cupE : Expr (𝐔).signature [] Cw}
    {chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)} {ed : Expr (𝐔).signature up vd}
    {pd : List ℕ} {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)}
    {W : List (Fin (𝐔).letters)} {o : ℕ}
    (hD : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd))
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)
      lab 1 t.E (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks) (Q : ℕ → Bool) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (da, k.2.1 ++ wrapSteps, ς, c₂) (words := words)).top ℓ =
      Expr.top (cbPartD X (Rd := Rd) Q eP cupE chiE ed)
        (wrapYInner (plusCrossLabM X Q eP cupE chiE ed h₁ (lab z))) := by
  let di : PlusDiscAtDataOn X r₀ t :=
    ⟨up, vd, ed, pd, ([] ++ Rd) ++ W,
      (0 + 1 + (1 + Expr.arity (idsE (S := (𝐔).signature) Lw)) +
        (1 + Expr.arity (Expr.tensor chiE (idsE (S := (𝐔).signature) Rd))) +
        (1 + Expr.arity (Expr.tensor eP cupE))) + o,
      fun z => wrapYInner (lab z)⟩
  have hdi : di.Valid (hid r₀ t) (da, k.2.1 ++ wrapSteps, ς, c₂) := by
    refine ⟨hD, ?_⟩
    have h := (wrapYInnerAt (R := 𝐓𝐃) (𝐓𝐋𝐔).σ eP cupE (idsE _) (idsE _) chiE ed h₁ lab
      (leftLift (𝐓𝐋𝐔).σ W 1)).trans hdisc
    rw [h.lift] at h
    exact h
  have hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) (da, k.2.1 ++ wrapSteps, ς, c₂) := ⟨di,hdi⟩
  rw [plusKeyDiscSumOn_top_of X hid frZ dfl cq hex hz, plusDiscAt_valid_unique_on X hex.choose_spec hdi]
  exact (plusCross_gate_top X Q eP cupE chiE ed h₁ (lab z)).symm

set_option maxHeartbeats 6000000 in
/-- A top code for the inner key gives the top-label equality at every expansion of the gate. -/
theorem facGateTops_inner {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) (k : PlusDiscKey X) (p : List Letter)
    (chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (da : 𝐃) (x : Letter) (Xs : List Letter)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks) {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hg : tops g = (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X)
      r₀ t (da, k.2.1 ++ wrapSteps, ς, c₂) (words := words)).top ℓ) :
    FacGateTops X r₀ t k p chi da x Xs z tops g := by
  intro wP Cw up vd eP cupE chiE ed pd h₁ lab W o hD _ _ _ hdisc
  exact hg.trans (plusCross_fac_inner_top X (plusHidOn X) frZ dfl (plusColourCoordsOn X)
    (words := words) (k := k) (da := da) (t := t) hD hdisc hz ς c₂ _)

set_option maxHeartbeats 8000000 in
/-- The top code of the crossing key itself names the same top at every expansion. -/
theorem facGateTops_parent {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ws c) {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : 𝐃} {leaf : 𝐃 → Bool} {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : 𝐃} {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hshape : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ) (hdom : PlusRouteDomAt ws t.hE z)
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    (hg : tops g = (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X)
      r₀ t k (words := words)).top ℓ) :
    FacGateTops X r₀ t k p chi da x Xs z tops g := by
  have hR := (congrArg (CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws) hc.symm).trans t.hE
  have hsub := (Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_plusDiscList hmem)).1
  have hex := plusDiscAtDataOn_exists X r₀ t k (plusHidOn X r₀ t) _ hR hsub hws
  have hY : ∀ a ∈ x :: Xs, a ∈ (concreteCat X).letters ∧ dualLetter a ∈ (concreteCat X).letters := by
    intro a ha
    rw [hk] at hfold
    have hname := routeNames_old X (routeTyping X) _ (hfold a (List.mem_append_left _ ha))
    exact ⟨mem_nameLetters.mpr hname, mem_nameLetters.mpr hname⟩
  apply facGateTops_inner X frZ dfl (words := words) t k p chi da x Xs hz k.2.2.1 k.2.2.2 tops g
  exact hg.trans (plusKeyDiscSumOn_crossCons_top_rd X (plusHidOn X) frZ dfl (words := words) hws h hv hd hR
    hmem hfold hex hk hshape hY k.2.2.1 k.2.2.2 hdom hz)


end SymPlGH.Paper.Section14Record

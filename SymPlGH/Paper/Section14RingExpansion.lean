module

public import SymPlGH.Paper.Section14DiscTopWords
public import SymPlGH.Paper.Section14FamilyExpansionRays
public import SymPlGH.Paper.Section14RingRoute
public import SymPlGH.Even.Direct.Route.RouteLoopCaps
public import SymPlGH.Evaluation.Odd.Record.Row.RowShared
public import SymPlGH.Paper.Section14RecordPlusDatumMembers
public import SymPlGH.Paper.Section14RecordKitRoute
public import SymPlGH.Paper.Section14DecorationsConcrete
public import SymPlGH.Paper.Section14MovingNamesRun

/-!
# The ring of four discs at the expansion (Lemma 14.55)

The ring of four copies of a disc of the expansion `D⁺` (`lemma_14_55_route`) at the typed datum of the expansion, with
the genuine cups and caps of the expansion (`plusLoopCaps`), the family of the labelled frame of the expansion (the
family of Lemma 14.35, with finitely many rays, `plusFamily_rays_finite`), an operation `φ` of that family, and a
decorated labelling of the disc on `Inv`, whose kinds and codes commute with `φ` (`plus_hdisc`):
`lemma_14_55_expansion`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
open SymPlGH.Statement SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
open scoped BigOperators ComplexOrder

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

attribute [local instance] Classical.propDecidable

section Ring

variable (X R ex) in
/-- **The genuine cups and caps of the expansion** as the kit of the loop transport (Section 13, Theorem 14.1). -/
abbrev plusLoopCaps :
    LoopCaps (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔) (routeSignatureM (plusCore X R ex) 𝐟 𝐜)
      (routeMatM (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) :=
  routeLoopCaps (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_lawsAct X R ex).one (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex)

/-- **Lemma 14.55 (Step 14, the ring of four discs) at the expansion**: when the coupons of the typed datum of the
expansion are zero or bank members, at a cyclic presentation of finite raw type, for an operation `φ` of the family of
the labelled frame of the expansion, a disc `D` at a right lift `r` with a decorated labelling `z ↦ lab z` on `Inv` and a station `ω`
reached at `r` from the base point, there are a table `Υ`, zero or a nonzero multiple of a member of
the family of Lemma 14.35, with nonnegative entries, and a map `ρ` on `Inv × Inv` commuting with `φ`, such that
`tr(𝔓_{Δ,ω}(z) 𝔓_{Δ,ω}(z')) = Υ(ρ(z, z'))` for all `z, z' ∈ Inv`. -/
theorem lemma_14_55_expansion (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex)
    {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s)))
    (r : Equiv.Perm (ClassVariant D DL DR C)) {ω : Fin (plusML X R ex).blocks}
    (hreach : (𝐓𝐋𝐔).Reached (plusML X R ex) r ω)
    {u v : List (Fin (plusRD X R ex).letters)} (Dd : Expr (routeSignatureM (plusCore X R ex) 𝐟 𝐜) u v)
    (lab : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) Dd)
    (hdec : PlusDecorated ws hE words dflt r Dd lab) :
    ∃ (m : ℕ) (Υ : (Fin m → Fin (plusTDatum X R ex).slotWidth) → (routeLetters X).K.K)
      (ρ : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
          Fin (plusTDatum X R ex).slotWidth) →
        (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
          Fin (plusTDatum X R ex).slotWidth) → Fin m → Fin (plusTDatum X R ex).slotWidth),
      (Υ = 0 ∨ Υ ∈ (twPlanarFamily (𝐂𝐋) (plusTwist X R ex) (plusAct X R ex)).scaled.functions m) ∧
      (∀ t, 0 ≤ (routeLetters X).K.complexEmbedding (Υ t)) ∧
      (∀ z₁ z₂ z₃ z₁' z₂' z₃', plusInv (le_refl _) (plusX X R ex) ws hE words z₁ →
        plusInv (le_refl _) (plusX X R ex) ws hE words z₂ → plusInv (le_refl _) (plusX X R ex) ws hE words z₃ →
        plusInv (le_refl _) (plusX X R ex) ws hE words z₁' → plusInv (le_refl _) (plusX X R ex) ws hE words z₂' →
        plusInv (le_refl _) (plusX X R ex) ws hE words z₃' →
        ρ (combineTuple op z₁ z₂ z₃) (combineTuple op z₁' z₂' z₃') =
          combineTuple op (ρ z₁ z₁') (ρ z₂ z₂') (ρ z₃ z₃')) ∧
      ∀ z z', plusInv (le_refl _) (plusX X R ex) ws hE words z → plusInv (le_refl _) (plusX X R ex) ws hE words z' →
        (discP (𝐓𝐋𝐔) (plusTD_laws X R ex) (routeMatM (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
            (plusML X R ex) r ω Dd (lab z) *
          discP (𝐓𝐋𝐔) (plusTD_laws X R ex) (routeMatM (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
            (plusML X R ex) r ω Dd (lab z')).trace =
          (routeLetters X).K.complexEmbedding (Υ (ρ z z')) := by
  obtain ⟨W, pos, hlift, hline, hω⟩ := hreach
  subst hlift
  obtain ⟨Υ, ρ, h₁, h₂, h₃, h₄⟩ := lemma_14_55_route (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex) (𝐂𝐋) (plusCore X R ex) (plusRD_laws X R ex)
    (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) (𝐡𝐫) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex)
    (plusLoopCaps X R ex) (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite))
    (tablePerm_dual D DL DR C X.fixed X.finite) (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex)
    (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex) (readerCount_le_textLabelCount (plusTDatum X R ex))
    (plusFamily_rays_finite Cp finite hcoupon _) (plusML X R ex) W pos hline hω Dd (malTsev_idem hmal)
    (plusInv (le_refl _) (plusX X R ex) ws hE words) lab (plus_hdisc hmal hop _ Dd lab hdec)
  exact ⟨_, Υ, ρ, h₁, h₂, h₃, h₄⟩

variable (X) in
/-- **Lemma 14.55 (Step 14, the ring of four discs) at the expansion of the route**: at the typing of the route and the
extra keys of its kit, at a cyclic presentation of finite raw type, at the operation `φ` of the expansion
(`plusOpRun`), for a disc at a right lift `r` with a decorated labelling on `Inv` and a station `ω` reached at `r`,
there are a table `Υ`, zero or a nonzero multiple of a member of the family of Lemma 14.35, with nonnegative entries,
and a map `ρ` on `Inv × Inv` commuting with `φ`, such that `tr(𝔓_{Δ,ω}(z) 𝔓_{Δ,ω}(z')) = Υ(ρ(z, z'))` for all
`z, z' ∈ Inv`. -/
theorem lemma_14_55_expansion_route (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (ws : WordProgram) {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words).code s)))
    (r : Equiv.Perm (ClassVariant D DL DR C)) {ω : Fin (plusML X (routeTyping X) (concExtra X)).blocks}
    (hreach : (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X (routeTyping X) (concExtra X))).Reached (plusML X (routeTyping X) (concExtra X)) r ω)
    {u v : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)} (Dd : Expr (routeSignatureM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) u v)
    (lab : (Fin (∑ j, (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X (routeTyping X) (concExtra X))).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) ws hE) j) →
      Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a) Dd)
    (hdec : PlusDecorated ws hE words dflt r Dd lab) :
    ∃ (m : ℕ) (Υ : (Fin m → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) → (routeLetters X).K.K)
      (ρ : (Fin (∑ j, (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X (routeTyping X) (concExtra X))).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) ws hE) j) →
          Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) →
        (Fin (∑ j, (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X (routeTyping X) (concExtra X))).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) ws hE) j) →
          Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth) → Fin m → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth),
      (Υ = 0 ∨ Υ ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X))) (plusTwist X (routeTyping X) (concExtra X)) (plusAct X (routeTyping X) (concExtra X))).scaled.functions m) ∧
      (∀ t, 0 ≤ (routeLetters X).K.complexEmbedding (Υ t)) ∧
      (∀ z₁ z₂ z₃ z₁' z₂' z₃', plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words z₁ →
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words z₂ → plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words z₃ →
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words z₁' → plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words z₂' →
        plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words z₃' →
        ρ (combineTuple (plusOpRun X Cp finite) z₁ z₂ z₃) (combineTuple (plusOpRun X Cp finite) z₁' z₂' z₃') =
          combineTuple (plusOpRun X Cp finite) (ρ z₁ z₁') (ρ z₂ z₂') (ρ z₃ z₃')) ∧
      ∀ z z', plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words z → plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws hE words z' →
        (discP (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusTD_laws X (routeTyping X) (concExtra X)) (routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) (plusTwist X (routeTyping X) (concExtra X)) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a) (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (plusML X (routeTyping X) (concExtra X)) r ω Dd (lab z) *
          discP (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
      (routePerm X) (plusCore X (routeTyping X) (concExtra X))) (plusTD_laws X (routeTyping X) (concExtra X)) (routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) (plusTwist X (routeTyping X) (concExtra X)) (fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a) (fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
            (plusML X (routeTyping X) (concExtra X)) r ω Dd (lab z')).trace =
          (routeLetters X).K.complexEmbedding (Υ (ρ z z')) :=
  lemma_14_55_expansion Cp finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X))
    (plusOp_spec X (routeTyping X) (concExtra X) Cp finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X))).1
    (plusOp_spec X (routeTyping X) (concExtra X) Cp finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X))).2
    ws hE words dflt r hreach Dd lab hdec

end Ring

end SymPlGH.Paper.Section14Record

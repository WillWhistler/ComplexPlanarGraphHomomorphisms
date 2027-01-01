module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessWalk
public import SymPlGH.Even.Direct.Route.RouteFrameAll
public import SymPlGH.Even.Direct.Route.RouteTDParts
public import SymPlGH.Even.Direct.LabelledWitness

/-!
# The slot operation of the route

Lemmas 13.28, 14.24, 14.34 and 14.35, with Lemma 12.1.

At a cyclic presentation of finite raw type, with the coupons of the datum of the typed names zero or bank members,
the code legs of the route have a physical frame with finitely many rays (`routeTD_parts`), so the family of the
labelled frame has finitely many rays and a common Mal'tsev operation (`labelledOp`). For Morita lines total on the
old letters, this operation is a slot operation of the frame of all sorts (`routeSortFrame_twistOperation_all`):
`routeLabelledOp_exists`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typed core of the route. -/
local notation "𝐂" => routeTD X (routeTyping X)
set_option hygiene false in
/-- The untyped core of the route. -/
local notation "𝐂₀" => routeDatumAt X (routeTyping X)
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The expansion of the route. -/
local notation "𝐗" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
set_option hygiene false in
/-- The compressed expressions of the route with the readers at the cuts. -/
local notation "𝐞" => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X)

set_option hygiene false in
/-- The action of the twists on the slot permutations of the route. -/
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The reorders of the slots of the copies of the route. -/
local notation "𝔱𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
/-- The twists of the letters of the route. -/
local notation "𝔥𝔗" => routeTD_twistsLetters X (routeTyping X) (routePerm X) (fun _ => rfl)
  (tablePerm_dual D DL DR C X.fixed X.finite) (routeTD_laws X (routeTyping X))

/-- **A slot operation of the route preserving the supports of the family of the labelled frame**
(Lemmas 12.1, 13.27, 13.28, 14.24, 14.34 and 14.35): at a cyclic presentation of finite raw type
with the coupons of the datum
of the typed names zero or bank members, and Morita lines total on the old letters, a Mal'tsev operation preserving
the supports of all members of the family of the labelled frame that is a slot operation of the frame of all sorts. -/
theorem routeLabelledOp_exists (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : RouteTDCouponsMem X (routeTyping X))
    (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
    (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))))
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c) {d : ℕ} (code : (routeTDatum X).Perms ↪ Fin d)
    (hrd : ∀ b, (routeTDatum X).readerCount b ≤ d) :
    ∃ (op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
        Fin (routeTDatum X).slotWidth)
      (_ : TwistOperation ((routeTDatum X).sortFrame (le_refl _) Finset.univ) op), IsMalTsev op ∧
      ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
        F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
          PreservesRelation op (fun a => F a ≠ 0) := by
  obtain ⟨-, PF, closure, top, rays, twist⟩ := routeTD_parts X (routeTyping X) Cp finite hcoupon
  have hfin := twPlanarFamily_rays_finite_of_physical closure top rays twist
    ((routeTDatum X).slotWidth * (routeTDatum X).slotWidth)
  have hmal := labelledOp_malTsev (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞 hfin
  have hfam : ∀ m (F : (Fin m → Fin (routeTDatum X).slotWidth) → (routeLetters X).K.K),
      F ∈ (twPlanarFamily (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞).functions m →
        PreservesRelation (labelledOp (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞 hfin)
          (fun a => F a ≠ 0) :=
    fun _ _ hF => labelledOp_preserves (routeCodeLegs X) (routeTwist X (routeTyping X)) 𝔞 hfin hF
  exact ⟨_, routeSortFrame_twistOperation_all 𝐂 𝐂₀ 𝐟 𝐜 (routePerm X) (routeTD_laws X (routeTyping X))
    (routeTwist X (routeTyping X)) (routeReaders X) (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) M
    (le_refl _) (routeTwist_laws X (routeTyping X)) 𝔥𝔗 (tablePerm_dual D DL DR C X.fixed X.finite)
    (routeTwist_laws X (routeTyping X)).one (routeDatum_rangeSection X (routeTyping X))
    (routeTD_rangeSection X (routeTyping X)) (RingHom.id _) (fun _ => rfl) (routeTypedCouponsOf X (routeTyping X))
    code hrd (routeLifted_dim_pos X) hmal hfam
    (fun a => (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters)
    (fun l a ha i c => routeTD_total_old M hML hcol (routePerm X) l a ha _ c)
    (routeTD_sorts_read X (routeTyping X) 𝐟 𝐜 (routePerm X)), hmal, hfam⟩

end Route

end SymPlGH.Record.Direct

module

public import SymPlGH.Paper.Section14FamilyExpansion
public import SymPlGH.Paper.Section14MovingNamesOp
public import SymPlGH.Paper.Section14RecordPlusDatumMembers
public import SymPlGH.Paper.Section14RecordKitRoute

/-!
# The family of the labelled frame of the expansion has finitely many rays (Lemma 14.35)

When the coupons of the typed datum of the expansion are zero or bank members (`PlusTDCouponsMemT`), at a cyclic
presentation of finite raw type, the code legs of the expansion have a physical frame realizing the labelled twisted
resolutions (`plusTD_parts`), so the family of the labelled frame of the expansion has finitely many rays at every
number of legs (`plusFamily_rays_finite`). With the membership of the table `F` of every closed text of the expansion
(`plusLiftedTable_mem`) this is Lemma 14.35 at the expansion (`lemma14_35_expansion`): one closed family of finite type
on the numbers of the family such that the table of every closed text is zero or a nonzero multiple of a member.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
open scoped BigOperators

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

/-- **The family of the labelled frame of the expansion has finitely many rays** (Lemma 14.35, finite type), when
the coupons of the typed datum of the expansion are zero or bank members, at a cyclic presentation of finite raw
type. -/
theorem plusFamily_rays_finite (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (n : ℕ) :
    (projectiveRay ((routeLetters X).K.toMatrixValuePresentation (plusTDatum X R ex).slotWidth).K ''
      (twPlanarFamily (𝐂𝐋) (plusTwist X R ex) (plusAct X R ex)).functions n).Finite := by
  obtain ⟨-, PF, closure, top, rays, twist⟩ := plusTD_parts X R ex Cp finite hcoupon
  exact twPlanarFamily_rays_finite_of_physical closure top rays twist n

/-- **Lemma 14.35 (Family) at the expansion**: when the coupons of the typed datum of the expansion are zero or bank
members, at a cyclic presentation of finite raw type, there is one closed family of tables of finite type on the
numbers of the family (the family of the labelled frame of the expansion) such that the table `F` of every closed text
of the expansion is zero or a nonzero multiple of a member. -/
theorem lemma14_35_expansion (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) :
    ∃ family : ClosedRecordFamily ((routeLetters X).K.toMatrixValuePresentation (plusTDatum X R ex).slotWidth),
      (∀ n, (projectiveRay ((routeLetters X).K.toMatrixValuePresentation (plusTDatum X R ex).slotWidth).K ''
        family.functions n).Finite) ∧
      ∀ (ws : WordProgram) (c : CExpr (plusRD X R ex).signature) (E : Expr (plusRD X R ex).signature [] [])
        (ps : List ℕ) (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)),
        plusLiftedTable ws hE = 0 ∨ plusLiftedTable ws hE ∈ family.scaled.functions
          (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) :=
  ⟨twPlanarFamily (𝐂𝐋) (plusTwist X R ex) (plusAct X R ex), plusFamily_rays_finite Cp finite hcoupon,
    fun ws _ _ _ hE => plusLiftedTable_mem ws hE⟩

variable (X) in
/-- **Lemma 14.35 (Family) at the expansion of the route**: at the typing of the route and the extra keys of its kit
(`concExtra X`), at a cyclic presentation of finite raw type, there is one closed family of tables of finite type on
the numbers of the family such that the table `F` of every closed text of the expansion is zero or a nonzero multiple
of a member. -/
theorem lemma14_35_expansion_route_core (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType) :
    ∃ family : ClosedRecordFamily ((routeLetters X).K.toMatrixValuePresentation
        (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).slotWidth),
      (∀ n, (projectiveRay ((routeLetters X).K.toMatrixValuePresentation
        (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).slotWidth).K ''
          family.functions n).Finite) ∧
      ∀ (ws : WordProgram) (c : CExpr (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature)
        (E : Expr (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature [] [])
        (ps : List ℕ) (hE : CExpr.expandVars (plusX X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) ws c =
          some (⟨[], [], E⟩, ps)),
        plusLiftedTable ws hE = 0 ∨ plusLiftedTable ws hE ∈ family.scaled.functions
          (∑ j, (routeLiftedU (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
            (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
            (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))).textWidth
            (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) (le_refl _) E
            (CExpr.selectOf (plusX X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) ws hE) j) :=
  lemma14_35_expansion Cp finite (plusTD_couponsMem X (routeBlocks X) (routeBanks X))

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusTextDiscKeysInv
public import SymPlGH.Paper.Section14PlusTextDiscHrel
public import SymPlGH.Paper.Section14PlusNaturalNames
public import SymPlGH.Paper.Section14RulesPrinted
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDomain

/-! # Occurrence labels and twists at the root through a key map -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

section Plus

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

/-- The codes of the labels of the expansion. -/
local notation "𝐂𝐨" => Fin (textLabelCount (plusTDatum X R ex))

local notation "𝐗" => plusX X R ex
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐔" => plusRD X R ex
local notation "𝐜𝐨𝐝𝐞" => textLabelCode 𝐓𝐃
local notation "𝐍𝐚𝐭" => fun (k : Fin (𝐔).signature.coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)) =>
  (𝐓𝐃).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
    (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (plusTwist X R ex) ρ k

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars 𝐗 ws c = some (⟨[], [], E⟩, ps))

local notation "𝐅" => Fin (Fintype.card ((𝐓𝐋𝐔).OccVar E (CExpr.selectOf 𝐗 ws hE)))
local notation "𝐯" => (𝐓𝐋𝐔).occIdx E (CExpr.selectOf 𝐗 ws hE)
local notation "𝐤" => occCoupon (𝐓𝐋𝐔) 𝐗 ws (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 ws) hE
local notation "𝐥" => occLift (𝐓𝐋𝐔) 𝐗 ws (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 ws) hE

/-- Read the coupon and its lift at the expansion coordinate of an occurrence. -/
theorem rootOcc_coord (f : 𝐅) :
    Expr.coordCoupon E (ps.get (𝐯 f)) = some (𝐤 f) ∧
    coordLift (𝐓𝐋𝐔).σ 1 E (ps.get (𝐯 f)) = 𝐥 f := by
  have hm := mem_couponLifts_occIdx (𝐓𝐋𝐔) 𝐗 ws (EvenProg.outPC (𝐓𝐋𝐔) 𝐗 ws)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) 𝐗 ws g hg) hE f
  rw [CExpr.selectOf_apply] at hm
  have hk := Expr.coordCoupon_of_mem_couponLifts (𝐓𝐋𝐔).σ 1 E _ hm
  have hc := mem_couponLifts_of_coordCoupon (𝐓𝐋𝐔).σ 1 E _ _ hk
  have hu := Expr.couponLifts_unique (𝐓𝐋𝐔).σ 1 E _ hc _ hm rfl
  simp only [Prod.mk.injEq] at hu
  exact ⟨hk, hu.2.2⟩

/-- Every coupon coordinate among the selected variables is indexed by an occurrence. -/
theorem rootOcc_of_coupon (v : Fin ps.length) {k : Fin (𝐔).signature.coupons}
    (hk : Expr.coordCoupon E (ps.get v) = some k) :
    ∃ f : 𝐅, 𝐯 f = v ∧ 𝐤 f = k ∧ 𝐥 f = coordLift (𝐓𝐋𝐔).σ 1 E (ps.get v) := by
  have hm := mem_couponLifts_of_coordCoupon (𝐓𝐋𝐔).σ 1 E _ _ hk
  have hp := Expr.couponLifts_spec (𝐓𝐋𝐔).σ 1 E _ hm
  have hperm : (𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf 𝐗 ws hE v) = .perm := by
    rw [← kindAt_val_eq_liftKindAt (𝐓𝐋𝐔) 1 E _, CExpr.selectOf_apply,
      kindAt_of_kindIdx (𝐓𝐋𝐔) hp.2]
    rfl
  let f : 𝐅 := Fintype.equivFin ((𝐓𝐋𝐔).OccVar E (CExpr.selectOf 𝐗 ws hE)) ⟨v, hperm⟩
  have hf : 𝐯 f = v := by simp [f, LiftedLetters.occIdx]
  obtain ⟨hk', hl'⟩ := rootOcc_coord hE f
  rw [hf, hk] at hk'
  rw [hf] at hl'
  exact ⟨f, hf, (Option.some.inj hk').symm, hl'.symm⟩

set_option maxHeartbeats 2000000 in
/-- Naturality forces the only possible permitted label. No support condition is needed. -/
theorem rootOcc_forced (f : 𝐅) (hn : ∀ ρ, (𝐍𝐚𝐭) (𝐤 f) ρ)
    (g : (𝐓𝐃).Perms) (hg : g ∈ plusOccPermitted hE f) : g = 1 :=
  (𝐓𝐋𝐔).eq_one_of_mem_permitted_natural (S := (𝐔).signature) (plusML X R ex)
    (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (fun a => (𝐔).readerCount a)
    (fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) l a)
    (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) hg (hn _)

end Plus


end SymPlGH.Paper.Section14Record

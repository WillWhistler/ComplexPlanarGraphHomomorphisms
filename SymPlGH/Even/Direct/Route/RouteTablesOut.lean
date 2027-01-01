module

public import SymPlGH.Even.Direct.ShapeCoreCoupons
public import SymPlGH.Even.Direct.Route.RouteIslandText
public import SymPlGH.Even.Direct.Route.RouteOldLabels

/-!
# The tables of the compressed expression outside its island cores are transports

Lemmas 14.34 and 14.37: the evaluator reads as blocks only the transports among the
table entries; every other table entry sits inside an island core.

A coupon of a recipe compiles to a table only at a label of list `1` (`couponExpr`), so a recipe whose coupons of
list `1` other than the transport lie inside its islands translates to an expression whose tables other than the
transport lie inside its island cores (`coreTablesIn_translateRecipeCut_tr`), and the compressed expression of a
state whose owner recipes are such has its tables other than the transport inside its island cores
(`coreTablesIn_compressReplayC_tr`). At the route the old labels are off list `1` (`routeListOne_old`), so every owner
recipe with a shape of the route is such (`routeTablesOutCoupons`, from `RouteRecipeShape.coreCouponsIn`), also at the
respelled state (`routeTablesOutCoupons_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Text

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K] {closeL : ℕ → Bool}
  (NT : NodeTables S) (ws : WordProgram) (trL : ℕ)

/-- **A coupon of a label off list `1` compiles to an expression without tables**: an occurrence read at its output,
a decoder or an identity. -/
theorem coreTablesIn_couponExpr_off {coreL : ℕ → Bool} {l s t : ℕ} (hl : NT.listOne l = false) :
    CExpr.CoreTablesIn coreL (isIslandC closeL) (couponExpr NT ws l s t) := by
  unfold couponExpr
  split_ifs with hL
  · rw [hl] at hL
    cases hL
  · split
    · split
      · exact coreTablesIn_of_tableFree ⟨trivial, trivial, trivial, trivial⟩
      · exact coreTablesIn_of_tableFree ⟨trivial, trivial, trivial⟩
    · trivial

/-- **The translation of a recipe whose coupons of list `1` other than the transport lie inside its islands has its
tables other than the transport inside its island cores**, when the closure coupons are bare tables (of list `1`,
without fresh outputs) and the compiled caps hold no table. -/
theorem coreTablesIn_translateRecipeCut_tr (ra : ℕ → ℕ) (capC : ℕ → CExpr S) (hcapT : ∀ w, CTableFree (capC w))
    (hone : ∀ l, closeL l = true → NT.listOne l = true)
    (hfresh : ∀ l, closeL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false) :
    ∀ {r : Recipe}, Expr.CoreCouponsIn (fun l => NT.listOne l && decide (l ≠ trL)) closeL r →
      CExpr.CoreTablesIn (fun l => decide (l ≠ trL)) (isIslandC closeL)
        (translateRecipeCut ra (couponExpr NT ws) capC r)
  | .coupon l s t, h => by
      cases h1 : NT.listOne l with
      | false => exact coreTablesIn_couponExpr_off NT ws h1
      | true =>
          have h' : (NT.listOne l && decide (l ≠ trL)) = false := h
          rw [h1, Bool.true_and] at h'
          exact coreTablesIn_couponExpr NT ws h'
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap w, _ => coreTablesIn_of_tableFree (hcapT w)
  | .comp f g, h => by
      rcases h with h | ⟨h₁, h₂⟩
      · cases f with
        | coupon l s t =>
            have hl : closeL l = true := h
            have e : translateRecipeCut ra (couponExpr NT ws) capC (.coupon l s t) =
                .table l (ra s, false) (ra t, false) :=
              couponExpr_of_none (hone l hl) (freshReadOf_eq_none (hfresh l hl))
            refine Or.inl ?_
            show isIslandC closeL (.comp (translateRecipeCut ra (couponExpr NT ws) capC (.coupon l s t)) _) = true
            rw [e]
            exact hl
        | _ => simp [isIslandR] at h
      · exact Or.inr ⟨coreTablesIn_translateRecipeCut_tr ra capC hcapT hone hfresh h₁,
          coreTablesIn_translateRecipeCut_tr ra capC hcapT hone hfresh h₂⟩
  | .tensor _ _, h => ⟨coreTablesIn_translateRecipeCut_tr ra capC hcapT hone hfresh h.1,
      coreTablesIn_translateRecipeCut_tr ra capC hcapT hone hfresh h.2⟩

/-- **The compressed expression of a state has its tables other than the transport inside its island cores**
(Lemma 14.37) when every owner recipe has its coupons of list `1` other than the transport inside its
islands: the coupon nodes hold no table when the nodes of list `1` are identities, the closure coupons are bare
tables, the compiled caps hold no table, and the readers of the strand starts and the moves of the elimination add no
table. -/
theorem coreTablesIn_compressReplayC_tr (X : CompressedExpansion S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) (hNT : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (hcapT : ∀ w, CTableFree (capOf p w)) (hone : ∀ l, closeL l = true → NT.listOne l = true)
    (hfresh : ∀ l, closeL l = true → ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      Expr.CoreCouponsIn (fun l => NT.listOne l && decide (l ≠ trL)) closeL r) :
    CExpr.CoreTablesIn (fun l => decide (l ≠ trL)) (isIslandC closeL)
      (compressReplayC X NT T progOf addrOf raOf capOf p) := by
  unfold compressReplayC
  refine coreTablesIn_closeNodes _ _ (coreTablesIn_eliminate _ _ _ _ fun z hz => ?_)
  unfold drawingNodes at hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  refine coreTablesIn_withReads _ _ _ _ _ _ ?_
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l => exact coreTablesIn_of_tableFree (cTableFree_nodeExpr_inl NT T p.1.1 (compressWords progOf addrOf p)
      (addrOf p) (raOf p) hNT l row)
  | inr r => exact coreTablesIn_translateRecipeCut_tr NT _ trL _ _ hcapT hone hfresh (hown _ hv r rfl)

end Text

section Route

open SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- **The owner recipes of a state with the shapes of the route have their coupons of list `1` other than the
transport inside their islands** (Lemma 14.37): the old labels are off list `1` (`routeListOne_old`). -/
theorem routeTablesOutCoupons {p : MacroState} (hs : routeShapes X p) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      Expr.CoreCouponsIn
        (fun l => (routeTableSide X).NT.listOne l && decide (l ≠ (routeTable X (routeTyping X)).transportLabel))
        (coreCloseL (routeIslandKinds X)) r :=
  fun v hv r hr => RouteRecipeShape.coreCouponsIn
    (coreL := fun l => (routeTableSide X).NT.listOne l && decide (l ≠ (routeTable X (routeTyping X)).transportLabel))
    (routeIslandLabelFacts X)
    (fun l h => by
      simp only [Bool.and_eq_true] at h
      exact h.1)
    (fun l hl => by simp [routeListOne_old X l hl])
    (by simp)
    (hs v hv r hr).1

/-- **The owner recipes of the respelled state of a state with the shapes of the route have their coupons of list `1`
other than the transport inside their islands** (Lemmas 14.34 and 14.37): a respelling keeps the labels and the
shape. -/
theorem routeTablesOutCoupons_respell {p : MacroState} (hs : routeShapes X p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      Expr.CoreCouponsIn
        (fun l => (routeTableSide X).NT.listOne l && decide (l ≠ (routeTable X (routeTyping X)).transportLabel))
        (coreCloseL (routeIslandKinds X)) r := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact Expr.coreCouponsIn_respell (routeTablesOutCoupons X hs v hv recipe hr) hrel

end Route

end SymPlGH.Record.Direct

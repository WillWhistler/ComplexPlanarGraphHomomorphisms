module

public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTyped

/-!
# The coupons of list `1` of the expansion are untwisted

A compressed expression is *forced* when it has no occurrence, no read and no selection: it is built from table nodes,
identities, cups and caps by composition and juxtaposition (`CExpr.Forced`), its coupons are those of list `1`. The
expansion of a forced expression over the letters of `D⁺` is untwisted (`plusX_expandVars_untwisted`; Section 14.10):
every table entry is (`plusTableT_untwistedT`), and so are the read cups and the
caps of words. So every coupon of list `1` has the trivial twist at every right lift (`untwisted_coupon_nodeTwist`),
in particular at the lift `leftLift σ W 1` of every exterior word `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

/-- **A forced compressed expression**: built from table nodes, identities, cups and caps; no occurrence, read or
selection. -/
def _root_.SymPlGH.Record.Direct.CExpr.Forced {n : ℕ} {S : CouponSignature n} : CExpr S → Prop
  | .occ _ => False
  | .read _ => False
  | .select _ => False
  | .table _ _ _ => True
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => SymPlGH.Record.Direct.CExpr.Forced f ∧ SymPlGH.Record.Direct.CExpr.Forced g
  | .tensor f g => SymPlGH.Record.Direct.CExpr.Forced f ∧ SymPlGH.Record.Direct.CExpr.Forced g

/-- **A coupon of an untwisted expression has the trivial twist at every right lift**. -/
theorem untwisted_coupon_nodeTwist {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H}
    {k : Fin S.coupons} (h : Expr.Untwisted σ (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k)) (ρ : H) :
    nodeTwist σ (S.input k) (S.output k) ρ = 1 :=
  nodeTwist_eq_one_of_untwisted h ρ

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)

/-- **The expansion of a forced expression over the letters of `D⁺` is untwisted** (Section 14.10):
the table entries, the read cups and the caps of words are untwisted, and composition and juxtaposition keep it. -/
theorem plusX_expandVars_untwisted (ws : WordProgram) :
    ∀ c : CExpr (plusRD X R ex).signature, c.Forced → ∀ {u v : List (Fin (plusRD X R ex).letters)}
      {e : OExpr (plusRD X R ex).signature u v} {ps : List ℕ},
      CExpr.expandVars (plusX X R ex) ws c = some (⟨u, v, e⟩, ps) → Expr.Untwisted (𝐓𝐋𝐔).σ e
  | .occ _, h, _, _, _, _, _ => h.elim
  | .read _, h, _, _, _, _, _ => h.elim
  | .select _, h, _, _, _, _, _ => h.elim
  | .table l s t, _, u, v, e, ps, he => by
    obtain ⟨a, ha, hae⟩ := Option.map_eq_some_iff.mp he
    cases hae
    exact plusTableT_untwistedT X R ex l _ _ a ha
  | .identity _, _, u, v, e, ps, he => by
    cases he
    trivial
  | .cup w, _, u, v, e, ps, he => by
    obtain ⟨a, ha, hae⟩ := Option.map_eq_some_iff.mp he
    cases ha
    cases hae
    exact plusCupU X R ex _
  | .cap w, _, u, v, e, ps, he => by
    obtain ⟨a, ha, hae⟩ := Option.map_eq_some_iff.mp he
    cases ha
    cases hae
    exact plusCapU X R ex _
  | .comp f g, ⟨hf, hg⟩, u, v, e, ps, he => by
    unfold CExpr.expandVars at he
    rcases ef : CExpr.expandVars (plusX X R ex) ws f with _ | ⟨⟨u₁, v₁, e₁⟩, pf⟩
    · rw [ef] at he; simp at he
    rcases eg : CExpr.expandVars (plusX X R ex) ws g with _ | ⟨⟨u₂, v₂, e₂⟩, pg⟩
    · rw [ef, eg] at he; simp at he
    rw [ef, eg] at he
    simp only at he
    split_ifs at he with hv
    cases he
    exact ⟨plusX_expandVars_untwisted ws f hf ef,
      (SymPlGH.Record.Direct.untwisted_castSource hv e₂).mpr (plusX_expandVars_untwisted ws g hg eg)⟩
  | .tensor f g, ⟨hf, hg⟩, u, v, e, ps, he => by
    unfold CExpr.expandVars at he
    rcases ef : CExpr.expandVars (plusX X R ex) ws f with _ | ⟨⟨u₁, v₁, e₁⟩, pf⟩
    · rw [ef] at he; simp at he
    rcases eg : CExpr.expandVars (plusX X R ex) ws g with _ | ⟨⟨u₂, v₂, e₂⟩, pg⟩
    · rw [ef, eg] at he; simp at he
    rw [ef, eg] at he
    simp only [Option.some.injEq] at he
    cases he
    exact ⟨plusX_expandVars_untwisted ws f hf ef, plusX_expandVars_untwisted ws g hg eg⟩

end SymPlGH.Paper.Section14Record

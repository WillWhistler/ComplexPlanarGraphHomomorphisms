module

public import SymPlGH.Paper.Section14PlusRootLabFacts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootLabels
public import SymPlGH.Paper.Section14RecordPlusEntryForcedNatural
public import SymPlGH.Paper.Section14PlusTextDiscRootDataNat

/-!
# The labels of the local tensors natural at every lift on the support of a closed text (proof of Lemma 14.36)

A tuple of the support of the table of a closed text names labels carried by a labelling of nonzero record; such a
labelling is consistent at the root lift, so it carries the list `1` at every coupon natural at its lift
(Lemma 13.27, rule 1). So at a variable of the text whose coupon is natural at every lift the label named by the tuple
is the list `1`.

* `mem_couponLifts_of_coordCoupon`: a coordinate carrying a coupon is among the coupons with their lifts;
* `plusNames_eq_one_of_liftNat`: **the label of a coupon natural at every lift on the support is the list `1`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Summation
  SymPlGH.Paper.MovingNames

attribute [local instance] Classical.propDecidable

section Generic

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H)

/-- **A coordinate carrying a coupon is among the coupons with their lifts**, at the lift of its node. -/
theorem mem_couponLifts_of_coordCoupon : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ)
    (k : Fin S.coupons), Expr.coordCoupon e j = some k → (j, k, coordLift σ ρ e j) ∈ Expr.couponLifts σ ρ e
  | ρ, _, _, .coupon k', 0, k, h => by
      simp only [Expr.coordCoupon, Option.some.injEq] at h
      subst h
      simp [Expr.couponLifts, coordLift]
  | _, _, _, .coupon _, _ + 1, _, h => by simp [Expr.coordCoupon] at h
  | _, _, _, .id _, _, _, h => by simp [Expr.coordCoupon] at h
  | _, _, _, .read _, _, _, h => by simp [Expr.coordCoupon] at h
  | _, _, _, .comp _ _, 0, _, h => by simp [Expr.coordCoupon] at h
  | ρ, _, _, .comp f g, j + 1, k, h => by
      simp only [Expr.coordCoupon] at h
      simp only [Expr.couponLifts, coordLift, List.mem_append, List.mem_map]
      split_ifs at h ⊢ with hj
      · exact Or.inl ⟨_, mem_couponLifts_of_coordCoupon ρ f j k h, rfl⟩
      · refine Or.inr ⟨_, mem_couponLifts_of_coordCoupon ρ g (j - Expr.arity f) k h, ?_⟩
        simp only [Prod.mk.injEq, and_true]
        omega
  | _, _, _, .tensor _ _, 0, _, h => by simp [Expr.coordCoupon] at h
  | ρ, _, _, .tensor (v' := v') f g, j + 1, k, h => by
      simp only [Expr.coordCoupon] at h
      simp only [Expr.couponLifts, coordLift, List.mem_append, List.mem_map]
      split_ifs at h ⊢ with hj
      · exact Or.inl ⟨_, mem_couponLifts_of_coordCoupon (leftLift σ v' ρ) f j k h, rfl⟩
      · refine Or.inr ⟨_, mem_couponLifts_of_coordCoupon ρ g (j - Expr.arity f) k h, ?_⟩
        simp only [Prod.mk.injEq, and_true]
        omega

end Generic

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
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupons natural at every lift of the typed datum. -/
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ}

set_option maxHeartbeats 1000000 in
/-- **The label of a coupon natural at every lift on the support of a closed text is the list `1`**: at a tuple where
the table does not vanish, the label named at a variable whose coordinate carries a coupon natural at every lift of the
typed datum is the code of `1`. -/
theorem plusNames_eq_one_of_liftNat (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth)
    (cz : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex)))
    (hz0 : plusLiftedTable ws hE z ≠ 0) (hz : PlusNames ws hE z cz) (v : Fin ps.length)
    {k : Fin (plusRD X R ex).signature.coupons} (hk : Expr.coordCoupon E (ps.get v) = some k) (hnat : (𝐋𝐍) k) :
    cz v = textLabelCode (plusTDatum X R ex) 1 := by
  have hex : ∃ cz', PlusNames ws hE z cz' := ⟨cz, hz⟩
  have hm : marginal (CExpr.selectOf (plusX X R ex) ws hE)
      (Expr.tupleRecord (textLabelCode (plusTDatum X R ex)) (plusRecord X R ex E)) cz ≠ 0 := by
    intro h0
    apply hz0
    unfold plusLiftedTable blockRecord
    simp only [PlusNames] at hex
    simp only [hex, ↓reduceDIte]
    rw [plusNames_unique ws hE (Classical.choose_spec hex) hz]
    exact h0
  rw [marginal_tupleRecord (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) E
    (CExpr.selectOf (plusX X R ex) ws hE) (plusRecord X R ex E) cz] at hm
  obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  by_cases hsel : Expr.codeTuple (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) E ℓ ∘
      CExpr.selectOf (plusX X R ex) ws hE = cz
  swap
  · exact absurd (if_neg hsel) hℓ
  rw [if_pos hsel] at hℓ
  have hc := privRoot_hcons X R ex E ℓ hℓ
  have hmem := mem_couponLifts_of_coordCoupon (𝐓𝐋𝐔).σ 1 E (ps.get v) k hk
  have h1 := encode_couponLifts_of_liftConsistent (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
    (routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) 1 E ℓ hc
    _ hmem (hnat _)
  rw [← hsel]
  have hlt : ps.get v < Expr.arity E := (CExpr.expandVars_spec (plusX X R ex) ws c hE).2 _ (List.get_mem ps v)
  have h2 : Expr.codeTuple (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) E ℓ
      (CExpr.selectOf (plusX X R ex) ws hE v) =
      (Expr.encode (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) E ℓ).get
        ⟨ps.get v, by rw [Expr.length_encode]; exact hlt⟩ := rfl
  simp only [Function.comp_apply, h2]
  have h3 := List.getElem?_eq_getElem (l := Expr.encode (textLabelCode (plusTDatum X R ex))
    (plusReaders_le X R ex) E ℓ) (i := ps.get v) (by rw [Expr.length_encode]; exact hlt)
  have h1' : (Expr.encode (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) E ℓ)[ps.get v]? =
      some (textLabelCode (plusTDatum X R ex) 1) := h1
  rw [h3] at h1'
  rw [List.get_eq_getElem]
  exact Option.some.inj h1'

end Plus

end SymPlGH.Paper.Section14Record

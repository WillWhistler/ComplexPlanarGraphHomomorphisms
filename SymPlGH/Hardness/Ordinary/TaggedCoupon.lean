module

public import SymPlGH.Hardness.Ordinary.Coupon.Init
public import SymPlGH.Hardness.Ordinary.Coupon.Weighted
public import SymPlGH.Hardness.Ordinary.CouponChain

/-!
# The tagged coupon of compiler data

See Lemma 38.3. From compiler data `D` of a positive reading, the network of
the gadget graph (`Coupon.exists_network`) with the `E`-indicator closed onto each terminal is
an approximable tensor with two marks and `t₀` reader marks. At classes `u, v` and reader
labels `z` it is the sum of the tag matrices of the tags whose outer labels the readers read as
`O ∘ z` (`exists_taggedCoupon`): the readers are functions of the outer labels of the vertices,
the class value splits term by term in the outer labels (`Coupon.weighted_split`), and the
currents of a live tag are determined by its outer labels (`current_unique`). The coupon
depends on its reader marks only through their outer labels (`coupon_tag_outer`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The indicator that two classes have the same outer, residual and active labels. -/
def eIndF (a b : Fin L.order) : ℂ :=
  if (C.label a).1 = (C.label b).1 ∧ (C.label a).2.1 = (C.label b).2.1 ∧
    (C.label a).2.2.1 = (C.label b).2.2.1 then 1 else 0

/-- The tag indicator on the outer labels of a tuple. -/
theorem tagInd_ofFn : ∀ {n : ℕ} (z : Fin n → Fin L.order) (g : ℕ → Fin C.h),
    tagInd C (List.ofFn z) g = if (fun j : Fin n => g j) = (fun j => outer C (z j)) then 1 else 0
  | 0, z, g => by
    simp only [List.ofFn_zero, tagInd]
    rw [iteT (funext fun j => j.elim0)]
  | n + 1, z, g => by
    rw [List.ofFn_succ, tagInd_cons, tagInd_ofFn]
    by_cases h0 : outer C (z 0) = g 0
    · simp only [h0, ↓reduceIte, one_mul]
      congr 1
      apply propext
      constructor
      · intro h
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact h0.symm
        · exact congrFun h i
      · intro h
        funext i
        exact congrFun h i.succ
    · simp only [h0, ↓reduceIte, zero_mul]
      symm
      exact iteF (fun h => h0 (congrFun h 0).symm) _ _

/-- The value of the final blob: terminals and readers. -/
theorem blobVal_final {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h))
    (d : (Fin 2 ⊕ V → Fin C.h) → Fin C.h) (c0 c1 : Fin L.order) (zs : List (Fin L.order))
    (hz : zs.length = φs.length) :
    blobVal C G Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) (c0 :: c1 :: zs) =
      ∑ κ : Fin 2 ⊕ V → Fin L.order, (∏ v, vtxWeight G v (κ v)) *
        (∏ e, L.core (κ (G.src e)) (κ (G.dst e))) *
        ((if c0 = κ (.inl 0) then 1 else 0) * (if c1 = κ (.inl 1) then 1 else 0) *
          tagInd C zs (fun i => (φs.getD i d) (fun v => outer C (κ v)))) := by
  unfold blobVal
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [Finset.mem_univ, ↓reduceIte, slotsVal, Slot.val, slotsVal_tags C G κ φs d zs hz]
  ring

/-- Closing a mark with the `E`-indicator sums over the hidden labels of the class. -/
theorem sum_eIndF (u : Fin L.order) (H : Fin L.order → ℂ) :
    ∑ d, eIndF C u d * H d =
      ∑ a, H (C.label.symm ((C.label u).1, (C.label u).2.1, (C.label u).2.2.1, a)) := by
  rw [← C.label.symm.sum_comp]
  have h : ∀ ℓ : Lab C, eIndF C u (C.label.symm ℓ) =
      if ℓ.1 = (C.label u).1 ∧ ℓ.2.1 = (C.label u).2.1 ∧ ℓ.2.2.1 = (C.label u).2.2.1 then 1 else 0 := by
    intro ℓ
    unfold eIndF
    simp only [Equiv.apply_symm_apply]
    by_cases h1 : ℓ.1 = (C.label u).1 <;> by_cases h2 : ℓ.2.1 = (C.label u).2.1 <;>
      by_cases h3 : ℓ.2.2.1 = (C.label u).2.2.1 <;> simp [h1, h2, h3, eq_comm]
  simp only [h]
  exact sum_lab_ind C _ _ _ (fun ℓ => H (C.label.symm ℓ))

/-- **The coupon value before normalization**: the network with the `E`-indicator closed onto
both terminals is the sum over hidden labels of the weighted class value. -/
theorem eSum_blob {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h))
    (d : (Fin 2 ⊕ V → Fin C.h) → Fin C.h) (u v : Fin L.order) (zs : List (Fin L.order))
    (hz : zs.length = φs.length) :
    ∑ c1, eIndF C v c1 * ∑ c0, eIndF C u c0 *
        blobVal C G Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) (c0 :: c1 :: zs) =
      ∑ a0, ∑ a1, weightedValue C G (fun ω => tagInd C zs (fun i => (φs.getD i d) ω))
        ![C.label.symm ((C.label u).1, (C.label u).2.1, (C.label u).2.2.1, a0),
          C.label.symm ((C.label v).1, (C.label v).2.1, (C.label v).2.2.1, a1)] := by
  simp only [blobVal_final C G φs d _ _ zs hz]
  set A : (Fin 2 ⊕ V → Fin L.order) → ℂ := fun κ => (∏ w, vtxWeight G w (κ w)) *
    (∏ e, L.core (κ (G.src e)) (κ (G.dst e))) *
      tagInd C zs (fun i => (φs.getD i d) (fun w => outer C (κ w))) with hA
  have step1 : ∀ c1 c0, eIndF C v c1 * (eIndF C u c0 * ∑ κ : Fin 2 ⊕ V → Fin L.order,
      (∏ w, vtxWeight G w (κ w)) * (∏ e, L.core (κ (G.src e)) (κ (G.dst e))) *
        ((if c0 = κ (.inl 0) then 1 else 0) * (if c1 = κ (.inl 1) then 1 else 0) *
          tagInd C zs (fun i => (φs.getD i d) (fun v => outer C (κ v))))) =
      ∑ κ : Fin 2 ⊕ V → Fin L.order, (if c1 = κ (.inl 1) then eIndF C v c1 else 0) *
        ((if c0 = κ (.inl 0) then eIndF C u c0 else 0) * A κ) := fun c1 c0 => by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [hA]
    split_ifs <;> ring
  simp only [Finset.mul_sum] at step1 ⊢
  rw [Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c0 _ => (step1 c1 c0)]
  have step2 : ∀ κ : Fin 2 ⊕ V → Fin L.order,
      ∑ c1, ∑ c0, (if c1 = κ (.inl 1) then eIndF C v c1 else 0) *
        ((if c0 = κ (.inl 0) then eIndF C u c0 else 0) * A κ) =
      eIndF C u (κ (.inl 0)) * (eIndF C v (κ (.inl 1)) * A κ) := fun κ => by
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have swap : ∑ c1, ∑ c0, ∑ κ : Fin 2 ⊕ V → Fin L.order,
      (if c1 = κ (.inl 1) then eIndF C v c1 else 0) * ((if c0 = κ (.inl 0) then eIndF C u c0 else 0) * A κ) =
      ∑ κ : Fin 2 ⊕ V → Fin L.order, ∑ c1, ∑ c0,
      (if c1 = κ (.inl 1) then eIndF C v c1 else 0) * ((if c0 = κ (.inl 0) then eIndF C u c0 else 0) * A κ) := by
    set F : Fin L.order → Fin L.order → (Fin 2 ⊕ V → Fin L.order) → ℂ := fun c1 c0 κ =>
      (if c1 = κ (.inl 1) then eIndF C v c1 else 0) * ((if c0 = κ (.inl 0) then eIndF C u c0 else 0) * A κ)
      with hF
    have h1 : ∀ c1, ∑ c0, ∑ κ : Fin 2 ⊕ V → Fin L.order, F c1 c0 κ = ∑ κ : Fin 2 ⊕ V → Fin L.order, ∑ c0, F c1 c0 κ :=
      fun c1 => Finset.sum_comm
    rw [Finset.sum_congr rfl fun c1 _ => h1 c1]
    exact Finset.sum_comm
  rw [swap, Finset.sum_congr rfl fun κ _ => step2 κ]
  have hsplit : ∀ F : (Fin 2 ⊕ V → Fin L.order) → ℂ, ∑ κ, F κ =
      ∑ d0, ∑ d1, ∑ κV : V → Fin L.order, F (Sum.elim ![d0, d1] κV) := by
    intro F
    rw [← (Equiv.sumArrowEquivProdArrow (Fin 2) V (Fin L.order)).symm.sum_comp, Fintype.sum_prod_type]
    rw [← (piFinTwoEquiv fun _ => Fin L.order).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun d1 _ =>
      Finset.sum_congr rfl fun κV _ => ?_
    rfl
  rw [hsplit]
  have hW : ∀ d0 d1, ∑ κV : V → Fin L.order, A (Sum.elim ![d0, d1] κV) =
      weightedValue C G (fun ω => tagInd C zs (fun i => (φs.getD i d) ω)) ![d0, d1] := by
    intro d0 d1
    unfold weightedValue
    refine Finset.sum_congr (Finset.ext fun _ => by simp) fun κV _ => ?_
    simp only [hA, Fintype.prod_sum_type, vtxWeight, Finset.prod_const_one, one_mul, Sum.elim_inr]
    rfl
  have e3 : ∀ d0 d1, ∑ κV : V → Fin L.order, eIndF C u (Sum.elim ![d0, d1] κV (.inl 0)) *
      (eIndF C v (Sum.elim ![d0, d1] κV (.inl 1)) * A (Sum.elim ![d0, d1] κV)) =
      eIndF C u d0 * (eIndF C v d1 * weightedValue C G (fun ω => tagInd C zs (fun i => (φs.getD i d) ω))
        ![d0, d1]) := fun d0 d1 => by
    rw [← hW, Finset.mul_sum, Finset.mul_sum]
    rfl
  simp only [e3, ← Finset.mul_sum]
  rw [sum_eIndF]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [sum_eIndF]


/-- **The currents of a current tag are determined by its outer labels.** -/
theorem current_unique {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (ω k k' : Fin 2 ⊕ V → Fin C.h) (h : IsCurrentTag C G (ω, k)) (h' : IsCurrentTag C G (ω, k')) :
    k = k' := by
  classical
  funext w
  have e1 := h.1 w
  have e2 := h'.1 w
  simp only at e1 e2
  unfold outerProd endsAt at e1 e2
  rw [@Finset.prod_insert _ _ _ none (outerMonoid C (ω w)) _ _ (by simp)] at e1 e2
  have key : ∀ s : Finset (Option (E ⊕ E)), (∀ t ∈ s, t ≠ none) →
      @Finset.prod _ _ (outerMonoid C (ω w)) s (endCurrent G ω k w) =
        @Finset.prod _ _ (outerMonoid C (ω w)) s (endCurrent G ω k' w) := fun s hs => by
    let _ := outerMonoid C (ω w)
    exact Finset.prod_congr rfl fun t ht => by
      rcases t with _ | x
      · exact absurd rfl (hs _ ht)
      · rcases x with e | e <;> rfl
  rw [key] at e1
  swap
  · intro t ht
    simp only [Finset.mem_union, Finset.mem_image] at ht
    rcases ht with ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩ <;> simp
  change C.mul (ω w) (k w) _ = ω w at e1
  change C.mul (ω w) (k' w) _ = ω w at e2
  have e3 := e1.trans e2.symm
  rw [C.mul_comm (ω w) (k w), C.mul_comm (ω w) (k' w)] at e3
  exact chart_mul_cancel C _ _ _ _ e3

variable {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}

/-- A live tag is a current tag. -/
theorem live_current (D : CompilerData C M r) (t : D.F.Tag) (ht : D.F.G t ≠ 0) :
    IsCurrentTag C D.graph (D.tag t) := by
  classical
  obtain ⟨x, y, hxy⟩ : ∃ x y, D.F.G t x y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ht (Matrix.ext hall)
  have hφ : D.F.φ (D.F.G t x y) ≠ 0 := fun h0 =>
    hxy (D.F.φ.injective (by rw [h0, map_zero]))
  rw [D.G_eq] at hφ
  by_contra hc
  apply hφ
  simp [actTag, hc]


/-- The value of a tag matrix under `φ`: the residual and active matrices of the tag at the
labels of the two classes, when their outer labels are those of the marks. -/
theorem phi_couponTagMatrix (D : CompilerData C M r) (t : D.F.Tag) (u v : Fin L.order) :
    D.F.φ (couponTagMatrix D t u v) =
      if (C.label u).1 = (D.tag t).1 (.inl 0) ∧ (C.label v).1 = (D.tag t).1 (.inl 1) then
        resTag C D.graph D.lam D.ρn D.qn (D.tag t) (C.label u).2.1 (C.label v).2.1 *
          actTag C D.graph D.qn (D.tag t) (C.label u).2.2.1 (C.label v).2.2.1 else 0 := by
  unfold couponTagMatrix
  rw [fibre_entry, apply_ite D.F.φ, map_zero, map_mul, D.R_eq, D.G_eq, D.outLabel_eq, D.inLabel_eq]

open scoped Classical in
/-- **The tag side of the slice**: the tag matrices of the tags read as `O ∘ z`. -/
theorem slice_tags (D : CompilerData C M r) (φs : List ((Fin 2 ⊕ D.V → Fin C.h) → Fin C.h))
    (d : (Fin 2 ⊕ D.V → Fin C.h) → Fin C.h) (u v : Fin L.order) (z : Fin φs.length → Fin L.order) :
    ∑ t ∈ Finset.univ.filter (fun t => (fun j => (φs.get j) (D.tag t).1) = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix D t u v) =
      ∑ ω, tagInd C (List.ofFn z) (fun i => (φs.getD i d) ω) *
        ∑ k, if (C.label u).1 = ω (.inl 0) ∧ (C.label v).1 = ω (.inl 1) then
          resTag C D.graph D.lam D.ρn D.qn (ω, k) (C.label u).2.1 (C.label v).2.1 *
            actTag C D.graph D.qn (ω, k) (C.label u).2.2.1 (C.label v).2.2.1 else 0 := by
  classical
  rw [Finset.sum_filter]
  simp only [phi_couponTagMatrix]
  rw [← D.tag.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tagInd_ofFn]
  have hget : (fun j : Fin φs.length => (φs.getD j d) ω) = fun j => (φs.get j) ω := by
    funext j
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl
  rw [hget]
  simp only [outer, List.get_eq_getElem]
  by_cases hc : (fun j : Fin φs.length => φs[(j : ℕ)] ω) = fun j => (C.label (z j)).1
  · simp [hc]
  · simp [hc]


/-- A graded list tensor whose exponents vanish below its arity is a graded list tensor with zero
    exponents. -/
theorem glist_zero {n : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ} (h : g ∈ GList P L n ex)
    (hex : ∀ j < n, ex j = 0) : g ∈ GList P L n (fun _ => 0) :=
  GList.congr_exp h fun j hj => by rw [hex j hj]

/-- **Closing the `E`-indicator onto both terminals**, keeping the order `u, v, z`. -/
theorem coupon_network
    (hE : (fun x : Fin 2 → Fin L.order => eIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {t : ℕ} {g : List (Fin L.order) → ℂ} (hg : g ∈ GList P L (2 + t) (fun _ => 0)) :
    ∃ F ∈ GList P L (2 + t) (fun _ => 0), ∀ (u v : Fin L.order) (zs : List (Fin L.order)), zs.length = t →
      F (u :: v :: zs) = (L.rowSize : ℂ) * ∑ c1, eIndF C v c1 *
        ((L.rowSize : ℂ) * ∑ c0, eIndF C u c0 * g (c0 :: c1 :: zs)) := by
  have hEb : GList.bin (eIndF C) ∈ GList P L 2 (fun _ => 0) :=
    GList.bin_mem (ApproxEven.graded hE fun _ => Nat.zero_mod _)
  have s1 := glist_zero (GList.cast (GList.juxt hEb hg) (show 2 + (2 + t) = 1 + 2 + (1 + t) by omega))
    (fun j _ => by split_ifs <;> rfl)
  have s2 := glist_zero (GList.contract0 (m := 1) (k := 1 + t) s1 (by simp)) (fun j _ => by split_ifs <;> rfl)
  have s3 := glist_zero (GList.rotateBy s2 (j := 1 + t) (by omega)) (fun j _ => rfl)
  have s4 := glist_zero (GList.cast (GList.juxt hEb s3) (show 2 + (1 + (1 + t)) = 1 + 2 + (1 + t) by omega))
    (fun j _ => by split_ifs <;> rfl)
  have s5 := glist_zero (GList.contract0 (m := 1) (k := 1 + t) s4 (by simp)) (fun j _ => by split_ifs <;> rfl)
  have s6 := glist_zero (GList.cast (GList.rotateBy s5 (j := 1) (by omega)) (show 1 + (1 + t) = 2 + t by omega))
    (fun j _ => rfl)
  refine ⟨_, s6, fun u v zs hzs => ?_⟩
  have hrot : (u :: v :: zs).rotate 1 = v :: (zs ++ [u]) := by simp
  simp only [hrot, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.singleton_append, List.getD_cons_zero, List.getD_cons_succ]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun c1 _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  have hr2 : (c1 :: (zs ++ [u])).rotate (1 + t) = u :: c1 :: zs := by
    have := List.rotate_append_length_eq (c1 :: zs) [u]
    simp only [List.length_cons, hzs] at this
    rw [show 1 + t = t + 1 by omega]
    simpa using this
  rw [hr2]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.singleton_append, GList.bin, List.getD_cons_zero, List.getD_cons_succ]


open scoped Classical in
/-- **The tagged coupon of compiler data** (Lemma 38.3): an encoding `enc` of the tags by the
outer labels read at `t₀` reader marks, injective on live tags, and an approximable coupon
with two marks and the reader marks whose slice at reader labels `z` is the sum of the tag
matrices of the tags with `enc t = O ∘ z`. -/
theorem exists_taggedCoupon (D : CompilerData C M r) (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (hE : (fun x : Fin 2 → Fin L.order => eIndF C (x 0) (x 1)) ∈ ApproxEven P L 2) :
    ∃ (t₀ : ℕ) (enc : D.F.Tag → Fin t₀ → Fin C.h) (coupon : (Fin (2 + t₀) → Fin L.order) → ℂ),
      coupon ∈ ApproxEven P L (2 + t₀) ∧
      (∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
        ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
          D.F.φ (couponTagMatrix D t u v)) ∧
      ∀ t t', D.F.G t ≠ 0 → D.F.G t' ≠ 0 → enc t = enc t' → t = t' := by
  obtain ⟨Dr⟩ := D.drawing
  obtain ⟨φs, hR, hT⟩ := exists_network D.graph C hdiag hO Dr D.connected D.degree_mark
  obtain ⟨-, -, g, hg, c, hc, hval⟩ := hR
  have hg0 : g ∈ GList P L (2 + φs.length) (fun _ => 0) := by
    refine glist_zero (GList.cast hg (by simp; omega)) fun j hj => ?_
    have hjl : j < (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag : List (Slot D.V D.E C.h)).length := by
      simp; omega
    rw [List.getD_eq_getElem _ _ hjl]
    have hm := List.getElem_mem hjl
    generalize (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag : List (Slot D.V D.E C.h))[j]'hjl = s at hm ⊢
    simp only [List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | rfl | ⟨φ, _, rfl⟩ <;> rfl
  obtain ⟨F, hF, hFv⟩ := coupon_network C hE hg0
  have hrs : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
  set K : ℂ := (L.rowSize : ℂ) * ((L.rowSize : ℂ) * c) with hK
  have hK0 : K ≠ 0 := mul_ne_zero hrs (mul_ne_zero hrs hc)
  set d : (Fin 2 ⊕ D.V → Fin C.h) → Fin C.h := fun ω => ω (.inl 0) with hd
  refine ⟨φs.length, fun t j => (φs.get j) (D.tag t).1, fun x => K⁻¹ * F (List.ofFn x), ?_, ?_, ?_⟩
  · exact (gradedApprox_zero_iff _).mp (GList.smul hF K⁻¹)
  · intro u v z
    have hl : List.ofFn (Fin.append ![u, v] z) = u :: v :: List.ofFn z := by
      rw [List.ofFn_fin_append]
      simp
    simp only [hl]
    rw [hFv u v _ (by simp), slice_tags C D φs d u v z]
    have hg' : ∀ c0 c1, g (c0 :: c1 :: List.ofFn z) = c * blobVal C D.graph Finset.univ Finset.univ
        (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) (c0 :: c1 :: List.ofFn z) :=
      fun c0 c1 => hval _ (by simp)
    simp only [hg']
    have hpull : (L.rowSize : ℂ) * ∑ c1, eIndF C v c1 * ((L.rowSize : ℂ) * ∑ c0, eIndF C u c0 *
        (c * blobVal C D.graph Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag)
          (c0 :: c1 :: List.ofFn z))) =
        K * ∑ c1, eIndF C v c1 * ∑ c0, eIndF C u c0 *
          blobVal C D.graph Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag)
            (c0 :: c1 :: List.ofFn z) := by
      simp only [hK, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c0 _ => ?_
      ring
    rw [hpull, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul,
      eSum_blob C D.graph φs d u v (List.ofFn z) (by simp)]
    have hws := weighted_split C D.graph D.lam D.ρn D.qn D.degree_mark D.moment
      (fun ω => tagInd C (List.ofFn z) (fun i => (φs.getD i d) ω))
      ![((C.label u).1, (C.label u).2.1, (C.label u).2.2.1), ((C.label v).1, (C.label v).2.1, (C.label v).2.2.1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hws
    exact hws
  · intro t t' ht ht' he
    have hω : (D.tag t).1 = (D.tag t').1 := by
      funext w
      refine hT _ _ (fun φ hφ => ?_) w (Finset.mem_univ _)
      simp only [List.mem_cons, reduceCtorEq, List.mem_map, Slot.tag.injEq, false_or] at hφ
      obtain ⟨φ', hφ', rfl⟩ := hφ
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hφ'
      exact congrFun he j
    have h1 := live_current C D t ht
    have h2 := live_current C D t' ht'
    rw [← Prod.mk.eta (p := D.tag t)] at h1
    rw [← Prod.mk.eta (p := D.tag t'), ← hω] at h2
    exact D.tag.injective (Prod.ext hω (current_unique C D.graph _ _ _ h1 h2))


end SymPlGH.Hardness.Ordinary.Coupon

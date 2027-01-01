module

public import SymPlGH.Paper.ReductionTypeIfPrinted
public import SymPlGH.Paper.SectionsPrinted
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenRawType

/-!
# Finite type of `Ψ` gives finite type of its two-power part (Theorem 11.1(b), "only if")

Every gadget of `𝒲` is lifted to a gadget of `Ψ` one occurrence of a weight at a
time (Lemma 11.5); in the library this is the finiteness of the rays of the induced
grading of the retained two-power chart (`TwoPrimaryMarkLift.Open.finite_unmarkedRays_of_source`).
A gadget of `𝒲` is an official input with ordered ports of the induced palette
(`officialGadget`), whose fields are, up to nonzero numbers, the functions `f_d`.

* `blockWeightedGadgetValue_embed`: the value of a gadget with sides at colours of
  given sides is the value of the instance read on indices.
* `TwinnedHadamardBlock.twoPart_finiteType`: the "only if" half of Theorem 11.1(b).
* `TwinnedHadamardBlock.finiteTypeBlock_iff_twoPart`: Theorem 11.1(b).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

/-- An index read on a side: a row on the left, a column on the right. -/
def embedSide {n : ℕ} (s : Fin 2) (x : Fin n) : Fin n ⊕ Fin n := if s = 0 then .inl x else .inr x

theorem shore_embedSide {n : ℕ} (s : Fin 2) (x : Fin n) : shore (embedSide s x) = s := by
  unfold embedSide
  split_ifs with h
  · rw [h]; rfl
  · show (1 : Fin 2) = s; omega

theorem blockTable_embedSide {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (s s' : Fin 2) (a b : Fin n) :
    blockTable (Matrix.of fun x y => M x y) (embedSide s a) (embedSide s' b) =
      if s = 0 ∧ s' = 1 then M a b else if s = 1 ∧ s' = 0 then M b a else 0 := by
  unfold embedSide
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨s', rfl⟩ with rfl | rfl <;>
    simp [blockTable, Matrix.fromBlocks]

/-- Sums over the colourings with declared sides of the vertices of a set are sums
over their indices. -/
theorem sum_shoreWeight_embed {K : Type} [Field K] {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (s : A → Fin 2) (F : (A → Fin n ⊕ Fin n) → K) :
    ∑ y : A → Fin n ⊕ Fin n, (∏ v, shoreWeight (s v) (y v)) * F y =
      ∑ β : A → Fin n, F (fun v => embedSide (s v) (β v)) := by
  have inj : Function.Injective (fun (β : A → Fin n) (v : A) => embedSide (s v) (β v)) := by
    intro β β' h
    funext v
    have := congrFun h v
    simp only [embedSide] at this
    by_cases hs : s v = 0
    · simp only [hs, ite_true] at this; exact Sum.inl_injective this
    · simp only [hs, ite_false] at this; exact Sum.inr_injective this
  let S := Finset.univ.image fun (β : A → Fin n) (v : A) => embedSide (s v) (β v)
  calc ∑ y : A → Fin n ⊕ Fin n, (∏ v, shoreWeight (s v) (y v)) * F y
      = ∑ y ∈ S, (∏ v, shoreWeight (s v) (y v)) * F y := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        have : ¬ ∀ v, shore (y v) = s v := by
          intro all
          apply hy
          refine Finset.mem_image.mpr ⟨fun v => Sum.elim id id (y v), Finset.mem_univ _, ?_⟩
          funext v
          have hv := all v
          rcases h : y v with a | b
          · rw [h] at hv
            have e : s v = 0 := by rw [← hv]; rfl
            simp [embedSide, e, h]
          · rw [h] at hv
            have e : s v = 1 := by rw [← hv]; rfl
            simp [embedSide, e, h]
        push Not at this
        obtain ⟨v, hv⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [shoreWeight, hv]), zero_mul]
    _ = ∑ y ∈ S, F y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.prod_eq_one fun v _ => by simp [shoreWeight, shore_embedSide], one_mul]
    _ = _ := Finset.sum_image fun f _ g _ h => inj h

/-- **The weighted value at colours of the declared sides** is the value of the
instance read on the indices. -/
theorem blockWeightedGadgetValue_embed {K : Type} [Field K] {n p : ℕ} (M : Matrix (Fin n) (Fin n) K)
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin p ⊕ V) E) (sort : Fin p ⊕ V → Fin 2)
    (wt : V → Fin n ⊕ Fin n → K) (αT : Fin p → Fin n) :
    blockWeightedGadgetValue (Matrix.of fun x y => M x y) G sort wt
        (fun i => embedSide (sort (.inl i)) (αT i)) =
      ∑ β : V → Fin n, (∏ v, wt v (embedSide (sort (.inr v)) (β v))) *
        ∏ e, (if sort (G.src e) = 0 ∧ sort (G.dst e) = 1 then
            M (Sum.elim αT β (G.src e)) (Sum.elim αT β (G.dst e))
          else if sort (G.src e) = 1 ∧ sort (G.dst e) = 0 then
            M (Sum.elim αT β (G.dst e)) (Sum.elim αT β (G.src e)) else 0) := by
  have hdef : blockWeightedGadgetValue (Matrix.of fun x y => M x y) G sort wt
      (fun i => embedSide (sort (.inl i)) (αT i)) =
      ∑ f : {f : Fin p ⊕ V → Fin n ⊕ Fin n // ∀ v, shore (f v) = sort v},
        (∏ i, if f.val (.inl i) = embedSide (sort (.inl i)) (αT i) then (1 : K) else 0) *
          (∏ v, wt v (f.val (.inr v))) *
          ∏ e, blockTable (Matrix.of fun x y => M x y) (f.val (G.src e)) (f.val (G.dst e)) := by
    unfold blockWeightedGadgetValue
    congr!
  rw [hdef, sum_shore_subtype sort
    (fun f => (∏ i, if f (.inl i) = embedSide (sort (.inl i)) (αT i) then (1 : K) else 0) *
      (∏ v, wt v (f (.inr v))) *
      ∏ e, blockTable (Matrix.of fun x y => M x y) (f (G.src e)) (f (G.dst e))),
    sum_colourings_sumElim, Finset.sum_eq_single (fun i => embedSide (sort (.inl i)) (αT i))]
  · let y₀ : Fin p → Fin n ⊕ Fin n := fun i => embedSide (sort (.inl i)) (αT i)
    let F : (V → Fin n ⊕ Fin n) → K := fun z => (∏ v, wt v (z v)) *
      ∏ e, blockTable (Matrix.of fun x y => M x y) (Sum.elim y₀ z (G.src e)) (Sum.elim y₀ z (G.dst e))
    have step (z : V → Fin n ⊕ Fin n) :
        (∏ u, shoreWeight (sort u) (Sum.elim y₀ z u)) *
          ((∏ i, if Sum.elim y₀ z (.inl i) = y₀ i then (1 : K) else 0) *
            (∏ v, wt v (Sum.elim y₀ z (.inr v))) *
            ∏ e, blockTable (Matrix.of fun x y => M x y) (Sum.elim y₀ z (G.src e))
              (Sum.elim y₀ z (G.dst e))) =
        (∏ v, shoreWeight (sort (.inr v)) (z v)) * F z := by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Finset.prod_eq_one (fun i _ => by simp [y₀, shoreWeight, shore_embedSide])]
      simp only [F, ite_true, Finset.prod_const_one, one_mul]
    refine (Finset.sum_congr rfl fun z _ => step z).trans ?_
    rw [sum_shoreWeight_embed (fun v : V => sort (.inr v)) F]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [F]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    have h (u : Fin p ⊕ V) : Sum.elim y₀ (fun v => embedSide (sort (.inr v)) (β v)) u =
        embedSide (sort u) (Sum.elim αT β u) := by
      rcases u <;> rfl
    rw [h, h, blockTable_embedSide]
  · intro y _ hy
    refine Finset.sum_eq_zero fun z _ => ?_
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ embedSide (sort (.inl i)) (αT i) := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    have : (∏ j, if Sum.elim y z (.inl j) = embedSide (sort (.inl j)) (αT j) then (1 : K) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [this]; ring
  · simp

/-- **Lines from a finite set of rays.** If the tensors `T` lie on a finite set of
rays (or are zero), the nonzero multiples of their images under an embedding and a
fixed linear map lie on finitely many lines. -/
theorem lines_finite_of_rayset {K K' X Y : Type*} [Field K] [Field K'] [AddCommGroup Y]
    [Module K' Y] (ι : K →+* K') {Rs : Set (Submodule K (X → K))} (finite : Rs.Finite)
    (Ψ : (X → K') →ₗ[K'] Y) (S : Set Y)
    (hS : ∀ y ∈ S, ∃ (c : K') (T : X → K), (T = 0 ∨ SymPlGH.projectiveRay K T ∈ Rs) ∧
      y = c • Ψ (fun x => ι (T x))) :
    ((fun y => Submodule.span K' {y}) '' S).Finite := by
  let Φ : Submodule K (X → K) → Submodule K' Y := fun L =>
    if h : ∃ T, SymPlGH.projectiveRay K T = L then
      Submodule.span K' {Ψ fun x => ι (h.choose x)} else ⊥
  refine ((finite.image Φ).insert ⊥).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, T, hT, rfl⟩ := hS y hy
  by_cases hc : c = 0
  · left
    show Submodule.span K' {c • _} = ⊥
    rw [hc, zero_smul]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  rcases hT with zero | mem
  · left
    have : (fun x => ι (T x)) = 0 := by rw [zero]; funext x; simp
    show Submodule.span K' {c • Ψ _} = ⊥
    rw [this, map_zero, smul_zero]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  right
  refine ⟨SymPlGH.projectiveRay K T, mem, ?_⟩
  have h : ∃ T', SymPlGH.projectiveRay K T' = SymPlGH.projectiveRay K T := ⟨_, rfl⟩
  simp only [Φ, dite_eq_left h]
  show _ = Submodule.span K' {c • _}
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]
  have e := span_map_eq_of_projectiveRay_eq ι h.choose_spec
  have := congrArg (Submodule.map Ψ) e
  simp only [Submodule.map_span, Set.image_singleton] at this
  exact this

/-- **A powered field is a nonzero multiple of a two-power field.** If the powers of
the values `M a x` are a field `F` on a nonempty support and zero off it, and the
values are `u a * f x` with `f x ^ P = f x`, where `f = 0` whenever every value is
zero, then `F` is a nonzero multiple of `f`. -/
theorem exists_scale_of_powered {K : Type*} [Field K] (ι : K →+* Qbar) {m n P : ℕ}
    (M : Fin m → Fin n → K) (F : Fin n → K) (S : Finset (Fin m))
    (nonempty : S.Nonempty) (read : ∀ a x, M a x ^ P = if a ∈ S then F x else 0)
    (u : Fin m → Qbar) (f : Fin n → Qbar) (scale : ∀ a x, ι (M a x) = u a * f x)
    (fP : ∀ x, f x ^ P = f x) (zero : (∀ a x, ι (M a x) = 0) → ∀ x, f x = 0) :
    ∃ c : Qbar, c ≠ 0 ∧ ∀ x, ι (F x) = c * f x := by
  have powered (a : Fin m) (x : Fin n) : ι (M a x ^ P) = u a ^ P * f x := by
    rw [map_pow, scale, mul_pow, fP]
  by_cases hf : ∀ x, f x = 0
  · refine ⟨1, one_ne_zero, fun x => ?_⟩
    obtain ⟨a₀, ha₀⟩ := nonempty
    have h := powered a₀ x
    rw [read, hf] at h
    simp only [ha₀, ite_true, mul_zero] at h
    rw [h, hf, mul_zero]
  push Not at hf
  obtain ⟨x₀, hx₀⟩ := hf
  have live : ¬ ∀ a x, ι (M a x) = 0 := fun h => hx₀ (zero h x₀)
  push Not at live
  obtain ⟨a, x₁, hx₁⟩ := live
  have ua : u a ≠ 0 := by
    intro h; apply hx₁; rw [scale, h, zero_mul]
  have mem : a ∈ S := by
    by_contra out
    have h := powered a x₀
    rw [read] at h
    simp only [out, ite_false, map_zero] at h
    exact mul_ne_zero (pow_ne_zero _ ua) hx₀ h.symm
  refine ⟨u a ^ P, pow_ne_zero _ ua, fun x => ?_⟩
  have h := powered a x
  rw [read] at h
  simp only [mem, ite_true] at h
  exact h

/-- **Finite type of `𝒲` from a palette with the fields `f_d`.** If an exact
presentation has the block `C` and, for every degree `d`, a left and a right field
that are nonzero multiples of `f_d` and `f'_d` with grade `d` modulo `2^t`, and the
unmarked rays of its palette are finite, then the two-power part `𝒲` has finite
type: every gadget of `𝒲` is a nonzero multiple of an official gadget. -/
theorem twoPart_finiteType_of_palette {n : ℕ} {P : Presentation n n} (R : ResiduePalette P)
    (Cm : Matrix (Fin n) (Fin n) Qbar) {t : ℕ} (ht : 0 < t) (hadC : IsButsonHadamard Cm)
    (innerRoots : ∀ x y, Cm x y ^ (2 ^ t : ℕ) = 1) (f : Fin 2 → ℕ → Fin n → Qbar)
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (block : ∀ x y, P.field.intoQbar (P.block x y) = Cm x y)
    (κ : Fin 2 → ℕ → Qbar) (κne : ∀ s d, κ s d ≠ 0)
    (mk0 : ℕ → Fin P.leftFields.length) (mk1 : ℕ → Fin P.rightFields.length)
    (fieldL : ∀ d x, P.field.intoQbar (P.leftFields.get (mk0 d) x) = κ 0 d * f 0 d x)
    (fieldR : ∀ d y, P.field.intoQbar (P.rightFields.get (mk1 d) y) = κ 1 d * f 1 d y)
    (orderL : R.leftOrder = 2 ^ t) (orderR : R.rightOrder = 2 ^ t)
    (gradeL : ∀ d, ((R.left_grade (mk0 d) : ℕ) : ZMod (2 ^ t)) = d)
    (gradeR : ∀ d, ((R.right_grade (mk1 d) : ℕ) : ZMod (2 ^ t)) = d)
    (finite : ∀ (k : ℕ) (word : Fin k → Bool), (ResidueBoundaryGadget.unmarkedRays R word).Finite) :
    (twoPart Cm ht hadC innerRoots f froot).FiniteType := by
  intro k word deg
  let φ := SymPlGH.Bridge.qbarComplexEmbedding
  let ι : P.field.K →+* ℂ := φ.comp P.field.intoQbar
  let bw : Fin k → Bool := fun i => decide (word i = 1)
  have hside (i : Fin k) : wordSide bw i = word i := by
    unfold wordSide
    rcases Fin.exists_fin_two.mp ⟨word i, rfl⟩ with h | h <;> simp [bw, h]
  let embedT : (Fin k → Fin n) → (Fin k → Fin n ⊕ Fin n) := fun α i => embedSide (word i) (α i)
  refine lines_finite_of_rayset ι (finite k bw) (LinearMap.funLeft ℂ ℂ embedT) _ ?_
  rintro _ ⟨Γ, bip, sides, -, rfl⟩
  choose ds hds using Γ.weight_mem
  let sort' : Γ.V → Fin 2 := fun v => Γ.side (.inr v)
  have full : fullSort bw sort' = Γ.side := by
    funext u
    rcases u with i | v
    · show wordSide bw i = _; rw [hside, sides]
    · rfl
  have bip' : ∀ e, fullSort bw sort' (Γ.graph.src e) ≠ fullSort bw sort' (Γ.graph.dst e) := by
    rw [full]; exact bip
  let mL : Γ.V → List (Fin P.leftFields.length) := fun v => (ds v).map mk0
  let mR : Γ.V → List (Fin P.rightFields.length) := fun v => (ds v).map mk1
  have castDeg (v : Γ.V) : (((ds v).sum : ℕ) : ZMod (2 ^ t)) = (vertexDegree Γ.graph (.inr v) : ℕ) :=
    (hds v).1
  have legL : ∀ v, sort' v = 0 →
      ((mL v).map R.left_grade).sum % R.leftOrder = vertexDegree Γ.graph (.inr v) % R.leftOrder := by
    intro v _
    rw [orderL, ← ZMod.natCast_eq_natCast_iff', ← castDeg, Nat.cast_list_sum, Nat.cast_list_sum,
      List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun d _ => gradeL d
  have legR : ∀ v, ¬ sort' v = 0 →
      ((mR v).map R.right_grade).sum % R.rightOrder = vertexDegree Γ.graph (.inr v) % R.rightOrder := by
    intro v _
    rw [orderR, ← ZMod.natCast_eq_natCast_iff', ← castDeg, Nat.cast_list_sum, Nat.cast_list_sum,
      List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun d _ => gradeR d
  let H := officialGadget R bip' Γ.drawing.some mL mR legL legR
  have unmarked : H.UnmarkedTerminals := by
    constructor
    · rintro j ⟨i, hi⟩
      exact (officialGadget_leftMarks R bip' Γ.drawing.some mL mR legL legR hi).trans rfl
    · rintro j ⟨i, hi⟩
      exact (officialGadget_rightMarks R bip' Γ.drawing.some mL mR legL legR hi).trans rfl
  let Λ : Γ.V → Qbar := fun v => ((ds v).map (κ (sort' v))).prod
  have Λne (v : Γ.V) : Λ v ≠ 0 := by
    refine List.prod_ne_zero ?_
    intro h
    obtain ⟨d, -, hd⟩ := List.mem_map.mp h
    exact κne _ d hd
  have wread (v : Γ.V) (s : Fin 2) (x : Fin n) :
      P.field.intoQbar (officialWeight mL mR v (embedSide s x)) =
        ((ds v).map (κ s)).prod * ((ds v).map fun d => f s d x).prod := by
    rw [← List.prod_map_mul]
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · show P.field.intoQbar (((mL v).map fun k => P.leftFields.get k x).prod) = _
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun d _ => fieldL d x
    · rw [show embedSide (1 : Fin 2) x = .inr x by simp [embedSide]]
      show P.field.intoQbar (((mR v).map fun k => P.rightFields.get k x).prod) = _
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun d _ => fieldR d x
  have key (α : Fin k → Fin n) :
      ι (H.tensor (embedT α)) = φ (∏ v, Λ v) * Γ.value α := by
    have hembed : embedT α = fun i => embedSide (fullSort bw sort' (.inl i)) (α i) := by
      funext i
      show _ = embedSide (wordSide bw i) _
      rw [hside]
    show φ (P.field.intoQbar (H.tensor (embedT α))) = _
    rw [officialGadget_tensor R bip' Γ.drawing.some mL mR legL legR, hembed,
      blockWeightedGadgetValue_embed (fun x y => P.field.intoQbar (P.block x y))]
    unfold WeightedGadget.value
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, map_prod, map_prod, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [wread, (hds v).2, map_mul]
      rfl
    · refine Finset.prod_congr rfl fun e _ => ?_
      have hb := bip e
      rw [full]
      generalize Γ.side (Γ.graph.src e) = s at hb ⊢
      generalize Γ.side (Γ.graph.dst e) = s' at hb ⊢
      rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨s', rfl⟩ with rfl | rfl
      · exact absurd rfl hb
      · simp [WeightedHadamard.read, twoPart, block]; rfl
      · simp [WeightedHadamard.read, twoPart, block]; rfl
      · exact absurd rfl hb
  have Λne' : φ (∏ v, Λ v) ≠ 0 :=
    (map_ne_zero φ).mpr (Finset.prod_ne_zero_iff.mpr fun v _ => Λne v)
  refine ⟨(φ (∏ v, Λ v))⁻¹, H.tensor, ?_, ?_⟩
  · by_cases h0 : H.tensor = 0
    · exact .inl h0
    · exact .inr ⟨H.tensor, ⟨H, unmarked, h0, rfl⟩, rfl⟩
  · funext α
    rw [Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul, key, ← mul_assoc, inv_mul_cancel₀ Λne',
      one_mul]

namespace TwinnedHadamardBlock

open SymPlGH.TwoSorted.TwinPhaseCompletionData

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock Ψ}

/-- **Theorem 11.1(b), "only if".** In the standing hypothesis of Section 11 (with
the moments in product form, `f_d = 0` for a moment that is zero), if `Ψ` has
finite type then its two-power part `𝒲` has finite type. -/
theorem twoPart_finiteType (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t) (ht : 0 < t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (zeroL : ∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ x, f 0 d x = 0)
    (zeroR : ∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ x, f 1 d x = 0) :
    (twoPart Cm ht hadC innerRoots f froot).FiniteType := by
  let S : Finset Qbar := Finset.univ.image (fun p : Fin m × Fin m => χ p.1 p.2) ∪
    Finset.univ.image (fun p : Fin n × Fin n => Cm p.1 p.2)
  obtain ⟨C, hS⟩ := T.exists_completion S hN
  have χmem (i j : Fin m) : χ i j ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have Cmem (i j : Fin n) : Cm i j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  let A : Matrix (Fin m) (Fin m) C.field.K := fun i j => (hS _ (χmem i j)).choose
  let Cf : Matrix (Fin n) (Fin n) C.field.K := fun i j => (hS _ (Cmem i j)).choose
  have Aread (i j : Fin m) : C.field.intoQbar (A i j) = χ i j := (hS _ (χmem i j)).choose_spec
  have Cread (i j : Fin n) : C.field.intoQbar (Cf i j) = Cm i j := (hS _ (Cmem i j)).choose_spec
  have inj := C.intoQbar_injective
  have nPos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).2.elim0
    · exact h
  have tensorF (i j : Fin T.order) :
      C.data.core i j = A (row i).1 (column j).1 * Cf (row i).2 (column j).2 :=
    inj (by rw [map_mul, Aread, Cread, C.core_read, tensor])
  have outerF (i j : Fin m) : A i j ^ oddPeriod = 1 :=
    inj (by rw [map_pow, map_one, Aread, outerRoots])
  have innerF (i j : Fin n) : Cf i j ^ (2 ^ t : ℕ) = 1 :=
    inj (by rw [map_pow, map_one, Cread, innerRoots])
  have readF (i j : Fin m) : C.field.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ) := by
    rw [C.complexEmbedding_eq, Aread, read]
  have hadCF : (Cf.map C.field.complexEmbedding).IsHadamard := by
    let φ := SymPlGH.Bridge.qbarComplexEmbedding
    have Ltors (a b : Fin n) : (Cm.map φ) a b ^ (2 ^ t) = 1 := by
      rw [Matrix.map_apply, ← map_pow, innerRoots a b, map_one]
    exact SymPlGH.Structure.Primary.hadamard_of_gauge (by positivity) nPos Cf (Cm.map φ)
      (IsButsonHadamard.map φ hadC) Ltors (fun _ => 1) (fun _ => 1)
      (fun _ => one_pow _) (fun _ => one_pow _)
      (fun a b => by rw [C.complexEmbedding_eq, Cread]; simp [φ])
  have roots (side' : Bool) (d' : ℕ) (i : Fin T.order) :
      C.data.normalizedMomentAt side' d' i = 0 ∨
        C.data.normalizedMomentAt side' d' i ^ (oddPeriod * 2 ^ t) = 1 := by
    rw [← period]; exact C.roots hN ft side' d' i
  have periodic : ∀ i j, C.data.core i j ^ C.data.period = 1 := C.periodic hN
  have wide : 2 ≤ C.data.period := by rw [C.period_eq]; exact hN.two_le
  have divides : C.data.period ∣ oddPeriod * 2 ^ t := by rw [C.period_eq, period]
  obtain ⟨rect, leftCoset, rightCoset⟩ := C.data.momentSupport_of_binaryTorsion A Cf row column
    oddRows oddColumns (N := oddPeriod * 2 ^ t) (Nat.mul_pos oddPeriodOdd.pos (by positivity)) oddG
    tensorF innerF readF (C.hadamard hN) T.order_pos periodic wide roots (C.torsion ft)
    (C.twinLeft hN) (C.twinRight hN) C.leftOnto C.rightOnto
  have laws := SymPlGH.Evaluation.Sorted.phaseNecessity C.data A Cf row column
    oddRows oddColumns oddPeriod t T.order_pos oddPeriodOdd (C.coupon_eq.trans C.period_eq.symm)
    (C.reduced hN) C.zeroth periodic (C.hadamard hN) tensorF outerF innerF hadCF oddG readF divides
    roots (fun _ word => C.finiteRays hN ft word) rect leftCoset rightCoset
  have odd3 : Odd (oddPeriod * 3) := oddPeriodOdd.mul (by decide)
  have wide3 : 1 < oddPeriod * 3 := by have := oddPeriodOdd.pos; omega
  have outer3 (i j : Fin m) : A i j ^ (oddPeriod * 3) = 1 := by rw [pow_mul, outerF, one_pow]
  have parent3 : C.data.period ∣ oddPeriod * 3 * 2 ^ t := divides.trans ⟨3, by ring⟩
  have roots3 (side : Bool) (d' : ℕ) (i : Fin T.order) : C.data.normalizedMomentAt side d' i = 0 ∨
      C.data.normalizedMomentAt side d' i ^ (oddPeriod * 3 * 2 ^ t) = 1 := by
    rcases roots side d' i with zero | one
    · exact .inl zero
    · exact .inr (by rw [show oddPeriod * 3 * 2 ^ t = oddPeriod * 2 ^ t * 3 by ring, pow_mul, one,
        one_pow])
  obtain ⟨L, O, W, oddMark, two, oddEq, inner, -, discarded, retained, gauge, -, -, -, -, -⟩ :=
    C.data.exists_twoPrimaryOddWordCertificates_of_momentLaws A Cf row column T.order_pos
      (oddPeriod * 3) odd3 t tensorF outer3 innerF hadCF oddRows oddColumns oddG readF parent3 roots3
      (MomentLaws.mul C.data row column laws 3) wide3 (fun side => C.finiteRays hN ft _)
  let ι := C.field.intoQbar
  have rowRead : (L.powered.onShore false).rowNumber = row :=
    Equiv.ext fun i => Prod.ext (by simpa using discarded false i) (by simpa using retained false i)
  have colRead : (L.powered.onShore true).rowNumber = column :=
    Equiv.ext fun i => Prod.ext (by simpa using discarded true i) (by simpa using retained true i)
  have gaugeOne (side : Bool) (i : Fin T.order) : (L.powered.onShore side).leftGauge i = 1 := by
    have := O.gauge_projection side i
    rw [gauge, one_pow] at this
    exact this.symm
  have powerTwo (z : Qbar) (hz : z = 0 ∨ z ^ (2 ^ t : ℕ) = 1) : z ^ L.period.power = z := by
    rcases hz with h | h
    · rw [h, zero_pow L.period.power_pos.ne']
    · have hm := L.period.power_mod_two
      rw [two] at hm
      have h1 : 1 % 2 ^ t = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow ht.ne')
      conv_lhs => rw [← Nat.mod_add_div L.period.power (2 ^ t)]
      rw [hm, h1, pow_add, pow_mul, h, one_pow, mul_one, pow_one]
  let markL : ℕ → ShoreMark C.data.normalizedCompletedPresentation false := fun d =>
    Fin.cast C.data.normalizedCompleted_leftFields_length.symm (C.data.degreeResidue d)
  let markR : ℕ → ShoreMark C.data.normalizedCompletedPresentation true := fun d =>
    Fin.cast C.data.normalizedCompleted_rightFields_length.symm (C.data.degreeResidue d)
  have read0 (d : ℕ) (a : Fin m) (x : Fin n) :
      C.data.normalizedMomentAt false d (row.symm (a, x)) ^ L.period.power =
        if a ∈ L.discardedSupport false (markL d) then L.projectedField false (markL d) x else 0 := by
    have fr := L.fieldRead false (markL d) a x
    simp only [TwoPrimaryPoweredBlock.referencePhase, gaugeOne, one_pow, mul_one, rowRead] at fr
    rw [← fr]
    simp only [markL, numberedMarkTable, normalizedCompletedPresentation, List.get_ofFn]
    rfl
  have read1 (d : ℕ) (a : Fin m) (y : Fin n) :
      C.data.normalizedMomentAt true d (column.symm (a, y)) ^ L.period.power =
        if a ∈ L.discardedSupport true (markR d) then L.projectedField true (markR d) y else 0 := by
    have fr := L.fieldRead true (markR d) a y
    simp only [TwoPrimaryPoweredBlock.referencePhase, gaugeOne, one_pow, mul_one, colRead] at fr
    rw [← fr]
    simp only [markR, numberedMarkTable, normalizedCompletedPresentation, List.get_ofFn]
    rfl
  have scaleL (d : ℕ) : ∃ κ : Qbar, κ ≠ 0 ∧ ∀ x, ι (L.projectedField false (markL d) x) = κ * f 0 d x := by
    refine exists_scale_of_powered ι
      (fun a x => C.data.normalizedMomentAt false d (row.symm (a, x))) _ _
      (L.discardedNonempty false (markL d)) (read0 d)
      (fun a => (ι (C.divisor false d))⁻¹ * (c d * g d a)) (f 0 d) ?_ (fun x => powerTwo _ (froot 0 d x)) ?_
    · intro a x
      have e := C.moment_eq false d (row.symm (a, x))
      simp only [Bool.false_eq_true, ite_false, map_mul] at e
      rw [left] at e
      have hD : ι (C.divisor false d) ≠ 0 := (map_ne_zero ι).mpr (C.divisor_ne_zero false d)
      show ι _ = _
      field_simp
      rw [e]; ring
    · intro all
      refine zeroL d fun i => ?_
      have e := C.moment_eq false d i
      simp only [Bool.false_eq_true, ite_false, map_mul] at e
      rw [e]
      have := all (row i).1 (row i).2
      simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
      rw [this, mul_zero]
  have scaleR (d : ℕ) : ∃ κ : Qbar, κ ≠ 0 ∧ ∀ y, ι (L.projectedField true (markR d) y) = κ * f 1 d y := by
    refine exists_scale_of_powered ι
      (fun a y => C.data.normalizedMomentAt true d (column.symm (a, y))) _ _
      (L.discardedNonempty true (markR d)) (read1 d)
      (fun a => (ι (C.divisor true d))⁻¹ * (c' d * g' d a)) (f 1 d) ?_ (fun y => powerTwo _ (froot 1 d y)) ?_
    · intro a y
      have e := C.moment_eq true d (column.symm (a, y))
      simp only [ite_true, map_mul] at e
      rw [right] at e
      have hD : ι (C.divisor true d) ≠ 0 := (map_ne_zero ι).mpr (C.divisor_ne_zero true d)
      show ι _ = _
      field_simp
      rw [e]; ring
    · intro all
      refine zeroR d fun i => ?_
      have e := C.moment_eq true d i
      simp only [ite_true, map_mul] at e
      rw [e]
      have := all (column i).1 (column i).2
      simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
      rw [this, mul_zero]
  let κ : Fin 2 → ℕ → Qbar := fun s d => if s = 0 then (scaleL d).choose else (scaleR d).choose
  have κ0 (d : ℕ) : κ 0 d = (scaleL d).choose := by simp [κ]
  have κ1 (d : ℕ) : κ 1 d = (scaleR d).choose := by simp [κ]
  have κne (s : Fin 2) (d : ℕ) : κ s d ≠ 0 := by
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · rw [κ0]; exact (scaleL d).choose_spec.1
    · rw [κ1]; exact (scaleR d).choose_spec.1
  let mk0 : ℕ → ShoreMark L.inducedPalette false := fun d => (L.sourceLabel false).symm (markL d)
  let mk1 : ℕ → ShoreMark L.inducedPalette true := fun d => (L.sourceLabel true).symm (markR d)
  have fieldL (d : ℕ) (x : Fin n) :
      ι (L.inducedPalette.leftFields.get (mk0 d) x) = κ 0 d * f 0 d x := by
    have h := L.inducedMark_read false (mk0 d) x
    rw [Equiv.apply_symm_apply] at h
    show ι (numberedMarkTable _ false (mk0 d) x) = _
    rw [h, κ0]
    exact (scaleL d).choose_spec.2 x
  have fieldR (d : ℕ) (y : Fin n) :
      ι (L.inducedPalette.rightFields.get (mk1 d) y) = κ 1 d * f 1 d y := by
    have h := L.inducedMark_read true (mk1 d) y
    rw [Equiv.apply_symm_apply] at h
    show ι (numberedMarkTable _ true (mk1 d) y) = _
    rw [h, κ1]
    exact (scaleR d).choose_spec.2 y
  have gradeOrderEq : C.data.gradeOrder = N := by
    unfold TwinPhaseCompletionData.gradeOrder
    rw [C.coupon_eq, C.period_eq, Nat.gcd_self]
  have twoDvd : 2 ^ t ∣ N := ⟨oddPeriod, by rw [period]; ring⟩
  have projected (side : Bool) : L.projectedOrder side = 2 ^ t := by
    cases side
    · show Nat.gcd C.data.gradeOrder (2 ^ L.period.twoExponent) = 2 ^ t
      rw [gradeOrderEq, two]
      exact Nat.gcd_eq_right twoDvd
    · show Nat.gcd C.data.gradeOrder (2 ^ L.period.twoExponent) = 2 ^ t
      rw [gradeOrderEq, two]
      exact Nat.gcd_eq_right twoDvd
  have gradeMod (side : Bool) (d : ℕ) :
      ((d % C.data.period % C.data.gradeOrder % L.projectedOrder side : ℕ) : ZMod (2 ^ t)) = d := by
    rw [ZMod.natCast_eq_natCast_iff', projected, Nat.mod_mod,
      Nat.mod_mod_of_dvd _ (by rw [gradeOrderEq]; exact twoDvd),
      Nat.mod_mod_of_dvd _ (by rw [C.period_eq]; exact twoDvd)]
  have gradeL (d : ℕ) : ((L.inducedGrading.left_grade (mk0 d) : ℕ) : ZMod (2 ^ t)) = d := by
    have e : L.inducedGrading.left_grade (mk0 d) =
        d % C.data.period % C.data.gradeOrder % L.projectedOrder false := by
      show L.projectedGrade false (L.sourceLabel false ((L.sourceLabel false).symm (markL d))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [e]; exact gradeMod false d
  have gradeR (d : ℕ) : ((L.inducedGrading.right_grade (mk1 d) : ℕ) : ZMod (2 ^ t)) = d := by
    have e : L.inducedGrading.right_grade (mk1 d) =
        d % C.data.period % C.data.gradeOrder % L.projectedOrder true := by
      show L.projectedGrade true (L.sourceLabel true ((L.sourceLabel true).symm (markR d))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [e]; exact gradeMod true d
  refine twoPart_finiteType_of_palette L.inducedGrading Cm ht hadC innerRoots f froot ?_ κ κne
    mk0 mk1 fieldL fieldR (projected false) (projected true) gradeL gradeR
    (fun k word => TwoPrimaryMarkLift.Open.finite_unmarkedRays_of_source L T.order_pos
      (C.finiteRays hN ft word))
  intro x y
  show ι (L.projectedBlock x y) = _
  rw [inner]
  exact Cread x y

variable (T) in
/-- **Theorem 11.1(b).** In the standing hypothesis of Section 11 (the split
`K = χ ⊗ C` with `χ` the character table of an odd abelian group, the moments in
product form with odd parts of form (Q) and `f_d = 0` for a moment that is zero),
`Ψ` has finite type if and only if its two-power part `𝒲` has finite type. -/
theorem finiteTypeBlock_iff_twoPart {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t) (ht : 0 < t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (zeroL : ∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ x, f 0 d x = 0)
    (zeroR : ∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ x, f 1 d x = 0) :
    FiniteTypeBlock (Matrix.of Ψ) ↔ (twoPart Cm ht hadC innerRoots f froot).FiniteType :=
  ⟨fun ft => twoPart_finiteType ft hN oddPeriodOdd period ht χ Cm row column oddRows oddColumns oddG
      read outerRoots hadC innerRoots tensor c c' g g' f left right froot zeroL zeroR,
    fun hW => T.finiteTypeBlock_of_twoPart hN period ht χ Cm row column oddRows oddColumns read hadC
      innerRoots tensor c c' g g' f left right gq gq' froot hW⟩

end TwinnedHadamardBlock

end SymPlGH.Paper

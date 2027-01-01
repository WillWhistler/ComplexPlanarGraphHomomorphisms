module

public import SymPlGH.Paper.RealHadamard.MarksTwin
public import SymPlGH.FiniteType.SortedCriterion

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twinned double with marks: finitely many rays

Section 8. Let `H` be a real Hadamard matrix of order
`q > 0`. Its sorted edge is `B((a,u),(b,v)) = (-1)^(u+v) H(a,b)` on the
colours `(a,u) ∈ [q] × 𝔽₂` of each shore; the symmetric double of `B` is the
twinned double `M(H)`.

* At one or two distinct cofacial marks, the tables of `M(H)` in ordinary mode
  take, on each graph, values in `{0, c, -c}` for one rational `c`; hence they
  lie on finitely many rays.
* In sorted mode the same holds at two marks of the row shore, so these
  tables are flat. The edge `B` is a periodic lift (classes the index `a`,
  phases `(-1)^u`, core `H`), and the boundary criterion for sheets
  (Theorem 7.1) gives physical finite raw type of `B` at every
  boundary.

The values come from the Euler reduction with at most two pins
(`pinnedFlat_of_card_le`); the plane drawing of a marked graph gives the
planarity used there.
-/

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.FiniteType SymPlGH SymPlGH.Assembly

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

section Rays

/-- Arrays with values in `{0, c, -c}` for some `c` lie on finitely many rays. -/
theorem finite_rays_of_sign_form {I : Type} [Fintype I] (S : Set (I → ℚ))
    (h : ∀ f ∈ S, ∃ c : ℚ, ∀ x, ∃ ε : ℤ, IsSign ε ∧ f x = c * ε) :
    (SymPlGH.projectiveRay ℚ '' S).Finite := by
  classical
  let sgn : Fin 3 → ℚ := ![0, 1, -1]
  have hT : (Set.range fun g : I → Fin 3 => fun x => sgn (g x)).Finite := Set.finite_range _
  refine ((hT.image (SymPlGH.projectiveRay ℚ))).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, hc⟩ := h f hf
  choose ε hεs hε using hc
  have hidx : ∀ x, ∃ i : Fin 3, sgn i = (ε x : ℚ) := by
    intro x
    rcases hεs x with h0 | h0 | h0
    · exact ⟨0, by simp [sgn, h0]⟩
    · exact ⟨1, by simp [sgn, h0]⟩
    · exact ⟨2, by simp [sgn, h0]⟩
  choose idx hidx using hidx
  by_cases hc0 : c = 0
  · refine ⟨fun x => sgn 0, ⟨fun _ => 0, rfl⟩, ?_⟩
    have hf0 : f = fun x => sgn 0 := by
      funext x
      rw [hε x, hc0, zero_mul]
      simp [sgn]
    rw [hf0]
  · refine ⟨fun x => sgn (idx x), ⟨idx, rfl⟩, ?_⟩
    have hfc : f = c • fun x => sgn (idx x) := by
      funext x
      rw [hε x, Pi.smul_apply, smul_eq_mul, hidx x]
    rw [hfc, SymPlGH.projectiveRay_smul_nonzero ℚ c hc0]

/-- Arrays with values in `{0, c, -c}` have torsion ratios. -/
theorem hasTorsionRatios_of_sign_form {I : Type} (f : I → ℚ) (c : ℚ)
    (h : ∀ x, ∃ ε : ℤ, IsSign ε ∧ f x = c * ε) : HasTorsionRatios f := by
  intro i j hi hj
  obtain ⟨εi, hεi, hi'⟩ := h i
  obtain ⟨εj, hεj, hj'⟩ := h j
  rw [hi'] at hi ⊢
  rw [hj'] at hj ⊢
  have hc : c ≠ 0 := fun h0 => hi (by rw [h0, zero_mul])
  have hmo : IsOfFinOrder (-1 : ℚ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by norm_num⟩
  have hone : IsOfFinOrder (1 : ℚ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by norm_num, by norm_num⟩
  rcases hεi with rfl | rfl | rfl <;> rcases hεj with rfl | rfl | rfl <;>
    simp_all

end Rays

section Marked

/-- A sum over a subtype is the sum of the indicator-weighted terms, for any
finite-type structure on the subtype. -/
theorem sum_subtype_eq_sum_ite {A R : Type} [Fintype A] [AddCommMonoid R] {p : A → Prop}
    [DecidablePred p] {inst : Fintype {a // p a}} {w : A → R} :
    @Finset.sum _ _ _ (@Finset.univ _ inst) (fun a => w a.1) = ∑ a, if p a then w a else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun x => by simp) w]

theorem colour_indicator {q : ℕ} (c y : Colour q) :
    ((if c.1 = y.1 then (1 : ℤ) else 0) * (if c.2.1 = y.2.1 then 1 else 0)) *
      (if c.2.2 = y.2.2 then 1 else 0) = if c = y then 1 else 0 := by
  obtain ⟨s, a, u⟩ := c
  obtain ⟨s', a', u'⟩ := y
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

variable {m : ℕ} {V E : Type} [Fintype V] [Fintype E]

theorem card_isLeft :
    (Finset.univ.filter fun w : Fin m ⊕ V => w.isLeft = true).card = m := by
  have : (Finset.univ.filter fun w : Fin m ⊕ V => w.isLeft = true) =
      (Finset.univ : Finset (Fin m)).map Function.Embedding.inl := by
    ext w
    cases w <;> simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The weight at a vertex of a marked graph: a mark admits only its colour. -/
def markWeight {C : Type} [DecidableEq C] (x : Fin m → C) : Fin m ⊕ V → C → ℤ
  | .inl i, c => if c = x i then 1 else 0
  | .inr _, _ => 1

theorem sum_sumElim {C : Type} [Fintype C] [DecidableEq C] [DecidableEq V] (x : Fin m → C)
    (F : (Fin m ⊕ V → C) → ℤ) :
    ∑ colour : V → C, F (Sum.elim x colour) =
      ∑ g : Fin m ⊕ V → C, (∏ w, markWeight x w (g w)) * F g := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin m) V C).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun colour _ => ?_
  rw [Fintype.sum_eq_single x]
  · simp [Fintype.prod_sum_type, markWeight, Equiv.sumArrowEquivProdArrow]
  · intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ i)]
    · ring
    · simp [markWeight, hi]

end Marked

section Ordinary

variable {m : ℕ} {V E : Type} [Fintype V] [Fintype E]

/-- The pin data of a boundary colouring `x` of `M(H)`, extended to the
private vertices by a fixed colour. -/
def markData (x₀ : Colour q) (x : Fin m → Colour q) : Fin m ⊕ V → Colour q :=
  Sum.elim x fun _ => x₀

omit [Fintype V] in
theorem fullWeight_markData [DecidableEq V] (x₀ : Colour q) (x : Fin m → Colour q)
    (w : Fin m ⊕ V) (c : Colour q) :
    fullWeight (fun w s => if w.isLeft then (if s = (markData (V := V) x₀ x w).1 then 1 else 0)
        else 1) (fun w => w.isLeft) (fun w => (markData x₀ x w).2.1)
        (fun w => (markData x₀ x w).2.2) w c = markWeight x w c := by
  obtain ⟨s, a, u⟩ := c
  cases w with
  | inl i =>
    simp only [fullWeight, pinWeight, bitPin, markData, markWeight, Sum.isLeft_inl, ite_true,
      Sum.elim_inl]
    exact colour_indicator (s, a, u) (x i)
  | inr v => simp [fullWeight, pinWeight, bitPin, markWeight]

/-- **Ordinary tables of `M(H)` at one or two marks.** On every plane graph
with at most two distinct cofacial marks the boundary table of the twinned
double takes values in `{0, c, -c}` for one rational `c`. -/
theorem ordinary_table_form (hH : IsRealHadamard H) (hq : 0 < q) (hm : m ≤ 2)
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (hG : Nonempty (OrderedBoundaryDrawing G)) :
    ∃ c : ℚ, ∀ x, ∃ ε : ℤ, IsSign ε ∧
      boundaryGraphValue G (fun _ => (twinnedDouble H).map (Int.castRingHom ℚ))
        (fun _ => 1) x = c * ε := by
  classical
  obtain ⟨d⟩ := hG
  let G' : MultiGraph (Fin m ⊕ V) E := fromPlanarHomGraph G
  have hplane : G'.IsPlane := fromPlanarHomGraph_isPlane ⟨d.drawing⟩
  have hpins : (Finset.univ.filter fun w : Fin m ⊕ V => w.isLeft = true).card ≤ 2 := by
    rw [card_isLeft]; exact hm
  obtain ⟨c, hc⟩ := ordinary_value_form hH hplane (fun w => w.isLeft) hpins
  refine ⟨c, fun x => ?_⟩
  let x₀ : Colour q := (false, ⟨0, hq⟩, false)
  obtain ⟨ε, hε, hval⟩ := hc (fun w => (markData x₀ x w).1) (fun w => (markData x₀ x w).2.1)
    (fun w => (markData x₀ x w).2.2)
  refine ⟨ε, hε, ?_⟩
  have hz : boundaryGraphValue G (fun _ => (twinnedDouble H).map (Int.castRingHom ℚ))
      (fun _ => 1) x =
      ((∑ colour : V → Colour q, ∏ e, twinnedDouble H (Sum.elim x colour (G.src e))
        (Sum.elim x colour (G.dst e)) : ℤ) : ℚ) := by
    simp [boundaryGraphValue, Matrix.map_apply]
  rw [hz, sum_sumElim x (fun g => ∏ e, twinnedDouble H (g (G.src e)) (g (G.dst e)))]
  have hw : ∀ g : Fin m ⊕ V → Colour q, ∏ w, markWeight x w (g w) =
      ∏ w, fullWeight (fun w s => if w.isLeft then (if s = (markData x₀ x w).1 then 1 else 0)
        else 1) (fun w => w.isLeft) (fun w => (markData x₀ x w).2.1)
        (fun w => (markData x₀ x w).2.2) w (g w) :=
    fun g => Finset.prod_congr rfl fun w _ => (fullWeight_markData x₀ x w (g w)).symm
  simp_rw [hw]
  exact_mod_cast hval

/-- **The unary and binary tables of `M(H)` lie on finitely many rays**
(Section 8): at one mark and at two distinct cofacial
marks, the boundary tables of the twinned double in ordinary mode have
finitely many rays. -/
theorem twinnedDouble_marked_rays_finite (hH : IsRealHadamard H) (hq : 0 < q) {m : ℕ}
    (hm : m ≤ 2) :
    (SymPlGH.projectiveRay ℚ ''
      ordinaryMarkedTensors ((twinnedDouble H).map (Int.castRingHom ℚ)) m).Finite := by
  refine finite_rays_of_sign_form _ fun f hf => ?_
  obtain ⟨V, E, _, _, G, hG, A, hA, rfl⟩ := hf
  have hA' : A = fun _ => (twinnedDouble H).map (Int.castRingHom ℚ) :=
    funext fun e => Set.mem_singleton_iff.mp (hA e)
  subst hA'
  exact ordinary_table_form hH hq hm G hG

end Ordinary

section Sorted

/-- The colours `(a, u) ∈ [q] × 𝔽₂` of one shore, numbered. -/
def twinIndex (q : ℕ) : Fin (q * 2) ≃ Fin q × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

/-- The sorted edge `B((a,u),(b,v)) = (-1)^(u+v) H(a,b)` of the twinned
double, on numbered colours. -/
def twinnedEdge (H : Matrix (Fin q) (Fin q) ℤ) (x y : Fin (q * 2)) : ℚ :=
  (((-1 : ℤ) ^ ((twinIndex q x).2.toNat + (twinIndex q y).2.toNat) *
    H (twinIndex q x).1 (twinIndex q y).1 : ℤ) : ℚ)

/-- A colour of the two-sorted colour set as a colour of `M(H)`: the row shore
is the shore `false`. -/
def twinColour (q : ℕ) : Fin (q * 2) ⊕ Fin (q * 2) ≃ Colour q where
  toFun := Sum.elim (fun x => (false, twinIndex q x)) (fun y => (true, twinIndex q y))
  invFun c := if c.1 then .inr ((twinIndex q).symm c.2) else .inl ((twinIndex q).symm c.2)
  left_inv c := by cases c <;> simp
  right_inv c := by
    obtain ⟨s, a⟩ := c
    cases s <;> simp

/-- The double table of the sorted edge is `M(H)` on colours. -/
theorem doubleTable_twinnedEdge (c d : Fin (q * 2) ⊕ Fin (q * 2)) :
    doubleTable (Matrix.of (twinnedEdge H)) c d =
      (twinnedDouble H (twinColour q c) (twinColour q d) : ℚ) := by
  cases c <;> cases d <;>
    simp [doubleTable, twinnedEdge, twinColour, twinnedDouble, add_comm]

theorem shore_twinColour (c : Fin (q * 2) ⊕ Fin (q * 2)) (s : Fin 2) :
    ((twinColour q c).1 = decide (s = 1)) ↔ shoreOf c = s := by
  cases c <;> fin_cases s <;> simp [twinColour, shoreOf]

variable {V E : Type} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem fullWeight_twinColour [DecidableEq V] (sort : V → Fin 2) (x : Fin 2 → Fin (q * 2))
    (w : Fin 2 ⊕ V) (c : Fin (q * 2) ⊕ Fin (q * 2)) :
    fullWeight (fun w s => if s = decide (Sum.elim (fun _ => (0 : Fin 2)) sort w = 1) then 1 else 0)
        (fun w => w.isLeft)
        (fun w => (twinIndex q (Sum.elim x (fun _ => x 0) w)).1)
        (fun w => (twinIndex q (Sum.elim x (fun _ => x 0) w)).2) w (twinColour q c) =
      (if shoreOf c = Sum.elim (fun _ => (0 : Fin 2)) sort w then 1 else 0) *
        markWeight (fun i => (Sum.inl (x i) : Fin (q * 2) ⊕ Fin (q * 2))) w c := by
  cases w with
  | inl i =>
    cases c with
    | inl z =>
      simp only [fullWeight, pinWeight, bitPin, markWeight, twinColour, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.isLeft_inl, ite_true, shoreOf, Sum.inl.injEq]
      by_cases hz : z = x i
      · subst hz; simp
      · rcases em ((twinIndex q z).1 = (twinIndex q (x i)).1) with h1 | h1 <;>
          rcases em ((twinIndex q z).2 = (twinIndex q (x i)).2) with h2 | h2
        · exact absurd ((twinIndex q).injective (Prod.ext h1 h2)) hz
        all_goals simp [h1, h2, hz]
    | inr z => simp [fullWeight, markWeight, twinColour, shoreOf]
  | inr v =>
    have h := shore_twinColour (q := q) c (sort v)
    simp only [fullWeight, pinWeight, bitPin, markWeight, Sum.elim_inr, Sum.isLeft_inr,
      Bool.false_eq_true, ite_false, mul_one]
    exact if_congr h rfl rfl

/-- **Sorted tables at two row-shore marks.** On every plane graph with two
distinct cofacial marks on the row shore and any sorts of the private
vertices, the table of the sorted edge on row colours takes values in
`{0, c, -c}` for one rational `c`. -/
theorem sorted_table_form (hH : IsRealHadamard H) (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (hG : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2) :
    ∃ c : ℚ, ∀ x y : Fin (q * 2), ∃ ε : ℤ, IsSign ε ∧
      typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of (twinnedEdge H))) shoreOf
        (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y] = c * ε := by
  classical
  obtain ⟨d⟩ := hG
  let G' : MultiGraph (Fin 2 ⊕ V) E := fromPlanarHomGraph G
  have hplane : G'.IsPlane := fromPlanarHomGraph_isPlane ⟨d.drawing⟩
  have hpins : (Finset.univ.filter fun w : Fin 2 ⊕ V => w.isLeft = true).card ≤ 2 := by
    rw [card_isLeft]
  obtain ⟨c, hc⟩ := sorted_value_form hH hplane (fun w => w.isLeft) hpins
    (fun w => decide (Sum.elim (fun _ => (0 : Fin 2)) sort w = 1))
  refine ⟨c, fun x y => ?_⟩
  obtain ⟨ε, hε, hval⟩ := hc (fun w => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).1)
    (fun w => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).2)
  refine ⟨ε, hε, ?_⟩
  rw [typedBoundaryGraphValue_eq_taggedSum,
    show (c : ℚ) * (ε : ℚ) = ((c * ε : ℤ) : ℚ) by push_cast; ring, ← hval, Int.cast_sum]
  refine (sum_subtype_eq_sum_ite (p := fun f : Fin 2 ⊕ V → Fin (q * 2) ⊕ Fin (q * 2) =>
      ∀ v, shoreOf (f v) = Sum.elim (fun _ => (0 : Fin 2)) sort v)
    (w := fun f => (∏ i, @ite ℚ (f (Sum.inl i) = ![Sum.inl x, Sum.inl y] i)
        (Classical.propDecidable _) 1 0) *
      ∏ e, doubleTable (Matrix.of (twinnedEdge H)) (f (G.src e)) (f (G.dst e)))).trans ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (twinColour q)) _ _ fun f => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq,
    G', fromPlanarHomGraph]
  have hw : ∀ w, fullWeight
      (fun w s => if s = decide (Sum.elim (fun _ => (0 : Fin 2)) sort w = 1) then 1 else 0)
      (fun w => w.isLeft) (fun w => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).1)
      (fun w => (twinIndex q (Sum.elim ![x, y] (fun _ => x) w)).2) w (twinColour q (f w)) =
      (if shoreOf (f w) = Sum.elim (fun _ => (0 : Fin 2)) sort w then 1 else 0) *
        markWeight (fun i => (Sum.inl (![x, y] i) : Fin (q * 2) ⊕ Fin (q * 2))) w (f w) :=
    fun w => fullWeight_twinColour sort ![x, y] w (f w)
  rw [Finset.prod_congr rfl fun w _ => hw w, Finset.prod_mul_distrib]
  by_cases hP : ∀ v, shoreOf (f v) = Sum.elim (fun _ => (0 : Fin 2)) sort v
  · have h1 : (∏ w, (if shoreOf (f w) = Sum.elim (fun _ => (0 : Fin 2)) sort w then (1 : ℤ)
        else 0)) = 1 := Finset.prod_eq_one fun w _ => by simp [hP w]
    rw [ite_eq_left hP, h1, one_mul, Fintype.prod_sum_type]
    simp only [markWeight, Finset.prod_const_one, mul_one]
    push_cast
    simp_rw [doubleTable_twinnedEdge]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i <;> first | (simp; done) | (simp; split_ifs <;> simp_all)
  · obtain ⟨v, hv⟩ := not_forall.mp hP
    have h0 : (∏ w, (if shoreOf (f w) = Sum.elim (fun _ => (0 : Fin 2)) sort w then (1 : ℤ)
        else 0)) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    rw [ite_eq_right hP, h0, zero_mul, zero_mul, Int.cast_zero]

/-- **Flatness of the sorted edge** at two connected cofacial row-shore marks
of any common degree. -/
theorem sortedExactFlat_twinnedEdge (hH : IsRealHadamard H) (h : ℕ) :
    SortedExactFlat (Matrix.of (twinnedEdge H)) h := by
  rintro t ⟨V, E, _, _, G, hG, -, -, sort, rfl⟩
  obtain ⟨c, hc⟩ := sorted_table_form hH G hG sort
  exact hasTorsionRatios_of_sign_form _ c fun p => hc p.1 p.2

theorem card_fst_eq (a : Fin q) : Fintype.card {b : Fin q × Bool // b.1 = a} = 2 := by
  rw [Fintype.card_congr (β := Bool)
    { toFun := fun b => b.1.2
      invFun := fun u => ⟨(a, u), rfl⟩
      left_inv := fun ⟨⟨a', u⟩, h⟩ => by subst h; rfl
      right_inv := fun u => rfl }]
  rfl

/-- The sorted edge is a periodic lift: classes the Hadamard index, phases
`(-1)^u`, core `H`. -/
noncomputable def twinnedEdgeLift (hH : IsRealHadamard H) (hq : 0 < q) :
    PeriodicLift fun x y => (Rat.castHom ℂ) (twinnedEdge H x y) where
  order := q
  order_pos := hq
  rowClass x := (twinIndex q x).1
  colClass y := (twinIndex q y).1
  rowSize := 2
  colSize := 2
  rowSize_pos := by norm_num
  colSize_pos := by norm_num
  row_card a := by
    rw [Fintype.card_congr ((twinIndex q).subtypeEquiv (p := fun x => (twinIndex q x).1 = a)
      (q := fun y => y.1 = a) fun _ => Iff.rfl)]
    exact card_fst_eq a
  col_card a := by
    rw [Fintype.card_congr ((twinIndex q).subtypeEquiv (p := fun x => (twinIndex q x).1 = a)
      (q := fun y => y.1 = a) fun _ => Iff.rfl)]
    exact card_fst_eq a
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase x := (-1 : ℂ) ^ (twinIndex q x).2.toNat
  colPhase y := (-1 : ℂ) ^ (twinIndex q y).2.toNat
  core := H.map (Int.castRingHom ℂ)
  rowPhase_torsion x := ⟨2, by norm_num, by rw [← pow_mul, mul_comm, pow_mul]; norm_num⟩
  colPhase_torsion y := ⟨2, by norm_num, by rw [← pow_mul, mul_comm, pow_mul]; norm_num⟩
  core_torsion a b := ⟨2, by norm_num, by rcases hH.entry a b with h | h <;> simp [h]⟩
  hadamard := by
    ext a b
    have h := congrArg (fun M => M a b) hH.mul_transpose
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h
    have h' : ((∑ j, H a j * H b j : ℤ) : ℂ) = (((q : ℤ) * if a = b then 1 else 0 : ℤ) : ℂ) := by
      rw [h]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_intCast, star_intCast]
    push_cast at h'
    exact h'
  entry x y := by
    simp only [twinnedEdge, eq_ratCast, Matrix.map_apply, eq_intCast]
    push_cast
    ring

/-- **Physical finite raw type of the twinned double** (Section 8). For a real Hadamard matrix `H` of order `q > 0`, the
sorted edge `B((a,u),(b,v)) = (-1)^(u+v) H(a,b)`, whose symmetric double is
`M(H)`, has finite raw type: at every boundary of cofacial slots with any
shores, its tables lie on finitely many rays. -/
theorem frt_twinnedEdge (hH : IsRealHadamard H) (hq : 0 < q) :
    FRT (PhysicalMatrix.sorted (q * 2) (q * 2) (Matrix.of (twinnedEdge H))) := by
  have : Nonempty (Fin (q * 2)) := ⟨⟨0, by omega⟩⟩
  let P := twinnedEdgeLift hH hq
  exact (sortedFRT_of_exactFlat (Matrix.of (twinnedEdge H)) P.period (Rat.castHom ℂ)
    (sortedEncoding_of_lift P) (sortedReadings_of_lift P)
    (sortedExactFlat_twinnedEdge hH P.period)).1

/-- The sorted unary and binary tables of the twinned edge lie on finitely many
rays, at every word of shores. -/
theorem twinnedEdge_marked_rays_finite (hH : IsRealHadamard H) (hq : 0 < q) (m : ℕ)
    (word : Fin m → Fin 2) :
    (SymPlGH.projectiveRay ℚ '' sortedMarkedTensors (Matrix.of (twinnedEdge H)) word).Finite :=
  (sortedFRT_iff_distinct _).mp (frt_twinnedEdge hH hq) m word

end Sorted

end SymPlGH.Paper.RealHadamard

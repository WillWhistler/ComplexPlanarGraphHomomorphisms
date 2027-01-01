module

public import SymPlGH.FiniteType.SortedReadings
public import SymPlGH.FiniteType.OrdinaryConnect

/-!
# The connection step for a sorted sheet

See Lemma 7.5: closed components are deleted, retaining their scalar, which may be zero;
if the two marks are in different components, each is joined to one common new vertex by a bundle of
`h` edges in the exterior face, on the other shore in sorted mode. To make the
two degrees exactly `h`, each exposed mark is replaced by a new one in its exterior sector, joined to the
old one by `h` parallel length-two paths.

Typed and untyped values of the double table:

* `typedBoundaryGraphValue_live`: deleting the closed components of a
  typed graph changes its value by one factor (possibly zero);
* `typed_eq_untyped_of_rooted`: if every vertex reaches a mark and the
  sort alternates along every edge, the typed value is the plain value of
  the double table, summed over all colours at every vertex (a colouring
  with nonzero weight alternates shores, so it follows the sort);
* `typed_eq_zero_of_improper`: an edge between equal sorts gives zero;
* `exists_sort_of_rooted`: the plain value of a graph in which every
  vertex reaches a mark is a typed value for some sort.

Hence the two-terminal gadget calculus of `SymPlGH.FiniteType.TwoMarkGadgets`
applies to the double table: the bundle between two row marks goes
through one column vertex as a series of two `h`-edge bundles, and the
reset paths go through a column middle vertex. The result is connected
with both marks of degree exactly `h` (`sortedConnect`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.Algorithm.Pfaffian
open scoped BigOperators Classical

section Live

variable {n : ℕ} {V E C S K : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
  (G : MultiGraph (Fin n ⊕ V) E)

/-- **Deletion of closed components, typed**: the typed value changes by
one factor, the typed value of the closed components (possibly zero). -/
theorem typedBoundaryGraphValue_live (W : E → Matrix C C K) (tag : C → S)
    (sort : Fin n ⊕ V → S) :
    ∃ s : K, ∀ x : Fin n → C, typedBoundaryGraphValue G W tag sort x =
      s * typedBoundaryGraphValue (liveGraph G) (fun e => W e.1) tag
        (fun u => sort (Sum.map id Subtype.val u)) x := by
  let p : V → Prop := fun v => Reach G (.inr v)
  let comb : (LiveVertex G → C) → ({v // ¬ p v} → C) → V → C := fun c1 c2 =>
    (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm (c1, c2)
  have comb_live (c1 c2) (v : V) (hv : p v) : comb c1 c2 v = c1 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  have comb_dead (c1 c2) (v : V) (hv : ¬ p v) : comb c1 c2 v = c2 ⟨v, hv⟩ := by
    simp [comb, Equiv.piEquivPiSubtypeProd, hv]
  let P2 : (Fin n → C) → (LiveVertex G → C) → ({v // ¬ p v} → C) → K := fun x c1 c2 =>
    ∏ e : {e // ¬ Reach G (G.src e)}, W e.1 (Sum.elim x (comb c1 c2) (G.src e.1))
      (Sum.elim x (comb c1 c2) (G.dst e.1))
  have P2_const : ∀ x x' c1 c1' c2, P2 x c1 c2 = P2 x' c1' c2 := by
    intro x x' c1 c1' c2
    refine Finset.prod_congr rfl fun e _ => ?_
    have hd : ¬ Reach G (G.dst e.1) := fun h =>
      e.2 (h.of_eqvGen (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e.1, rfl, rfl⟩)))
    have key : ∀ u, ¬ Reach G u → Sum.elim x (comb c1 c2) u = Sum.elim x' (comb c1' c2) u := by
      rintro (i | v) hu
      · exact absurd ⟨i, Relation.EqvGen.refl _⟩ hu
      · simp only [Sum.elim_inr]
        rw [comb_dead _ _ v hu, comb_dead _ _ v hu]
    rw [key _ e.2, key _ hd]
  have live_eq : ∀ x c1 c2, ∏ e : LiveEdge G, W e.1 (Sum.elim x (comb c1 c2) (G.src e.1))
      (Sum.elim x (comb c1 c2) (G.dst e.1)) =
      ∏ e : LiveEdge G, W e.1 (Sum.elim x c1 ((liveGraph G).src e))
        (Sum.elim x c1 ((liveGraph G).dst e)) := by
    intro x c1 c2
    refine Finset.prod_congr rfl fun e _ => ?_
    have key : ∀ (u : Fin n ⊕ V) (hu : Reach G u),
        Sum.elim x (comb c1 c2) u = Sum.elim x c1 (liveVertex G u hu) := by
      rintro (i | v) hu
      · rfl
      · simp only [Sum.elim_inr, liveVertex]
        exact comb_live _ _ v hu
    rw [key _ e.2, key _ (reach_dst e.1 e.2)]
    rfl
  have weight_split : ∀ c1 c2, (∏ v, if tag (comb c1 c2 v) = sort (.inr v) then (1 : K) else 0) =
      (∏ v : LiveVertex G,
        if tag (c1 v) = sort (Sum.map id Subtype.val (Sum.inr v)) then (1 : K) else 0) *
        ∏ v : {v // ¬ p v}, if tag (c2 v) = sort (.inr v.1) then (1 : K) else 0 := by
    intro c1 c2
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · exact Finset.prod_congr rfl fun v _ => by rw [comb_live _ _ v.1 v.2]; rfl
    · exact Finset.prod_congr rfl fun v _ => by rw [comb_dead _ _ v.1 v.2]
  by_cases hx : IsEmpty (Fin n → C)
  · exact ⟨0, fun x => (hx.false x).elim⟩
  obtain ⟨x0⟩ := not_isEmpty_iff.mp hx
  by_cases hC : IsEmpty (LiveVertex G → C)
  · refine ⟨0, fun x => ?_⟩
    rw [zero_mul]
    have : IsEmpty (V → C) := ⟨fun col => hC.false fun v => col v.1⟩
    by_cases fits : ∀ i, tag (x i) = sort (.inl i)
    · rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
      simp
    · obtain ⟨i, hi⟩ := not_forall.mp fits
      exact typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i hi
  obtain ⟨c0⟩ := not_isEmpty_iff.mp hC
  refine ⟨∑ c2 : {v // ¬ p v} → C,
    (∏ v : {v // ¬ p v}, if tag (c2 v) = sort (.inr v.1) then (1 : K) else 0) * P2 x0 c0 c2,
    fun x => ?_⟩
  by_cases fits : ∀ i, tag (x i) = sort (.inl i)
  · rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits,
      typedBoundaryGraphValue_eq_pinned (liveGraph G) _ _ _ _ fits]
    have split : ∀ c1 c2, ∏ e, W e (Sum.elim x (comb c1 c2) (G.src e))
        (Sum.elim x (comb c1 c2) (G.dst e)) =
        (∏ e : LiveEdge G, W e.1 (Sum.elim x c1 ((liveGraph G).src e))
          (Sum.elim x c1 ((liveGraph G).dst e))) * P2 x c1 c2 := by
      intro c1 c2
      rw [← live_eq x c1 c2]
      exact (Fintype.prod_subtype_mul_prod_subtype (fun e => Reach G (G.src e)) _).symm
    rw [← (Equiv.piEquivPiSubtypeProd p (fun _ => C)).symm.sum_comp, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_congr (by convert rfl) fun c1 _ => ?_
    change ∑ c2, (∏ v, if tag (comb c1 c2 v) = sort (.inr v) then (1 : K) else 0) *
      ∏ e, W e (Sum.elim x (comb c1 c2) (G.src e)) (Sum.elim x (comb c1 c2) (G.dst e)) = _
    simp only [split, weight_split, P2_const x x0 c1 c0]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    ring
  · obtain ⟨i, hi⟩ := not_forall.mp fits
    rw [typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i hi,
      typedBoundaryGraphValue_zero_of_wrongPin (liveGraph G) _ _ _ _ i hi, mul_zero]

end Live

section Proper

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)

omit [Fintype L] [Fintype R] in
/-- A nonzero entry of the double table joins different shores. -/
theorem doubleTable_ne_zero_shore {p q : L ⊕ R} (h : doubleTable B p q ≠ 0) :
    shoreOf p ≠ shoreOf q := by
  rcases p with x | y <;> rcases q with x' | y' <;> simp_all [doubleTable, shoreOf]

/-- For `a ≠ b` and `c ≠ d` in `Fin 2`, `a = c` exactly when `b = d`. -/
theorem fin2_step {a b c d : Fin 2} (h1 : a ≠ b) (h2 : c ≠ d) : (a = c ↔ b = d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- **Typed and plain values agree** on a graph in which every vertex
reaches a mark and the sort alternates along every edge. -/
theorem typed_eq_untyped_of_rooted {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E)
    (rooted : ∀ u, ∃ i, Relation.EqvGen (EndpointStep G.src G.dst) (.inl i) u)
    (sort : Fin n ⊕ V → Fin 2) (proper : ∀ e, sort (G.src e) ≠ sort (G.dst e))
    (x : Fin n → L ⊕ R) (fits : ∀ i, shoreOf (x i) = sort (.inl i)) :
    typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf sort x =
      boundaryGraphValue G (fun _ => doubleTable B) (fun _ => 1) x := by
  rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
  unfold boundaryGraphValue
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_const_one, one_mul]
  by_cases hz : ∏ e, doubleTable B (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e)) = 0
  · rw [hz, mul_zero]
  · have hne : ∀ e, shoreOf (Sum.elim x f (G.src e)) ≠ shoreOf (Sum.elim x f (G.dst e)) :=
      fun e => doubleTable_ne_zero_shore B (fun h => hz (Finset.prod_eq_zero (Finset.mem_univ e) h))
    have step : ∀ u v, Relation.EqvGen (EndpointStep G.src G.dst) u v →
        (shoreOf (Sum.elim x f u) = sort u ↔ shoreOf (Sum.elim x f v) = sort v) := by
      intro u v h
      induction h with
      | rel a b hab =>
        obtain ⟨e, rfl, rfl⟩ := hab
        exact fin2_step (hne e) (proper e)
      | refl a => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    have all : ∀ v : V, shoreOf (f v) = sort (.inr v) := by
      intro v
      obtain ⟨i, hi⟩ := rooted (.inr v)
      exact (step _ _ hi).mp (fits i)
    calc _ = (1 : K) * ∏ e, doubleTable B (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e)) := by
          congr 1
          exact Finset.prod_eq_one fun v _ => ite_eq_left (all v)
      _ = _ := one_mul _

/-- An edge between vertices of equal sort makes the typed value zero. -/
theorem typed_eq_zero_of_improper {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (e : E)
    (he : sort (G.src e) = sort (G.dst e)) (x : Fin n → L ⊕ R) :
    typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf sort x = 0 := by
  rw [typedBoundaryGraphValue_eq_taggedSum]
  refine Finset.sum_eq_zero fun f _ => ?_
  have : doubleTable B (f.val (G.src e)) (f.val (G.dst e)) = 0 := by
    by_contra h
    exact doubleTable_ne_zero_shore B h (by rw [f.2, f.2, he])
  rw [Finset.prod_eq_zero (Finset.mem_univ e) this, mul_zero]

/-- **A plain value is a typed value** when every vertex reaches a mark. -/
theorem exists_sort_of_rooted {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E)
    (rooted : ∀ u, ∃ i, Relation.EqvGen (EndpointStep G.src G.dst) (.inl i) u)
    (word : Fin n → Fin 2) :
    ∃ sort : V → Fin 2, ∀ x : Fin n → L ⊕ R, (∀ i, shoreOf (x i) = word i) →
      typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim word sort) x =
        boundaryGraphValue G (fun _ => doubleTable B) (fun _ => 1) x := by
  by_cases h : ∃ s : V → Fin 2, ∀ e, Sum.elim word s (G.src e) ≠ Sum.elim word s (G.dst e)
  · obtain ⟨s, hs⟩ := h
    exact ⟨s, fun x hx => typed_eq_untyped_of_rooted B G rooted _ hs x hx⟩
  · push Not at h
    refine ⟨fun _ => 0, fun x hx => ?_⟩
    obtain ⟨e, he⟩ := h (fun _ => 0)
    rw [typed_eq_zero_of_improper B G _ e he x]
    unfold boundaryGraphValue
    symm
    refine Finset.sum_eq_zero fun f _ => ?_
    obtain ⟨e', he'⟩ := h (fun v => shoreOf (f v))
    have hsh : ∀ u, Sum.elim word (fun v => shoreOf (f v)) u = shoreOf (Sum.elim x f u) := by
      rintro (i | v)
      · exact (hx i).symm
      · rfl
    rw [hsh, hsh] at he'
    have : doubleTable B (Sum.elim x f (G.src e')) (Sum.elim x f (G.dst e')) = 0 := by
      by_contra hne
      exact doubleTable_ne_zero_shore B hne he'
    rw [Finset.prod_eq_zero (Finset.mem_univ e') this, mul_zero]

end Proper

section Gadgets

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- The bundle between two row marks through one column vertex. -/
def bundleGad (h : ℕ) : Gad := (Gad.edges h).series (Gad.edges h)

/-- The path gadget between left states `x` and `k` of the doubled table of `B` has signature `∑ z,
    B x z * B k z ^ (h - 1)`. -/
theorem pathGad_sig_inl (h : ℕ) (x k : Fin l) :
    (pathGad h).sig (doubleTable (Matrix.of B)) (Sum.inl x) (Sum.inl k) =
      ∑ z, B x z * B k z ^ (h - 1) := by
  simp [pathGad, Gad.sig_series, Gad.sig_edges, Fintype.sum_sum_type, doubleTable]

/-- The path gadget vanishes from a left to a right state. -/
theorem pathGad_sig_inr {h : ℕ} (hh : 2 ≤ h) (x : Fin l) (k : Fin r) :
    (pathGad h).sig (doubleTable (Matrix.of B)) (Sum.inl x) (Sum.inr k) = 0 := by
  have : h - 1 ≠ 0 := by omega
  simp [pathGad, Gad.sig_series, Gad.sig_edges, Fintype.sum_sum_type, doubleTable, this]

/-- The reversed path gadget between left states `l0` and `y` of the doubled table of `B` has
    signature `∑ z, B y z * B l0 z ^ (h - 1)`. -/
theorem pathGadRev_sig_inl (h : ℕ) (l0 y : Fin l) :
    (pathGadRev h).sig (doubleTable (Matrix.of B)) (Sum.inl l0) (Sum.inl y) =
      ∑ z, B y z * B l0 z ^ (h - 1) := by
  simp [pathGadRev, Gad.sig_series, Gad.sig_edges, Fintype.sum_sum_type, doubleTable, mul_comm]

/-- The reversed path gadget vanishes from a right to a left state. -/
theorem pathGadRev_sig_inr {h : ℕ} (hh : 2 ≤ h) (k : Fin r) (y : Fin l) :
    (pathGadRev h).sig (doubleTable (Matrix.of B)) (Sum.inr k) (Sum.inl y) = 0 := by
  have : h - 1 ≠ 0 := by omega
  simp [pathGadRev, Gad.sig_series, Gad.sig_edges, Fintype.sum_sum_type, doubleTable, this]

/-- For `h > 0`, the bundle gadget between left states `k` and `l0` of the doubled table of `B` has
    signature `∑ z, B k z ^ h * B l0 z ^ h`. -/
theorem bundleGad_sig {h : ℕ} (hh : 0 < h) (k l0 : Fin l) :
    (bundleGad h).sig (doubleTable (Matrix.of B)) (Sum.inl k) (Sum.inl l0) =
      ∑ z, B k z ^ h * B l0 z ^ h := by
  have : h ≠ 0 := by omega
  simp [this, bundleGad, Gad.sig_series, Gad.sig_edges, Fintype.sum_sum_type, doubleTable]

/-- The bundle gadget is connected. -/
theorem bundleGad_conn {h : ℕ} (hh : 0 < h) : (bundleGad h).Conn :=
  Gad.conn_series (Gad.conn_edges hh) (Gad.conn_edges hh)

/-- The sorted bundle gadget at left colours has value `r * scale ^ period * scale ^ period`. -/
theorem sorted_bundle_value (k l0 : Fin l) :
    ι ((bundleGad P.period).sig (doubleTable (Matrix.of B)) (Sum.inl k) (Sum.inl l0)) =
      (r : ℂ) * P.scale ^ P.period * P.scale ^ P.period := by
  rw [bundleGad_sig P.period_pos, map_sum]
  simp only [map_mul, map_pow, sorted_entry_pow ι P, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The repeated sorted path gadget at left colours `(x, k)` is `(scale ^ period * r) ^ period`
    when `x` and `k` have the same row class, and `0` otherwise. -/
theorem sorted_pathRep_value (x k : Fin l) :
    ι (((pathGad P.period).rep (P.period - 1)).sig (doubleTable (Matrix.of B))
        (Sum.inl x) (Sum.inl k)) =
      (P.scale ^ P.period * (r : ℂ)) ^ P.period *
        if P.rowClass x = P.rowClass k then 1 else 0 := by
  have hp := P.period_pos
  rw [Gad.sig_rep, Nat.sub_add_cancel hp, map_pow, pathGad_sig_inl, sorted_rowPath_value ι P]
  have hb : (P.rowPhase k ^ (P.period - 1)) ^ P.period = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, P.rowPhase_pow_period, one_pow]
  simp only [mul_pow, P.rowPhase_pow_period, hb, one_mul, mul_one]
  split_ifs <;> simp [hp.ne']

/-- The reversed repeated sorted path gadget at left colours `(l0, y)` is `(scale ^ period * r) ^
    period` when they have the same row class, and `0` otherwise. -/
theorem sorted_pathRevRep_value (l0 y : Fin l) :
    ι (((pathGadRev P.period).rep (P.period - 1)).sig (doubleTable (Matrix.of B))
        (Sum.inl l0) (Sum.inl y)) =
      (P.scale ^ P.period * (r : ℂ)) ^ P.period *
        if P.rowClass l0 = P.rowClass y then 1 else 0 := by
  have hp := P.period_pos
  rw [Gad.sig_rep, Nat.sub_add_cancel hp, map_pow, pathGadRev_sig_inl, sorted_rowPath_value ι P]
  have hb : (P.rowPhase l0 ^ (P.period - 1)) ^ P.period = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, P.rowPhase_pow_period, one_pow]
  simp only [mul_pow, P.rowPhase_pow_period, hb, one_mul, mul_one]
  by_cases h : P.rowClass y = P.rowClass l0
  · rw [ite_eq_left h, ite_eq_left h.symm]; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp [hp.ne']

/-- The repeated sorted path gadget vanishes from left to right. -/
theorem sorted_pathRep_inr (x : Fin l) (k : Fin r) :
    ((pathGad P.period).rep (P.period - 1)).sig (doubleTable (Matrix.of B))
        (Sum.inl x) (Sum.inr k) = 0 := by
  rw [Gad.sig_rep, pathGad_sig_inr P.two_le_period, zero_pow (by omega)]

/-- The reversed repeated sorted path gadget vanishes from right to left. -/
theorem sorted_pathRevRep_inr (k : Fin r) (y : Fin l) :
    ((pathGadRev P.period).rep (P.period - 1)).sig (doubleTable (Matrix.of B))
        (Sum.inr k) (Sum.inl y) = 0 := by
  rw [Gad.sig_rep, pathGadRev_sig_inr P.two_le_period, zero_pow (by omega)]

/-- Summing a twin-constant function over a row class. -/
theorem sorted_class_sum (x : Fin l) (g : Fin l → ℂ)
    (hg : ∀ k, P.rowClass k = P.rowClass x → g k = g x) :
    ∑ k, (if P.rowClass x = P.rowClass k then (1 : ℂ) else 0) * g k = P.rowSize * g x := by
  have : ∀ k, (if P.rowClass x = P.rowClass k then (1 : ℂ) else 0) * g k =
      if P.rowClass k = P.rowClass x then g x else 0 := by
    intro k
    by_cases h : P.rowClass k = P.rowClass x
    · rw [ite_eq_left h.symm, ite_eq_left h, one_mul, hg k h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h := P.row_card (P.rowClass x)
  rw [Fintype.card_subtype] at h
  exact_mod_cast h

/-- **The connection step, sorted mode.** -/
theorem sortedConnect : SortedConnect B P.period ι P.rowClass := by
  intro t ht tc
  obtain ⟨V, E, _, _, G, ⟨D⟩, sort, rfl⟩ := ht
  have hp := P.period_pos
  have h2 := P.two_le_period
  obtain ⟨s, hs⟩ := typedBoundaryGraphValue_live G (fun _ => doubleTable (Matrix.of B)) shoreOf
    (Sum.elim (fun _ => (0 : Fin 2)) sort)
  set G1 := liveGraph G
  set sort1 : Fin 2 ⊕ LiveVertex G → Fin 2 :=
    fun u => Sum.elim (fun _ => (0 : Fin 2)) sort (Sum.map id Subtype.val u)
  obtain ⟨q, hq⟩ : ∃ q : K, ∀ x : Fin 2 → Fin l ⊕ Fin r, (∀ i, shoreOf (x i) = 0) →
      typedBoundaryGraphValue G1 (fun _ => doubleTable (Matrix.of B)) shoreOf sort1 x =
        q * boundaryGraphValue G1 (fun _ => doubleTable (Matrix.of B)) (fun _ => 1) x := by
    by_cases hpr : ∀ e, sort1 (G1.src e) ≠ sort1 (G1.dst e)
    · exact ⟨1, fun x hx => by
        rw [one_mul]
        exact typed_eq_untyped_of_rooted _ G1 (live_rooted G) sort1 hpr x hx⟩
    · push Not at hpr
      obtain ⟨e, he⟩ := hpr
      exact ⟨0, fun x _ => by
        rw [zero_mul]
        exact typed_eq_zero_of_improper _ G1 sort1 e he x⟩
  let U : Fin l → Fin l → K := fun k l0 =>
    boundaryGraphValue G1 (fun _ => doubleTable (Matrix.of B)) (fun _ => 1)
      ![Sum.inl k, Sum.inl l0]
  have ht : ∀ x y : Fin l, typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf
      (Sum.elim (fun _ => 0) sort) ![Sum.inl x, Sum.inl y] = s * q * U x y := by
    intro x y
    rw [hs, hq _ (fun i => by fin_cases i <;> rfl), mul_assoc]
  let T1 := Gad.ofOrdered G1 (OrderedBoundaryDrawing.live G D)
  have root1 : T1.Rooted := Gad.ofOrdered_rooted _ _ (live_rooted G)
  let P1 := (pathGad P.period).rep (P.period - 1)
  let P2 := (pathGadRev P.period).rep (P.period - 1)
  let T3 := P1.series ((T1.parallel (bundleGad P.period)).series P2)
  have hconn : T3.Conn :=
    Gad.conn_series (Gad.conn_rep (pathGad_conn h2) _)
      (Gad.conn_series (Gad.conn_parallel root1 (bundleGad_conn hp))
        (Gad.conn_rep (pathGadRev_conn h2) _))
  have rooted3 : ∀ u, ∃ i, Relation.EqvGen (EndpointStep T3.toGraph.src T3.toGraph.dst)
      (.inl i) u := fun u => ⟨0, T3.toGraph_connected hconn _ u⟩
  obtain ⟨sort3, hsort3⟩ := exists_sort_of_rooted (Matrix.of B) T3.toGraph rooted3
    (fun _ => 0)
  let t3 : Matrix (Fin l) (Fin l) K :=
    Matrix.of fun x y => T3.sig (doubleTable (Matrix.of B)) (Sum.inl x) (Sum.inl y)
  have mem : t3 ∈ sortedExactTables (Matrix.of B) P.period := by
    refine ⟨T3.I, T3.E, inferInstance, inferInstance, T3.toGraph, T3.toGraph_drawing,
      T3.toGraph_connected hconn, fun i => ?_, sort3, ?_⟩
    · rw [Gad.toGraph_degree]
      fin_cases i
      · change T3.deg false = P.period
        simp only [T3, P1, Gad.deg_series_false, Gad.deg_rep, pathGad, Gad.deg_edges]
        omega
      · change T3.deg true = P.period
        simp only [T3, P2, Gad.deg_series_true, Gad.deg_rep, pathGadRev, Gad.deg_edges]
        omega
    · ext x y
      simp only [t3, Matrix.of_apply]
      rw [hsort3 _ (fun i => by fin_cases i <;> rfl), Gad.toGraph_value]
      rfl
  set κ : ℂ := (P.scale ^ P.period * (r : ℂ)) ^ P.period with hκ
  have hr : (r : ℂ) ≠ 0 := by
    rw [sorted_card_col ι P]
    exact mul_ne_zero (by exact_mod_cast P.colSize_pos.ne') (by exact_mod_cast P.order_pos.ne')
  have hκ0 : κ ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ P.scale_ne_zero) hr)
  set β : ℂ := (r : ℂ) * P.scale ^ P.period * P.scale ^ P.period with hβ
  have hβ0 : β ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr (pow_ne_zero _ P.scale_ne_zero)) (pow_ne_zero _ P.scale_ne_zero)
  have value3 : ∀ x y, ι (t3 x y) = κ * κ * β *
      ∑ k, (if P.rowClass x = P.rowClass k then (1 : ℂ) else 0) *
        ∑ l0, ι (U k l0) * (if P.rowClass l0 = P.rowClass y then 1 else 0) := by
    intro x y
    have e1 : t3 x y = ∑ k, P1.sig (doubleTable (Matrix.of B)) (Sum.inl x) k *
        ∑ l0, (T1.sig (doubleTable (Matrix.of B)) k l0 *
          (bundleGad P.period).sig (doubleTable (Matrix.of B)) k l0) *
            P2.sig (doubleTable (Matrix.of B)) l0 (Sum.inl y) := by
      simp only [t3, Matrix.of_apply, T3, Gad.sig_series, Gad.sig_parallel]
    rw [e1, Fintype.sum_sum_type]
    simp only [P1, sorted_pathRep_inr P, zero_mul, Finset.sum_const_zero, add_zero]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_sum_type]
    simp only [P2, sorted_pathRevRep_inr P, mul_zero, Finset.sum_const_zero, add_zero]
    rw [map_mul, sorted_pathRep_value P, map_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l0 _ => ?_
    rw [map_mul, map_mul, sorted_bundle_value P, sorted_pathRevRep_value P, Gad.ofOrdered_sig]
    simp only [U]
    ring
  by_cases hsq : s * q = 0
  · refine ⟨t3, mem, 0, ?_⟩
    ext x y
    simp [ht, hsq]
  · have hιs : ι (s * q) ≠ 0 := (map_ne_zero ι).mpr hsq
    have tc1 : ∀ x x' y y', P.rowClass x = P.rowClass x' → P.rowClass y = P.rowClass y' →
        ι (U x y) = ι (U x' y') := by
      intro x x' y y' hx hy
      have h := tc x x' y y' hx hy
      simp only [Matrix.of_apply, ht, map_mul] at h
      rw [← map_mul] at h
      exact mul_left_cancel₀ hιs h
    have hsize : (P.rowSize : ℂ) ≠ 0 := by exact_mod_cast P.rowSize_pos.ne'
    have value3' : ∀ x y, ι (t3 x y) = κ * κ * β * (P.rowSize : ℂ) ^ 2 * ι (U x y) := by
      intro x y
      rw [value3]
      have inner : ∀ k, ∑ l0, ι (U k l0) * (if P.rowClass l0 = P.rowClass y then (1 : ℂ) else 0) =
          P.rowSize * ι (U k y) := by
        intro k
        have := sorted_class_sum P y (fun l0 => ι (U k l0)) (fun l0 hl => tc1 k k l0 y rfl hl)
        rw [← this]
        refine Finset.sum_congr rfl fun l0 _ => ?_
        by_cases h : P.rowClass l0 = P.rowClass y
        · rw [ite_eq_left h, ite_eq_left h.symm]; ring
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
      simp only [inner]
      have := sorted_class_sum P x (fun k => (P.rowSize : ℂ) * ι (U k y))
        (fun k hk => by rw [tc1 k x y y hk rfl])
      rw [this]
      ring
    refine ⟨t3, mem, ι (s * q) * (κ * κ * β * (P.rowSize : ℂ) ^ 2)⁻¹, ?_⟩
    have hc : κ * κ * β * (P.rowSize : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hκ0 hκ0) hβ0) (pow_ne_zero _ hsize)
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ht, map_mul,
      value3']
    field_simp

/-- **`SortedReadings` for every sorted sheet.** -/
theorem sortedReadings_of_lift : SortedReadings (Matrix.of B) P.period ι :=
  sortedReadings_of_connect P (sortedConnect P)

end Gadgets

end SymPlGH.FiniteType

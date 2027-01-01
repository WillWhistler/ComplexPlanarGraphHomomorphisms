module

public import SymPlGH.Decision.Negative.Search
public import SymPlGH.Paper.OpeningPeriod

/-!
# Gadgets with two terminals, and the test of their values

A *gadget code* lists the number of inner vertices, the edges (on vertex codes, `0` and `1`
being the two terminals), the sides of the inner vertices (read only in the bipartite kind)
and a rotation table. Its *candidate* at four colours is the library's two-mark candidate
(`SymPlGH.Decision.Negative.Cand`), whose finite check (`Cand.Valid`) says that the rotation
table draws the graph in the plane with both terminals on the outer face.

* `GadgetCode.IsExact ℓ g`: `g` is a gadget, connected, whose two distinct terminals both
  have degree exactly `ℓ`.
* `nonTorsion c g`: the test of the value of `g` at a code `c`: some two nonzero entries of
  the value at colours of the terminal side differ by a number that is not a root of unity.
  It computes each entry in the numbers described by the code and raises the two entries to
  one fixed power (`torsionExp`), which is the exact arithmetic of Section 40.1; the test is
  computable (`nonTorsion_computable`).
* `not_frt_of_nonTorsion`: a gadget that passes the test shows infinite type (parallel
  copies, Lemma 2.1).
* `exists_isExact_nonTorsion`: at infinite type, for every period `ℓ`, some connected gadget
  with two distinct terminals of degree exactly `ℓ` passes the test (Theorem 7.1 at the
  period `ℓ`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.DoubleSearch

open SymPlGH.Decision.Run SymPlGH.Decision.Negative SymPlGH.Decision.RealTest
open SymPlGH.Decision.Arithmetic SymPlGH.Assembly SymPlGH.FiniteType SymPlGH PlanarHom
open scoped Classical

/-! ### Relabelling a graph -/

section Relabel

variable {V V' E E' : Type} [Fintype V] [Fintype V'] [Fintype E] [Fintype E']
  (G : MultiGraph V E) (G' : MultiGraph V' E') (φ : V ≃ V') (ψ : E ≃ E')

omit [Fintype E] [Fintype E'] in
/-- A relabelling of a connected graph is connected. -/
theorem graphConnected_of_relabel (hs : ∀ e, G'.src (ψ e) = φ (G.src e))
    (hd : ∀ e, G'.dst (ψ e) = φ (G.dst e)) (h : GraphConnected G) : GraphConnected G' := by
  have step : ∀ u v, Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep G.src G.dst) u v →
      Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep G'.src G'.dst) (φ u) (φ v) := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      obtain ⟨e, ha, hb⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨ψ e, by rw [hs, ha], by rw [hd, hb]⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  intro u v
  have := step _ _ (h (φ.symm u) (φ.symm v))
  simpa using this

omit [Fintype V] [Fintype V'] in
/-- A relabelling keeps the degree of every vertex. -/
theorem degree_relabel (hs : ∀ e, G'.src (ψ e) = φ (G.src e))
    (hd : ∀ e, G'.dst (ψ e) = φ (G.dst e)) (v : V) : G'.degree (φ v) = G.degree v := by
  unfold MultiGraph.degree
  congr 1
  · refine (Finset.card_equiv ψ fun e => ?_).symm
    simp [hs]
  · refine (Finset.card_equiv ψ fun e => ?_).symm
    simp [hd]

end Relabel

/-! ### Gadget codes -/

/-- **A gadget code**: the number `k` of inner vertices, the edges on vertex codes (`0` and `1`
are the terminals, `2 + j` the inner vertex `j`), the sides of the inner vertices and a
rotation table. -/
abbrev GadgetCode := ℕ × List (ℕ × ℕ) × List Bool × List ℕ

namespace GadgetCode

/-- The candidate of a gadget code at two pairs of colours. -/
def withCols (g : GadgetCode) (q : (ℕ × ℕ) × (ℕ × ℕ)) : Cand := (g.1, g.2.1, g.2.2.1, g.2.2.2, q)

/-- The candidate of a gadget code, at the colours `0`. -/
def cand (g : GadgetCode) : Cand := g.withCols ((0, 0), (0, 0))

/-- **A connected gadget with two distinct terminals, both of degree exactly `ℓ`**: the rotation
table draws the graph in the plane with the two terminals on the outer face (`Cand.Valid`),
the graph is connected, and each terminal has degree `ℓ`. In the bipartite kind the terminals
are on the left side and the inner vertices have the listed sides. -/
def IsExact (ℓ : ℕ) (g : GadgetCode) : Prop :=
  g.cand.Valid ∧ GraphConnected g.cand.innerGraph ∧ ∀ i : Fin 2, g.cand.innerGraph.degree (.inl i) = ℓ

theorem valid_withCols (g : GadgetCode) (q : (ℕ × ℕ) × (ℕ × ℕ)) :
    (g.withCols q).Valid ↔ g.cand.Valid := Iff.rfl

theorem withCols_primrec : Primrec₂ withCols :=
  (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp
    Primrec.fst)) (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      Primrec.fst))) (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        Primrec.fst))) Primrec.snd)))).to₂

end GadgetCode

/-! ### The test of a value -/

/-- The `i`-th quadruple of colours below `n`. -/
def quad (n i : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((i % n, i / n % n), (i / n / n % n, i / n / n / n % n))

theorem quad_primrec : Primrec₂ quad := by
  have m : Primrec₂ fun a b : ℕ => a % b := Primrec.nat_mod
  have d : Primrec₂ fun a b : ℕ => a / b := Primrec.nat_div
  have i0 : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have n0 : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have d1 : Primrec fun p : ℕ × ℕ => p.2 / p.1 := d.comp i0 n0
  have d2 : Primrec fun p : ℕ × ℕ => p.2 / p.1 / p.1 := d.comp d1 n0
  have d3 : Primrec fun p : ℕ × ℕ => p.2 / p.1 / p.1 / p.1 := d.comp d2 n0
  exact (Primrec.pair (Primrec.pair (m.comp i0 n0) (m.comp d1 n0))
    (Primrec.pair (m.comp d2 n0) (m.comp d3 n0))).to₂

theorem quad_lt {n i : ℕ} (hn : 0 < n) :
    (quad n i).1.1 < n ∧ (quad n i).1.2 < n ∧ (quad n i).2.1 < n ∧ (quad n i).2.2 < n :=
  ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩

/-- Every quadruple of colours below `n` is listed below `n ^ 4`. -/
theorem exists_quad {n x y x' y' : ℕ} (hx : x < n) (hy : y < n) (hx' : x' < n) (hy' : y' < n) :
    ∃ i < n ^ 4, quad n i = ((x, y), (x', y')) := by
  have hn : 0 < n := by omega
  refine ⟨x + n * (y + n * (x' + n * y')), ?_, ?_⟩
  · have h1 : x' + n * y' < n * n := by nlinarith
    have h2 : y + n * (x' + n * y') < n * (n * n) := by nlinarith
    have h3 : x + n * (y + n * (x' + n * y')) < n * (n * (n * n)) := by nlinarith
    calc _ < n * (n * (n * n)) := h3
      _ = n ^ 4 := by ring
  · have e1 : (x + n * (y + n * (x' + n * y'))) / n = y + n * (x' + n * y') := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, zero_add]
    have e2 : (y + n * (x' + n * y')) / n = x' + n * y' := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hy, zero_add]
    have e3 : (x' + n * y') / n = y' := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx', zero_add]
    simp only [quad, e1, e2, e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy']

/-- A bounded search over the numbers below `n` is computable. -/
theorem any_range_computable {α : Type} [Primcodable α] {f : α → ℕ → Bool} (hf : Computable₂ f)
    {n : α → ℕ} (hn : Computable n) : Computable fun a => (List.range (n a)).any (f a) := by
  have hr : Computable fun a : α => Nat.rec (motive := fun _ => Bool) false
      (fun k b => b || f a k) (n a) :=
    Computable.nat_rec hn (Computable.const false)
      ((Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂)
  refine hr.of_eq fun a => ?_
  generalize n a = m
  induction m with
  | zero => rfl
  | succ k ih => simp only [List.range_succ, List.any_append, ← ih]; simp

/-- **The test of the value of a gadget at a code**: some two entries of the value at colours
of the terminal side are nonzero and have different `torsionExp`-th powers, so that their
quotient is not a root of unity. -/
def nonTorsion (c : SheetCode) (g : GadgetCode) : Bool :=
  (List.range (c.rows ^ 4)).any fun i => witnessB c (g.withCols (quad c.rows i))

theorem nonTorsion_computable : Computable₂ nonTorsion := by
  have rows : Primrec fun p : SheetCode × GadgetCode => p.1.rows :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).of_eq fun _ => rfl
  have f : Computable₂ fun (p : SheetCode × GadgetCode) (i : ℕ) =>
      witnessB p.1 (p.2.withCols (quad p.1.rows i)) :=
    (witnessB_computable.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (GadgetCode.withCols_primrec.to_comp.comp (Computable.snd.comp Computable.fst)
        (quad_primrec.to_comp.comp (rows.to_comp.comp Computable.fst) Computable.snd)))).to₂
  have n : Computable fun p : SheetCode × GadgetCode => p.1.rows ^ 4 :=
    ((Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp rows rows) rows)
      rows).to_comp).of_eq fun p => by ring
  exact any_range_computable f n

/-- **A gadget whose value fails the test shows infinite type** (parallel copies). -/
theorem not_frt_of_nonTorsion {c : SheetCode} {S : EdgeProblem} (hd : Denotes c S)
    {g : GadgetCode} (hg : g.cand.Valid) (h : nonTorsion c g = true) : ¬ S.FRT := by
  simp only [nonTorsion, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hw⟩ := h
  have hn : 0 < c.rows := by
    rcases Nat.eq_zero_or_pos c.rows with h0 | h0
    · rw [h0] at hi; simp at hi
    · exact h0
  obtain ⟨h1, h2, h3, h4⟩ := quad_lt (i := i) hn
  have hcols : colsOk c (g.withCols (quad c.rows i)) = true := by
    simp only [colsOk, decide_eq_true_eq]
    exact ⟨h1, h2, h3, h4⟩
  exact witness_sound hd (g.withCols (quad c.rows i)) ((g.valid_withCols _).2 hg) hcols hw

/-- The test passes as soon as one quadruple of colours of the terminal side passes. -/
theorem nonTorsion_of_witnessB {c : SheetCode} {g : GadgetCode} {x y x' y' : ℕ}
    (hx : x < c.rows) (hy : y < c.rows) (hx' : x' < c.rows) (hy' : y' < c.rows)
    (h : witnessB c (g.withCols ((x, y), (x', y'))) = true) : nonTorsion c g = true := by
  obtain ⟨i, hi, hq⟩ := exists_quad hx hy hx' hy'
  simp only [nonTorsion, List.any_eq_true, List.mem_range]
  exact ⟨i, hi, by rw [hq]; exact h⟩

/-! ### Infinite type gives a gadget that fails the test -/

section Complete

variable {V E : Type} [Fintype V] [Fintype E]

/-- The gadget code of a graph with a rotation table and sides. -/
def gadgetOf (G : MultiGraph (Fin 2 ⊕ V) E) (rot : List ℕ) (sorts : List Bool) : GadgetCode :=
  (Fintype.card V, candEdges G, sorts, rot)

theorem gadgetOf_withCols (G : MultiGraph (Fin 2 ⊕ V) E) (rot : List ℕ) (sorts : List Bool)
    (q : (ℕ × ℕ) × (ℕ × ℕ)) : (gadgetOf G rot sorts).withCols q = candOf G rot sorts q := rfl

/-- The gadget code of a drawn, connected graph whose terminals have degree `ℓ` is exact. -/
theorem isExact_gadgetOf {G : MultiGraph (Fin 2 ⊕ V) E} {ℓ : ℕ} {rot : List ℕ}
    (hrot : ∀ sorts cols, (candOf G rot sorts cols).Valid) (sorts : List Bool)
    (hc : GraphConnected G) (hdeg : ∀ i, G.degree (.inl i) = ℓ) :
    (gadgetOf G rot sorts).IsExact ℓ := by
  let φ : Fin 2 ⊕ V ≃ Fin 2 ⊕ Fin (Fintype.card V) :=
    Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin V)
  have hφ : ∀ v, φ v = Sum.map id (Fintype.equivFin V) v := fun v => by
    rcases v with i | v <;> rfl
  have hs : ∀ e, (candOf G rot sorts ((0, 0), (0, 0))).innerGraph.src (edgeIndex e) =
      φ (G.src e) := fun e => by rw [hφ]; exact candOf_innerGraph_src e
  have hd : ∀ e, (candOf G rot sorts ((0, 0), (0, 0))).innerGraph.dst (edgeIndex e) =
      φ (G.dst e) := fun e => by rw [hφ]; exact candOf_innerGraph_dst e
  refine ⟨hrot sorts _, graphConnected_of_relabel G _ φ edgeIndex hs hd hc, fun i => ?_⟩
  have := degree_relabel G _ φ edgeIndex hs hd (.inl i)
  rw [hdeg] at this
  exact this

/-- **At infinite type some exact gadget fails the test** (Theorem 7.1 at a period `ℓ`). -/
theorem exists_isExact_nonTorsion {c : SheetCode} {S : EdgeProblem} (hd : Denotes c S)
    {ℓ : ℕ} (hℓ : S.IsPeriod ℓ) (hf : ¬ S.FRT) :
    ∃ g : GadgetCode, g.IsExact ℓ ∧ nonTorsion c g = true := by
  rw [S.frt_iff_exactFlat_of_isPeriod hℓ] at hf
  obtain ⟨hmode, hrows, hcolsS, L, hL, hentry⟩ := hd
  have hN := torsionExp_pos (degBound c.vars)
  cases S with
  | ordinary P =>
    rename_i q
    have hr : c.rows = q := hrows
    change ¬ OrdinaryExactFlat (Matrix.of P.interaction.table) _ at hf
    simp only [OrdinaryExactFlat, HasTorsionRatios, not_forall] at hf
    obtain ⟨t, ⟨V, E, _, _, G, ⟨D⟩, hconn, hdeg, rfl⟩, p, p', hp, hp', ht⟩ := hf
    obtain ⟨rot, hrot⟩ := exists_rot_valid D
    let g := gadgetOf G rot []
    let cand := candOf G rot [] ((p.1.val, p.2.val), (p'.1.val, p'.2.val))
    have hE : cand.EdgesIn := (hrot _ _).1
    have hcol : cand.cols = ((p.1.val, p.2.val), (p'.1.val, p'.2.val)) := rfl
    obtain ⟨ga, va⟩ := ordinary_tableN P hmode hr _ (fun x x' => hentry x x') cand hE
      (show cand.cols.1.1 < q by rw [hcol]; exact p.1.isLt)
      (show cand.cols.1.2 < q by rw [hcol]; exact p.2.isLt)
    obtain ⟨gb, vb⟩ := ordinary_tableN P hmode hr _ (fun x x' => hentry x x') cand hE
      (show cand.cols.2.1 < q by rw [hcol]; exact p'.1.isLt)
      (show cand.cols.2.2 < q by rw [hcol]; exact p'.2.isLt)
    have hval : ∀ x x' : Fin q, gval cand.innerGraph (Matrix.of P.interaction.table)
        (fun _ _ => 1) ![x, x'] =
        boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x, x'] :=
      fun x x' => by
        rw [boundaryGraphValue_eq_gval]
        exact gval_candOf rot [] _ (Matrix.of P.interaction.table) (fun _ _ => 1) _
    have hw : witnessB c cand = true := by
      refine (witnessB_iff hL cand ga gb).mpr ?_
      rw [va, vb, hval, hval]
      refine ⟨(map_ne_zero _).mpr hp, (map_ne_zero _).mpr hp', ?_⟩
      exact pow_ne_of_not_isOfFinOrder _ hp' ht _ hN
    refine ⟨g, isExact_gadgetOf hrot [] hconn hdeg, ?_⟩
    exact nonTorsion_of_witnessB (by rw [hr]; exact p.1.isLt) (by rw [hr]; exact p.2.isLt)
      (by rw [hr]; exact p'.1.isLt) (by rw [hr]; exact p'.2.isLt) hw
  | sorted F B =>
    rename_i l r
    have hr : c.rows = l := hrows
    have hc : c.ordinary = false := hmode
    change ¬ SortedExactFlat (Matrix.of B) _ at hf
    simp only [SortedExactFlat, HasTorsionRatios, not_forall] at hf
    obtain ⟨t, ⟨V, E, _, _, G, ⟨D⟩, hconn, hdeg, sort, rfl⟩, p, p', hp, hp', ht⟩ := hf
    obtain ⟨rot, hrot⟩ := exists_rot_valid D
    let sorts := List.ofFn fun j : Fin (Fintype.card V) =>
      decide (sort ((Fintype.equivFin V).symm j) = 1)
    let g := gadgetOf G rot sorts
    let cand := candOf G rot sorts ((p.1.val, p.2.val), (p'.1.val, p'.2.val))
    have hE : cand.EdgesIn := (hrot _ _).1
    have hcol : cand.cols = ((p.1.val, p.2.val), (p'.1.val, p'.2.val)) := rfl
    obtain ⟨ga, va⟩ := sorted_tableN F B hc hr hcolsS _ (fun x x' => hentry x x') cand hE
      (show cand.cols.1.1 < l by rw [hcol]; exact p.1.isLt)
      (show cand.cols.1.2 < l by rw [hcol]; exact p.2.isLt)
    obtain ⟨gb, vb⟩ := sorted_tableN F B hc hr hcolsS _ (fun x x' => hentry x x') cand hE
      (show cand.cols.2.1 < l by rw [hcol]; exact p'.1.isLt)
      (show cand.cols.2.2 < l by rw [hcol]; exact p'.2.isLt)
    have hsort : ∀ j : Fin cand.k, sortOf cand j = sort ((Fintype.equivFin V).symm j) := by
      intro j
      simp only [sortOf, cand, candOf, Cand.sorts]
      rw [getD_ofFn_bool (fun j : Fin (Fintype.card V) =>
        decide (sort ((Fintype.equivFin V).symm j) = 1)) j]
      generalize sort ((Fintype.equivFin V).symm j) = s
      fin_cases s <;> rfl
    have hval : ∀ x x' : Fin l, gval cand.innerGraph (doubleTable (Matrix.of B))
        (fun j col => if shoreOf col = sortOf cand j then 1 else 0) ![.inl x, .inl x'] =
        typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf
          (Sum.elim (fun _ => 0) sort) ![.inl x, .inl x'] := fun x x' => by
      rw [typedBoundaryGraphValue_eq_gval _ _ _ _ _ (fun i => by fin_cases i <;> rfl)]
      have := gval_candOf (G := G) rot sorts ((p.1.val, p.2.val), (p'.1.val, p'.2.val))
        (doubleTable (Matrix.of B)) (fun v col => if shoreOf col = sort v then 1 else 0)
        ![.inl x, .inl x']
      refine Eq.trans ?_ (this.trans ?_)
      · congr 1
        funext j col
        rw [hsort j]
      · congr 1
        funext v col
        by_cases h : shoreOf col = sort v <;> simp [h]
    have hw : witnessB c cand = true := by
      refine (witnessB_iff hL cand ga gb).mpr ?_
      rw [va, vb, hval, hval]
      refine ⟨(map_ne_zero _).mpr hp, (map_ne_zero _).mpr hp', ?_⟩
      exact pow_ne_of_not_isOfFinOrder _ hp' ht _ hN
    refine ⟨g, isExact_gadgetOf hrot sorts hconn hdeg, ?_⟩
    exact nonTorsion_of_witnessB (by rw [hr]; exact p.1.isLt) (by rw [hr]; exact p.2.isLt)
      (by rw [hr]; exact p'.1.isLt) (by rw [hr]; exact p'.2.isLt) hw

end Complete

end SymPlGH.Paper.DoubleSearch

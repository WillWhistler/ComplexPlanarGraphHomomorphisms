module

public import SymPlGH.Paper.DoubleSearch.Lemma

/-!
# The two enumerations of the double search exist and are computable

The gadgets are plane graphs with two marked vertices on the outer face, and the valid shapes
are finite objects that pass a computable check; so both enumerations of Lemma 39.6 exist and
are computable.

* `gadgetEnum ℓ`: the `N`-th entry decodes `N` as a gadget code together with a list of walks,
  one from the first terminal to every vertex, and keeps the gadget code when the finite check
  passes (`ExactCheck`): the rotation table draws the graph (`Cand.Valid`), both terminals have
  degree `ℓ` (counted on the edge list), and the walks are walks of the graph, so that it is
  connected. `gadgetEnumeration` shows that this enumerates exactly the connected gadgets with
  two distinct terminals of degree `ℓ`, and `gadgetEnum_computable` that it is computable.
* `shapeEnum K`: the `N`-th entry decodes `N` as a shape and keeps it when it is valid.
* `doubleSearch_decides`: **Lemma 39.6 with these enumerations**: under exactly the hypotheses
  of the lemma, every step of the double search is a finite computation, the search stops, and
  its answer is the type of `D`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.DoubleSearch

open SymPlGH.Decision.Run SymPlGH.Decision.Negative SymPlGH.Decision.RealTest
open SymPlGH.Assembly SymPlGH.FiniteType PlanarHom Primrec
open scoped Classical

/-! ### Vertex codes -/

/-- The code of a vertex: `0` and `1` for the terminals, `2 + j` for the inner vertex `j`. -/
def vcode {k : ℕ} : Fin 2 ⊕ Fin k → ℕ := Sum.elim (fun i => i.val) (fun j => 2 + j.val)

theorem vcode_lt {k : ℕ} (v : Fin 2 ⊕ Fin k) : vcode v < k + 2 := by
  rcases v with i | j
  · simp [vcode]; omega
  · simp [vcode]; omega

theorem dec_vcode (c : Cand) (v : Fin 2 ⊕ Fin c.k) : c.dec (vcode v) = v := by
  rcases v with i | j
  · simp only [Cand.dec, vcode, Sum.elim_inl, i.isLt, ↓reduceDIte]
  · have h1 : ¬ (2 + j.val < 2) := by omega
    have h2 : 2 + j.val < c.k + 2 := by omega
    simp only [Cand.dec, vcode, Sum.elim_inr, h1, h2, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)

theorem vcode_dec (c : Cand) {x : ℕ} (hx : x < c.k + 2) : vcode (c.dec x) = x := by
  unfold Cand.dec
  split_ifs with h1
  · simp [vcode]
  · simp [vcode]; omega

/-! ### Degrees counted on the edge list -/

/-- The degree of the vertex with code `i`, counted on the edge list. -/
def degCount (E : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (E.filter fun p => p.1 = i).length + (E.filter fun p => p.2 = i).length

theorem card_filter_getD {α : Type} (P : α → Prop) [DecidablePred P] (d : α) :
    ∀ l : List α, (Finset.univ.filter fun e : Fin l.length => P (l.getD e.val d)).card =
      (l.filter fun a => P a).length := by
  intro l
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun j => if P (l.getD j d) then 1 else 0)]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]
    by_cases h : P a <;> simp [h]

theorem degree_inl (c : Cand) (hE : c.EdgesIn) (i : Fin 2) :
    c.innerGraph.degree (.inl i) = degCount c.edges i.val := by
  have key : ∀ x, x < c.k + 2 → (c.dec x = .inl i ↔ x = i.val) := by
    intro x hx
    constructor
    · intro h
      have := vcode_dec c hx
      rw [h] at this
      simpa [vcode] using this.symm
    · rintro rfl
      exact dec_vcode c (.inl i)
  have hmem : ∀ e : Fin c.m, c.edges.getD e.val (0, 0) ∈ c.edges := fun e => Cand.getD_mem_edges e.isLt
  unfold MultiGraph.degree degCount
  congr 1
  · rw [← card_filter_getD (fun p : ℕ × ℕ => p.1 = i.val) (0, 0) c.edges]
    refine Finset.card_equiv (Equiv.refl _) fun e => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact key _ (hE _ (hmem e)).1
  · rw [← card_filter_getD (fun p : ℕ × ℕ => p.2 = i.val) (0, 0) c.edges]
    refine Finset.card_equiv (Equiv.refl _) fun e => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact key _ (hE _ (hmem e)).2

/-! ### Walks -/

/-- Two vertex codes are equal or joined by an edge of the list. -/
def Adj (E : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a = b ∨ ∃ p ∈ E, (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)

theorem adj_symm {E : List (ℕ × ℕ)} {a b : ℕ} (h : Adj E a b) : Adj E b a := by
  rcases h with rfl | ⟨p, hp, h | h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p, hp, Or.inr h⟩
  · exact Or.inr ⟨p, hp, Or.inl h⟩

/-- A walk from `s` to `v`, written with list lookups. -/
def WalkOK (E : List (ℕ × ℕ)) (w : List ℕ) (s v : ℕ) : Prop :=
  0 < w.length ∧ w.getD 0 0 = s ∧ w.getD (w.length - 1) 0 = v ∧
    ∀ i < w.length - 1, Adj E (w.getD i 0) (w.getD (i + 1) 0)

theorem walkOK_iff (E : List (ℕ × ℕ)) (w : List ℕ) (s v : ℕ) :
    WalkOK E w s v ↔ w.head? = some s ∧ w.getLast? = some v ∧ w.IsChain (Adj E) := by
  constructor
  · rintro ⟨hl, h0, hv, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl, ← h0,
        List.getD_eq_getElem _ _ hl]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), ← hv,
        List.getD_eq_getElem _ _ (by omega)]
    · rw [List.isChain_iff_getElem]
      intro i hi
      have := hc i (by omega)
      rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi] at this
  · rintro ⟨h0, hv, hc⟩
    have hl : 0 < w.length := by
      rcases w with _ | ⟨a, w⟩
      · simp at h0
      · simp
    refine ⟨hl, ?_, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl] at h0
      rw [List.getD_eq_getElem _ _ hl]
      exact Option.some_injective _ h0
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hv
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact Option.some_injective _ hv
    · intro i hi
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact List.isChain_iff_getElem.mp hc i (by omega)

section Graph

variable (c : Cand)

/-- An edge of the list gives a step of the inner graph. -/
theorem endpointStep_of_mem {p : ℕ × ℕ} (hp : p ∈ c.edges) :
    SymPlGH.Algorithm.Pfaffian.EndpointStep c.innerGraph.src c.innerGraph.dst
      (c.dec p.1) (c.dec p.2) := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hp
  refine ⟨⟨n, hn⟩, ?_, ?_⟩
  · simp only [Cand.innerGraph]; rw [List.getD_eq_getElem _ _ hn]
  · simp only [Cand.innerGraph]; rw [List.getD_eq_getElem _ _ hn]

/-- Along a walk every code is a vertex reached from the first. -/
theorem chain_reach (hE : c.EdgesIn) : ∀ (l : List ℕ) (a : ℕ), (a :: l).IsChain (Adj c.edges) →
    a < c.k + 2 → ∀ x ∈ a :: l, x < c.k + 2 ∧
      Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep c.innerGraph.src c.innerGraph.dst)
        (c.dec a) (c.dec x)
  | [], a, _, ha, x, hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨ha, Relation.EqvGen.refl _⟩
  | b :: l, a, hc, ha, x, hx => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hab, hc⟩ := hc
    have hb : b < c.k + 2 ∧
        Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep c.innerGraph.src c.innerGraph.dst)
          (c.dec a) (c.dec b) := by
      rcases hab with rfl | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨ha, Relation.EqvGen.refl _⟩
      · refine ⟨h2 ▸ (hE p hp).2, ?_⟩
        rw [← h1, ← h2]
        exact Relation.EqvGen.rel _ _ (endpointStep_of_mem c hp)
      · refine ⟨h1 ▸ (hE p hp).1, ?_⟩
        rw [← h1, ← h2]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (endpointStep_of_mem c hp))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨ha, Relation.EqvGen.refl _⟩
    · obtain ⟨hx1, hx2⟩ := chain_reach hE l b hc hb.1 x hx
      exact ⟨hx1, Relation.EqvGen.trans _ _ _ hb.2 hx2⟩

/-- Walks from the first terminal to every vertex make the inner graph connected. -/
theorem graphConnected_of_walks (hE : c.EdgesIn) (W : List (List ℕ))
    (hW : ∀ v < c.k + 2, WalkOK c.edges (W.getD v []) 0 v) : GraphConnected c.innerGraph := by
  have reach : ∀ u : Fin 2 ⊕ Fin c.k, Relation.EqvGen
      (SymPlGH.Algorithm.Pfaffian.EndpointStep c.innerGraph.src c.innerGraph.dst) (.inl 0) u := by
    intro u
    obtain ⟨h0, hv, hc⟩ := (walkOK_iff _ _ _ _).mp (hW _ (vcode_lt u))
    obtain ⟨a, l, hw⟩ : ∃ a l, W.getD (vcode u) [] = a :: l := by
      cases h : W.getD (vcode u) [] with
      | nil => rw [h] at h0; simp at h0
      | cons a l => exact ⟨a, l, rfl⟩
    rw [hw] at h0 hv hc
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    have hlast : vcode u ∈ 0 :: l := List.mem_of_getLast? hv
    have := (chain_reach c hE l 0 hc (by omega) _ hlast).2
    rw [dec_vcode] at this
    have h00 : c.dec 0 = .inl 0 := rfl
    rwa [h00] at this
  intro u v
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (reach u)) (reach v)

/-- A connected inner graph has walks from every vertex to every vertex. -/
theorem exists_walk (hE : c.EdgesIn) {u v : Fin 2 ⊕ Fin c.k}
    (h : Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep c.innerGraph.src
      c.innerGraph.dst) u v) :
    ∃ w : List ℕ, w.head? = some (vcode u) ∧ w.getLast? = some (vcode v) ∧
      w.IsChain (Adj c.edges) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, ha, hb⟩ := hab
    have hp : c.edges.getD e.val (0, 0) ∈ c.edges := Cand.getD_mem_edges e.isLt
    refine ⟨[vcode a, vcode b], rfl, rfl, List.isChain_pair.mpr (Or.inr ⟨_, hp, Or.inl ⟨?_, ?_⟩⟩)⟩
    · rw [← ha]; exact (vcode_dec c (hE _ hp).1).symm
    · rw [← hb]; exact (vcode_dec c (hE _ hp).2).symm
  | refl a => exact ⟨[vcode a], rfl, rfl, List.isChain_singleton _⟩
  | symm a b _ ih =>
    obtain ⟨w, h0, h1, hc⟩ := ih
    refine ⟨w.reverse, by rw [List.head?_reverse, h1], by rw [List.getLast?_reverse, h0], ?_⟩
    exact List.isChain_reverse.mpr (hc.imp fun _ _ h => adj_symm h)
  | trans a b d _ _ ih1 ih2 =>
    obtain ⟨w1, h10, h11, hc1⟩ := ih1
    obtain ⟨w2, h20, h21, hc2⟩ := ih2
    have hw2 : w2 ≠ [] := by rintro rfl; simp at h20
    have hw1 : w1 ≠ [] := by rintro rfl; simp at h10
    refine ⟨w1 ++ w2, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hw1]; exact h10
    · rw [List.getLast?_append_of_ne_nil _ hw2]; exact h21
    · refine List.isChain_append.mpr ⟨hc1, hc2, fun x hx y hy => ?_⟩
      rw [h11, Option.mem_some_iff] at hx
      rw [h20, Option.mem_some_iff] at hy
      exact Or.inl (hx.symm.trans hy)

end Graph

/-! ### The finite check of an exact gadget -/

/-- **The finite check** of a gadget code with a list of walks at the degree `ℓ`. -/
def ExactCheck (ℓ : ℕ) (g : GadgetCode) (W : List (List ℕ)) : Prop :=
  g.cand.Valid ∧ degCount g.2.1 0 = ℓ ∧ degCount g.2.1 1 = ℓ ∧
    ∀ v < g.1 + 2, WalkOK g.2.1 (W.getD v []) 0 v

theorem isExact_of_check {ℓ : ℕ} {g : GadgetCode} {W : List (List ℕ)} (h : ExactCheck ℓ g W) :
    g.IsExact ℓ := by
  obtain ⟨hv, h0, h1, hw⟩ := h
  have hE : g.cand.EdgesIn := hv.1
  refine ⟨hv, graphConnected_of_walks g.cand hE W hw, fun i => ?_⟩
  rw [degree_inl g.cand hE]
  fin_cases i
  · exact h0
  · exact h1

theorem exists_check {ℓ : ℕ} {g : GadgetCode} (h : g.IsExact ℓ) : ∃ W, ExactCheck ℓ g W := by
  obtain ⟨hv, hc, hd⟩ := h
  have hE : g.cand.EdgesIn := hv.1
  have walk : ∀ v : Fin (g.1 + 2), ∃ w : List ℕ, WalkOK g.2.1 w 0 v.val := by
    intro v
    obtain ⟨w, h0, h1, hch⟩ := exists_walk g.cand hE (hc (.inl 0) (g.cand.dec v.val))
    refine ⟨w, (walkOK_iff _ _ _ _).mpr ⟨h0, ?_, hch⟩⟩
    rw [h1, vcode_dec g.cand v.isLt]
  choose W hW using walk
  refine ⟨List.ofFn W, hv, ?_, ?_, fun v hv' => ?_⟩
  · have := hd 0; rw [degree_inl g.cand hE] at this; exact this
  · have := hd 1; rw [degree_inl g.cand hE] at this; exact this
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    exact hW ⟨v, hv'⟩

/-! ### The check is primitive recursive -/

theorem adj_primrec : PrimrecPred fun z : List (ℕ × ℕ) × ℕ × ℕ => Adj z.1 z.2.1 z.2.2 := by
  have r : PrimrecRel fun (p : ℕ × ℕ) (z : List (ℕ × ℕ) × ℕ × ℕ) =>
      (p.1 = z.2.1 ∧ p.2 = z.2.2) ∨ (p.1 = z.2.2 ∧ p.2 = z.2.1) :=
    ((Primrec.eq.comp (fst.comp fst) (fst.comp (snd.comp snd))).and
      (Primrec.eq.comp (snd.comp fst) (snd.comp (snd.comp snd)))).or
      ((Primrec.eq.comp (fst.comp fst) (snd.comp (snd.comp snd))).and
        (Primrec.eq.comp (snd.comp fst) (fst.comp (snd.comp snd))))
  exact ((Primrec.eq.comp (fst.comp snd) (snd.comp snd)).or
    (r.exists_mem_list.comp fst Primrec.id)).of_eq fun _ => Iff.rfl

theorem walkOK_primrec :
    PrimrecPred fun z : List (ℕ × ℕ) × List ℕ × ℕ × ℕ => WalkOK z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have w : Primrec fun z : List (ℕ × ℕ) × List ℕ × ℕ × ℕ => z.2.1 := fst.comp snd
  have len : Primrec fun z : List (ℕ × ℕ) × List ℕ × ℕ × ℕ => z.2.1.length := list_length.comp w
  have r : PrimrecRel fun (i : ℕ) (z : List (ℕ × ℕ) × List ℕ × ℕ × ℕ) =>
      Adj z.1 (z.2.1.getD i 0) (z.2.1.getD (i + 1) 0) :=
    adj_primrec.comp (Primrec.pair (fst.comp snd) (Primrec.pair
      ((list_getD 0).comp (w.comp snd) fst)
      ((list_getD 0).comp (w.comp snd) (succ.comp fst))))
  have hall : PrimrecPred fun z : List (ℕ × ℕ) × List ℕ × ℕ × ℕ =>
      ∀ i < z.2.1.length - 1, Adj z.1 (z.2.1.getD i 0) (z.2.1.getD (i + 1) 0) :=
    (r.forall_mem_list.comp (list_range.comp (nat_sub.comp len (const 1))) Primrec.id).of_eq
      fun z => by simp
  have h : PrimrecPred fun z : List (ℕ × ℕ) × List ℕ × ℕ × ℕ => 0 < z.2.1.length ∧
      z.2.1.getD 0 0 = z.2.2.1 ∧ z.2.1.getD (z.2.1.length - 1) 0 = z.2.2.2 ∧
        ∀ i < z.2.1.length - 1, Adj z.1 (z.2.1.getD i 0) (z.2.1.getD (i + 1) 0) :=
    (nat_lt.comp (const 0) len).and ((Primrec.eq.comp ((list_getD 0).comp w (const 0))
      (fst.comp (snd.comp snd))).and ((Primrec.eq.comp ((list_getD 0).comp w
        (nat_sub.comp len (const 1))) (snd.comp (snd.comp snd))).and
          hall))
  exact h.of_eq fun _ => Iff.rfl

theorem exactCheck_primrec :
    PrimrecPred fun x : ℕ × GadgetCode × List (List ℕ) => ExactCheck x.1 x.2.1 x.2.2 := by
  have g : Primrec fun x : ℕ × GadgetCode × List (List ℕ) => x.2.1 := fst.comp snd
  have E : Primrec fun x : ℕ × GadgetCode × List (List ℕ) => x.2.1.2.1 := fst.comp (snd.comp g)
  have cand : Primrec fun x : ℕ × GadgetCode × List (List ℕ) => x.2.1.cand :=
    GadgetCode.withCols_primrec.comp g (const ((0, 0), (0, 0)))
  have deg : Primrec₂ degCount := by
    have f1 : PrimrecRel fun (p : ℕ × ℕ) (i : ℕ) => p.1 = i := Primrec.eq.comp (fst.comp fst) snd
    have f2 : PrimrecRel fun (p : ℕ × ℕ) (i : ℕ) => p.2 = i := Primrec.eq.comp (snd.comp fst) snd
    exact (nat_add.comp (list_length.comp f1.listFilter) (list_length.comp f2.listFilter)).of_eq
      fun _ => rfl
  have r : PrimrecRel fun (v : ℕ) (x : ℕ × GadgetCode × List (List ℕ)) =>
      WalkOK x.2.1.2.1 (x.2.2.getD v []) 0 v :=
    walkOK_primrec.comp (Primrec.pair (E.comp snd) (Primrec.pair
      ((list_getD []).comp (snd.comp (snd.comp snd)) fst) (Primrec.pair (const 0) fst)))
  have hall : PrimrecPred fun x : ℕ × GadgetCode × List (List ℕ) =>
      ∀ v < x.2.1.1 + 2, WalkOK x.2.1.2.1 (x.2.2.getD v []) 0 v :=
    (r.forall_mem_list.comp (list_range.comp (nat_add.comp (fst.comp g) (const 2)))
      Primrec.id).of_eq fun z => by simp
  have h : PrimrecPred fun x : ℕ × GadgetCode × List (List ℕ) => x.2.1.cand.Valid ∧
      degCount x.2.1.2.1 0 = x.1 ∧ degCount x.2.1.2.1 1 = x.1 ∧
        ∀ v < x.2.1.1 + 2, WalkOK x.2.1.2.1 (x.2.2.getD v []) 0 v :=
    (Cand.valid_primrec.comp cand).and ((Primrec.eq.comp (deg.comp E (const 0)) fst).and
      ((Primrec.eq.comp (deg.comp E (const 1)) fst).and
        hall))
  exact h.of_eq fun _ => Iff.rfl

/-! ### The two enumerations -/

/-- **The enumeration of the connected gadgets with two distinct terminals of degree `ℓ`.** -/
def gadgetEnum (ℓ N : ℕ) : Option GadgetCode :=
  (Encodable.decode N : Option (GadgetCode × List (List ℕ))).bind fun gw =>
    bif decide (ExactCheck ℓ gw.1 gw.2) then some gw.1 else none

theorem gadgetEnum_computable : Computable₂ gadgetEnum := by
  have dec : Primrec fun x : ℕ × GadgetCode × List (List ℕ) => decide (ExactCheck x.1 x.2.1 x.2.2) :=
    exactCheck_primrec.decide
  have f : Computable₂ fun (p : ℕ × ℕ) (gw : GadgetCode × List (List ℕ)) =>
      bif decide (ExactCheck p.1 gw.1 gw.2) then some gw.1 else none :=
    (Computable.cond (dec.to_comp.comp (Computable.pair (Computable.fst.comp Computable.fst)
      Computable.snd)) (Computable.option_some.comp (Computable.fst.comp Computable.snd))
        (Computable.const none)).to₂
  exact (Computable.option_bind (Computable.decode.comp Computable.snd) f).of_eq fun _ => rfl

theorem gadgetEnumeration (ℓ : ℕ) : GadgetEnumeration ℓ (gadgetEnum ℓ) := by
  refine ⟨fun N g h => ?_, fun g hg => ?_⟩
  · simp only [gadgetEnum, Option.bind_eq_some_iff] at h
    obtain ⟨gw, -, h⟩ := h
    by_cases hc : ExactCheck ℓ gw.1 gw.2
    · simp only [hc, decide_true, Bool.cond_true, Option.some.injEq] at h
      exact h ▸ isExact_of_check hc
    · simp [hc] at h
  · obtain ⟨W, hW⟩ := exists_check hg
    refine ⟨Encodable.encode (g, W), ?_⟩
    simp [gadgetEnum, Encodable.encodek, hW]

/-- **The enumeration of the valid shapes of a kind for an input.** -/
def shapeEnum (K : CertificateKind) (i : K.Input) (N : ℕ) : Option K.Shape :=
  (Encodable.decode N : Option K.Shape).bind fun s => bif K.valid i s then some s else none

theorem shapeEnum_computable (K : CertificateKind) : Computable₂ (shapeEnum K) := by
  have f : Computable₂ fun (p : K.Input × ℕ) (s : K.Shape) =>
      bif K.valid p.1 s then some s else none :=
    (Computable.cond (K.valid_computable.comp (Computable.fst.comp Computable.fst)
      Computable.snd) (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂
  exact (Computable.option_bind (Computable.decode.comp Computable.snd) f).of_eq fun _ => rfl

theorem shapeEnumeration (K : CertificateKind) (i : K.Input) :
    ShapeEnumeration K i (shapeEnum K i) := by
  refine ⟨fun N s h => ?_, fun s hs => ⟨Encodable.encode s, ?_⟩⟩
  · simp only [shapeEnum, Option.bind_eq_some_iff] at h
    obtain ⟨s', -, h⟩ := h
    cases hv : K.valid i s'
    · simp [hv] at h
    · simp only [hv, Bool.cond_true, Option.some.injEq] at h
      exact h ▸ hv
  · simp [shapeEnum, Encodable.encodek, hs]

/-- **Lemma 39.6 (the double search)**, with the enumerations `gadgetEnum` and `shapeEnum`. Let
`D` (the edge problem `S`) be a twinned Hadamard matrix with scalar `1`, given by the code of the
input `i` (with candidate data in the bipartite kind), and let `ℓ` be a period of a choice for
`D`. Let a kind of certificate for the case of `D` be sound, and suppose that, if `D` has finite
type, some valid shape of this kind has, completed, a true sentence. Then every step of the
double search is a finite computation, the double search stops at `D`, and its answer is the
type of `D`: `true` exactly when `D` has finite type. -/
theorem doubleSearch_decides (K : CertificateKind) {i : K.Input} {ℓ : ℕ} {S : EdgeProblem}
    (hS : S.HasScalarOne) (hd : Denotes (K.code i) S) (hℓ : S.IsPeriod ℓ)
    (hcase : K.case i) (hK : K.Sound) (hcert : S.FRT → K.HasTrueSentence i) :
    Computable₂ (step K (fun p => gadgetEnum p.2) (shapeEnum K)) ∧
      (doubleSearch K (fun p => gadgetEnum p.2) (shapeEnum K) (i, ℓ)).Dom ∧
      ∀ b ∈ doubleSearch K (fun p => gadgetEnum p.2) (shapeEnum K) (i, ℓ), (b = true ↔ S.FRT) :=
  doubleSearch_spec (gadgetEnum_computable.comp (Computable.snd.comp Computable.fst)
    Computable.snd) (shapeEnum_computable K) hS hd hℓ hcase hK hcert (gadgetEnumeration ℓ)
    (shapeEnumeration K i)

end SymPlGH.Paper.DoubleSearch

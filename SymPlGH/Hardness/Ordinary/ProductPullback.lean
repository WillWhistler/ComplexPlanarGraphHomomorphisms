module

public import SymPlGH.Problem.Balanced.BalancedClassFiniteQuery
public import SymPlGH.Hardness.Ordinary.UndirectedBalance

/-!
# Product-charged colour lifts on undirected balanced graphs

Lemmas 31.2 and 31.3 (the realization rule): on the class
alphabet of an ordinary sheet the interaction `H` reads physically as
`c β_x β_y H(i(x), i(y))`, a product of the two endpoint phases, and its
conjugate bundle as the product of the inverse phases. At a vertex the
phases therefore cancel when the charges of the incident edges sum to
zero, counted without orientation and with loops twice
(`IncidenceChargeBalanced`).

* `evaluate_uniformProductColourPullback`: on an undirected balanced
  graph, the product-charged pullback of class labels to uniform fibres
  evaluates the class labels times the fibre size per vertex.
* `uniformProductColourPullbackStructuredFiniteQuery`: one costed query
  on the same graph, for any validity predicate that implies planar
  validity and undirected balance.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.ProductPullback

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped BigOperators Classical

variable {C D K : Type} [Field K] {b : ℕ}

/-- The endpoints and label of every edge of a valid mixed code are in range. -/
theorem edgeBounds (g : MixedCode) (valid : g.Valid b 0) (e : Fin g.edges.length) :
    g.edges[e.val].1 < g.vertices ∧ g.edges[e.val].2.1 < g.vertices ∧ g.edges[e.val].2.2 < b :=
  valid.1 _ (List.getElem_mem e.isLt)

/-- The source of an edge occurrence. -/
def source (g : MixedCode) (valid : g.Valid b 0) (e : Fin g.edges.length) : Fin g.vertices :=
  ⟨g.edges[e.val].1, (edgeBounds g valid e).1⟩

/-- The target of an edge occurrence. -/
def target (g : MixedCode) (valid : g.Valid b 0) (e : Fin g.edges.length) : Fin g.vertices :=
  ⟨g.edges[e.val].2.1, (edgeBounds g valid e).2.1⟩

/-- The label of an edge occurrence. -/
def label (g : MixedCode) (valid : g.Valid b 0) (e : Fin g.edges.length) : Fin b :=
  ⟨g.edges[e.val].2.2, (edgeBounds g valid e).2.2⟩

/-- **Undirected charge balance**: at every vertex the charges of the
incident edge occurrences sum to zero, a loop counted twice. -/
def IncidenceChargeBalanced (g : MixedCode) (valid : g.Valid b 0) (charge : Fin b → ℤ) : Prop :=
  ∀ v : Fin g.vertices,
    (∑ e : Fin g.edges.length, if source g valid e = v then charge (label g valid e) else 0) +
      (∑ e : Fin g.edges.length, if target g valid e = v then charge (label g valid e) else 0) = 0

/-- An edge includes one factor of each endpoint amplitude per unit of
its label's charge. -/
def binaryProductColourPullback (projection : C → D) (amplitude : C → Kˣ)
    (charge : Fin b → ℤ) (Y : Fin b → Matrix D D K) : Fin b → Matrix C C K :=
  fun j x y => ((amplitude x * amplitude y) ^ charge j : Kˣ).val * Y j (projection x) (projection y)

/-- A product over edges of amplitude powers at their endpoints regroups as a product over
    vertices. -/
theorem prod_endpoint_zpow {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommGroup G]
    (endpt : E → V) (charge : E → ℤ) (amplitude : V → G) :
    (∏ e, amplitude (endpt e) ^ charge e) =
      ∏ v, amplitude v ^ (∑ e, if endpt e = v then charge e else 0) := by
  calc
    _ = ∏ e, ∏ v, amplitude v ^ (if endpt e = v then charge e else 0) := by
      apply Finset.prod_congr rfl
      intro e _
      symm
      rw [Finset.prod_eq_single (endpt e)]
      · simp only [ite_true]
      · intro v _ ne
        simp only [ite_eq_right (Ne.symm ne), zpow_zero]
      · simp
    _ = ∏ v, ∏ e, amplitude v ^ (if endpt e = v then charge e else 0) := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      let weight (e : E) := if endpt e = v then charge e else 0
      have powers (s : Finset E) : (∏ e ∈ s, amplitude v ^ weight e) =
          amplitude v ^ (∑ e ∈ s, weight e) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert e s absent ih => rw [Finset.prod_insert absent, Finset.sum_insert absent, zpow_add, ih]
      exact powers Finset.univ

/-- For balanced charges, the product over edges of the endpoint amplitudes raised to the charges
    is one. -/
theorem undirected_unit_product {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommGroup G]
    (src dst : E → V) (charge : E → ℤ) (amplitude : V → G)
    (balance : ∀ v, (∑ e, if src e = v then charge e else 0) +
      (∑ e, if dst e = v then charge e else 0) = 0) :
    (∏ e, (amplitude (src e) * amplitude (dst e)) ^ charge e) = 1 := by
  rw [show (∏ e, (amplitude (src e) * amplitude (dst e)) ^ charge e) =
      (∏ e, amplitude (src e) ^ charge e) * (∏ e, amplitude (dst e) ^ charge e) by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => mul_zpow _ _ _,
    prod_endpoint_zpow src, prod_endpoint_zpow dst, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => by rw [← zpow_add, balance, zpow_zero]

/-- The encoded undirected balance gives the balance on edge occurrences. -/
theorem incidenceChargeBalanced_of_encoded (g : MixedCode) (valid : g.Valid b 0) (charge : Fin b → ℤ)
    (h : SymPlGH.Hardness.Ordinary.UndirectedChargeBalanced charge g.edges) :
    IncidenceChargeBalanced g valid charge := by
  intro v
  have hv := h v.val
  unfold SymPlGH.Hardness.Ordinary.undirectedTally at hv
  have word : g.edges = List.ofFn (fun e : Fin g.edges.length => g.edges[e.val]) :=
    List.ofFn_getElem.symm
  rw [word, List.map_ofFn, List.sum_ofFn] at hv
  rw [← Finset.sum_add_distrib]
  convert hv using 2 with e
  simp only [Function.comp_apply, source, target, label, Fin.ext_iff, encodedEdgeCharge,
    dite_eq_left (edgeBounds g valid e).2.2]

/-- A balanced graph evaluates the same over the product-charged colour pullback as over the
    uncharged colour pullback. -/
theorem evaluate_binaryProductColourPullback [Fintype C] [Fintype D]
    (g : MixedCode) (valid : g.Valid b 0) (projection : C → D) (amplitude : C → Kˣ)
    (charge : Fin b → ℤ) (Y : Fin b → Matrix D D K)
    (balance : IncidenceChargeBalanced g valid charge) :
    g.evaluate valid (binaryProductColourPullback projection amplitude charge Y)
        (fun u : Fin 0 => u.elim0) (fun _ => 1) =
      g.evaluate valid (binaryColourPullback projection Y) (fun u : Fin 0 => u.elim0)
        (fun _ => 1) := by
  unfold evaluate
  apply Finset.sum_congr rfl
  intro σ _
  congr 2
  let M := binaryProductColourPullback projection amplitude charge Y
  let N := binaryColourPullback projection Y
  change (g.edges.map (binaryValue g.vertices b M σ)).prod =
    (g.edges.map (binaryValue g.vertices b N σ)).prod
  have word : g.edges = List.ofFn (fun e : Fin g.edges.length => g.edges[e.val]) :=
    List.ofFn_getElem.symm
  have rows (F : Fin b → Matrix C C K) :
      (g.edges.map (binaryValue g.vertices b F σ)).prod =
        ∏ e : Fin g.edges.length, F (label g valid e) (σ (source g valid e)) (σ (target g valid e)) := by
    conv_lhs => rw [word, List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro e _
    exact dite_eq_left (edgeBounds g valid e)
  rw [rows, rows]
  let gauge (e : Fin g.edges.length) := (amplitude (σ (source g valid e)) *
    amplitude (σ (target g valid e))) ^ charge (label g valid e)
  have one : (∏ e, gauge e) = 1 :=
    undirected_unit_product (source g valid) (target g valid) (fun e => charge (label g valid e))
      (amplitude ∘ σ) balance
  have fieldProduct : (∏ e, (gauge e).val) = (1 : K) := by
    change (∏ e, Units.coeHom K (gauge e)) = 1
    rw [← map_prod, one, map_one]
  change (∏ e : Fin g.edges.length, (gauge e).val *
    N (label g valid e) (σ (source g valid e)) (σ (target g valid e))) = _
  rw [Finset.prod_mul_distrib, fieldProduct, one_mul]

/-- For a balanced graph and fibres of common size `w`, the evaluation over the product-charged
    colour pullback is `w ^ v` times the evaluation over the projected palette, where `v` is the
    number of vertices. -/
theorem evaluate_uniformProductColourPullback [Fintype C] [Fintype D]
    (g : MixedCode) (valid : g.Valid b 0) (projection : C → D) (amplitude : C → Kˣ)
    (charge : Fin b → ℤ) (Y : Fin b → Matrix D D K)
    (balance : IncidenceChargeBalanced g valid charge)
    (width : ℕ) (fibres : ∀ c, Nat.card {a // projection a = c} = width) :
    g.evaluate valid (binaryProductColourPullback projection amplitude charge Y)
        (fun u : Fin 0 => u.elim0) (fun _ => 1) =
      (width : K) ^ g.vertices * g.evaluate valid Y (fun u : Fin 0 => u.elim0) (fun _ => 1) := by
  rw [evaluate_binaryProductColourPullback g valid projection amplitude charge Y balance,
    evaluate_uniformColourPullback g valid projection width fibres Y]

variable [Algebra ℚ K] {n dimension : ℕ}

/-- **One query for undirected balanced class graphs**: the same graph
with the product-charged physical palette, recovered by dividing by the
fibre factor. Any validity predicate implying planar validity and
undirected balance may be used. -/
def uniformProductColourPullbackStructuredFiniteQuery
    {C I : Type} [Fintype C] [Fintype I]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (projection : C → I) (amplitude : C → Kˣ) (charge : Fin n → ℤ)
    (width : ℕ) (positive : 0 < width) (fibres : ∀ i, Nat.card {x // projection x = i} = width)
    (Y : Fin n → Matrix I I K) (Valid : MixedCode → Prop)
    (hValid : ∀ g, Valid g → ∃ valid : g.PlanarValid n 0, IncidenceChargeBalanced g valid.1 charge) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding Valid)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid n 0))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // Valid g} =>
        totalEvaluation Y (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid n 0} =>
        totalEvaluation (binaryProductColourPullback projection amplitude charge Y)
          (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val) := by
  let field := numberFieldEncoding basis
  have power : FP (encoding.prod field.list) field
      (fun pair : MixedCode × List K => (width : K) ^ pair.1.vertices) :=
    ((fp_fst encoding field.list).comp fp_vertices).comp
      (PlanarHom.FixedPowerMachines.fp_power basis (width : K))
  have answer : FP (encoding.prod field.list) field (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  have divide : FP (encoding.prod field.list) field
      (fun pair : MixedCode × List K => pair.2.sum / (width : K) ^ pair.1.vertices) :=
    (answer.pair power).comp (PlanarHom.FixedFieldArithmetic.fp_division basis)
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field
    Valid (PlanarValid n 0)
    (totalEvaluation Y (fun l : Fin 0 => l.elim0) (fun _ => 1))
    (totalEvaluation (binaryProductColourPullback projection amplitude charge Y)
      (fun l : Fin 0 => l.elim0) (fun _ => 1))
    (fun g => [g]) (fun g answers => answers.sum / (width : K) ^ g.vertices)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding) divide
  · intro g hg query member
    obtain rfl := List.mem_singleton.mp member
    exact (hValid _ hg).choose
  · intro g hg
    obtain ⟨valid, balance⟩ := hValid g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ valid.1, totalEvaluation_valid _ _ _ _ valid.1,
      evaluate_uniformProductColourPullback g valid.1 projection amplitude charge Y balance width fibres]
    let _ : CharZero K := Algebra.charZero_of_charZero ℚ K
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))

end SymPlGH.Hardness.Ordinary.ProductPullback

module

public import SymPlGH.Problem.UniformColourPullback

/-!
# Weighted colour lifts on balanced directed graphs

At a vertex the outgoing and incoming charges cancel in every
assignment. A loop supplies both incidences. Summing the uniform
colour fibres then contributes one size factor per declared vertex.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open scoped BigOperators

variable {C D K : Type} [Field K] {b : ℕ}

private theorem balanced_unit_product
    {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommGroup G]
    (src dst : E → V) (charge : E → ℤ) (amplitude : V → G)
    (balance : ∀ v, (∑ e, if src e = v then charge e else 0) =
      ∑ e, if dst e = v then charge e else 0) :
    (∏ e, (amplitude (src e) / amplitude (dst e)) ^ charge e) = 1 := by
  have read (endpt : E → V) :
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
        classical
        let weight (e : E) := if endpt e = v then charge e else 0
        have powers (s : Finset E) : (∏ e ∈ s, amplitude v ^ weight e) =
            amplitude v ^ (∑ e ∈ s, weight e) := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert e s absent ih => rw [Finset.prod_insert absent, Finset.sum_insert absent, zpow_add, ih]
        exact powers Finset.univ
  simp only [div_zpow, Finset.prod_div_distrib, read src, read dst, balance, div_self']

theorem BalancedColourPullback.edgeBounds (g : MixedCode) (valid : g.Valid b 0) (e : Fin g.edges.length) :
    g.edges[e.val].1 < g.vertices ∧ g.edges[e.val].2.1 < g.vertices ∧ g.edges[e.val].2.2 < b :=
  valid.1 _ (List.getElem_mem e.isLt)
open BalancedColourPullback

def BalancedColourPullback.source (g : MixedCode) (valid : g.Valid b 0) (e : Fin g.edges.length) :
    Fin g.vertices := ⟨g.edges[e.val].1, (edgeBounds g valid e).1⟩

def BalancedColourPullback.target (g : MixedCode) (valid : g.Valid b 0) (e : Fin g.edges.length) :
    Fin g.vertices := ⟨g.edges[e.val].2.1, (edgeBounds g valid e).2.1⟩

def BalancedColourPullback.label (g : MixedCode) (valid : g.Valid b 0) (e : Fin g.edges.length) :
    Fin b := ⟨g.edges[e.val].2.2, (edgeBounds g valid e).2.2⟩

/-- Every vertex balances the charges on its physical edge occurrences. -/
def BinaryChargeBalanced (g : MixedCode) (valid : g.Valid b 0) (charge : Fin b → ℤ) : Prop :=
  ∀ v : Fin g.vertices,
    (∑ e : Fin g.edges.length, if source g valid e = v then charge (label g valid e) else 0) =
    ∑ e : Fin g.edges.length, if target g valid e = v then charge (label g valid e) else 0

/-- An oriented edge includes one endpoint amplitude for each unit
of its fixed label's charge. -/
def binaryChargedColourPullback (projection : C → D) (amplitude : C → Kˣ)
    (charge : Fin b → ℤ) (Y : Fin b → Matrix D D K) : Fin b → Matrix C C K :=
  fun j x y => ((amplitude x / amplitude y) ^ charge j : Kˣ).val * Y j (projection x) (projection y)

/-- On a closed graph, the charged colour pullback has the same evaluation as the uncharged colour
    pullback. -/
theorem evaluate_binaryChargedColourPullback [Fintype C] [Fintype D]
    (g : MixedCode) (valid : g.Valid b 0) (projection : C → D) (amplitude : C → Kˣ)
    (charge : Fin b → ℤ) (Y : Fin b → Matrix D D K)
    (balance : BinaryChargeBalanced g valid charge) :
    g.evaluate valid (binaryChargedColourPullback projection amplitude charge Y) (fun u : Fin 0 => u.elim0)
        (fun _ => 1) =
      g.evaluate valid (binaryColourPullback projection Y) (fun u : Fin 0 => u.elim0) (fun _ => 1) := by
  unfold evaluate
  apply Finset.sum_congr rfl
  intro σ _
  congr 2
  let M := binaryChargedColourPullback projection amplitude charge Y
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
  let gauge (e : Fin g.edges.length) := (amplitude (σ (source g valid e)) /
    amplitude (σ (target g valid e))) ^ charge (label g valid e)
  have one : (∏ e, gauge e) = 1 :=
    balanced_unit_product (source g valid) (target g valid) (fun e => charge (label g valid e))
      (amplitude ∘ σ) balance
  have fieldProduct : (∏ e, (gauge e).val) = (1 : K) := by
    change (∏ e, Units.coeHom K (gauge e)) = 1
    rw [← map_prod, one, map_one]
  change (∏ e : Fin g.edges.length, (gauge e).val *
    N (label g valid e) (σ (source g valid e)) (σ (target g valid e))) = _
  rw [Finset.prod_mul_distrib, fieldProduct, one_mul]

/-- For a balanced charge and fibres of constant size `width`, evaluating the uniformly charged
    colour pullback gives `width ^ vertices` times the evaluation of `Y`. -/
theorem evaluate_uniformChargedColourPullback [Fintype C] [Fintype D]
    (g : MixedCode) (valid : g.Valid b 0) (projection : C → D) (amplitude : C → Kˣ)
    (charge : Fin b → ℤ) (Y : Fin b → Matrix D D K)
    (balance : BinaryChargeBalanced g valid charge)
    (width : ℕ) (fibres : ∀ c, Nat.card {a // projection a = c} = width) :
    g.evaluate valid (binaryChargedColourPullback projection amplitude charge Y) (fun u : Fin 0 => u.elim0)
        (fun _ => 1) =
      (width : K) ^ g.vertices * g.evaluate valid Y (fun u : Fin 0 => u.elim0) (fun _ => 1) := by
  rw [evaluate_binaryChargedColourPullback g valid projection amplitude charge Y balance,
    evaluate_uniformColourPullback g valid projection width fibres Y]

/-- Read the charge of a label in the encoded incidence word. -/
def encodedEdgeCharge (charge : Fin b → ℤ) (e : ℕ × (ℕ × ℕ)) : ℤ :=
  if h : e.2.2 < b then charge ⟨e.2.2,h⟩ else 0

/-- Balance can be read from the untyped edge word at every
vertex number. At numbers outside a valid code both tallies vanish. -/
def EncodedBinaryChargeBalanced (charge : Fin b → ℤ)
    (edges : List (ℕ × (ℕ × ℕ))) : Prop :=
  ∀ v : ℕ,
    (edges.map fun e => if e.1 = v then encodedEdgeCharge charge e else 0).sum =
      (edges.map fun e => if e.2.1 = v then encodedEdgeCharge charge e else 0).sum

/-- A mixed code is charge balanced exactly when its encoded edge list is charge balanced. -/
theorem binaryChargeBalanced_iff_encoded (g : MixedCode) (valid : g.Valid b 0)
    (charge : Fin b → ℤ) :
    BinaryChargeBalanced g valid charge ↔ EncodedBinaryChargeBalanced charge g.edges := by
  have atVertex (v : Fin g.vertices) :
      ((g.edges.map fun e => if e.1 = v.val then encodedEdgeCharge charge e else 0).sum =
        (g.edges.map fun e => if e.2.1 = v.val then encodedEdgeCharge charge e else 0).sum) ↔
      ((∑ e : Fin g.edges.length, if source g valid e = v then charge (label g valid e) else 0) =
        ∑ e : Fin g.edges.length, if target g valid e = v then charge (label g valid e) else 0) := by
    let outgoing (e : ℕ × (ℕ × ℕ)) := if e.1 = v.val then encodedEdgeCharge charge e else 0
    let incoming (e : ℕ × (ℕ × ℕ)) := if e.2.1 = v.val then encodedEdgeCharge charge e else 0
    have word : g.edges = List.ofFn (fun e : Fin g.edges.length => g.edges[e.val]) :=
      List.ofFn_getElem.symm
    have outRead : (g.edges.map outgoing).sum =
        ∑ e : Fin g.edges.length, if source g valid e = v then charge (label g valid e) else 0 := by
      conv_lhs => rw [word, List.map_ofFn, List.sum_ofFn]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Function.comp_apply, outgoing, source, label, Fin.ext_iff, encodedEdgeCharge,
        dite_eq_left (edgeBounds g valid e).2.2]
    have inRead : (g.edges.map incoming).sum =
        ∑ e : Fin g.edges.length, if target g valid e = v then charge (label g valid e) else 0 := by
      conv_lhs => rw [word, List.map_ofFn, List.sum_ofFn]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Function.comp_apply, incoming, target, label, Fin.ext_iff, encodedEdgeCharge,
        dite_eq_left (edgeBounds g valid e).2.2]
    rw [← outRead, ← inRead]
  constructor
  · intro balanced v
    by_cases old : v < g.vertices
    · exact (atVertex ⟨v,old⟩).mpr (balanced ⟨v,old⟩)
    · apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      have bounds := valid.1 e he
      have src : e.1 ≠ v := fun eq => old (eq ▸ bounds.1)
      have dst : e.2.1 ≠ v := fun eq => old (eq ▸ bounds.2.1)
      rw [ite_eq_right src,ite_eq_right dst]
  · intro balanced v
    exact (atVertex v).mp (balanced v.val)

end PlanarHom.Complexity.MixedCode

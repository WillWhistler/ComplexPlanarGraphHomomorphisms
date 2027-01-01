module

public import SymPlGH.Problem.Balanced.BalancedComponentQueries

/-!
# Undirected charge balance of plane binary graphs

A physical edge of an ordinary palette is a product of the phases of its
two ends: a vertex sees each incident odd edge once, whatever its
orientation. The promise matching this is the undirected balance: at
every vertex the charges of the incident edge occurrences sum to zero, a
loop counted twice (`UndirectedChargeBalanced`). Attaching balanced
probes by a neutral bridge and extracting connected components keep it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.GraphComponentCode SymPlGH.IsingAmbient

variable {b : ℕ}

/-- The total charge of the edge occurrences at the vertex number `v`,
a loop counted twice. -/
def undirectedTally (charge : Fin b → ℤ) (edges : List (ℕ × (ℕ × ℕ))) (v : ℕ) : ℤ :=
  (edges.map fun e =>
    (if e.1 = v then encodedEdgeCharge charge e else 0) +
      (if e.2.1 = v then encodedEdgeCharge charge e else 0)).sum

/-- **Undirected charge balance**: zero total charge at every vertex. -/
def UndirectedChargeBalanced (charge : Fin b → ℤ) (edges : List (ℕ × (ℕ × ℕ))) : Prop :=
  ∀ v, undirectedTally charge edges v = 0

/-- A plane binary graph over `b` labels with undirected charge balance. -/
def UndirectedPlaneValid (charge : Fin b → ℤ) (g : MixedCode) : Prop :=
  g.PlanarValid b 0 ∧ UndirectedChargeBalanced charge g.edges

/-- The undirected tally of a concatenated edge list is the sum of the tallies. -/
theorem undirectedTally_append (charge : Fin b → ℤ) (xs ys : List (ℕ × (ℕ × ℕ))) (v : ℕ) :
    undirectedTally charge (xs ++ ys) v = undirectedTally charge xs v + undirectedTally charge ys v := by
  simp [undirectedTally]

/-- Adding a charge-zero edge does not change the undirected tally. -/
theorem undirectedTally_cons_neutral (charge : Fin b → ℤ) (e : ℕ × (ℕ × ℕ))
    (xs : List (ℕ × (ℕ × ℕ))) (zero : encodedEdgeCharge charge e = 0) (v : ℕ) :
    undirectedTally charge (e :: xs) v = undirectedTally charge xs v := by
  simp [undirectedTally, zero]

/-- The tally of a shifted edge list at `v` is the tally of the original at `v - offset`, and zero
    below the offset. -/
theorem undirectedTally_shift (charge : Fin b → ℤ) (xs : List (ℕ × (ℕ × ℕ))) (offset v : ℕ) :
    undirectedTally charge (xs.map fun e => (offset + e.1, offset + e.2.1, e.2.2)) v =
      if offset ≤ v then undirectedTally charge xs (v - offset) else 0 := by
  unfold undirectedTally
  simp only [List.map_map, Function.comp_def]
  have charge_eq (e : ℕ × (ℕ × ℕ)) :
      encodedEdgeCharge charge (offset + e.1, offset + e.2.1, e.2.2) = encodedEdgeCharge charge e := rfl
  simp only [charge_eq]
  split_ifs with inside
  · have shift (i : ℕ) : offset + i = v ↔ i = v - offset := by omega
    simp only [shift]
  · have outside (i : ℕ) : offset + i ≠ v := by omega
    simp only [ite_eq_right (outside _), add_zero, List.map_const', List.sum_replicate, smul_zero]

/-- The concatenation of two balanced edge lists is balanced. -/
theorem UndirectedChargeBalanced.append {charge : Fin b → ℤ} {xs ys : List (ℕ × (ℕ × ℕ))}
    (hx : UndirectedChargeBalanced charge xs) (hy : UndirectedChargeBalanced charge ys) :
    UndirectedChargeBalanced charge (xs ++ ys) := fun v => by
  rw [undirectedTally_append, hx v, hy v, add_zero]

/-- Adding an edge of charge zero to a balanced edge list keeps it balanced. -/
theorem UndirectedChargeBalanced.cons_neutral {charge : Fin b → ℤ} {xs : List (ℕ × (ℕ × ℕ))}
    (hx : UndirectedChargeBalanced charge xs) (e : ℕ × (ℕ × ℕ))
    (zero : encodedEdgeCharge charge e = 0) : UndirectedChargeBalanced charge (e :: xs) := fun v => by
  rw [undirectedTally_cons_neutral charge e xs zero, hx v]

/-- Shifting all vertices of a balanced edge list keeps it balanced. -/
theorem UndirectedChargeBalanced.shift {charge : Fin b → ℤ} {xs : List (ℕ × (ℕ × ℕ))}
    (hx : UndirectedChargeBalanced charge xs) (offset : ℕ) :
    UndirectedChargeBalanced charge (xs.map fun e => (offset + e.1, offset + e.2.1, e.2.2)) :=
  fun v => by
    rw [undirectedTally_shift]
    split_ifs
    · exact hx _
    · rfl

/-- Attaching probe copies by a neutral bridge keeps the undirected
balance. -/
theorem attachProbeWord_undirectedBalanced
    (charge : Fin b → ℤ) (word : List (LabelledProbe b)) (bridge : Fin b)
    (neutral : charge bridge = 0) (host : ℕ × MixedCode)
    (hostBalance : UndirectedChargeBalanced charge host.2.edges)
    (probeBalance : ∀ p ∈ word, UndirectedChargeBalanced charge p.code.edges) :
    UndirectedChargeBalanced charge (attachProbeWord word bridge host).edges := by
  induction word generalizing host with
  | nil => exact hostBalance
  | cons p rest ih =>
    let next := attachProbe p.code p.root bridge host
    change UndirectedChargeBalanced charge (attachProbeWord rest bridge (host.1, next)).edges
    apply ih
    · change UndirectedChargeBalanced charge next.edges
      rw [attachProbe_edges]
      have shifted := (probeBalance p List.mem_cons_self).shift host.2.vertices
      apply hostBalance.append (shifted.cons_neutral _ _)
      exact (dite_eq_left bridge.isLt).trans neutral
    · intro probe mem
      exact probeBalance probe (List.mem_cons_of_mem _ mem)

private theorem sum_map_filter_of_zero' {A : Type}
    (p : A → Bool) (f : A → ℤ) (xs : List A)
    (zero : ∀ a ∈ xs, p a = false → f a = 0) :
    ((xs.filter p).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have tailRead := ih (fun x hx => zero x (List.mem_cons_of_mem _ hx))
    cases read : p a
    · simp only [List.filter_cons, read, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons,
        zero a List.mem_cons_self read, zero_add, tailRead]
    · simp only [List.filter_cons, read, ite_true, List.map_cons, List.sum_cons, tailRead]

/-- Extracting a connected part keeps the undirected balance. -/
theorem extract_undirectedBalanced
    (charge : Fin b → ℤ) (g : MixedCode) (valid : g.Valid b 0)
    (balance : UndirectedChargeBalanced charge g.edges) (xs : List ℕ) (part : xs ∈ parts g) :
    UndirectedChargeBalanced charge (extract g xs).edges := by
  intro v
  by_cases old : v < xs.length
  · have nodup := part_nodup g xs part
    have both (e : ℕ × (ℕ × ℕ)) (mem : e ∈ g.edges) := part_edge_closed g valid xs part e mem
    let weight (e : ℕ × (ℕ × ℕ)) : ℤ :=
      (if e.1 = xs[v] then encodedEdgeCharge charge e else 0) +
        (if e.2.1 = xs[v] then encodedEdgeCharge charge e else 0)
    have idx (x : ℕ) (mem : x ∈ xs) : xs.idxOf x = v ↔ x = xs[v] := by
      constructor
      · intro eq
        have read := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
        exact read.symm.trans (by congr 1)
      · intro eq
        rw [eq, nodup.idxOf_getElem v old]
    calc
      undirectedTally charge (extract g xs).edges v = ((g.edges.filter (edgeInside xs)).map weight).sum := by
        unfold undirectedTally extract
        simp only [List.map_map, Function.comp_def]
        apply congrArg List.sum
        apply List.map_congr_left
        intro e member
        have inside : e.1 ∈ xs ∧ e.2.1 ∈ xs := by
          simpa [edgeInside] using (List.mem_filter.mp member).2
        simp only [weight, idx e.1 inside.1, idx e.2.1 inside.2]
        rfl
      _ = (g.edges.map weight).sum := sum_map_filter_of_zero' (edgeInside xs) weight g.edges (by
        intro e member removed
        have out : ¬ (e.1 ∈ xs ∧ e.2.1 ∈ xs) := by simpa [edgeInside] using removed
        have left : e.1 ≠ xs[v] := fun h => out ⟨h ▸ List.getElem_mem old,
          (both e member).mp (h ▸ List.getElem_mem old)⟩
        have right : e.2.1 ≠ xs[v] := fun h => out ⟨(both e member).mpr (h ▸ List.getElem_mem old),
          h ▸ List.getElem_mem old⟩
        simp [weight, left, right])
      _ = 0 := balance xs[v]
  · unfold undirectedTally
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    have numbers := (extract_valid g valid xs).1 e he
    have left : e.1 ≠ v := fun h => old (h ▸ numbers.1)
    have right : e.2.1 ≠ v := fun h => old (h ▸ numbers.2.1)
    rw [ite_eq_right left, ite_eq_right right, add_zero]

/-- The connected parts of an undirected balanced plane graph are
undirected balanced plane graphs. -/
theorem components_undirectedPlaneValid
    (charge : Fin b → ℤ) (g c : MixedCode) (good : UndirectedPlaneValid charge g)
    (mem : c ∈ components g) : UndirectedPlaneValid charge c := by
  obtain ⟨xs, part, rfl⟩ := List.mem_map.mp mem
  exact ⟨(components_promises g good.1 _ mem).1,
    extract_undirectedBalanced charge g good.1.1 good.2 xs part⟩

end SymPlGH.Hardness.Ordinary

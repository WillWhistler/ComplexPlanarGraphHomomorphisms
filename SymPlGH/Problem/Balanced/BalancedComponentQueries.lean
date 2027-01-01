module

public import SymPlGH.Problem.Balanced.BalancedProbeClosure
public import SymPlGH.Problem.Mixed.MixedTriangleFiniteQuery
public import SymPlGH.Problem.Ordered.OrderedSupportComponentQuery

/-!
# Connected components and support restrictions with balanced charges

A connected component contains every incidence at any of its
vertices. Renumbering its edges and vertices preserves each
incoming and outgoing charge tally. The component splitter and
rooted interpolation can therefore use the balanced oracle.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.GraphComponentCode

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {b : ℕ}

private theorem sum_map_filter_of_zero {A : Type}
    (p : A → Bool) (f : A → ℤ) (xs : List A)
    (zero : ∀ a ∈ xs, p a = false → f a = 0) :
    ((xs.filter p).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have tailRead := ih (fun x hx => zero x (List.mem_cons_of_mem _ hx))
    cases read : p a
    · simp only [List.filter_cons,read,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        zero a List.mem_cons_self read,zero_add,tailRead]
    · simp only [List.filter_cons,read,ite_true,List.map_cons,List.sum_cons,tailRead]

private theorem extracted_tally (charge : Fin b → ℤ) (g : MixedCode) (xs : List ℕ)
    (nodup : xs.Nodup) (v : Fin xs.length) (endpoint : Edge → ℕ)
    (atBoth : ∀ e, endpoint e ∈ xs → e ∈ g.edges → edgeInside xs e = true)
    (inside : ∀ e, edgeInside xs e = true → endpoint e ∈ xs) :
    (((g.edges.filter (edgeInside xs)).map fun e =>
      if xs.idxOf (endpoint e) = v.val then encodedEdgeCharge charge e else 0)).sum =
      (g.edges.map fun e => if endpoint e = xs[v.val] then encodedEdgeCharge charge e else 0).sum := by
  let weight (e : Edge) := if endpoint e = xs[v.val] then encodedEdgeCharge charge e else 0
  calc
    _ = ((g.edges.filter (edgeInside xs)).map weight).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro e member
      have mem := inside e (List.mem_filter.mp member).2
      have number : xs.idxOf (endpoint e) = v.val ↔ endpoint e = xs[v.val] := by
        constructor
        · intro eq
          have read := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
          exact read.symm.trans (by congr 1)
        · intro eq
          rw [eq,nodup.idxOf_getElem v.val v.isLt]
      simp only [weight,number]
    _ = _ := sum_map_filter_of_zero (edgeInside xs) weight g.edges (by
      intro e member removed
      unfold weight
      split_ifs with h
      · have live := atBoth e (h.symm ▸ List.getElem_mem v.isLt) member
        rw [removed] at live
        cases live
      · rfl)

/-- The extracted component's exact ordinal numbering leaves its
balance unchanged. -/
theorem extract_encodedBinaryChargeBalanced
    (charge : Fin b → ℤ) (g : MixedCode) (valid : g.Valid b 0)
    (balance : EncodedBinaryChargeBalanced charge g.edges) (xs : List ℕ) (part : xs ∈ parts g) :
    EncodedBinaryChargeBalanced charge (extract g xs).edges := by
  intro v
  by_cases old : v < xs.length
  · let i : Fin xs.length := ⟨v,old⟩
    have both (e : Edge) (mem : e ∈ g.edges) := part_edge_closed g valid xs part e mem
    have leftTally := extracted_tally charge g xs (part_nodup g xs part) i Prod.fst
      (fun e h mem => by simp [edgeInside,h,(both e mem).mp h])
      (fun e h => ((show e.1 ∈ xs ∧ e.2.1 ∈ xs from by simpa [edgeInside] using h)).1)
    have rightTally := extracted_tally charge g xs (part_nodup g xs part) i (fun e => e.2.1)
      (fun e h mem => by simp [edgeInside,h,(both e mem).mpr h])
      (fun e h => ((show e.1 ∈ xs ∧ e.2.1 ∈ xs from by simpa [edgeInside] using h)).2)
    simpa only [extract,List.map_map,Function.comp_def,i,encodedEdgeCharge] using
      leftTally.trans ((balance xs[v]).trans rightTally.symm)
  · apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    have numbers := (extract_valid g valid xs).1 e he
    have left : e.1 ≠ v := fun h => old (h ▸ numbers.1)
    have right : e.2.1 ≠ v := fun h => old (h ▸ numbers.2.1)
    rw [ite_eq_right left,ite_eq_right right]

/-- The computed nonempty connected parts all lie in the same
balanced planar language. -/
theorem components_balancedPlaneValid
    (charge : Fin b → ℤ) (g c : MixedCode) (good : BalancedPlaneValid charge g)
    (mem : c ∈ components g) : BalancedPlaneValid charge c := by
  obtain ⟨xs,part,rfl⟩ := List.mem_map.mp mem
  obtain ⟨valid,balance⟩ := good
  have plane := (components_promises g valid _ mem).1
  refine ⟨plane,(binaryChargeBalanced_iff_encoded _ plane.1 charge).mpr ?_⟩
  exact extract_encodedBinaryChargeBalanced charge g valid.1
    ((binaryChargeBalanced_iff_encoded g valid.1 charge).mp balance) xs part

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension : ℕ}

end PlanarHom.GraphComponentCode

namespace SymPlGH.MixedRootedClass

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.GraphComponentCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical

variable {C I K : Type} [Fintype C] [Fintype I] [Field K] [Algebra ℚ K] {b dimension : ℕ}

end SymPlGH.MixedRootedClass

namespace SymPlGH.MixedTriangles.Code

open SymPlGH.MixedRootedClass
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open scoped Classical

variable {b t dimension : ℕ} {C I K : Type} [Fintype C] [Fintype I] [Field K] [Algebra ℚ K]

end SymPlGH.MixedTriangles.Code

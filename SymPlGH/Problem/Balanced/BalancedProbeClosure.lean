module

public import SymPlGH.Problem.Balanced.BalancedClassFiniteQuery
public import SymPlGH.Problem.Rooted.RootedMixedClassFiniteQuery

/-!
# Rooted class probes in a balanced charged palette

Shifting a probe's vertex numbers preserves its edge charge
balance. A neutral bridge adds no charge at either root.
The rooted class interpolation therefore queries the same
balanced language at every point of its fixed interpolation grid.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

variable {b : ℕ} {charge : Fin b → ℤ}

/-- Concatenating two charge-balanced edge lists gives a charge-balanced edge list. -/
theorem EncodedBinaryChargeBalanced.append {xs ys : List (ℕ × (ℕ × ℕ))}
    (hx : EncodedBinaryChargeBalanced charge xs) (hy : EncodedBinaryChargeBalanced charge ys) :
    EncodedBinaryChargeBalanced charge (xs ++ ys) := by
  intro v
  simp only [List.map_append,List.sum_append,hx v,hy v]

/-- Prepending a neutral entry keeps a list charge balanced. -/
theorem EncodedBinaryChargeBalanced.cons_neutral {xs : List (ℕ × (ℕ × ℕ))}
    (hx : EncodedBinaryChargeBalanced charge xs) (e : ℕ × (ℕ × ℕ))
    (zero : encodedEdgeCharge charge e = 0) : EncodedBinaryChargeBalanced charge (e :: xs) := by
  intro v
  simp only [List.map_cons,List.sum_cons,zero,ite_self,zero_add,hx v]

/-- Shifting the vertex numbers of a charge-balanced edge list keeps it charge balanced. -/
theorem EncodedBinaryChargeBalanced.shift {xs : List (ℕ × (ℕ × ℕ))}
    (hx : EncodedBinaryChargeBalanced charge xs) (offset : ℕ) :
    EncodedBinaryChargeBalanced charge
      (xs.map fun e => (offset + e.1,offset + e.2.1,e.2.2)) := by
  intro v
  simp only [List.map_map,Function.comp_def]
  by_cases inside : offset ≤ v
  · have shift (i : ℕ) : offset + i = v ↔ i = v - offset := by omega
    simp only [shift]
    exact hx (v-offset)
  · have outside (i : ℕ) : offset + i ≠ v := by omega
    simp only [ite_eq_right (outside _)]

end PlanarHom.Complexity.MixedCode

namespace SymPlGH.IsingAmbient

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode

variable {b : ℕ}

/-- Each probe copy is shifted away from the host vertices and is
connected only by one zero-charge edge. -/
theorem attachProbeWord_encodedChargeBalanced
    (charge : Fin b → ℤ) (word : List (LabelledProbe b)) (bridge : Fin b)
    (neutral : charge bridge = 0) (host : ℕ × MixedCode)
    (hostBalance : EncodedBinaryChargeBalanced charge host.2.edges)
    (probeBalance : ∀ p ∈ word, EncodedBinaryChargeBalanced charge p.code.edges) :
    EncodedBinaryChargeBalanced charge (attachProbeWord word bridge host).edges := by
  induction word generalizing host with
  | nil => exact hostBalance
  | cons p rest ih =>
    let next := attachProbe p.code p.root bridge host
    change EncodedBinaryChargeBalanced charge (attachProbeWord rest bridge (host.1,next)).edges
    apply ih
    · change EncodedBinaryChargeBalanced charge next.edges
      rw [attachProbe_edges]
      have shifted := (probeBalance p List.mem_cons_self).shift host.2.vertices
      apply hostBalance.append (shifted.cons_neutral _ _)
      exact (dite_eq_left bridge.isLt).trans neutral
    · intro probe mem
      exact probeBalance probe (List.mem_cons_of_mem _ mem)

end SymPlGH.IsingAmbient

namespace SymPlGH.MixedRootedClass

open SymPlGH.IsingAmbient
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open scoped Classical

variable {b dimension : ℕ} {C I K : Type} [Field K] [Algebra ℚ K] [Fintype C] [Fintype I]

end SymPlGH.MixedRootedClass

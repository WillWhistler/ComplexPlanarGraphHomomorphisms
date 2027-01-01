module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationFiniteQuery
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured

/-!
# Checked raw CSP codes for fixed-width cable graphs

The printed code has `n*k` declared variables and one `2*k`-port
constraint per ordered graph edge occurrence. No edge is discarded;
loops and parallel occurrences therefore retain their factors.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type*}

/-- One fixed matrix relation over `k` base-domain wires per side. -/
def cableMatrixLanguage {k d : ℕ}
    (colour : Fin (d ^ k) ≃ (Fin k → Fin d))
    (M : Fin (d ^ k) → Fin (d ^ k) → K) :
    WeightedLanguage K d where
  signatureCount := 1
  arity _ := k + k
  signature _ assignment :=
    M (colour.symm (fun slot => assignment (Fin.castAdd k slot)))
      (colour.symm (fun slot => assignment (Fin.natAdd k slot)))

/-- The numeric scope written for one graph edge. -/
def cableScope {n k : ℕ} (edge : Fin n × Fin n) : List ℕ :=
  (List.ofFn fun slot : Fin k =>
    (finProdFinEquiv (edge.1, slot)).val) ++
  (List.ofFn fun slot : Fin k =>
    (finProdFinEquiv (edge.2, slot)).val)

/-- The cable scope of an edge has twice the cable width. -/
@[simp] theorem cableScope_length {n k : ℕ}
    (edge : Fin n × Fin n) :
    (cableScope (k := k) edge).length = k + k := by
  simp [cableScope]

/-- The cable scope entries are in range. -/
theorem cableScope_in_range {n k : ℕ}
    (edge : Fin n × Fin n) (index : ℕ)
    (hindex : index ∈ cableScope (k := k) edge) :
    index < n * k := by
  rcases List.mem_append.mp hindex with hleft | hright
  · obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hleft
    exact (finProdFinEquiv (edge.1, port)).isLt
  · obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hright
    exact (finProdFinEquiv (edge.2, port)).isLt

/-- One checked base-domain raw CSP code per graph edge list. -/
def cableCheckedCode {n k d : ℕ}
    (colour : Fin (d ^ k) ≃ (Fin k → Fin d))
    (M : Fin (d ^ k) → Fin (d ^ k) → K)
    (edges : List (Fin n × Fin n)) :
    CheckedRawCSP (cableMatrixLanguage colour M) := by
  let raw : RawInstance :=
    { variableCount := n * k
      constraints := edges.map fun edge =>
        { label := 0, scope := cableScope (k := k) edge } }
  refine ⟨raw, ?_⟩
  constructor
  intro item hitem
  obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hitem
  refine ⟨by simp [cableMatrixLanguage], ?_, ?_⟩
  · simp [cableMatrixLanguage, cableScope]
  · intro value hvalue
    exact cableScope_in_range edge value hvalue

/-- Public graph codes carry the same ordered edge list after
normalization; the cable compiler retains all occurrences. -/
def cableCheckedOfGraph {k d : ℕ}
    (colour : Fin (d ^ k) ≃ (Fin k → Fin d))
    (M : Fin (d ^ k) → Fin (d ^ k) → K)
    (code : Code) :
    CheckedRawCSP (cableMatrixLanguage colour M) :=
  cableCheckedCode colour M (edgesOfCode code)

end SymPlGH.Problem.GraphMatrix

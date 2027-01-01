module

public import SymPlGH.Statement.Defs
public import SymPlGH.Problem.Bipartite.BipartiteHolantEncoding

/-!
# The statement's finite Holant syntax in the integrated foundation

This module imports the canonical definitions from
`SymPlGH.Statement.Defs`. It never imports the self-contained
`Challenge` module or its admitted theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.Holant
open SymPlGH.Statement

/-- A challenge signature list, indexed by its canonical list positions. -/
def languageOfList {K : Type} {d : ℕ}
    (side : List (SymPlGH.Statement.Signature K d)) :
    WeightedLanguage K d where
  signatureCount := side.length
  arity label := (side.get label).arity
  signature label := (side.get label).table

/-- The language of a list of signatures has one signature per entry. -/
@[simp]
theorem languageOfList_signatureCount {K : Type} {d : ℕ}
    (side : List (SymPlGH.Statement.Signature K d)) :
    (languageOfList side).signatureCount = side.length := rfl

/-- The arity of a label of the language of a list is the arity of the entry. -/
@[simp]
theorem languageOfList_arity {K : Type} {d : ℕ}
    (side : List (SymPlGH.Statement.Signature K d))
    (label : Fin side.length) :
    (languageOfList side).arity label = (side.get label).arity := rfl

/-- The signature of a label of the language of a list is the table of the entry. -/
@[simp]
theorem languageOfList_signature {K : Type} {d : ℕ}
    (side : List (SymPlGH.Statement.Signature K d))
    (label : Fin side.length) :
    (languageOfList side).signature label = (side.get label).table := rfl

/-- Forget the `Fin` edge bounds after serialising one challenge row. -/
def rawConstraintOfRow {e : ℕ} (row : SymPlGH.Statement.Row e) :
    CSP.RawConstraint where
  label := row.label
  scope := row.ports.map Fin.val

/-- The raw instance obtained by forgetting the bounds already present in
the challenge's `Fin` ports. Row and port order are preserved literally. -/
def rawCodeOfCode (code : SymPlGH.Statement.RawCode) :
    RawBipartiteInstance where
  edgeCount := code.edgeCount
  leftConstraints := code.left.map rawConstraintOfRow
  rightConstraints := code.right.map rawConstraintOfRow

/-- The raw code of a code has the same number of edges. -/
@[simp]
theorem rawCodeOfCode_edgeCount (code : SymPlGH.Statement.RawCode) :
    (rawCodeOfCode code).edgeCount = code.edgeCount := rfl

/-- The constraint of a row has the label of the row. -/
@[simp]
theorem rawConstraintOfRow_label {e : ℕ}
    (row : SymPlGH.Statement.Row e) :
    (rawConstraintOfRow row).label = row.label := rfl

/-- The constraint of a row has the ports of the row as scope. -/
@[simp]
theorem rawConstraintOfRow_scope {e : ℕ}
    (row : SymPlGH.Statement.Row e) :
    (rawConstraintOfRow row).scope = row.ports.map Fin.val := rfl

/-- Counting ports through the finite index of one row is the same as
counting the corresponding edge in that row's ordered list. -/
theorem card_ports_eq_count {e : ℕ}
    (ports : List (Fin e)) (edge : Fin e) :
    Fintype.card {i : Fin ports.length // ports.get i = edge} =
      ports.count edge := by
  classical
  rw [Fintype.card_subtype]
  let v : List.Vector (Fin e) ports.length := ⟨ports, rfl⟩
  have hv (i : Fin ports.length) : v.get i = ports.get i := by rfl
  have h := (List.Vector.count_toList edge v).symm
  simpa only [hv, v, List.Vector.toList_mk] using h

/-- The foundation's incidence degree for an ordered row table is exactly
the number of times the edge appears in the flattened challenge port list. -/
theorem incidenceDegree_rows {e : ℕ}
    (rows : List (SymPlGH.Statement.Row e)) (edge : Fin e) :
    EdgeCSP.incidenceDegree
      (fun i : Fin rows.length => (rows.get i).ports.length)
      (fun i j => (rows.get i).ports.get j) edge =
        (SymPlGH.Statement.sidePorts rows).count edge := by
  unfold EdgeCSP.incidenceDegree SymPlGH.Statement.sidePorts
  simp_rw [card_ports_eq_count]
  rw [← Fin.sum_ofFn]
  have hmap :
      (List.ofFn fun x : Fin rows.length =>
        List.count edge (rows.get x).ports) =
        rows.map (fun row => row.ports.count edge) := by
    calc
      _ = (List.ofFn rows.get).map (fun row => row.ports.count edge) := by
        rw [List.map_ofFn]
        rfl
      _ = _ := by rw [List.ofFn_get]
  rw [hmap, List.count_flatMap]
  rfl

end SymPlGH.Bridge

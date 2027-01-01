module

public import SymPlGH.Complexity.Structured.MalTsevConstraintFoldCorrect

/-!
# Pulling back a fixed support table through variable indices

A palette support table is a relation of fixed arity. An encoded CSP
constraint reindexes that relation through its physical variable
list, possibly repeating indices. The preservation theorem
for reindexing supplies exactly the per-entry hypothesis used by the
source-paid frame-construction fold.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- The map from constraint positions to variables given by a valid index list. -/
def malTsevConstraintIndexMap
    {n m : ℕ}
    (indices : List ℕ)
    (hlen : indices.length = m)
    (hvalid : ∀ index ∈ indices, index < n) :
    Fin m → Fin n :=
  fun position =>
    ⟨indices[position.val]'(by omega),
      hvalid _ (List.getElem_mem (by omega))⟩

/-- The projected key of a tuple along valid indices is the tuple reindexed by those indices. -/
theorem malTsevProjectedKey_eq_reindex
    {d n m : ℕ} (default : Fin d)
    (indices : List ℕ)
    (hlen : indices.length = m)
    (hvalid : ∀ index ∈ indices, index < n)
    (tuple : Fin n → Fin d) :
    malTsevProjectedKey default indices
        (List.ofFn tuple) =
      List.ofFn (tuple ∘
        malTsevConstraintIndexMap indices hlen hvalid) := by
  apply List.ext_getElem
  · simp [malTsevProjectedKey, hlen]
  · intro position hleft hright
    have hposition : position < indices.length := by
      simpa [malTsevProjectedKey] using hleft
    have hindex : indices[position] < n :=
      hvalid _ (List.getElem_mem hposition)
    simp [malTsevProjectedKey,
      malTsevConstraintIndexMap,
      hindex]

/-- A preserved fixed support relation remains preserved after its
variables are identified or reused in an encoded CSP constraint. -/
theorem malTsevConstraintSatisfied_preserves
    {d n m : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (hlen : indices.length = m)
    (hvalid : ∀ index ∈ indices, index < n)
    (allowed : List (List (Fin d)))
    (hallowed : SymPlGH.PreservesRelation
      operation
        (fun key : Fin m → Fin d =>
          List.ofFn key ∈ allowed)) :
    SymPlGH.PreservesRelation operation
      (MalTsevConstraintSatisfied (n := n) default
        (indices, allowed)) := by
  let index :=
    malTsevConstraintIndexMap indices hlen hvalid
  have hreindexed := hallowed.reindex index
  have hpred :
      (MalTsevConstraintSatisfied (n := n) default
        (indices, allowed)) =
      (fun tuple : Fin n → Fin d =>
        List.ofFn (tuple ∘ index) ∈ allowed) := by
    funext tuple
    apply propext
    change malTsevProjectedKey default indices
        (List.ofFn tuple) ∈ allowed ↔
      List.ofFn (tuple ∘ index) ∈ allowed
    rw [malTsevProjectedKey_eq_reindex default
      indices hlen hvalid tuple]
  rw [hpred]
  exact hreindexed

/-- A constraint whose support table is preserved by the operation and whose indices are valid
    satisfies the constraint entry specification. -/
theorem malTsevConstraintEntrySpec_of_support
    {d n m : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (hlen : indices.length = m)
    (hvalid : ∀ index ∈ indices, index < n)
    (allowed : List (List (Fin d)))
    (hallowed : SymPlGH.PreservesRelation
      operation
        (fun key : Fin m → Fin d =>
          List.ofFn key ∈ allowed)) :
    MalTsevConstraintEntrySpec n default
      operation m (indices, allowed) := by
  exact ⟨hlen, hvalid,
    malTsevConstraintSatisfied_preserves default
      operation indices hlen hvalid allowed hallowed⟩

/-- The source-paid fixed-arity constructor from ordinary palette
data: each physical support table is certified preserved at its
declared arity, and repeated variable indices are admitted. -/
theorem malTsevConstraintFoldProgram_isFrame_of_support
    {d n m : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (hn : 0 < n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (entries : List (List ℕ × List (List (Fin d))))
    (hentries : ∀ entry ∈ entries,
      entry.1.length = m ∧
      (∀ index ∈ entry.1, index < n) ∧
      SymPlGH.PreservesRelation operation
        (fun key : Fin m → Fin d =>
          List.ofFn key ∈ entry.2)) :
    MalTsevFrame
      (MalTsevConstraintConjunction default relation entries)
      (fun tuple => List.ofFn tuple ∈
        ((malTsevConstraintFoldProgram d m
          default operation).run
            ((markers, rows), entries)).2) := by
  apply malTsevConstraintFoldProgram_isFrame
    default operation hmalTsev m relation
      hpreserves markers hlen hn rows hrows hframe
        entries
  intro entry hentry
  obtain ⟨hentryArity, hvalid, hsupport⟩ :=
    hentries entry hentry
  exact malTsevConstraintEntrySpec_of_support
    default operation entry.1 hentryArity
      hvalid entry.2 hsupport

end SymPlGH.Complexity.Structured

module

public import SymPlGH.Problem.Degree.DegreeWeightFinitePaletteWriter
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.MixedTotalEvaluation
public import SymPlGH.Problem.CSPEncoding

/-!
# One binary table and finitely many unary tables as a CSP language

The graph's declared vertex count is retained as the CSP variable
count, so isolated vertices contribute to the partition sum. Each
binary or unary occurrence becomes one ordered CSP constraint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Label zero is binary; the remaining labels are unary. -/
def binaryUnaryFamily (labels : ℕ) : IndexedArityFamily where
  signatureCount := labels + 1
  arity := Fin.cases 2 (fun _ => 1)

/-- A fixed finite CSP language carrying a GH matrix and unary tables. -/
def binaryUnaryLanguage {q labels : ℕ} {P : Presentation q}
    {weight : Fin q → ℕ → P.field.K}
    (D : FiniteDegreeWeightPalette P weight labels) :
    WeightedLanguage P.field.K q where
  toIndexedArityFamily := binaryUnaryFamily labels
  signature := Fin.cases
    (motive := fun label =>
      SymPlGH.Signature P.field.K q
        ((binaryUnaryFamily labels).arity label))
    (fun assignment =>
      P.interaction.table
        (assignment ⟨0, by simp [binaryUnaryFamily]⟩)
        (assignment ⟨1, by simp [binaryUnaryFamily]⟩))
    (fun label assignment =>
      D.unary label
        (assignment ⟨0, by simp [binaryUnaryFamily]⟩))

/-- The signature of label `0` of the binary-unary language is the interaction table at the two
    assigned values. -/
theorem binaryUnaryLanguage_binary {q labels : ℕ}
    {P : Presentation q} {weight : Fin q → ℕ → P.field.K}
    (D : FiniteDegreeWeightPalette P weight labels)
    (label : Fin (labels + 1)) (h : label = 0)
    (assignment : Fin ((binaryUnaryLanguage D).arity label) → Fin q) :
    (binaryUnaryLanguage D).signature label assignment =
      P.interaction.table
        (assignment ⟨0, by simp [binaryUnaryLanguage, binaryUnaryFamily, h]⟩)
        (assignment ⟨1, by simp [binaryUnaryLanguage, binaryUnaryFamily, h]⟩) := by
  subst label
  rfl

/-- The signature of label `index + 1` of the binary-unary language is the unary weight `D.unary
    index` at the assigned value. -/
theorem binaryUnaryLanguage_unary {q labels : ℕ}
    {P : Presentation q} {weight : Fin q → ℕ → P.field.K}
    (D : FiniteDegreeWeightPalette P weight labels)
    (index : Fin labels) (label : Fin (labels + 1))
    (h : label = index.succ)
    (assignment : Fin ((binaryUnaryLanguage D).arity label) → Fin q) :
    (binaryUnaryLanguage D).signature label assignment =
      D.unary index
        (assignment ⟨0, by simp [binaryUnaryLanguage, binaryUnaryFamily, h]⟩) := by
  subst label
  rfl

/-- Store each ordered edge first, then each unary occurrence. Labels
are shifted by one to leave binary label zero. -/
def mixedToBinaryUnaryRaw (g : MixedCode) : RawInstance where
  variableCount := g.vertices
  constraints :=
    g.edges.map (fun edge =>
      { label := 0, scope := [edge.1, edge.2.1] }) ++
    g.unaries.map (fun unary =>
      { label := unary.2 + 1, scope := [unary.1] })

/-- Valid mixed labels and vertices give a checked fixed-language CSP
instance, including loops, repeated edges and isolated vertices. -/
theorem mixedToBinaryUnaryRaw_wellFormed
    {labels : ℕ} (g : MixedCode) (hg : g.Valid 1 labels) :
    (mixedToBinaryUnaryRaw g).WellFormed
      (binaryUnaryFamily labels) := by
  constructor
  intro item hitem
  rcases List.mem_append.mp hitem with hbin | hrecord
  · obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hbin
    have hv := hg.1 edge hedge
    refine ⟨by simp [binaryUnaryFamily], ?_, ?_⟩
    · rfl
    · intro value hvalue
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvalue
      rcases hvalue with hfirst | hsecond
      · subst value
        exact hv.1
      · subst value
        exact hv.2.1
  · obtain ⟨unary, hunary, rfl⟩ := List.mem_map.mp hrecord
    have hv := hg.2 unary hunary
    refine ⟨by simpa [binaryUnaryFamily] using
        Nat.succ_lt_succ hv.2, ?_, ?_⟩
    · rfl
    · intro value hvalue
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvalue
      subst value
      exact hv.1

end SymPlGH.GHStatement

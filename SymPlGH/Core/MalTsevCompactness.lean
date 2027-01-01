module

public import Mathlib.Tactic

/-!
# Finite-domain Mal'tsev polymorphisms

The operation space on a finite domain is finite. Thus, if every
finite subfamily of an arbitrary family of relations has a common
Mal'tsev polymorphism, the whole family has one. The relation family
may have infinitely many indices and unbounded arities.

The preservation lemmas record the elementary primitive-positive
operations used by the nonplanar constraint language. No claim that
strong rectangularity produces a Mal'tsev polymorphism is made here;
that finite-family theorem is a separate combinatorial obligation.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

/-- A ternary operation satisfying the two Mal'tsev identities. -/
def IsMalTsev {D : Type*} (operation : D → D → D → D) : Prop :=
  (∀ x y, operation x x y = y) ∧
    (∀ x y, operation x y y = x)

/-- A ternary operation preserves a relation by acting coordinatewise
on any three of its tuples. -/
def PreservesRelation {D : Type*} {n : ℕ}
    (operation : D → D → D → D)
    (relation : (Fin n → D) → Prop) : Prop :=
  ∀ first second third,
    relation first → relation second → relation third →
      relation (fun i => operation (first i) (second i) (third i))

/-- Preservation is stable under intersection of relations. -/
theorem PreservesRelation.inter
    {D : Type*} {n : ℕ}
    {operation : D → D → D → D}
    {first second : (Fin n → D) → Prop}
    (hfirst : PreservesRelation operation first)
    (hsecond : PreservesRelation operation second) :
    PreservesRelation operation
      (fun assignment => first assignment ∧ second assignment) := by
  intro a b c ha hb hc
  exact ⟨hfirst a b c ha.1 hb.1 hc.1,
    hsecond a b c ha.2 hb.2 hc.2⟩

/-- Preservation is stable under identifying variables and adding
unused variables through a coordinate map. -/
theorem PreservesRelation.reindex
    {D : Type*} {arity newArity : ℕ}
    {operation : D → D → D → D}
    {relation : (Fin arity → D) → Prop}
    (hrelation : PreservesRelation operation relation)
    (index : Fin arity → Fin newArity) :
    PreservesRelation operation
      (fun assignment => relation (assignment ∘ index)) := by
  intro a b c ha hb hc
  exact hrelation (a ∘ index) (b ∘ index) (c ∘ index)
    ha hb hc

/-- Existentially quantifying the last variable preserves every
coordinatewise polymorphism. -/
theorem PreservesRelation.existsLast
    {D : Type*} {arity : ℕ}
    {operation : D → D → D → D}
    {relation : (Fin (arity + 1) → D) → Prop}
    (hrelation : PreservesRelation operation relation) :
    PreservesRelation operation
      (fun assignment =>
        ∃ value : D, relation (Fin.snoc assignment value)) := by
  intro a b c ha hb hc
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨z, hz⟩ := hc
  refine ⟨operation x y z, ?_⟩
  have h := hrelation (Fin.snoc a x) (Fin.snoc b y)
    (Fin.snoc c z) hx hy hz
  have heq :
      (fun i : Fin (arity + 1) => operation
        ((Fin.snoc (α := fun _ => D) a x) i)
        ((Fin.snoc (α := fun _ => D) b y) i)
        ((Fin.snoc (α := fun _ => D) c z) i)) =
      Fin.snoc (fun i => operation (a i) (b i) (c i))
        (operation x y z) := by
    funext i
    refine Fin.lastCases ?_ (fun prior => ?_) i
    · simp
    · simp
  simpa only [heq] using h

/-- One common operation exists for an arbitrary relation family if
every finite subfamily admits one. Only the domain must be finite. -/
theorem commonMalTsev_of_finite_sublanguages
    {D I : Type*} [Fintype D]
    (arity : I → ℕ)
    (relation : (i : I) → (Fin (arity i) → D) → Prop)
    (hfinite : ∀ selected : Finset I,
      ∃ operation : D → D → D → D,
        IsMalTsev operation ∧
        ∀ i ∈ selected,
          PreservesRelation operation (relation i)) :
    ∃ operation : D → D → D → D,
      IsMalTsev operation ∧
      ∀ i : I, PreservesRelation operation (relation i) := by
  classical
  by_contra hnone
  let candidates : Finset (D → D → D → D) :=
    Finset.univ.filter IsMalTsev
  have hfail (operation : D → D → D → D)
      (hmember : operation ∈ candidates) :
      ∃ i : I, ¬ PreservesRelation operation (relation i) := by
    have hmal : IsMalTsev operation :=
      (Finset.mem_filter.mp hmember).2
    by_contra hall
    have hpres : ∀ i : I,
        PreservesRelation operation (relation i) := by
      intro i
      by_contra hbad
      exact hall ⟨i, hbad⟩
    exact hnone ⟨operation, hmal, hpres⟩
  let Candidate := {operation : D → D → D → D //
    operation ∈ candidates}
  let badIndex (operation : Candidate) : I :=
    Classical.choose (hfail operation.1 operation.2)
  let selected : Finset I := Finset.univ.image badIndex
  obtain ⟨operation, hmal, hpres⟩ := hfinite selected
  have hmember : operation ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmal⟩
  let candidate : Candidate := ⟨operation, hmember⟩
  have hselected : badIndex candidate ∈ selected :=
    Finset.mem_image.mpr ⟨candidate, Finset.mem_univ _, rfl⟩
  have hbad : ¬ PreservesRelation operation
      (relation (badIndex candidate)) := by
    simpa only [badIndex, candidate] using
      (Classical.choose_spec (hfail operation hmember))
  exact hbad (hpres (badIndex candidate) hselected)

end SymPlGH

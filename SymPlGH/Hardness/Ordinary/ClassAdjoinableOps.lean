module

public import SymPlGH.Hardness.Ordinary.ClassAdjoinable
public import SymPlGH.Problem.Graph.GraphBinaryFramePropagation
public import SymPlGH.Core.PositiveHadamardPowerClosureCompatibility
public import SymPlGH.Structure.Tools.Specialization

@[expose] public section

attribute [local simp] Function.swap

/-!
# Closure operations on adjoinable class matrices

Section 18 and Lemmas 31.2 and 31.3: the
operations used on adjoinable binaries of the class alphabet, derived from
the steps of `ClassAdjoinable`:

* scalar multiples, series and parallel composition, transposition;
* zero-preserving specializations (Section 18) and points of the
  closure of the positive Hadamard powers (support indicators at exponent
  zero, twin indicators as normalized limits);
* points with positive entries of the closure of a finitely generated
  stacking monoid (`stackClosure_positive`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom PlanarHom.TwoTerminal PlanarHom.ProductCompatibility
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

namespace ClassAdjoinable

/-- Points of the closure of the positive Hadamard powers. -/
theorem hadamard_power_closure {A B : Matrix (Fin L.order) (Fin L.order) Qbar}
    (hA : ClassAdjoinable L A)
    (hB : (fun p : Fin L.order × Fin L.order => B p.1 p.2) ∈
      SymPlGH.polynomialClosure
        (SymPlGH.positiveHadamardPowers fun p : Fin L.order × Fin L.order => A p.1 p.2)) :
    ClassAdjoinable L B :=
  .compatible hA (fun a b h => SymPlGH.positiveHadamardClosure_zero _ _ hB (a, b) h)
    (SymPlGH.positiveHadamardClosure_compatible _ _ hB)

/-- Zero-preserving specializations (Section 18). -/
theorem special {A B : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassAdjoinable L A)
    (h : SymPlGH.Structure.Tools.IsZeroPreservingSpecialization (fun p : Fin L.order × Fin L.order => A p.1 p.2)
      (fun p => B p.1 p.2)) : ClassAdjoinable L B :=
  hadamard_power_closure hA (SymPlGH.Structure.Tools.mem_polynomialClosure_of_specialization _ _ h)

/-- Scalar multiples. -/
theorem smul {A : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassAdjoinable L A) (c : Qbar) :
    ClassAdjoinable L (c • A) := by
  refine .compatible hA (fun a b h => by simp [h]) ?_
  intro xs ys hlen _ _ heq
  simp only [Matrix.smul_apply, smul_eq_mul, List.prod_map_mul, List.map_const',
    List.prod_replicate, ← hlen]
  rw [heq]

/-- A family of two class matrices. -/
private theorem range_pair (A B : Matrix (Fin L.order) (Fin L.order) Qbar) :
    A ∈ Set.range ![A, B] ∧ B ∈ Set.range ![A, B] :=
  ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

private theorem pair_adjoinable {A B : Matrix (Fin L.order) (Fin L.order) Qbar}
    (hA : ClassAdjoinable L A) (hB : ClassAdjoinable L B) : ∀ i, ClassAdjoinable L (![A, B] i) := by
  intro i
  fin_cases i
  · exact hA
  · exact hB

/-- **Series composition** (matrix product on classes). -/
theorem series {A B : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassAdjoinable L A)
    (hB : ClassAdjoinable L B) : ClassAdjoinable L (A * B) :=
  .network ![A, B] (pair_adjoinable hA hB)
    ((PlanarBinaryGraphValue.of_label _ _ (range_pair A B).1).mul
      (PlanarBinaryGraphValue.of_label _ _ (range_pair A B).2))

/-- **Parallel composition** (entrywise product). -/
theorem parallel {A B : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassAdjoinable L A)
    (hB : ClassAdjoinable L B) : ClassAdjoinable L (Matrix.of fun a b => A a b * B a b) :=
  .network ![A, B] (pair_adjoinable hA hB)
    ((PlanarBinaryGraphValue.of_label _ _ (range_pair A B).1).hadamard
      (PlanarBinaryGraphValue.of_label _ _ (range_pair A B).2))

/-- **Transposition** (exchange of the two terminals). -/
theorem transpose {A : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassAdjoinable L A) :
    ClassAdjoinable L A.transpose :=
  .network ![A] (fun i => by fin_cases i; exact hA)
    (PlanarBinaryGraphValue.of_label (Set.range ![A]) A ⟨0, rfl⟩).transpose

end ClassAdjoinable

/-- The words of a family under series composition. -/
def wordProduct {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar) :
    List (Fin n) → Matrix (Fin L.order) (Fin L.order) Qbar
  | [] => 1
  | i :: w => Rs i * wordProduct Rs w

/-- A nonempty word is a class network value. -/
theorem classNetworkValue_wordProduct {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (i : Fin n) (w : List (Fin n)) : ClassNetworkValue L Rs (wordProduct Rs (i :: w)) := by
  induction w generalizing i with
  | nil =>
    refine ⟨Empty, PUnit, inferInstance, inferInstance, TwoTerminal.singleEdge,
      TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget, fun _ => Rs i, fun _ => ⟨i, rfl⟩, ?_⟩
    rw [coloredSignature_const, signature_singleEdge]
    simp [wordProduct]
  | cons j w ih =>
    obtain ⟨V, E, _, _, G, hG, W, hW, hval⟩ := ih j
    refine ⟨PUnit ⊕ (Empty ⊕ V), PUnit ⊕ E, inferInstance, inferInstance,
      TwoTerminal.singleEdge.series G,
      TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget.series hG,
      Sum.elim (fun _ => Rs i) W, Sum.rec (fun _ => ⟨i, rfl⟩) hW, ?_⟩
    ext a b
    rw [coloredSignature_series]
    change (Rs i * wordProduct Rs (j :: w)) a b = _
    rw [hval, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coloredSignature_const, signature_singleEdge, mul_one]

namespace ClassAdjoinable

end ClassAdjoinable

end SymPlGH.Hardness.Ordinary

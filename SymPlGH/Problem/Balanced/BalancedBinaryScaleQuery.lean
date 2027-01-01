module

public import SymPlGH.Problem.Balanced.BalancedClassFiniteQuery
public import PlanarHom.FiniteLabelLookupMachines

/-!
# Recovering fixed binary scalars on balanced plane graphs

The query keeps all occurrences and their original charges.
Recovery multiplies its answer by the product of the fixed
coefficient of every occurrence label.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical Matrix BigOperators

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension b : ℕ}

def BalancedBinaryScaleQuery.lookupScale (table : List (ℕ × K)) (n : ℕ) : K :=
  match table with
  | [] => 1
  | (i,c) :: rest => if n = i then c else BalancedBinaryScaleQuery.lookupScale rest n
open BalancedBinaryScaleQuery

omit [Algebra ℚ K] in
private theorem lookupScale_read (table : List (ℕ × K)) (n : ℕ) (c : K)
    (present : (n,c) ∈ table) (unique : ∀ p ∈ table, p.1 = n → p.2 = c) :
    lookupScale table n = c := by
  induction table with
  | nil => simp at present
  | cons first tail ih =>
    by_cases head : n = first.1
    · have matchFirst := unique first (List.mem_cons_self) head.symm
      rcases first with ⟨i, value⟩
      simp only [lookupScale, head, ite_true]
      exact matchFirst
    · have inTail : (n,c) ∈ tail := by
        rcases List.mem_cons.mp present with eq | member
        · exact False.elim (head (congrArg Prod.fst eq))
        · exact member
      obtain ⟨i, value⟩ := first
      simpa only [lookupScale, ite_eq_right head] using
        ih inTail (fun p hp => unique p (List.mem_cons_of_mem _ hp))

def BalancedBinaryScaleQuery.scaleTable (scale : Fin b → K) : List (ℕ × K) :=
  List.ofFn fun i => (i.val, scale i)

omit [Algebra ℚ K] in
private theorem lookupScale_scaleTable (scale : Fin b → K) (i : Fin b) :
    lookupScale (scaleTable scale) i.val = scale i := by
  apply lookupScale_read
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro p hp key
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact congrArg scale (Fin.ext key)

private theorem fp_lookupScale (basis : Module.Basis (Fin dimension) ℚ K)
    (table : List (ℕ × K)) :
    FP BitEncoding.nat (numberFieldEncoding basis) (lookupScale table) := by
  induction table with
  | nil => exact fp_const _ _ 1
  | cons entry tail ih =>
    obtain ⟨i, c⟩ := entry
    have key := ((fp_id BitEncoding.nat).pair (fp_const BitEncoding.nat BitEncoding.nat i)).comp
      PlanarHom.NatListSumMachines.fp_equal
    exact key.ite (fp_const _ _ c) ih

def BalancedBinaryScaleQuery.scaleProduct (scale : Fin b → K) (g : MixedCode) : K :=
  (g.edges.map fun e => lookupScale (scaleTable scale) e.2.2).prod

theorem BalancedBinaryScaleQuery.fp_scaleProduct (basis : Module.Basis (Fin dimension) ℚ K) (scale : Fin b → K) :
    FP encoding (numberFieldEncoding basis) (scaleProduct scale) := by
  let N := BitEncoding.nat
  have label : FP (N.prod (N.prod N)) N (fun e => e.2.2) :=
    (fp_snd N (N.prod N)).comp (fp_snd N N)
  have coefficient := label.comp (fp_lookupScale basis (scaleTable scale))
  exact fp_edges.comp
    ((ListMapMachines.fp_map _ _ _ coefficient).comp (PlanarHom.MaterializedFieldListMachines.fp_product basis))

omit [Algebra ℚ K] in
theorem BalancedBinaryScaleQuery.evaluate_scaleBinaryFamily (g : MixedCode) (valid : g.Valid b 0)
    (M : Fin b → Matrix C C K) (scale : Fin b → K) :
    g.evaluate valid (fun i => scale i • M i) Fin.elim0 (fun _ => 1) =
      scaleProduct scale g * g.evaluate valid M Fin.elim0 (fun _ => 1) := by
  have product (σ : Fin g.vertices → C) :
      (g.edges.map (binaryValue g.vertices b (fun i => scale i • M i) σ)).prod =
        scaleProduct scale g * (g.edges.map (binaryValue g.vertices b M σ)).prod := by
    have weighted :
        g.edges.map (binaryValue g.vertices b (fun i => scale i • M i) σ) =
          g.edges.map (fun e => lookupScale (scaleTable scale) e.2.2 *
            binaryValue g.vertices b M σ e) := by
      apply List.map_congr_left
      intro e he
      have h := valid.1 e he
      let i : Fin b := ⟨e.2.2, h.2.2⟩
      have read := lookupScale_scaleTable scale i
      change lookupScale (scaleTable scale) e.2.2 = scale i at read
      simp only [binaryValue, dite_eq_left h, Matrix.smul_apply, smul_eq_mul, read]
      rfl
    rw [weighted, List.prod_map_mul]
    rfl
  simp only [evaluate, Finset.mul_sum, product]
  apply Finset.sum_congr rfl
  intro σ _
  ring

/-- The query recovering fixed binary scalars on balanced plane graphs. -/
def balancedScaledBinaryStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (scale : Fin b → K) (charge : Fin b → ℤ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} =>
        totalEvaluation (fun i => scale i • M i) Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let F := numberFieldEncoding basis
  have scalar : FP (encoding.prod F.list) F (fun p : MixedCode × List K => scaleProduct scale p.1) :=
    (fp_fst encoding F.list).comp (fp_scaleProduct basis scale)
  have answer : FP (encoding.prod F.list) F (fun p : MixedCode × List K => p.2.sum) :=
    (fp_snd encoding F.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery encoding encoding F F
    (BalancedPlaneValid charge) (BalancedPlaneValid charge)
    (totalEvaluation (fun i => scale i • M i) Fin.elim0 (fun _ => 1))
    (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [g]) (fun g answers => scaleProduct scale g * answers.sum)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding)
    ((scalar.pair answer).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis))
  · intro g h q hq
    obtain rfl := List.mem_singleton.mp hq
    exact h
  · intro g h
    obtain ⟨valid, _⟩ := h
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    simp only [totalEvaluation_valid _ _ _ _ valid.1]
    exact (evaluate_scaleBinaryFamily g valid.1 M scale).symm

end PlanarHom.Complexity.MixedCode

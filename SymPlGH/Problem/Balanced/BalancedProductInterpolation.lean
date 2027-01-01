module

public import SymPlGH.Problem.Balanced.BalancedIndexedGadgetQuery
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import PlanarHom.MixedColorReindex

/-!
# Product interpolation at neutral occurrences

The interpolation batches replicate a single neutral label.
The exact charge tallies of every other occurrence stay fixed.
Relabelling a neutral alias by its original neutral label then
discharges the full enlarged balanced promise.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.FiniteLabelLookupMachines PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility PlanarHom.ProductInterpolationPreparationMachines
open PlanarHom.PreparedRecoveryCorrectness PlanarHom.GraphInterpolationQueries
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.EdgeSubstitution (BalancedGraphQuery)
open SymPlGH.Reduction.Exact
open scoped Classical

private theorem sum_repeatSelected_of_zero {A : Type} (test : A → Bool) (weight : A → ℤ) (n : ℕ)
    (xs : List A) (neutral : ∀ x ∈ xs, test x = true → weight x = 0) :
    ((repeatSelected test n xs).map weight).sum = (xs.map weight).sum := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have smaller := ih fun y hy => neutral y (List.mem_cons_of_mem _ hy)
    cases chosen : test x with
    | false => simp [repeatSelected_cons, chosen, smaller]
    | true =>
      have zero := neutral x List.mem_cons_self chosen
      simp [repeatSelected_cons, chosen, smaller, zero]

/-- Replicating neutral occurrences leaves the balance valid, even
if the selected occurrences are all removed. -/
theorem BalancedPlaneValid.parallel_neutral {b : ℕ}
    {g : MixedCode} {charge : Fin b → ℤ} (balanced : BalancedPlaneValid charge g)
    (selected : Fin b) (neutral : charge selected = 0) (copies : ℕ) :
    BalancedPlaneValid charge (g.parallelLabel selected.val copies) := by
  obtain ⟨valid, balance⟩ := balanced
  let plane := valid.parallelLabel selected.val copies
  refine ⟨plane, (binaryChargeBalanced_iff_encoded _ plane.1 charge).mpr ?_⟩
  have original := (binaryChargeBalanced_iff_encoded g valid.1 charge).mp balance
  intro v
  have tally (endpoint : (ℕ × (ℕ × ℕ)) → ℕ) :
      (((g.parallelLabel selected.val copies).edges).map fun e =>
        if endpoint e = v then encodedEdgeCharge charge e else 0).sum =
      (g.edges.map fun e => if endpoint e = v then encodedEdgeCharge charge e else 0).sum := by
    apply sum_repeatSelected_of_zero
    intro e _ h
    have label : e.2.2 = selected.val := of_decide_eq_true h
    have read : encodedEdgeCharge charge e = 0 := by
      simp only [encodedEdgeCharge, label, dite_eq_left selected.isLt, neutral]
    simp only [read, ite_self]
  rw [tally Prod.fst, tally (fun e => e.2.1)]
  exact original v

/-- Relabelling the edge types of a balanced plane code along `ρ` keeps it balanced for the
    pulled-back charge. -/
theorem BalancedPlaneValid.relabel {a b : ℕ} {g : MixedCode}
    (ρ : Fin a → Fin b) (charge : Fin b → ℤ)
    (h : BalancedPlaneValid (charge ∘ ρ) g) :
    BalancedPlaneValid charge (g.relabelBinary (finTable ρ)) := by
  obtain ⟨valid, balance⟩ := h
  let plane := relabelBinary_planar (finTable ρ) valid (lookup_finTable_lt ρ)
  refine ⟨plane, (binaryChargeBalanced_iff_encoded _ plane.1 charge).mpr ?_⟩
  have original := (binaryChargeBalanced_iff_encoded g valid.1 (charge ∘ ρ)).mp balance
  intro v
  have tally (endpoint : (ℕ × ℕ) → ℕ) :
      (((g.relabelBinary (finTable ρ)).edges).map fun e =>
        if endpoint (e.1,e.2.1) = v then encodedEdgeCharge charge e else 0).sum =
      (g.edges.map fun e => if endpoint (e.1,e.2.1) = v
        then encodedEdgeCharge (charge ∘ ρ) e else 0).sum := by
    simp only [relabelBinary, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    have bound := (valid.1.1 e he).2.2
    let label : Fin a := ⟨e.2.2, bound⟩
    have eq : lookup (finTable ρ) e.2.2 = (ρ label).val := lookup_finTable ρ label
    simp only [Function.comp_apply, encodedEdgeCharge, eq, dite_eq_left bound,
      dite_eq_left (ρ label).isLt]
    rfl
  rw [tally Prod.fst, tally Prod.snd]
  exact original v

variable {K : Type} [Field K] [Algebra ℚ K] {dimension q b : ℕ}

/-- The balanced query reduction along a relabelling of the labels. -/
def balancedRelabelStructuredFiniteQuery {C : Type} [Fintype C] {a : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (ρ : Fin a → Fin b)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) :
    BalancedGraphQuery basis (M ∘ ρ) (charge ∘ ρ) M charge := by
  let field := numberFieldEncoding basis
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field
    (BalancedPlaneValid (charge ∘ ρ)) (BalancedPlaneValid charge)
    (totalEvaluation (M ∘ ρ) Fin.elim0 (fun _ => 1)) (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [g.relabelBinary (finTable ρ)]) (fun _ answers => answers.sum)
    ((fp_relabelBinary (finTable ρ)).comp (PlanarHom.FisherCodeMachines.fp_singleton encoding))
    ((fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
  · intro g h queried used
    obtain rfl := List.mem_singleton.mp used
    exact BalancedPlaneValid.relabel ρ charge h
  · intro g h
    have valid := h.choose.1
    have result := relabelBinary_valid (finTable ρ) valid (lookup_finTable_lt ρ)
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ result, totalEvaluation_valid _ _ _ _ valid]
    exact evaluate_relabelBinary g valid ρ M Fin.elim0 (fun _ => 1)

def balancedReplaceNeutralFinStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M N : Fin b → Matrix (Fin q) (Fin q) K) (charge : Fin b → ℤ)
    (selected : Fin b) (neutral : charge selected = 0)
    (retained : ∀ l, l.val ≠ selected.val → N l = M l)
    (zeros : ∀ x y, M selected x y = 0 → N selected x y = 0)
    (products : HasProductMaps (fun p : Fin q × Fin q => M selected p.1 p.2)
      (fun p : Fin q × Fin q => N selected p.1 p.2)) :
    BalancedGraphQuery basis N charge M charge := by
  classical
  let A := binaryAlphabet (M selected)
  let B := binaryAlphabet (N selected)
  apply sourceCertifiedPipelineFiniteQuery encoding encoding (metadataEncoding basis A)
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (BalancedPlaneValid charge) (BalancedPlaneValid charge)
    (totalEvaluation N Fin.elim0 (fun _ => 1)) (totalEvaluation M Fin.elim0 (fun _ => 1))
    (binaryPreparation A B selected.val) (recoverContext A)
    (fp_binaryPreparation basis A B selected.val) (fp_recover_context basis A)
  · intro g balanced query used
    obtain ⟨copies, _, _, rfl⟩ := mem_queries used
    exact balanced.parallel_neutral selected neutral copies
  · intro g balanced
    have valid := balanced.choose.1
    rw [totalEvaluation_valid _ _ _ _ valid]
    exact binary_preparation_recovery_correct g valid selected M N Fin.elim0 (fun _ => 1)
      retained zeros (compatible_of_hasProductMaps _ _ products)

/-- Reindexing the colours along a bijection does not change the total evaluation of a balanced
    code. -/
theorem totalEvaluation_balancedColourReindex {C X : Type} [Fintype C] [Fintype X]
    (e : X ≃ C) (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (g : {g // BalancedPlaneValid charge g}) :
    totalEvaluation (fun i x y => M i (e x) (e y)) Fin.elim0 (fun _ => 1) g.val =
      totalEvaluation M Fin.elim0 (fun _ => 1) g.val := by
  have valid := g.property.choose.1
  let numbered (i : Fin b) : Matrix X X K := (M i).submatrix e e
  change totalEvaluation numbered Fin.elim0 (fun _ => 1) g.val =
    totalEvaluation M Fin.elim0 (fun _ => 1) g.val
  rw [totalEvaluation_valid numbered Fin.elim0 (fun _ => 1) g.val valid,
    totalEvaluation_valid M Fin.elim0 (fun _ => 1) g.val valid]
  have h := evaluate_colorReindex e g.val valid M (Fin.elim0 : Fin 0 → C → K) (fun _ => 1)
  have noUnaries : (fun (l : Fin 0) (i : X) => (Fin.elim0 : Fin 0 → C → K) l (e i)) =
      Fin.elim0 := funext fun l => l.elim0
  rwa [noUnaries] at h

/-- Interpolate one neutral table on any fixed finite colour type.
Only the finite interpolation alphabet is numbered. -/
def balancedReplaceNeutralStructuredFiniteQuery {C : Type} [Fintype C]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M N : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (selected : Fin b) (neutral : charge selected = 0)
    (retained : ∀ l, l.val ≠ selected.val → N l = M l)
    (zeros : ∀ x y, M selected x y = 0 → N selected x y = 0)
    (products : HasProductMaps (fun p : C × C => M selected p.1 p.2)
      (fun p : C × C => N selected p.1 p.2)) :
    BalancedGraphQuery basis N charge M charge := by
  let e := (Fintype.equivFin C).symm
  let M' (i : Fin b) : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) K :=
    (M i).submatrix e e
  let N' (i : Fin b) : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) K :=
    (N i).submatrix e e
  have compatible := compatible_of_hasProductMaps _ _ products
  have result := balancedReplaceNeutralFinStructuredFiniteQuery basis M' N' charge selected neutral
    (fun l h => congrArg (fun A : Matrix C C K => A.submatrix e e) (retained l h))
    (fun x y => zeros (e x) (e y))
    (hasProductMaps_of_compatible _ _ (compatible.comp (fun p : Fin (Fintype.card C) × Fin (Fintype.card C) => (e p.1,e p.2))))
  exact result.changeSemantics
    (funext (totalEvaluation_balancedColourReindex e N charge))
    (funext (totalEvaluation_balancedColourReindex e M charge))

/-- One neutral product-compatible table can be appended while every old
charged label remains usable. -/
def balancedAppendNeutralProductStructuredFiniteQuery {C : Type} [Fintype C]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)
    (old : Fin b) (neutral : charge old = 0) (N : Matrix C C K)
    (zeros : ∀ x y, M old x y = 0 → N x y = 0)
    (products : HasProductMaps (fun p : C × C => M old p.1 p.2)
      (fun p : C × C => N p.1 p.2)) :
    BalancedGraphQuery basis (appendOne M N) (appendOne charge 0) M charge := by
  let relabelTo := aliasAux old
  have chargeRead : charge ∘ relabelTo = appendOne charge 0 := by
    rw [show charge ∘ relabelTo = appendOne charge (charge old) from comp_aliasAux charge old, neutral]
  have rename := balancedRelabelStructuredFiniteQuery basis relabelTo M charge
  rw [chargeRead, show M ∘ relabelTo = appendOne M (M old) from comp_aliasAux M old] at rename
  exact rename.comp (balancedReplaceNeutralStructuredFiniteQuery basis (appendOne M (M old))
    (appendOne M N) (appendOne charge 0) (Fin.last b) (appendOne_aux charge 0)
    (fun label h => appendOne_eq_of_ne_aux M N (M old) label h)
    (by simpa only [appendOne_aux] using zeros) (by simpa only [appendOne_aux] using products))

end PlanarHom.Complexity.MixedCode

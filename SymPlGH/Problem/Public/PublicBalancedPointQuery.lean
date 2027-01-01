module

public import SymPlGH.Problem.Mixed.MixedCofacialAllOnesPayment
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# Public queries through a neutral label of a balanced language

Every ordinary query is balanced when its single label is neutral.
Reindexing that label and recoding its exact answer pay the full
public graph input, including isolated vertices and loops.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.Complexity.PairProjectionMachines SymPlGH.Reduction.Exact
open scoped Classical

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension b : ℕ}

/-- A code is balanced plane valid for the zero charge. -/
theorem BalancedPlaneValid.of_zero {g : MixedCode} (valid : g.PlanarValid b 0) :
    BalancedPlaneValid (fun _ : Fin b => 0) g := by
  refine ⟨valid, (binaryChargeBalanced_iff_encoded g valid.1 _).mpr ?_⟩
  have charge (e : ℕ × (ℕ × ℕ)) : encodedEdgeCharge (fun _ : Fin b => 0) e = 0 := by
    simp [encodedEdgeCharge]
  intro v
  simp [charge]

/-- The structured finite query reducing a planar query to a balanced query through a neutral
    label. -/
def planarToBalancedZeroStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (M : Fin b → Matrix C C K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid (fun _ : Fin b => 0)))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // g.PlanarValid b 0} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g // BalancedPlaneValid (fun _ : Fin b => 0) g} =>
        totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let field := numberFieldEncoding basis
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field
    (PlanarValid b 0) (BalancedPlaneValid (fun _ : Fin b => 0))
    (totalEvaluation M Fin.elim0 (fun _ => 1)) (totalEvaluation M Fin.elim0 (fun _ => 1))
    (fun g => [g]) (fun _ answers => answers.sum)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding)
    ((fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
  · intro g hg query member
    obtain rfl := List.mem_singleton.mp member
    exact .of_zero hg
  · intro _ _
    simp

end PlanarHom.Complexity.MixedCode

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted SymPlGH.MixedTriangles
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {q h b : ℕ}

/-- A neutral label reading the public table in a fixed overfield
suffices to pay the complete public problem. -/
def publicToBalancedLabelStructuredFiniteQuery
    (P : Presentation q) (F : ExactFieldPresentation)
    (embed : P.field.K →ₐ[ℚ] F.K) (M : Fin b → Matrix (Fin q) (Fin q) F.K) (charge : Fin b → ℤ)
    (i : Fin b) (neutral : charge i = 0) (reads : ∀ x y, M i x y = embed (P.interaction.table x y)) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value P) (fun g : {g // BalancedPlaneValid charge g} =>
        totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let A : Fin 1 → Matrix (Fin q) (Fin q) P.field.K := fun _ => P.interaction.table
  let rename := balancedRelabelStructuredFiniteQuery F.planarHomBasis (fun _ : Fin 1 => i) M charge
  have labels : M ∘ (fun _ : Fin 1 => i) = fun l x y => embed (A l x y) :=
    funext fun _ => funext fun x => funext fun y => reads x y
  have grades : charge ∘ (fun _ : Fin 1 => i) = fun _ => 0 := funext fun _ => neutral
  rw [labels, grades] at rename
  let intoField := balancedFieldDescentStructuredFiniteQuery P.field.planarHomBasis F.planarHomBasis
    embed A (fun _ => 0)
  exact rename.comp (intoField.comp
    ((planarToBalancedZeroStructuredFiniteQuery P.field.planarHomBasis A).comp
      (publicToOneLabelMixedFiniteQuery P)))

end SymPlGH.GHStatement

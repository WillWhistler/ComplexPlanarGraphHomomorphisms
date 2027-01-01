module

public import SymPlGH.Problem.Source.SourceTypedSideAccessBatch
public import SymPlGH.Problem.Source.SourceLabelAliasBatch
public import PlanarHom.LoopCancellationReduction
public import PlanarHom.PrescribedDomainAliases
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.RealizedWeightedPublicClass
public import SymPlGH.Problem.NeutralLevelProjector
public import SymPlGH.Problem.PrimeIsingTypedSideTables

/-!
# Same-shore weighted classification through a diagonal edge

One loop at each vertex changes its background by the chosen edge
diagonal. The fixed source writer also places a loop on isolated
vertices. A single paid same-shore context supplies the base matrix
and the selected diagonal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PrescribedDomains
open PlanarHom.Structures
open SymPlGH.Reduction.Exact
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]
variable {l r b u dimension host : ℕ}

/-- Move the chosen diagonal background to one loop at every
old vertex, including each isolated vertex. -/
def diagonalBackgroundStructuredFiniteQuery
    {C : Type} [Fintype C] (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K) (f : Fin b) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U (fun i => M f i i) g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U (fun _ => 1) g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid b u) (PlanarValid b u)
    (totalEvaluation M U (fun i => M f i i)) (totalEvaluation M U (fun _ => 1))
    (fun g => [g.addLoops f.val]) (fun _ answers => answers.sum)
  · exact (fp_addLoops f.val).comp (PlanarHom.FisherCodeMachines.fp_singleton encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hquery
    obtain rfl := List.mem_singleton.mp hquery
    exact addLoops_planar f.val f.isLt g hg
  · intro g hg
    have hvalid := addLoops_valid f g hg.1
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid M U _ _ hvalid, totalEvaluation_valid M U _ _ hg.1,
      evaluate_addLoops f g hg.1]
    simp only [one_mul]

private theorem sideAccessDomains_eq_crossDomains :
    PlanarHom.TypedBipartiteContext.domains l r = crossDomains l r := by
  rw [PlanarHom.TypedSideSourceAccess.domains_eq_bipartite]
  have sideRead : PlanarHom.TypedSideSourceAccess.ambientSide l r =
      (colourSide (leftColours := l) (rightColours := r)) := by
    funext i
    obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective i
    cases c with
    | inl x =>
      change PlanarHom.TypedSideSourceAccess.ambientSide l r (Fin.castAdd r x) = colourSide (Fin.castAdd r x)
      simp
    | inr y =>
      change PlanarHom.TypedSideSourceAccess.ambientSide l r (Fin.natAdd l y) = colourSide (Fin.natAdd l y)
      simp
  rw [sideRead]

/-- On a positive constant-diagonal base matrix, a neutral positive
vertex weight available as a paid same-shore diagonal is constant. -/
theorem sameShoreDiagonalWeight_constant_of_public_notHard
    (P : SymPlGH.GHStatement.Presentation host) (basis : Module.Basis (Fin dimension) ℚ K)
    (embed : K →ₐ[ℚ] ℂ)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K) (U : Fin u → Fin (l + r) → K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (base weight : Fin b) (basePlaced : B base 0 0) (weightPlaced : B weight 0 0)
    (H : Matrix (Fin l) (Fin l) ℝ) (w : Fin l → ℝ)
    (entries : ∀ i j, embed (M base (Fin.castAdd r i) (Fin.castAdd r j)) = (H i j : ℂ))
    (readWeight : ∀ i, embed (M weight (Fin.castAdd r i) (Fin.castAdd r i)) = (w i : ℂ))
    (symmetric : ∀ i j, H i j = H j i) (positive : ∀ i j, 0 < H i j)
    (diagonal : ℝ) (diagonalPositive : 0 < diagonal) (diagonalRead : ∀ i, H i i = diagonal)
    (weightPositive : ∀ i, 0 < w i)
    (neutral : ∀ i j, (∀ k, H i k = H j k) → w i = w j)
    (available : DomainProductQuery basis M U (fun _ => 1) (crossDomains l r) B T
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P))
    (notHard : ¬ IsTuringHard P) : ∀ i j, w i = w j := by
  let labels : Fin 2 → Fin b := ![base, weight]
  let M' (e : Fin 2) (i j : Fin l) := M (labels e) (Fin.castAdd r i) (Fin.castAdd r j)
  let R (i j : Fin l) := M base (Fin.castAdd r i) (Fin.castAdd r j)
  let wK (i : Fin l) := M weight (Fin.castAdd r i) (Fin.castAdd r i)
  have placed (e : Fin 2) : B (labels e) 0 0 := by
    fin_cases e
    · exact basePlaced
    · exact weightPlaced
  have access := PlanarHom.TypedSideSourceAccess.structuredFiniteQuery basis M U B T labels placed
  rw [sideAccessDomains_eq_crossDomains] at access
  let side := available.comp access
  let U₀ : Fin 0 → Fin l → K := Fin.elim0
  let useBase : Fin 1 → Fin 2 := fun _ => 0
  let addWeight := diagonalBackgroundStructuredFiniteQuery basis M' U₀ (1 : Fin 2)
  let withWeight := binaryRelabelStructuredFiniteQuery basis useBase M' U₀ wK
  let withUnit := binaryRelabelStructuredFiniteQuery basis useBase M' U₀ (fun _ => 1)
  have weightClass := positiveVertexWeightClass_of_realizedPublicFiniteQuery P basis embed R wK H w
    entries readWeight symmetric (fun i j => (positive i j).le) weightPositive
    (side.comp (addWeight.comp withWeight)) notHard
  have unitClass := positiveVertexWeightClass_of_realizedPublicFiniteQuery P basis embed R
    (fun _ => 1) H (fun _ => 1) entries (fun _ => by simp) symmetric
    (fun i j => (positive i j).le) (fun _ => zero_lt_one) (side.comp withUnit) notHard
  intro i j
  exact neutralWeight_eq_of_nonzero_of_positiveVertexWeightClasses H symmetric diagonal
    diagonalPositive diagonalRead w neutral unitClass weightClass (positive i j).ne'

end SymPlGH.TwoSorted

module

public import SymPlGH.Structure.Sheet.Exact
public import SymPlGH.Structure.Sheet.ZeroSheet
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Problem.TieSheetCostedFP
public import SymPlGH.Problem.Ising.IsingSiteQueryCompiler
public import SymPlGH.Problem.Ising.IsingPlainSiteQuery
public import SymPlGH.Problem.Ising.IsingLayerFPClosure
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.FixedFieldArithmeticMachines
public import PlanarHom.RadialPottsMachinePrimitives
public import PlanarHom.UnaryNatConversionMachine
public import PlanarHom.ListMapMachines
public import PlanarHom.ConditionalMachines

/-!
# The forward reduction to the zero sheet, ordinary mode

Corollary 4.6 and Theorem 25.5, with Lemma 4.3: at a presentation
in ordinary mode the value of the edge is the value of its zero sheet times
one Ising sum with sign insertions per word axis,

  `Z_D(G) = Z_{D₀}(G) ∏_j I(G, {v : b(deg v)_j = 1}; κ_j)`.

The identity is read in an exact field `L` containing the field of the edge
and the data of the presentation (`Structure/Sheet/Exact.lean`). The zero
sheet is evaluated by the given algorithm and moved to `L` by the field
embedding; the Ising sums are evaluated in `L` by the planar spin-site
evaluator, with the insertion sites read from the degrees through the
periodic characters; a rational-linear retraction of the embedding returns
the value to the field of the edge. No nonhardness premise is used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open scoped BigOperators

/-! ## Periodic insertion sites -/

/-- Membership of the residue of a unary degree in a fixed list. -/
theorem fp_residueMember (N : ℕ) (R : List ℕ) :
    FP BitEncoding.unaryNat BitEncoding.bool (fun d => decide (d % N ∈ R)) := by
  have hmod : FP BitEncoding.unaryNat BitEncoding.nat (fun d => id d % N) :=
    PlanarHom.RadialPotts.Numeric.fp_mod PlanarHom.UnaryNatConversionMachine.fp_conversion
      (fp_const BitEncoding.unaryNat BitEncoding.nat N)
  induction R with
  | nil => simpa using fp_const BitEncoding.unaryNat BitEncoding.bool false
  | cons r R ih =>
      have heq := PlanarHom.RadialPotts.Numeric.fp_eq hmod
        (fp_const BitEncoding.unaryNat BitEncoding.nat r)
      refine (heq.ite (fp_const BitEncoding.unaryNat BitEncoding.bool true) ih).congr fun d => ?_
      by_cases h : d % N = r <;> simp [h]

/-- A Boolean function of the degree with a positive period is computed
from the unary degree. -/
theorem fp_periodicSite (N : ℕ) (positive : 0 < N) (f : ℕ → Bool)
    (periodic : ∀ d, f d = f (d % N)) : FP BitEncoding.unaryNat BitEncoding.bool f := by
  refine (fp_residueMember N ((List.range N).filter fun r => f r)).congr fun d => ?_
  rw [periodic d]
  simp [List.mem_filter, Nat.mod_lt d positive]

/-- The product of the Ising sums with periodic insertion sites read at the
degrees is computed in the exact field. -/
theorem fp_isingProduct (L : ExactFieldPresentation) {e : ℕ} (κ : Fin e → L.K)
    (site : ℕ → Fin e → Bool) (N : ℕ) (positive : 0 < N)
    (periodic : ∀ d, site d = site (d % N)) :
    FP publicInputBits (numberFieldEncoding L.planarHomBasis) (fun input : PlaneGraphInput =>
      ∏ ν, requestedSpinIsingValue L (κ ν) input
        (fun v => site ((input.val.toGraph (Classical.choose input.property)).degree v) ν)) := by
  apply fp_fixedFieldProduct publicInputBits L Finset.univ
  intro ν
  have hsite : FP BitEncoding.unaryNat BitEncoding.bool (fun d => site d ν) :=
    fp_periodicSite N positive _ fun d => by rw [periodic d]
  have hlist : FP publicInputBits BitEncoding.bool.list (fun input : PlaneGraphInput =>
      List.ofFn (fun v => site ((input.val.toGraph (Classical.choose input.property)).degree v) ν)) := by
    refine (fp_tieSheetDegreeList.comp (PlanarHom.ListMapMachines.fp_map
      BitEncoding.unaryNat BitEncoding.bool (fun d => site d ν) hsite)).congr fun input => ?_
    simp only [Function.comp_apply, tieSheetDegreeList_eq_ofFn, List.map_ofFn]
    rfl
  exact fp_requestedSpinIsingValue_of_siteWriters publicInputBits L (κ ν) id _
    fp_publicPlanarHomGraphCode hlist

/-! ## Graph sums -/

namespace Grid

variable {K L : Type} [Field K] [Field L] {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Field maps commute with homomorphism sums. -/
theorem map_homSum {X Φ : Type} [Fintype X] [FunLike Φ K L] [RingHomClass Φ K L] (σ : Φ)
    (G : MultiGraph V E) (B : X → X → K) :
    σ (homSum G B) = homSum G (fun x y => σ (B x y)) := by
  unfold homSum
  simp only [map_sum, map_prod]

/-- Relabelling the colours along an equivalence keeps the homomorphism sum. -/
theorem homSum_equiv {X Y : Type} [Fintype X] [Fintype Y] (G : MultiGraph V E) (e : X ≃ Y)
    (B : Y → Y → K) : homSum G (fun x y => B (e x) (e y)) = homSum G B := by
  unfold homSum
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) e) _ _ fun σ => rfl

end Grid

/-! ## Ordinary mode -/

/-- **(for Corollary 4.6), forward reduction, ordinary mode**, for a presentation
of the complex table of an ordinary edge and any enumeration `row` of the
colours of word zero: polynomial time for the restriction of the edge to
those colours gives polynomial time for the edge. -/
theorem hasPolynomialTimeAlgorithm_of_wordZero_ordinary {q m : ℕ} (P : Presentation q)
    {A : Fin q → Fin q → ℂ} (G : GridPresentation A)
    (read : ∀ x y, A x y = P.field.complexEmbedding (P.interaction.table x y)) (x0 : Fin q)
    (ordinary : G.IsOrdinary) (row : Fin m → Fin q) (injective : Function.Injective row)
    (word : ∀ i, G.leftWord (row i) = fun _ => false)
    (onto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, row i = x)
    (fast : HasPolynomialTimeAlgorithm (⟨P.field, ⟨fun i j => P.interaction.table (row i) (row j),
      fun _ _ => P.interaction.symmetric _ _⟩⟩ : Presentation m)) :
    HasPolynomialTimeAlgorithm P := by
  classical
  let P₀ : Presentation m := ⟨P.field, ⟨fun i j => P.interaction.table (row i) (row j),
      fun _ _ => P.interaction.symmetric _ _⟩⟩
  change HasPolynomialTimeAlgorithm P₀ at fast
  obtain ⟨E⟩ := G.exists_exact P.field P.interaction.table read x0
  obtain ⟨N, positive, left, -, periodic, -, law, -⟩ := E.exists_periodic_laws
  let D := E.gridForm P.interaction.table read ordinary
  let character : ℕ → Fin D.bits → Bool := fun d ν => left d ((Fintype.equivFin G.Axis).symm ν)
  have momentLaw : D.MomentLaw character :=
    E.gridForm_momentLaw P.interaction.table read ordinary left law
  let rows : Fin m ≃ {x : Fin q // D.word x = 0} :=
    Equiv.ofBijective (fun i => ⟨row i, (finWord_eq_zero_iff _).mpr (word i)⟩)
      ⟨fun i j h => injective (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := onto x.1 ((finWord_eq_zero_iff _).mp x.2)
        exact ⟨i, Subtype.ext hi⟩⟩
  have identity : ∀ input : PlaneGraphInput, E.ι (value P input) =
      E.ι (value P₀ input) * ∏ ν, requestedSpinIsingValue E.L (D.coupling ν) input
        (fun v => character ((input.val.toGraph (Classical.choose input.property)).degree v) ν) := by
    intro input
    let g := input.val.toGraph (Classical.choose input.property)
    have h₀ : value P input = Grid.homSum g P.interaction.table := rfl
    have h₁ : value P₀ input = Grid.homSum g P₀.interaction.table := rfl
    rw [h₀, h₁, Grid.map_homSum, Grid.map_homSum,
      Grid.homSum_gridForm_factor D momentLaw g]
    congr 1
    exact (Grid.homSum_equiv g rows
      (fun x y : {x // D.word x = 0} => E.ι (P.interaction.table x y))).symm
  have hsheet : FP publicInputBits (numberFieldEncoding E.L.planarHomBasis)
      (fun input => E.ι (value P₀ input)) :=
    (fp_publicValue_of_algorithm P₀ fast).comp
      (PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding _ _ E.ι)
  have hising := fp_isingProduct E.L D.coupling character N positive
    (fun d => funext fun ν => congrFun (periodic d) _)
  have hproduct : FP publicInputBits (numberFieldEncoding E.L.planarHomBasis)
      (fun input => E.ι (value P input)) :=
    ((hsheet.pair hising).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication E.L.planarHomBasis)).congr
      fun input => (identity input).symm
  obtain ⟨ret, inverse, fpRet⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    P.field.planarHomBasis E.L.planarHomBasis E.ι.toLinearMap E.ι.injective
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue P
    ((hproduct.comp fpRet).congr fun input => inverse (value P input))

open SymPlGH.Assembly in
/-- **(for Corollary 4.6), forward reduction, ordinary mode**, on the zero sheet. -/
theorem hasPolynomialTimeAlgorithm_of_zeroSheet_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P))) (x0 : Fin q)
    (ordinary : G.IsOrdinary)
    (fast : HasPolynomialTimeAlgorithm (EdgeProblem.zeroSheet (.ordinary P) G).member.2) :
    HasPolynomialTimeAlgorithm P :=
  hasPolynomialTimeAlgorithm_of_wordZero_ordinary P G (fun _ _ => rfl) x0 ordinary
    (EdgeProblem.zeroRow (S := .ordinary P) G) (EdgeProblem.zeroRow_injective (S := .ordinary P) G)
    (EdgeProblem.zeroRow_word (S := .ordinary P) G) (EdgeProblem.zeroRow_onto (S := .ordinary P) G)
    fast

end SymPlGH.Structure

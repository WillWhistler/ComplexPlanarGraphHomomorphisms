module

public import SymPlGH.Problem.Two.TwoColumnFactorHolant
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.Finite.FiniteBatchHardness
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# A costed fixed-degree two-state Holant query to planar GH

For a supplied factorization of the interaction over the presentation
field, an `n`-regular plane graph has one fixed binary signature at every
vertex: the degree-`n` sum of tensor powers of the two factor columns.
The source value below contracts this single signature. Forgetting the
regularity proof leaves exactly the public plane-graph word and is a
zero-cost standard-bit program. The GH oracle value recovers the source
value by projection, giving one costed finite-query reduction.

This is a same-field and regular-input comparison. It does not turn a
hardness theorem for the unrestricted two-state Holant problem into a
hardness theorem for GH without an additional regularity reduction.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

variable {q : ℕ}

/-- The degree-indexed two-state Holant value on the public plane graph. -/
def factorHolantPublicValue (P : Presentation q)
    (A : Fin q → Fin 2 → P.field.K) (input : PlaneGraphInput) : P.field.K :=
  (graphFactorHolantInstance
    (input.val.toGraph (Classical.choose input.property)) A).partitionFunction

/-- The contraction using one fixed arity-`n` binary signature. -/
def graphFactorFixedSignatureValue
    {K V E : Type} [Field K] [Fintype V] [Fintype E]
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K)
    (n : ℕ) (hregular : ∀ v : V, G.degree v = n) : K := by
  classical
  exact ∑ τ : E → Fin 2,
    ∏ v : V,
      (binaryPowerSignature
        (fun x => A x 1) (fun x => A x 0)
        (fun _ => (1 : K)) n).table
          (fun j : Fin n =>
            τ (graphFactorEdgeAt G v (Fin.cast (hregular v).symm j)))

/-- A regular graph uses the same signature at every vertex. -/
theorem graphFactorDegreeSignatureValue_eq_fixed
    {K V E : Type} [Field K] [Fintype V] [Fintype E]
    (G : MultiGraph V E) (A : Fin q → Fin 2 → K)
    (n : ℕ) (hregular : ∀ v : V, G.degree v = n) :
    graphFactorDegreeSignatureValue G A =
      graphFactorFixedSignatureValue G A n hregular := by
  classical
  unfold graphFactorDegreeSignatureValue graphFactorFixedSignatureValue
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.prod_congr rfl
  intro v _
  cases hregular v
  rfl

/-- Every vertex, including isolates, has the specified degree. -/
def PublicRegular (n : ℕ) (input : PlaneGraphInput) : Prop :=
  ∀ v : Fin input.val.vertices,
    (input.val.toGraph (Classical.choose input.property)).degree v = n

/-- The `n`-regular public plane graph inputs. -/
abbrev RegularPlaneGraphInput (n : ℕ) :=
  {input : PlaneGraphInput // PublicRegular n input}

/-- The bit encoding of `RegularPlaneGraphInput n`. -/
abbrev regularPublicBits (n : ℕ) :
    SymPlGH.BitEncoding (RegularPlaneGraphInput n) :=
  SymPlGH.BitEncoding.restrict publicInputBits.toFinEncoding (PublicRegular n)

/-- The fixed arity-`n` two-state Holant source value, with the regularity
certificate erased from its input word. -/
def regularFactorHolantValue (P : Presentation q)
    (A : Fin q → Fin 2 → P.field.K) (n : ℕ)
    (input : RegularPlaneGraphInput n) : P.field.K :=
  graphFactorFixedSignatureValue
    (input.val.val.toGraph (Classical.choose input.val.property))
    A n input.property

/-- The fixed-signature contraction equals the native Holant instance. -/
theorem regularFactorHolantValue_eq_factorHolantPublicValue
    (P : Presentation q) (A : Fin q → Fin 2 → P.field.K)
    (n : ℕ) (input : RegularPlaneGraphInput n) :
    regularFactorHolantValue P A n input =
      factorHolantPublicValue P A input.val := by
  change graphFactorFixedSignatureValue
      (input.val.val.toGraph (Classical.choose input.val.property))
      A n input.property =
    (graphFactorHolantInstance
      (input.val.val.toGraph (Classical.choose input.val.property))
      A).partitionFunction
  rw [graphFactorHolantInstance_partitionFunction]
  exact (graphFactorDegreeSignatureValue_eq_fixed
    (input.val.val.toGraph (Classical.choose input.val.property))
    A n input.property).symm

/-- The native factor contraction is the public GH value. -/
theorem factorHolantPublicValue_eq_value
    (P : Presentation q) (A : Fin q → Fin 2 → P.field.K)
    (hfactor : ∀ x y,
      P.interaction.table x y =
        ∑ b : Fin 2, A x b * A y b)
    (input : PlaneGraphInput) :
    factorHolantPublicValue P A input = value P input := by
  classical
  let G := input.val.toGraph (Classical.choose input.property)
  have hsource : value P input = graphFactorGHValue G A := by
    change (∑ σ : Fin input.val.vertices → Fin q,
      ∏ e : Fin input.val.edges.length,
        P.interaction.table (σ (G.src e)) (σ (G.dst e))) =
      graphFactorGHValue G A
    unfold graphFactorGHValue graphFactorInteraction
    refine Finset.sum_congr ?_ ?_
    · ext σ
      simp
    · intro σ _
      refine Finset.prod_congr ?_ ?_
      · ext e
        simp
      · intro e _
        exact hfactor _ _
  rw [hsource, graphFactorGHValue_eq_tensorValue,
    graphFactorTensorValue_eq_degreeSignatureValue]
  exact (graphFactorHolantInstance_partitionFunction G A).symm

/-- The regular factor source has a costed one-query reduction to GH. -/
noncomputable def regularFactorHolantToGHFiniteQuery
    (P : Presentation q) (A : Fin q → Fin 2 → P.field.K)
    (n : ℕ)
    (hfactor : ∀ x y,
      P.interaction.table x y =
        ∑ b : Fin 2, A x b * A y b) :
    StructuredFiniteQuery (regularPublicBits n)
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (regularFactorHolantValue P A n) (value P) := by
  let reduction : ProgramRecovery (regularPublicBits n)
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (regularFactorHolantValue P A n) (value P) := {
    transformProgram := Program.eraseSubtype publicInputBits.toFinEncoding
      (PublicRegular n)
    recoverProgram := projectSecond (regularPublicBits n)
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
    correct := by
      intro input
      exact (factorHolantPublicValue_eq_value P A hfactor input.val).symm.trans
        (regularFactorHolantValue_eq_factorHolantPublicValue P A n input).symm
  }
  exact reduction.toStructuredFiniteQuery 0

/-- The regular factor reduction asks the single input graph. -/
@[simp] theorem regularFactorHolantToGHFiniteQuery_queries
    (P : Presentation q) (A : Fin q → Fin 2 → P.field.K)
    (n : ℕ)
    (hfactor : ∀ x y,
      P.interaction.table x y =
        ∑ b : Fin 2, A x b * A y b)
    (input : RegularPlaneGraphInput n) :
    (regularFactorHolantToGHFiniteQuery P A n hfactor).queries input =
      [input.val] := by
  rfl

end SymPlGH.GHStatement

module

public import SymPlGH.Problem.Source.SourceTypedSupportWeightQuery
public import SymPlGH.Problem.Source.SourceDomainUnaryProductBatch
public import SymPlGH.Problem.Source.SourceUnarySupportBatch
public import SymPlGH.Problem.Source.SourceFieldBatch
public import SymPlGH.Problem.WeightedPublicDichotomy

/-!
# Weighted and unit queries on the support of a paid unary

The original unary pays the weighted source on its support. Its
product-compatible support indicator pays the unit-weight source on
the same colours. A supplied field embedding calibrates the
Liu–Meng real-language input to these exact oracle answers.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q count dimension bt ut dt : ℕ}

/-- Using the support indicator as the vertex mark evaluates the
unit-weight language on the same colour subset. -/
def domainSupportedUnitWeightStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (binary : Fin bt) (mark : Fin ut) (tag : Fin dt) (hB : B binary tag tag) (hT : T mark tag)
    (e : Fin count ≃ {i : Fin q // i ∈ D tag ∧ U mark i ≠ 0}) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun (_ : Fin 1) i j => M binary (e i).val (e j).val)
          Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  classical
  let mask (i : Fin q) : K := if U mark i = 0 then 0 else 1
  let U' := appendOne U mask
  let T' := appendOne T (T mark)
  let maskLabel := Fin.last ut
  have maskPlaced : T' maskLabel tag := by
    simpa only [T', maskLabel, appendOne_aux] using hT
  have sameSupport (i : Fin q) :
      (i ∈ D tag ∧ U mark i ≠ 0) ↔ (i ∈ D tag ∧ U' maskLabel i ≠ 0) := by
    change _ ↔ (i ∈ D tag ∧ appendOne U mask (Fin.last ut) i ≠ 0)
    rw [appendOne_aux]
    by_cases live : U mark i = 0 <;> simp [mask, live]
  let e' := e.trans (Equiv.subtypeEquivRight sameSupport)
  have weights : (fun i => U' maskLabel (e' i).val) = (fun _ => (1 : K)) := by
    funext i
    change appendOne U mask (Fin.last ut) (e i).val = 1
    rw [appendOne_aux]
    exact ite_eq_right (e i).property.2
  have fromWeighted := domainSupportedWeightStructuredFiniteQuery basis M U' D B T'
    binary maskLabel tag hB maskPlaced e'
  rw [weights] at fromWeighted
  let fromMask := domainUnaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1)
    D B T (T mark) mask mark (fun _ h => h)
    (fun i hz => by simp [mask, hz]) (supportUnary_hasProductMaps (U mark))
  exact fromMask.comp fromWeighted

end PlanarHom.Complexity.MixedCode

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.Structures
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [Algebra ℚ K]
variable {count dimension hostColours : ℕ}

/-- A paid weighted problem may use a supplied field containing the
canonical real-language presentation. The field retraction applies
to true partition values with the given entry and weight alignment. -/
theorem positiveVertexWeightClass_of_mappedPublicFiniteQuery
    (P : Presentation hostColours) (L : RealLanguage count 1 0)
    (basis : Module.Basis (Fin dimension) ℚ K) (φ : L.field →ₐ[ℚ] K)
    (M : Matrix (Fin count) (Fin count) K) (w : Fin count → K)
    (entries : ∀ i j, φ (L.matricesK 0 i j) = M i j)
    (weights : ∀ i, φ (L.weightsK i) = w i)
    (symmetric : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (nonnegative : ∀ i j, 0 ≤ L.matrices 0 i j) (positive : ∀ i, 0 < L.weights i)
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => M) Fin.elim0 w g.val) (value P))
    (notHard : ¬ IsTuringHard P) :
    PositiveVertexWeightClass (L.matrices 0) L.weights symmetric := by
  have matrices :
      (fun (l : Fin 1) (i j : Fin count) => φ (L.matricesK l i j)) = (fun _ : Fin 1 => M) := by
    funext l i j
    rw [Fin.eq_zero l]
    exact entries i j
  have unaries :
      (fun (l : Fin 0) (i : Fin count) => φ (L.unariesK l i)) = Fin.elim0 := by
    funext l
    exact l.elim0
  have descent := fieldDescentStructuredFiniteQuery
    L.basis basis φ L.matricesK L.unariesK L.weightsK
  rw [matrices, unaries, funext weights] at descent
  exact positiveVertexWeightClass_of_publicFiniteQuery P L symmetric nonnegative positive
    (access.comp descent) notHard

end SymPlGH.GHStatement

module

public import SymPlGH.Problem.TwoSorted.TwoSortedBlockValue
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.HomogeneousSourceOrientationComponents

/-!
# Declared shores as intrinsic mixed-code tags

The ordinary graph obtained from a two-sorted input preserves every
edge occurrence and isolated vertex. One reserved unary record per
vertex stores the declared shore. The records are input metadata;
the off-diagonal interaction and root-colour tests remain unchanged.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation

noncomputable section

/-- The Boolean declared side as one of two fixed domain labels. -/
def PlaneInput.declaredTag (input : PlaneInput) :
    Fin input.toOrdinaryInput.val.toPlanarHomMixedCode.vertices → Fin 2 :=
  fun vertex => if input.val.vertexSide vertex then 1 else 0

/-- A vertex has declared tag 1 exactly when it is a right vertex. -/
@[simp] theorem PlaneInput.declaredTag_side
    (input : PlaneInput)
    (vertex : Fin input.toOrdinaryInput.val.toPlanarHomMixedCode.vertices) :
    decide (input.declaredTag vertex = 1) =
      input.val.vertexSide vertex := by
  cases h : input.val.vertexSide vertex <;>
    simp [PlaneInput.declaredTag, h]

/-- One intrinsic domain record is written for every original vertex.
The unary records are part of the occurrence code, not an oracle
supplied pinning resource. -/
def PlaneInput.markedMixedCode (input : PlaneInput) : MixedCode :=
  withDomains (unaryTypes := 0)
    input.toOrdinaryInput.val.toPlanarHomMixedCode
    input.declaredTag

/-- The marked mixed code of a plane input is valid with one binary and two unary types. -/
theorem PlaneInput.markedMixedCode_valid (input : PlaneInput) :
    input.markedMixedCode.Valid 1 2 := by
  exact withDomains_valid
    input.toOrdinaryInput.val.toPlanarHomMixedCode
    (input.toOrdinaryInput.val.toPlanarHomMixedCode_valid
      (Classical.choose input.toOrdinaryInput.property))
    input.declaredTag

/-- The intrinsic tags respect every ordered cross-shore occurrence. -/
theorem PlaneInput.markedMixedCode_typed (input : PlaneInput) :
    Typed sidePolicies emptyPolicies
      input.toOrdinaryInput.val.toPlanarHomMixedCode
      (input.toOrdinaryInput.val.toPlanarHomMixedCode_valid
        (Classical.choose input.toOrdinaryInput.property))
      input.declaredTag := by
  constructor
  · intro edge hedge
    obtain ⟨ends, hends, rfl⟩ := List.mem_map.mp hedge
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hends
    have hproper := input.declaredSide_proper index
    change input.val.vertexSide
      ⟨(input.toOrdinaryInput.val.edges.get index).1, _⟩ ≠
      input.val.vertexSide
        ⟨(input.toOrdinaryInput.val.edges.get index).2, _⟩ at hproper
    change input.declaredTag
      ⟨(input.toOrdinaryInput.val.edges.get index).1, _⟩ ≠
      input.declaredTag
        ⟨(input.toOrdinaryInput.val.edges.get index).2, _⟩
    intro heq
    apply hproper
    have hside := congrArg
      (fun tag : Fin 2 => decide (tag = 1)) heq
    simp only [input.declaredTag_side] at hside
    convert hside using 1 <;>
      apply congrArg input.val.vertexSide <;>
      apply Fin.ext <;> rfl
  · intro unary hunary
    cases hunary

/-- The marked mixed code encodes an input for the side policies. -/
theorem PlaneInput.markedMixedCode_encodedInput
    (input : PlaneInput) :
    EncodedInput sidePolicies emptyPolicies
      (MixedCode.encoding.encode input.markedMixedCode) := by
  exact encodedInput_encode_withDomains
    input.markedMixedCode_typed
    input.toOrdinaryInput.to_planar_hom_mixed_planar_valid.2

/-- The checked source component machine retains the two intrinsic
shore tags, planarity, connectedness and nonemptiness on every part. -/
theorem PlaneInput.markedMixed_components_promises
    (input : PlaneInput) :
    ∀ code ∈ PlanarHom.GraphComponentCode.components
        input.markedMixedCode,
      connectedTypedGraph
        (canonicalDomains code) := by
  exact canonical_components_promises
    input.markedMixedCode input.markedMixedCode_encodedInput

/-- The mixed evaluator with one reserved shore indicator per vertex.
It uses the original off-diagonal block and no source unary palette. -/
def markedMixedValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) : P.field.K :=
  input.markedMixedCode.evaluate input.markedMixedCode_valid
    (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
    (extendedUnaries (fun u : Fin 0 => Fin.elim0 u)
      (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours))))
    (fun _ => 1)

/-- Exact product factorization over the computed and canonically
retagged components, with the empty product equal to one. -/
theorem markedMixedValue_eq_componentProduct
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    markedMixedValue P input =
      ((PlanarHom.GraphComponentCode.components
        input.markedMixedCode).map
        (fun code =>
          MixedCode.totalEvaluation
            (fun _ : Fin 1 =>
              P.symmetricBlockPresentation.interaction.table)
            (extendedUnaries
              (fun u : Fin 0 => Fin.elim0 u)
              (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
                (colourSide (leftColours := leftColours)
                  (rightColours := rightColours))))
            (fun _ => (1 : P.field.K))
            (canonicalDomains code))).prod := by
  exact (canonical_components_evaluate
    input.markedMixedCode input.markedMixedCode_encodedInput
    (fun _ : Fin 1 =>
      P.symmetricBlockPresentation.interaction.table)
    (extendedUnaries
      (fun u : Fin 0 => Fin.elim0 u)
      (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours))))
    (fun _ => (1 : P.field.K))).symm

end
end SymPlGH.TwoSorted

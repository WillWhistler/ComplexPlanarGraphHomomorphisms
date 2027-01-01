module

public import SymPlGH.Problem.ParallelInterpolationPrep
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import PlanarHom.PreparedRecoveryCorrectness
public import PlanarHom.ProductCompatibility

/-!
# Exact values of public GH interpolation queries

Each public parallel-copy query carries exactly the one-label mixed
code used by the product-interpolation recovery identity. This gives
the ordered answer-list comparison at the actual number of computed
representatives.
-/

@[expose] public section

namespace SymPlGH.GHStatement

noncomputable section

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.ProductInterpolationPreparationMachines

/-- One source parallel-label answer equals its public plane-graph
counterpart, including zero copies, loops and isolates. -/
theorem mixedParallel_value_eq_public {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (copies : ℕ) :
    MixedCode.totalEvaluation
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1)
        (input.toPlanarHomMixedInput.val.parallelLabel 0 copies) =
      value P (input.parallel copies) := by
  have hvalid :
      (input.toPlanarHomMixedInput.val.parallelLabel 0 copies).Valid 1 0 :=
    MixedCode.parallelLabel_valid 0 copies 1 0
      input.toPlanarHomMixedInput.val
      input.toPlanarHomMixedInput.property.1
  have hsource : input.toPlanarHomMixedInput.val.Valid 1 0 :=
    input.toPlanarHomMixedInput.property.1
  calc
    _ = (input.toPlanarHomMixedInput.val.parallelLabel 0 copies).evaluate
          hvalid (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1) :=
        MixedCode.totalEvaluation_valid _ _ _ _ hvalid
    _ = input.toPlanarHomMixedInput.val.evaluate hsource
          (fun _ : Fin 1 =>
            (fun i j => P.interaction.table i j ^ copies))
          (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1) := by
      have h := MixedCode.evaluate_parallelLabel
        input.toPlanarHomMixedInput.val hsource 0 copies
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1)
      have hmatrix :
          (fun l : Fin 1 =>
            (fun i j => if l.val = 0 then
              P.interaction.table i j ^ copies else
              P.interaction.table i j)) =
            (fun _ : Fin 1 =>
              (fun i j => P.interaction.table i j ^ copies)) := by
        funext l i j
        have hl : l.val = 0 := by omega
        simp
      rw [hmatrix] at h
      exact h
    _ = (show P.field.K from value (P.edgePower copies) input) := by
      convert (value_eq_planarHomMixed
        (P.edgePower copies) input).symm using 1 <;> rfl
    _ = value P (input.parallel copies) :=
      (value_parallel_edges P input copies).symm

def mixedBinaryPreparation {q : ℕ} (P : Presentation q)
    (B : Fin (q * q) → P.field.K) (input : PlaneGraphInput) :
    Ctx (MixedCode.binaryAlphabet P.interaction.table) ×
      List MixedCode := by
  classical
  exact binaryPreparation
    (MixedCode.binaryAlphabet P.interaction.table) B 0
    input.toPlanarHomMixedInput.val

/-- The two physical batch writers have equal ordered answer lists.
The number of queries is the number of actual representative products,
not an externally supplied interpolation bound. -/
theorem publicBinaryQueries_values_eq_mixed {q : ℕ}
    (P : Presentation q)
    (B : Fin (q * q) → P.field.K)
    (input : PlaneGraphInput) :
    (publicBinaryQueries
        (MixedCode.binaryAlphabet P.interaction.table) B input).map
        (value P) =
      (mixedBinaryPreparation P B input).2.map
        (MixedCode.totalEvaluation
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u)
          (fun _ => 1)) := by
  classical
  unfold publicBinaryQueries publicBinaryQueryCount
    parallelQueries mixedBinaryPreparation binaryPreparation
    PlanarHom.GraphInterpolationQueries.queries
  simp only [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact (mixedParallel_value_eq_public P input (i + 1)).symm

/-- Exact public recovery of one binary interaction from another under
the source-zero and equal-product hypotheses. The actual query list is
the compiled public parallel batch. -/
theorem publicBinaryInterpolation_correct {q : ℕ}
    (P : Presentation q)
    (N : SymmetricInteraction P.field.K q)
    (hzero : ∀ i j, P.interaction.table i j = 0 →
      N.table i j = 0)
    (hproducts : PlanarHom.ProductCompatibility.HasProductMaps
      (fun pair : Fin q × Fin q =>
        P.interaction.table pair.1 pair.2)
      (fun pair : Fin q × Fin q =>
        N.table pair.1 pair.2))
    (input : PlaneGraphInput) :
    publicBinaryRecover
        (MixedCode.binaryAlphabet P.interaction.table)
        (MixedCode.binaryAlphabet N.table)
        (input,
          (publicBinaryQueries
            (MixedCode.binaryAlphabet P.interaction.table)
            (MixedCode.binaryAlphabet N.table) input).map (value P)) =
      value { P with interaction := N } input := by
  classical
  let A := MixedCode.binaryAlphabet P.interaction.table
  let B := MixedCode.binaryAlphabet N.table
  let g := input.toPlanarHomMixedInput.val
  let M : Fin 1 → Matrix (Fin q) (Fin q) P.field.K :=
    fun _ => P.interaction.table
  let M' : Fin 1 → Matrix (Fin q) (Fin q) P.field.K :=
    fun _ => N.table
  let U : Fin 0 → Fin q → P.field.K := fun u => Fin.elim0 u
  let w : Fin q → P.field.K := fun _ => 1
  have hunchanged : ∀ l : Fin 1, l.val ≠ 0 → M' l = M l := by
    intro l hl
    have h : l.val = 0 := by omega
    exact (hl h).elim
  have hcompat :=
    PlanarHom.ProductCompatibility.compatible_of_hasProductMaps
      (fun pair : Fin q × Fin q =>
        P.interaction.table pair.1 pair.2)
      (fun pair : Fin q × Fin q =>
        N.table pair.1 pair.2) hproducts
  have hsource :=
    PlanarHom.PreparedRecoveryCorrectness.binary_preparation_recovery_correct
      g input.toPlanarHomMixedInput.property.1
      (0 : Fin 1) M M' U w hunchanged hzero hcompat
  have hanswers := publicBinaryQueries_values_eq_mixed P B input
  have hmetadata : publicBinaryMetadata A B input =
      (mixedBinaryPreparation P B input).1 := rfl
  have hsource' :
      recoverContext A
        ((mixedBinaryPreparation P B input).1,
          (mixedBinaryPreparation P B input).2.map
            (MixedCode.totalEvaluation M U w)) =
        g.evaluate input.toPlanarHomMixedInput.property.1 M' U w := by
    exact hsource
  have hrec :
      recoverContext A
        (publicBinaryMetadata A B input,
          (publicBinaryQueries A B input).map (value P)) =
        g.evaluate input.toPlanarHomMixedInput.property.1 M' U w := by
    simpa only [hmetadata, hanswers, A, B, M, U, w]
      using hsource'
  calc
    _ = g.evaluate input.toPlanarHomMixedInput.property.1 M' U w := by
      simpa only [publicBinaryRecover] using hrec
    _ = value { P with interaction := N } input := by
      convert (value_eq_planarHomMixed
        ({ P with interaction := N } : Presentation q) input).symm using 1
      rfl

end

end SymPlGH.GHStatement

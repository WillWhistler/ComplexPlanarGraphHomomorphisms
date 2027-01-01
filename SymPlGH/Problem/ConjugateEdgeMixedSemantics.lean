module

public import SymPlGH.Problem.ConjugateEdgeInterpolation
public import PlanarHom.PreparedRecoveryCorrectness
public import PlanarHom.PlanarRibbonExistence

/-!
# Conjugate edge labels on planar mixed codes

One selected binary label reads the ring-homomorphic conjugate of a
fixed table. The ordinary label and every unary remain unchanged. The
standard positive parallel-query preparation recovers the exact value
of the conjugate-labelled instance while preserving its plane promise.
-/

@[expose] public section

namespace SymPlGH.ConjugateInterpolation

open PlanarHom.Complexity
open PlanarHom.ProductInterpolationPreparationMachines

noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
variable {q u : ℕ}

/-- Planar valid mixed codes. -/
abbrev MixedPlaneInput (u : ℕ) :=
  {code : MixedCode // code.PlanarValid 2 u}

/-- Both edge labels use `A`. -/
def plainTables (A : Matrix (Fin q) (Fin q) K) :
    Fin 2 → Matrix (Fin q) (Fin q) K :=
  fun _ => A

/-- The first label uses `A` and the second its conjugate. -/
def conjugateTables (A : Matrix (Fin q) (Fin q) K)
    (conj : K →+* K) :
    Fin 2 → Matrix (Fin q) (Fin q) K :=
  fun label => if label.val = 1 then fun i j => conj (A i j) else A

/-- The plain value of a mixed input. -/
def plainValue (A : Matrix (Fin q) (Fin q) K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (input : MixedPlaneInput u) : K :=
  input.val.evaluate input.property.1 (plainTables A) U w

/-- The conjugate-edge value of a mixed input. -/
def conjugateValue (A : Matrix (Fin q) (Fin q) K)
    (conj : K →+* K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (input : MixedPlaneInput u) : K :=
  input.val.evaluate input.property.1 (conjugateTables A conj) U w

/-- Replicating the selected edge occurrence preserves the full planar
mixed-code promise, including loops and isolated vertices. -/
def parallelQuery (input : MixedPlaneInput u) (copies : ℕ) :
    MixedPlaneInput u :=
  ⟨input.val.parallelLabel 1 copies,
    input.property.parallelLabel 1 copies⟩

/-- The binary alphabet of `A`. -/
def sourceAlphabet (A : Matrix (Fin q) (Fin q) K) :
    Fin (q * q) → K := MixedCode.binaryAlphabet A

/-- The binary alphabet of the conjugate tables. -/
def targetAlphabet (A : Matrix (Fin q) (Fin q) K)
    (conj : K →+* K) : Fin (q * q) → K :=
  MixedCode.binaryAlphabet (fun i j => conj (A i j))

/-- The number of interpolation queries. -/
def queryCount (A : Matrix (Fin q) (Fin q) K)
    (conj : K →+* K) (input : MixedPlaneInput u) : ℕ :=
  (PlanarHom.ExponentProductTables.representatives
    (sourceAlphabet A) (targetAlphabet A conj)
    (input.val.markedCount 1)).length

/-- The interpolation queries. -/
def queries (A : Matrix (Fin q) (Fin q) K)
    (conj : K →+* K) (input : MixedPlaneInput u) :
    List (MixedPlaneInput u) :=
  (List.range (queryCount A conj input)).map
    (fun i => parallelQuery input (i + 1))

/-- The recovery of the conjugate value from the query answers. -/
def recover (A : Matrix (Fin q) (Fin q) K)
    (conj : K →+* K)
    (input : MixedPlaneInput u) (answers : List K) : K :=
  recoverContext (sourceAlphabet A)
    (metadataFor (sourceAlphabet A) (targetAlphabet A conj)
      (input.val.markedCount 1), answers)

/-- The exact recovery theorem for the actual planar query list. The
number of queries is the computed representative count. -/
theorem recover_correct (A : Matrix (Fin q) (Fin q) K)
    (conj : K →+* K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (input : MixedPlaneInput u) :
    recover A conj input ((queries A conj input).map
      (plainValue A U w)) =
      conjugateValue A conj U w input := by
  let M := plainTables A
  let M' := conjugateTables A conj
  have hunchanged : ∀ l : Fin 2, l.val ≠ 1 → M' l = M l := by
    intro l hl
    simp [M', M, conjugateTables, plainTables, hl]
  have hzero : ∀ i j : Fin q, M ⟨1, by omega⟩ i j = 0 →
      M' ⟨1, by omega⟩ i j = 0 := by
    intro i j hz
    simpa [M', M, conjugateTables, plainTables, hz]
  have hcompat : PlanarHom.ProductCompatibility.Compatible
      (fun p : Fin q × Fin q => M ⟨1, by omega⟩ p.1 p.2)
      (fun p : Fin q × Fin q => M' ⟨1, by omega⟩ p.1 p.2) := by
    simpa [M, M', plainTables, conjugateTables,
      sourceAlphabet, targetAlphabet, Function.comp_def] using
      compatible_ringHom
        (fun p : Fin q × Fin q => A p.1 p.2) conj
  have hmain :=
    PlanarHom.PreparedRecoveryCorrectness.binary_preparation_recovery_correct
      input.val input.property.1 (⟨1, by omega⟩ : Fin 2)
      M M' U w hunchanged hzero hcompat
  change recoverContext (sourceAlphabet A)
      ((binaryPreparation (sourceAlphabet A) (targetAlphabet A conj)
        1 input.val).1,
        ((binaryPreparation (sourceAlphabet A) (targetAlphabet A conj)
          1 input.val).2.map (MixedCode.totalEvaluation M U w))) =
      input.val.evaluate input.property.1 M' U w at hmain
  change recoverContext (sourceAlphabet A)
      (metadataFor (sourceAlphabet A) (targetAlphabet A conj)
        (input.val.markedCount 1),
        ((List.range (queryCount A conj input)).map
          (fun i => parallelQuery input (i + 1))).map
            (plainValue A U w)) = _
  rw [List.map_map]
  simp only [Function.comp_def]
  have hanswers :
      (List.range (queryCount A conj input)).map
          (fun i => plainValue A U w (parallelQuery input (i + 1))) =
        (binaryPreparation (sourceAlphabet A) (targetAlphabet A conj)
          1 input.val).2.map (MixedCode.totalEvaluation M U w) := by
    unfold binaryPreparation PlanarHom.GraphInterpolationQueries.queries
    simp only [List.map_map]
    apply List.map_congr_left
    intro i _
    exact (MixedCode.totalEvaluation_valid M U w
      (input.val.parallelLabel 1 (i + 1))
      (input.property.parallelLabel 1 (i + 1)).1).symm
  rw [hanswers]
  exact hmain

end
end SymPlGH.ConjugateInterpolation

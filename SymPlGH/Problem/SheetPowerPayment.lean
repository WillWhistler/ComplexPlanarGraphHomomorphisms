module

public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch

/-!
# Interpolation of fixed distance probes

Positive parallel copies preserve the sum of distances.
One nontrivial rational base permits every target base in the
same exact field, including the zero-distance indicator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact

variable {K I : Type} [Field K] [CharZero K]

/-- For a positive rational base other than 1, the powers of the base at the distances have product
    maps to the same powers of any target. -/
theorem distancePower_hasProductMaps (distance : I → ℕ) (base : ℚ) (target : K)
    (positive : 0 < base) (active : base ≠ 1) :
    HasProductMaps (fun i => ((base ^ distance i : ℚ) : K)) (fun i => target ^ distance i) := by
  apply hasProductMaps_of_compatible
  intro left right _ _ _ equal
  have power (word : List I) :
      (word.map (fun i => ((base ^ distance i : ℚ) : K))).prod =
        ((base ^ (word.map distance).sum : ℚ) : K) := by
    induction word with
    | nil => simp
    | cons a word ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add, Rat.cast_mul]
  have deformed (word : List I) :
      (word.map (fun i => target ^ distance i)).prod =
        target ^ (word.map distance).sum := by
    induction word with
    | nil => simp
    | cons a word ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
  rw [power, power] at equal
  have distances := pow_right_injective₀ positive active (Rat.cast_injective (α := K) equal)
  rw [deformed, deformed, distances]

variable [Algebra ℚ K] {q b u dt dimension : ℕ}

/-- Change the base of a placed distance probe in a fixed exact field,
keeping the domains and all existing labels. -/
def appendDistancePowerStructuredFiniteQuery (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (probe : Fin b) (policy : Fin dt → Fin dt → Prop) (placed : ∀ x y, policy x y → B probe x y)
    (distance : Fin q → Fin q → ℕ) (base : ℚ) (target : K) (positive : 0 < base) (active : base ≠ 1)
    (read : ∀ i j, M probe i j = ((base ^ distance i j : ℚ) : K)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B policy) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g => totalEvaluation (appendOne M (fun i j => target ^ distance i j))
        (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g => totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  apply domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1) D B T policy _ probe placed
  · intro i j vanish
    rw [read] at vanish
    exact ((Rat.cast_ne_zero.mpr (pow_ne_zero _ positive.ne')) vanish).elim
  · simpa only [read] using distancePower_hasProductMaps (K := K)
      (fun x : Fin q × Fin q => distance x.1 x.2) base target positive active

end SymPlGH.SheetSelector

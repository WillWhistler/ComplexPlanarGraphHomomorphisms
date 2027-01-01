module

public import SymPlGH.Problem.Mixed.MixedCofacialFrame
public import SymPlGH.Problem.Binary.BinaryFrameFieldMap
public import SymPlGH.Problem.ExposedTernaryAdjacentDressing

/-!
# Extending the field of a mixed cofacial frame

A coefficient map preserves the numbered graph and its
cofacial drawing. Binary and ternary labels use the same
occurrence indices after the map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open SymPlGH.TwoSorted
open scoped Classical Matrix BigOperators

variable {C K L : Type} [Fintype C] [Field K] [Field L]

/-- The pinned value of a mixed code commutes with a ring homomorphism applied to all binary and
    ternary data. -/
theorem Code.pinnedValue_map {b t : ℕ}
    (g : Code) (valid : g.Valid b t) (f : K →+* L)
    (M : Fin b → Matrix C C K) (A : Fin t → (Fin 3 → C) → K)
    (pin : Bool ↪ Fin g.vertices) (x y : C) :
    g.pinnedValue (fun j => (M j).map f) (fun j => f ∘ A j) pin (pairPins x y) =
      f (g.pinnedValue M A pin (pairPins x y)) := by
  rw [g.pinnedValue_occurrences valid,g.pinnedValue_occurrences valid,map_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs
  · simp only [Matrix.map_apply,Function.comp_apply,map_mul,map_prod]
  · rw [map_zero]

/-- The actual cofacial graph still places the mapped value
in any roster containing the mapped labels. -/
theorem PlacedBinaryValue.mapField
    {neutral : Set (Matrix C C K)} {ternary : Set ((Fin 3 → C) → K)}
    {mappedNeutral : Set (Matrix C C L)} {mappedTernary : Set ((Fin 3 → C) → L)}
    {B : Matrix C C K} (placed : PlacedBinaryValue neutral ternary B)
    (f : K →+* L)
    (binary : ∀ A ∈ neutral, A.map f ∈ mappedNeutral)
    (ternaries : ∀ A ∈ ternary, f ∘ A ∈ mappedTernary) :
    PlacedBinaryValue mappedNeutral mappedTernary (B.map f) := by
  obtain ⟨b,t,M,A,hM,hA,g,pin,valid,D,scale,outer,read⟩ := placed
  refine ⟨b,t,fun j => (M j).map f,fun j => f ∘ A j,fun j => binary _ (hM j),
    fun j => ternaries _ (hA j),g,pin,valid,D,Units.map f.toMonoidHom scale,outer,?_⟩
  rw [read]
  ext x y
  change f ((scale : K) * g.pinnedValue M A pin (pairPins x y)) = _
  rw [map_mul]
  exact congrArg (f (scale : K) * ·) (g.pinnedValue_map valid f M A pin x y).symm

end SymPlGH.MixedTriangles

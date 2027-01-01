module

public import SymPlGH.Problem.Native.NativeRecordReferenceProjection

/-!
# The three original code factors on one occupied carrier

Each factor has its own fixed regular read. Their ordered tensor
uses the original three fine intervals. Both paid carrier placements
intertwine that same tensor in the coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TypedMarkedReferenceComparison

open SymPlGH CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {Source : Type*} {start stop : Source}
  {A B C : Source → NativeReferenceChart R emb}
  {a : ∀ s, Matrix (A s).Label (A s).Label ℂ}
  {b : ∀ s, Matrix (B s).Label (B s).Label ℂ}
  {c : ∀ s, Matrix (C s).Label (C s).Label ℂ}

/-- Bundling three comparisons preserves the original signed carrier. -/
@[simp] theorem threeCodeBundle_carrier
    (L : TypedMarkedReferenceComparison A A a start stop)
    (M : TypedMarkedReferenceComparison B B b start stop)
    (H : TypedMarkedReferenceComparison C C c start stop)
    (middle : M.carrier = L.carrier) (last : H.carrier = L.carrier) :
    (L.threeCodeBundle M H middle last).carrier = L.carrier := by
  unfold threeCodeBundle
  exact bundle_carrier _ _ _

variable (A₀ : ∀ s, NativeReferenceProjection (A s))
  (B₀ : ∀ s, NativeReferenceProjection (B s))
  (C₀ : ∀ s, NativeReferenceProjection (C s))

end SymPlGH.TwoSorted.TypedMarkedReferenceComparison

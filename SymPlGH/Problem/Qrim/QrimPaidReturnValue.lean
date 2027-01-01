module

public import SymPlGH.Problem.Qrim.QrimWireContraction
public import SymPlGH.Problem.Qrim.QrimPaidReturnBody

/-!
# Read both paid crossings of the actual clipped return

The row cuts occur left to right at crossing ports 3 and 1.
The contour may enter a crossing at either column port. Both
directions give the same symmetric Q entry, without moving a
boundary port or switching the original paid row label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.HomogeneousSourceOrientation SymPlGH.TypedPendant
open PlanarHom.FiniteLanguageAliases
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K] {l r count : ℕ}
local notation "Domain" => crossDomains l r
local notation "Colour" => Fin (l+r)

/-- The physical entry on the two old row cut points and two
contour-direction column pins. The old row endpoints are ordered
by the original edge, including when the edge is a loop. -/
def qrimReturnCrossingEntry (M : Fin count → Matrix Colour Colour K)
    (cross row column : Fin count) (tag : Fin 2) (h : ℕ) (incomingUpper : Bool)
    (a b : Domain tag) (i j : Domain (1-tag)) : K :=
  typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross row column h)
    nativeColourTag (qrimCrossingSort tag)
    ![(if incomingUpper then j else i).val,b.val,(if incomingUpper then i else j).val,a.val]

/-- The two paid instances on the actual P-cut order and either
actual transverse contour direction. The exterior stems use the
same normalised label adjoined at the original bank. -/
theorem qrimPaidReturnBody_atEntry (M : Fin count → Matrix Colour Colour K)
    (cross row column oldReturn : Fin count) (tag : Fin 2) (h : ℕ) (price width : K)
    (widthNonzero : width ≠ 0)
    (rowSymmetric : ∀ a b : Domain tag, M row a.val b.val = M row b.val a.val)
    (columnSymmetric : ∀ i j : Domain (1-tag), M column i.val j.val = M column j.val i.val)
    (paid : ∀ (a : Domain tag) (i : Domain (1-tag)) (b : Domain tag) (j : Domain (1-tag)),
      typedBoundaryGraphValue (qrimCrossingGraph h) (M ∘ qrimCrossingLabels cross row column h)
        nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
      price * M row a.val b.val * M column i.val j.val)
    (left :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M row a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      P * R = R)
    (right :
      let P : Matrix (Domain tag) (Domain tag) K := fun a b => M row a.val b.val / width
      let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
      R * P = R)
    (first second : Bool) (a b : Domain tag) (i j k z : Domain (1-tag)) :
    (∑ p : Domain tag, ∑ s : Domain tag, (M row a.val p.val / width) *
      (∑ u : Domain tag, ∑ v : Domain tag,
        qrimReturnCrossingEntry M cross row column tag h first p u i j *
        M oldReturn u.val v.val *
        qrimReturnCrossingEntry M cross row column tag h second v s k z) *
      (M row s.val b.val / width)) =
      (price * width)^2 * M oldReturn a.val b.val * M column i.val j.val * M column k.val z.val := by
  let P : Matrix (Domain tag) (Domain tag) K := fun a b => M row a.val b.val / width
  let R : Matrix (Domain tag) (Domain tag) K := fun a b => M oldReturn a.val b.val
  let Q : Matrix (Domain (1-tag)) (Domain (1-tag)) K := fun i j => M column i.val j.val
  let w (a b : Domain tag) (i j : Domain (1-tag)) : K := price * ((width • P) a b) * Q i j
  have raw (a b : Domain tag) : (width • P) a b = M row a.val b.val := by
    change width * (M row a.val b.val / width) = M row a.val b.val
    rw [mul_comm,div_mul_cancel₀ _ widthNonzero]
  have read (upper : Bool) (a b : Domain tag) (i j : Domain (1-tag)) :
      qrimReturnCrossingEntry M cross row column tag h upper a b i j = w a b i j := by
    dsimp only [w,Q]
    rw [raw, rowSymmetric a b]
    cases upper
    · exact paid b i a j
    · rw [columnSymmetric i j]
      exact paid b j a i
  simp only [read]
  exact qrimReturn_withPaidStems P R Q w price width left right (fun _ _ _ _ => rfl) a b i j k z

end SymPlGH.TwoSorted

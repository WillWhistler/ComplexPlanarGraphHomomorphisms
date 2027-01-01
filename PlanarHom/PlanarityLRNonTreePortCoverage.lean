module

public import PlanarHom.PlanarityLRNonTreeCircleDrawing

/-!
# Coverage of the LR contour ports

Every non-tree port in a computed component contour is one endpoint
of exactly one retained occurrence. This identifies the circle drawing's
port vertices with the physical occurrence darts.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRConstraints

noncomputable section

private theorem dart_eq_or_reverse_of_first_eq
    {E : Type} (a b : Dart E) (h : a.1 = b.1) :
    a = b ∨ a = reversePerm E b := by
  rcases a with ⟨e, s⟩
  rcases b with ⟨f, t⟩
  cases h
  cases s <;> cases t <;> simp [reversePerm]

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

/-- A contour port is the outgoing or incoming endpoint of its own
non-tree occurrence in the computed component. -/
theorem nonTreePort_covered
    (p : NonTreePort g hg base) :
    ∃ e : NonTreeOccurrence g hg base,
      p = (nonTreeMatching g hg base).src e ∨
        p = (nonTreeMatching g hg base).dst e := by
  let a := p.val
  let t := typedOutward g a.1
  have hindex : a.1 = t.1 := by
    simp [a, t, typedOutward_index]
  rcases dart_eq_or_reverse_of_first_eq a t hindex with ha | ha
  · have hmem : t ∈ componentPortWord g hg (decideAligned g).2 base := by
      rw [← ha]
      exact p.property
    let e : NonTreeOccurrence g hg base := ⟨a.1, hmem⟩
    refine ⟨e, Or.inl ?_⟩
    apply Subtype.ext
    exact ha
  · have hmem : t ∈ componentPortWord g hg (decideAligned g).2 base := by
      have h := componentPortWord_reverse_mem g hg (decideAligned g).2 base p.property
      rw [show p.val = reversePerm _ t from ha] at h
      simpa [reversePerm] using h
    let e : NonTreeOccurrence g hg base := ⟨a.1, hmem⟩
    refine ⟨e, Or.inr ?_⟩
    apply Subtype.ext
    exact ha


/-- A physical non-tree port belongs to just one edge occurrence. -/
theorem nonTreePort_occurrence_unique
    (p : NonTreePort g hg base)
    (e f : NonTreeOccurrence g hg base)
    (he : p = (nonTreeMatching g hg base).src e ∨
      p = (nonTreeMatching g hg base).dst e)
    (hf : p = (nonTreeMatching g hg base).src f ∨
      p = (nonTreeMatching g hg base).dst f) : e = f := by
  have heidx : p.val.1 = e.val := by
    rcases he with h | h <;> rw [h] <;>
      simp [nonTreeMatching, typedOutward_index, reversePerm]
  have hfidx : p.val.1 = f.val := by
    rcases hf with h | h <;> rw [h] <;>
      simp [nonTreeMatching, typedOutward_index, reversePerm]
  exact Subtype.ext (heidx.symm.trans hfidx)

end
end PlanarHom.PlanarityLRRealization

module

public import PlanarHom.PlanarityLRNonTreePortCoverage

/-!
# Physical addresses of computed LR contour ports

Each selected non-tree occurrence has two distinct contour ports, and
those pairs exhaust the component's contour port set. The equivalence
keeps loops as ordinary two-dart occurrences.
-/

@[expose] public section

namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn

noncomputable section

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
  (base : Dart (Fin g.edges.length))

def nonTreePortAddress :
    NonTreeOccurrence g hg base × Bool → NonTreePort g hg base
  | (e, true) => (nonTreeMatching g hg base).src e
  | (e, false) => (nonTreeMatching g hg base).dst e

theorem nonTreePortAddress_injective :
    Function.Injective (nonTreePortAddress g hg base) := by
  rintro ⟨e, s⟩ ⟨f, t⟩ h
  have hindex := congrArg (fun p : NonTreePort g hg base => p.val.1) h
  have he : e = f := by
    apply Subtype.ext
    cases s <;> cases t <;>
      simpa [nonTreePortAddress, nonTreeMatching,
        typedOutward_index, reversePerm] using hindex
  subst f
  cases s <;> cases t
  · rfl
  · have hbad : (nonTreeMatching g hg base).dst e =
        (nonTreeMatching g hg base).src e := h
    exact ((nonTreeMatching_nonloop g hg base e) hbad.symm).elim
  · have hbad : (nonTreeMatching g hg base).src e =
        (nonTreeMatching g hg base).dst e := h
    exact ((nonTreeMatching_nonloop g hg base e) hbad).elim
  · rfl

theorem nonTreePortAddress_surjective :
    Function.Surjective (nonTreePortAddress g hg base) := by
  intro p
  obtain ⟨e, he | he⟩ := nonTreePort_covered g hg base p
  · exact ⟨(e, true), he.symm⟩
  · exact ⟨(e, false), he.symm⟩

noncomputable def nonTreePortEquiv :
    NonTreeOccurrence g hg base × Bool ≃ NonTreePort g hg base :=
  Equiv.ofBijective (nonTreePortAddress g hg base)
    ⟨nonTreePortAddress_injective g hg base,
      nonTreePortAddress_surjective g hg base⟩


theorem nonTreePort_card :
    Fintype.card (NonTreePort g hg base) =
      2 * Fintype.card (NonTreeOccurrence g hg base) := by
  classical
  rw [← Fintype.card_congr (nonTreePortEquiv g hg base)]
  simp [Fintype.card_prod, mul_comm]

end
end PlanarHom.PlanarityLRRealization

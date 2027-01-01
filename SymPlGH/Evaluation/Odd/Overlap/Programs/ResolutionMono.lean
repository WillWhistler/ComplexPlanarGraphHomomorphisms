module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Skeleton

/-!
# Resolutions in a larger collection

Lemma 12.7: a resolution of a site in an actual collection is a
resolution in every actual collection containing it, since only its transported COPY tensor is
asked to be actual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- **A resolution stays a resolution in a larger collection.** -/
theorem IsResolution.mono {C D : ActualCollection L S conj}
    (hCD : ∀ X Y, C.actual X Y ⊆ D.actual X Y) {t : Fin S.types} {m : ℕ}
    {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) : IsResolution D t m r where
  ne_zero := hr.ne_zero
  idem := hr.idem
  orth := hr.orth
  sum := hr.sum
  selfAdj := hr.selfAdj
  even := hr.even
  spider := by
    obtain ⟨c, hc, h⟩ := hr.spider
    exact ⟨c, hc, hCD _ _ h⟩

end SymPlGH.Evaluation.Odd.Overlap

module

public import SymPlGH.Even.Direct.Seed.SeedInput

/-!
# The seed value against the fielded value of the input

Lemmas 14.3 and 14.21: a colour per
vertex of the seed is a colouring of the sites of the input (`seedSiteEquiv`), and the dart values
of the black darts are, edge by edge, `q⁻¹ H_(xy)` on the edges of `E_+` and `e · H_(xy)` on the
edges of `E_-` (`computedPublicNegativeEdge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The vertices of the seed are the sites of the input. -/
def seedSiteEquiv (x : Input D) : Fin (seedSites x).length ≃ PublicExteriorSite (seedGraph x) :=
  List.Nodup.getEquivOfForallMemList (seedSites x) (seedSites_nodup x) (mem_seedSites x)

/-- The seed plan has one vertex per site. -/
theorem seedPlanOf_verts_length (x : Input D) (well : (board D x).WellFormed) (nm : ℕ → ℕ → ℕ)
    (state : PublicExteriorSite (seedGraph x) → ℕ) :
    (seedPlanOf x well nm state).verts.length = (seedSites x).length := by
  simp [seedPlanOf]

end SymPlGH.Record.Direct

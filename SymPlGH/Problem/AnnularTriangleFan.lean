module

public import SymPlGH.Problem.AnnularFanHost
public import SymPlGH.Problem.AnnularFanValue
public import SymPlGH.Problem.Mixed.MixedTriangleNumbering
public import SymPlGH.Problem.SignedStarGraph

/-!
# The annular fan of one placed ternary occurrence

The ordered incidence spokes draw the central coupon. Only
its three variable vertices are coloured. The spoke centre
is private to the planarity witness, and contributes no factor
or sum to the pinned value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom PlanarHom.MultiGraph
open PlanarHom.Boolean (Cube)
open SymPlGH.MixedTriangles SymPlGH.TwoSorted
open scoped Classical

variable {d b t : ℕ}

/-- The legs of the triangle fan. -/
def triangleFanLegs : Fin 1 → Fin 3 → Fin 3 ⊕ Site 3 d :=
  fun _ => Sum.inl

private def spokeEquiv : Fin 3 ≃ Fin 1 × Fin 3 where
  toFun j := (0, j)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv x := Prod.ext (Fin.eq_zero x.1).symm rfl

private def incidenceEquiv (d : ℕ) :
    IncidenceEquiv (withHost ternaryIncidenceStar d)
      (incidenceGraph (graph 3 d).src (graph 3 d).dst (triangleFanLegs (d := d))) := by
  let vertices : Fin 3 ⊕ (Fin 1 ⊕ Site 3 d) ≃ (Fin 3 ⊕ Site 3 d) ⊕ Fin 1 :=
    ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm
  let edges : Fin 3 ⊕ Edge 3 d ≃ Edge 3 d ⊕ (Fin 1 × Fin 3) :=
    (Equiv.sumComm _ _).trans ((Equiv.refl _).sumCongr spokeEquiv)
  refine ⟨vertices, edges, ?_, ?_⟩
  · rintro (i | e)
    · rfl
    · change Sum.inl ((graph 3 d).src e) = vertices (includeOutside ((graph 3 d).src e))
      cases (graph 3 d).src e <;> rfl
  · rintro (i | e)
    · rfl
    · change Sum.inl ((graph 3 d).dst e) = vertices (includeOutside ((graph 3 d).dst e))
      cases (graph 3 d).dst e <;> rfl

end SymPlGH.IsingProbes.AnnularFan

module

public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Core.OrdinaryConjugateNormSUnits

/-!
# A fixed S-unit group for closed graph values

The finite palette controls the possible denominators. A group
bound for the conjugate norm products then controls all other
valuations of the nonzero closed values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom SymPlGH IsDedekindDomain
open scoped Classical NumberField

variable {C K : Type} [Fintype C] [Field K]

/-- A ring map of the closed value lies in any subring containing
the mapped edge entries. Each edge occurrence is read exactly once. -/
theorem labelledPlaneGraphValue_map_mem_subring {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph V E) (W : E → Matrix C C K) (φ : K →+* K) (R : Subring K)
    (coefficients : ∀ e i j, φ (W e i j) ∈ R) :
    φ (labelledPlaneGraphValue G W) ∈ R := by
  unfold labelledPlaneGraphValue GHStatement.labelledMultigraphValue
  rw [map_sum]
  apply R.sum_mem
  intro x _
  rw [map_prod]
  exact R.prod_mem fun e _ => coefficients e _ _

variable [NumberField K]

/-- Closed plane graph values and their conjugates are integral at
every place outside a finite set determined by the palette. -/
theorem exists_planeGraph_integralPlaces (tables : Set (Matrix C C K))
    (finite : tables.Finite) (conjugate : K →+* K) :
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E)
        (W : E → Matrix C C K), (∀ e, W e ∈ tables) → ∀ v ∉ S,
          v.valuation K (labelledPlaneGraphValue G W) ≤ 1 ∧
          v.valuation K (conjugate (labelledPlaneGraphValue G W)) ≤ 1 := by
  let entries := ⋃ A ∈ tables, Set.range (fun p : C × C => A p.1 p.2)
  let both := entries ∪ conjugate '' entries
  have hentries : entries.Finite := finite.biUnion (fun _ _ => Set.finite_range _)
  have hboth : both.Finite := hentries.union (hentries.image conjugate)
  let S := ⋃ a ∈ both, HeightOneSpectrum.Support (𝓞 K) a
  refine ⟨S,hboth.biUnion (fun a _ => HeightOneSpectrum.Support.finite (𝓞 K) a),?_⟩
  intro V E _ _ G W labels v hv
  have integral {x : K} (hx : x ∈ both) : x ∈ (v.valuation K).integer :=
    ((v.valuation K).mem_integer_iff x).mpr
      (le_of_not_gt fun h => hv (Set.mem_biUnion hx h))
  have entry (e : E) (i j : C) : W e i j ∈ entries :=
    Set.mem_biUnion (labels e) ⟨(i,j),rfl⟩
  constructor
  · exact labelledPlaneGraphValue_map_mem_subring G W (RingHom.id K) _
      (fun e i j => integral (Or.inl (entry e i j)))
  · exact labelledPlaneGraphValue_map_mem_subring G W conjugate _
      (fun e i j => integral (Or.inr ⟨_,entry e i j,rfl⟩))

/-- The closed graph values read by the ordinary graph palette. -/
def closedPlaneGraphValues (tables : Set (Matrix C C K)) : Set K :=
  {z | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph V E),
    G.Planar ∧ ∃ W : E → Matrix C C K, (∀ e, W e ∈ tables) ∧
      z = labelledPlaneGraphValue G W}

/-- A finite multiplicative norm bound gives a group bound on all
closed plane graph values in the same field. -/
theorem exists_closedPlaneGraphValueGroup_of_normProducts
    (tables : Set (Matrix C C K)) (finite : tables.Finite) (conjugate : K →+* K)
    (group : Subgroup Kˣ) (fg : group.FG)
    (bounded : ∀ u : Kˣ, (u : K) ∈ closedPlaneGraphValues tables →
      u * Units.map conjugate.toMonoidHom u ∈ group) :
    ∃ H : Subgroup Kˣ, H.FG ∧ closedPlaneGraphValues tables ⊆ unitValuesWithZero H := by
  obtain ⟨original,finiteOriginal,integral⟩ :=
    exists_planeGraph_integralPlaces tables finite conjugate
  obtain ⟨S,_,_,fgS,mem⟩ := UnitEquation.exists_finite_sUnitGroup_of_conjugateProducts
    K conjugate (closedPlaneGraphValues tables) original finiteOriginal
    (by
      rintro _ ⟨V,E,_,_,G,_,W,labels,rfl⟩ v hv
      exact integral V E G W labels v hv) group fg bounded
  refine ⟨S.unit K,fgS,?_⟩
  intro z hz
  by_cases zero : z = 0
  · exact Or.inl zero
  · let u := Units.mk0 z zero
    exact Or.inr ⟨u,mem u hz,rfl⟩

/-- For a finite conjugation-closed palette the norm-product bound
implies finite raw type at every ordered boundary. -/
theorem finite_orderedBoundaryGraphRays_of_closedNormProducts
    (tables : Set (Matrix C C K)) (finite : tables.Finite)
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (compatible : ∀ x, embed (conjugate x) = star (embed x))
    (closed : ∀ A ∈ tables, A.map conjugate ∈ tables)
    (group : Subgroup Kˣ) (fg : group.FG)
    (bounded : ∀ u : Kˣ, (u : K) ∈ closedPlaneGraphValues tables →
      u * Units.map conjugate.toMonoidHom u ∈ group) (n : ℕ) :
    (projectiveRay K '' orderedBoundaryGraphValues tables n).Finite := by
  obtain ⟨H,hfg,values⟩ :=
    exists_closedPlaneGraphValueGroup_of_normProducts tables finite conjugate group fg bounded
  exact finite_orderedBoundaryGraphRays_of_closedGroup tables embed conjugate compatible closed
    H hfg (fun V E _ _ G plane W labels => values ⟨V,E,_,_,G,plane,W,labels,rfl⟩) n

end SymPlGH

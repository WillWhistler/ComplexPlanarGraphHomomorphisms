module

public import SymPlGH.Problem.Marked.MarkedOperatorCoefficientExtension
public import SymPlGH.Problem.Native.NativeRegularBundleProjection
public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead

/-!
# One exact extension for a placed reference cut

The extension keeps the same physical graph and ordered ports
of the cut and of a paid operator. Only its field table is
mapped, with the normalized chart and regular projection fixed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {E : ExactFieldPresentation} (lift : P.field.K →+* E.K)
  (keep : ∀ a, E.complexEmbedding (lift a) = emb a)

include keep in
theorem map_embeddedTable {I J : Type*} (F : Matrix I J P.field.K) :
    (F.map lift).map E.complexEmbedding = F.map emb := by
  ext i j
  exact keep (F i j)

namespace NativePacketCut

variable {m n : ℕ} {u : Fin m → Bool} {v : Fin n → Bool}
  {p : Fin m → R.PortCurrent} {q : Fin n → R.PortCurrent}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (A : NativePacketCut R emb u p X) (B : NativePacketCut R emb v q Y)

/-- The projector keeps its original marked graph at the fixed
larger field and the occupied chart is unchanged. -/
def coefficientExtend :
    NativePacketCut (R.coefficientExtend lift) E.complexEmbedding u p X where
  chart := A.chart
  isometry := A.isometry
  gauge := A.gauge
  projector := A.projector.coefficientExtend lift
  projectorScale := Units.map lift.toMonoidHom A.projectorScale
  projectorRead := by
    change (A.projector.coefficientExtend lift).table.map E.complexEmbedding =
      E.complexEmbedding (lift (A.projectorScale : P.field.K)) • (A.chart * A.chartᴴ)
    rw [MarkedRectangularOperator.table_coefficientExtend,map_embeddedTable lift keep,keep]
    exact A.projectorRead

namespace PaidMap

variable {A B} {f : Matrix Y X ℂ}

/-- The original paid operation maps into the same two occupied
charts. The literal placement and its payment are both retained. -/
def coefficientExtend (F : A.PaidMap B f) :
    (A.coefficientExtend lift keep).PaidMap (B.coefficientExtend lift keep) f where
  placed := F.placed.coefficientExtend lift
  scale := Units.map lift.toMonoidHom F.scale
  read := by
    change (F.placed.coefficientExtend lift).table.map E.complexEmbedding =
      (E.complexEmbedding (lift (F.scale : P.field.K)) * ((B.gauge / A.gauge : ℂˣ) : ℂ)) •
        (B.chart * f * A.chartᴴ)
    rw [MarkedRectangularOperator.table_coefficientExtend,map_embeddedTable lift keep,keep]
    exact F.read

end PaidMap
end NativePacketCut

namespace NativeReferenceChart

/-- The entire fixed reference uses its original ordered port
and logical coordinate types in the enlarged field. -/
def coefficientExtend (A : NativeReferenceChart R emb) :
    NativeReferenceChart (R.coefficientExtend lift) E.complexEmbedding :=
  ⟨A.width,A.shore,A.currents,A.Label,A.finite,A.discrete,A.cut.coefficientExtend lift keep⟩

end NativeReferenceChart

namespace NativeReferenceProjection

variable {A : NativeReferenceChart R emb}

/-- The one linear read of the regular projection uses the
embedded original table at the same occupied chart. -/
def coefficientExtend (O : NativeReferenceProjection A) :
    NativeReferenceProjection (A.coefficientExtend lift keep) where
  operator := O.operator
  projection := O.projection
  table := O.table.map lift
  read := by
    change (O.table.map lift).map E.complexEmbedding = A.cut.linearTable A.cut O.operator
    rw [map_embeddedTable lift keep]
    exact O.read

end NativeReferenceProjection

namespace ResidueBoundaryGadget

variable {n : ℕ} {w : Fin n → Bool}

/-- Every marked test in the larger field is the embedding of
an original marked test, so its finite ray bound is preserved. -/
theorem finite_rays_coefficientExtend (finite : (rays R w).Finite) :
    (rays (R.coefficientExtend lift) w).Finite := by
  let values : Set ((Fin n → Fin l ⊕ Fin r) → P.field.K) :=
    {f | ∃ G : ResidueBoundaryGadget R w, G.tensor ≠ 0 ∧ G.tensor = f}
  have valuesFinite : (projectiveRay P.field.K '' values).Finite := finite.subset (by
    rintro f ⟨g,⟨G,live,equal⟩,rfl⟩
    exact ⟨G,live,congrArg (projectiveRay P.field.K) equal⟩)
  apply (finite_projectiveRays_coefficientMap lift values valuesFinite).subset
  rintro line ⟨H,live,read⟩
  obtain ⟨G,rfl⟩ := coefficientExtend_surjective lift H
  have oldLive : G.tensor ≠ 0 := by
    intro zero
    apply live
    funext pins
    rw [coefficientExtend_tensor,show G.tensor pins = 0 from congrFun zero pins,map_zero]
    rfl
  have retained : (G.coefficientExtend lift).tensor = lift ∘ G.tensor := funext (G.coefficientExtend_tensor lift)
  exact ⟨lift ∘ G.tensor,⟨G.tensor,⟨G,oldLive,rfl⟩,rfl⟩,
    (congrArg (projectiveRay E.K) retained).symm.trans read⟩

end ResidueBoundaryGadget
end SymPlGH.TwoSorted

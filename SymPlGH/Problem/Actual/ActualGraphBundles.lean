module

public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import SymPlGH.Problem.BoundaryRibbon
public import PlanarHom.PlanarGadgetInsertion
public import PlanarHom.PlaneDrawingMap

/-!
# Substituting parallel bundles in actual binary graph values

Each label may be replaced by a scaled pointwise power of
a permitted label. The replacement uses distinct occurrences along
a ribbon, preserves the terminals, and multiplies by the product
of the given label factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal unitInterval
open scoped Classical Matrix

private def stripShear : C(Plane,Plane) where
  toFun p := (p.1,p.2 + p.1 * (1-p.1))
  continuous_toFun := by fun_prop

private theorem stripShear_injective : Function.Injective stripShear := by
  intro p q eq
  have horizontal := congrArg Prod.fst eq
  change p.1 = q.1 at horizontal
  have height : p.2 + p.1 * (1-p.1) = q.2 + q.1 * (1-q.1) := congrArg Prod.snd eq
  rw [horizontal] at height
  exact Prod.ext horizontal (add_right_cancel height)

private def replicatedTwoTerminal {V E : Type} (G : TwoTerminal V E)
    (count : E → ℕ) : TwoTerminal V (Σ e, Fin (count e)) :=
  G.replicateOccurrences count

private theorem binary_replica_planar {V E : Type} [Fintype V] [Fintype E]
    {G : TwoTerminal V E} (plane : PlanarEdgeGadget G) (count : E → ℕ) :
    PlanarEdgeGadget (replicatedTwoTerminal G count) := by
  obtain ⟨S⟩ := plane.exists_stripDrawing
  let D := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing S.toPlaneDrawing
    stripShear stripShear_injective
  have points (v : Bool ⊕ V) : 0 ≤ (D.point v).2 := by
    change 0 ≤ (S.point v).2.val + (S.point v).1.val * (1-(S.point v).1.val)
    exact add_nonneg (S.point v).2.property.1
      (mul_nonneg (S.point v).1.property.1 (sub_nonneg.mpr (S.point v).1.property.2))
  have inside (e : E) (t : I) (ht : Inside t) : 0 < (D.curve e t).2 := by
    change 0 < (S.curve e t).2.val + (S.curve e t).1.val * (1-(S.curve e t).1.val)
    have h := S.curve_inside e t ht
    exact add_pos_of_nonneg_of_pos (S.curve e t).2.property.1
      (mul_pos h.1 (sub_pos.mpr h.2))
  obtain ⟨out,same,curves⟩ := D.exists_replicateDrawing_upperHalfPlane points inside count
  have axis (b : Bool) : (out.point (.inl b)).2 = 0 := by
    rw [same]
    change (S.point (.inl b)).2.val + (S.point (.inl b)).1.val *
      (1-(S.point (.inl b)).1.val) = 0
    cases b
    · rw [S.left]
      norm_num
    · rw [S.right]
      norm_num
  refine ⟨out,out.outerCofacial_of_upperHalfPlane ?_ (.inl false) (.inl true)
    (axis false) (axis true)⟩
  have nonnegative (v : Bool ⊕ V) : 0 ≤ (out.point v).2 := by
    rw [same]
    exact points v
  intro p hp
  rcases hp with ⟨v,rfl⟩ | he
  · exact nonnegative v
  simp only [Set.mem_iUnion, Set.mem_range] at he
  obtain ⟨e,t,rfl⟩ := he
  rcases eq_or_ne t 0 with rfl | h0
  · rw [out.curve_zero]
    exact nonnegative _
  rcases eq_or_ne t 1 with rfl | h1
  · rw [out.curve_one]
    exact nonnegative _
  exact (curves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1)).le

private theorem coloredSignature_replicated {V E C K : Type}
    [Fintype V] [Fintype E] [Fintype C] [CommSemiring K]
    (G : TwoTerminal V E) (count : E → ℕ) (W : E → Matrix C C K) (i j : C) :
    coloredSignature (replicatedTwoTerminal G count) (fun e => W e.1) (fun _ => 1) i j =
      coloredSignature G (fun e => Matrix.of fun x y => W e x y ^ count e) (fun _ => 1) i j := by
  simp only [coloredSignature, replicatedTwoTerminal, replicateOccurrences, Fintype.prod_sigma,
    Matrix.of_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Every edge occurrence can use its own number of parallel copies. -/
theorem PlanarBinaryGraphValue.of_pointwisePowerLabels {C K : Type} [Fintype C] [Field K]
    {tables extended : Set (Matrix C C K)} {A : Matrix C C K}
    (value : PlanarBinaryGraphValue extended A)
    (labels : ∀ W ∈ extended, ∃ Z ∈ tables, ∃ n : ℕ, ∃ c : Kˣ,
      W = (c : K) • (Matrix.of fun i j => Z i j ^ n)) :
    PlanarBinaryGraphValue tables A := by
  obtain ⟨V,E,_,_,G,plane,W,mem,α,rfl⟩ := value
  choose Z hZ count scalar eq using fun e => labels (W e) (mem e)
  refine ⟨V,(Σ e, Fin (count e)),inferInstance,inferInstance,replicatedTwoTerminal G count,
    binary_replica_planar plane count,fun e => Z e.1,fun e => hZ e.1,α * ∏ e, scalar e,?_⟩
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,coloredSignature_replicated]
  have prodFactor : (↑(∏ e, scalar e) : K) = ∏ e, (scalar e : K) :=
    map_prod (Units.coeHom K) _ _
  simp only [Units.val_mul,prodFactor,smul_eq_mul,mul_assoc]
  apply congrArg (fun v : K => (α : K) * v)
  simp only [coloredSignature,Finset.prod_const_one,one_mul,eq,Matrix.smul_apply,
    smul_eq_mul,Matrix.of_apply,Finset.prod_mul_distrib,Finset.mul_sum]

end SymPlGH

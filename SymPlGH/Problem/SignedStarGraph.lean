module

public import SymPlGH.Problem.Local.LocalPeriodRawType
public import PlanarHom.FisherMonotonePath
public import SymPlGH.Problem.AdjacentPairGraph

/-!
# The three-arm star with ordered shore ports

The three left leaves lie on the boundary and the right centre lies
strictly above it. Each arm may be replaced by a finite parallel
bundle. The centre receives exactly the sum of the three bundle sizes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.MultiGraph
open PlanarHom.Fisher (straightCurve straightCurve_zero straightCurve_one)
open unitInterval

abbrev signedStarFrameCode : GraphCode := ⟨3, 1, [(0, 0), (1, 0), (2, 0)]⟩

theorem signedStarFrame_valid : signedStarFrameCode.Valid := by
  intro e
  fin_cases e <;> decide

theorem SignedStarGraph.frame_left (e : Fin signedStarFrameCode.edges.length) :
    (signedStarFrameCode.edges.get e).1 = e.val := by
  fin_cases e <;> rfl
open SignedStarGraph

theorem SignedStarGraph.frame_right (e : Fin signedStarFrameCode.edges.length) :
    (signedStarFrameCode.edges.get e).2 = 0 := by
  fin_cases e <;> rfl

def starPoint : Fin 3 ⊕ Fin 1 → PlanarHom.MultiGraph.Plane
  | .inl i => ((i.val : ℝ), 0)
  | .inr _ => (0, 1)

def starCurve (e : Fin 3) : C(I, PlanarHom.MultiGraph.Plane) :=
  straightCurve (starPoint (.inl e)) (starPoint (.inr 0))

theorem starCurve_height (e : Fin 3) (t : I) : (starCurve e t).2 = (t : ℝ) := by
  simp [starCurve, straightCurve, starPoint]

theorem starCurve_horizontal (e : Fin 3) (t : I) :
    (starCurve e t).1 = (1 - (t : ℝ)) * e.val := by
  simp [starCurve, straightCurve, starPoint]

def signedStarFrameDrawing : PlaneDrawing
    (toPlanarHomGraph (signedStarFrameCode.toGraph signedStarFrame_valid)) where
  point := starPoint
  point_injective := by
    intro v w h
    rcases v with a | a <;> rcases w with b | b
    · apply congrArg Sum.inl
      apply Fin.ext
      have h' := congrArg Prod.fst h
      change (a.val : ℝ) = (b.val : ℝ) at h'
      exact_mod_cast h'
    · have h' := congrArg Prod.snd h
      norm_num [starPoint] at h'
    · have h' := congrArg Prod.snd h
      norm_num [starPoint] at h'
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  curve := starCurve
  curve_zero := by
    intro e
    unfold starCurve
    rw [straightCurve_zero]
    congr 2
    exact Fin.ext (frame_left e).symm
  curve_one := by
    intro e
    unfold starCurve
    rw [straightCurve_one]
    congr 2
    exact Fin.ext (frame_right e).symm
  interior_injective := by
    intro e f s t hs _ h
    have y := congrArg Prod.snd h
    simp only [starCurve_height] at y
    have same : s = t := Subtype.ext y
    subst t
    have x := congrArg Prod.fst h
    simp only [starCurve_horizontal] at x
    have pos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs.2
    have h' := mul_left_cancel₀ pos.ne' x
    exact ⟨Fin.ext (by exact_mod_cast h'), rfl⟩
  interior_avoids := by
    intro e t ht v overlap
    have y := congrArg Prod.snd overlap
    rw [starCurve_height] at y
    cases v <;> simp only [starPoint] at y
    · exact ht.1.ne' y
    · exact ht.2.ne y

abbrev signedStarFrame : PlaneInput :=
  ⟨signedStarFrameCode, signedStarFrame_valid,
    fromPlanarHomGraph_isPlane ⟨signedStarFrameDrawing⟩⟩

def framePort : Fin 3 ↪ Fin signedStarFrame.val.leftVertices ⊕ Fin signedStarFrame.val.rightVertices :=
  ⟨Sum.inl, Sum.inl_injective⟩

private theorem signedStarFrame_ordered : signedStarFrame.HasOrderedBoundary framePort := by
  refine ⟨signedStarFrameDrawing, ?_, ?_, fun _ => rfl, ?_⟩
  · rintro (i | i) <;> simp [signedStarFrameDrawing, starPoint]
  · intro e t ht
    exact (starCurve_height e t).symm ▸ ht.1
  · intro i j h
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast h

/-- The three ordered incidence spokes of an atomic ternary occurrence. -/
def ternaryIncidenceStar : PlanarHom.MultiGraph (Fin 3 ⊕ Fin 1) (Fin 3) where
  src := Sum.inl
  dst := fun _ => Sum.inr 0

/-- Put the supplied number of physical edge occurrences on each arm. -/
def signedStarPlane (copies : Fin 3 → ℕ) : PlaneInput :=
  signedStarFrame.replicateEdgeOccurrences copies

/-- The three left leaves in their geometric boundary order. -/
def signedStarPort (copies : Fin 3 → ℕ) :
    Fin 3 ↪ Fin (signedStarPlane copies).val.leftVertices ⊕ Fin (signedStarPlane copies).val.rightVertices :=
  framePort

/-- The signed star has ordered boundary ports. -/
theorem signedStarPlane_ordered (copies : Fin 3 → ℕ) :
    (signedStarPlane copies).HasOrderedBoundary (signedStarPort copies) :=
  signedStarFrame_ordered.replicateEdgeOccurrences signedStarFrame copies

/-- The right centre sees each occurrence from all three bundles. -/
theorem signedStarPlane_centreDegree (copies : Fin 3 → ℕ) (v : Fin 1) :
    (signedStarPlane copies).val.rightDegree v = ∑ e, copies e := by
  change (signedStarFrameCode.replicateEdgeOccurrences copies).rightDegree v = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences signedStarFrameCode copies v]
  have all : Finset.univ.filter (fun e : Fin 3 => (signedStarFrameCode.edges.get e).2 = v.val) =
      Finset.univ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true ((frame_right e).trans (Fin.val_eq_zero_iff.mpr (Fin.eq_zero v)).symm) trivial
  change ∑ e ∈ Finset.univ.filter (fun e : Fin 3 => (signedStarFrameCode.edges.get e).2 = v.val),
    copies e = _
  rw [all]

/-- A bundled star with empty internal marks is an actual residue
gadget if its centre degree is divisible by the right modulus. -/
def signedStarResidueGadget {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (copies : Fin 3 → ℕ) (neutral : R.rightOrder ∣ ∑ i, copies i) :
    ResidueBoundaryGadget R (fun _ : Fin 3 => false) where
  input := noFieldsInput P (signedStarPlane copies)
  ports := signedStarPort copies
  typed := fun _ => rfl
  ordered := signedStarPlane_ordered copies
  legal := by
    constructor
    · intro v inner
      exact (inner ⟨v, rfl⟩).elim
    · intro v _
      change Fin 1 at v
      change 0 % R.rightOrder = (signedStarPlane copies).val.rightDegree v % R.rightOrder
      rw [signedStarPlane_centreDegree copies v, Nat.zero_mod, Nat.mod_eq_zero_of_dvd neutral]

private theorem signedStar_pinnedValue {l r : ℕ} (P : Presentation l r)
    (copies : Fin 3 → ℕ) (colour : Fin 3 → Fin l) :
    (noFieldsInput P (signedStarPlane copies)).pinnedValue (fun i => some (colour i)) (fun _ => none) =
      ∑ j : Fin r, ∏ i : Fin 3, P.block (colour i) j ^ copies i := by
  classical
  let g := signedStarPlane copies
  let h := Classical.choose g.property
  let pin (i : Fin 3) (a : Fin l) : P.field.K := if a = colour i then 1 else 0
  have replace : (noFieldsInput P g).pinnedValue (fun i => some (colour i)) (fun _ => none) =
      weightedEdgeTableValue g.val h (fun _ => P.block) pin (fun _ _ => 1) := by
    exact noFieldsInput_pinnedValue_eq_weightedEdgeTableValue P g (fun i => some (colour i)) (fun _ => none)
  have replication : weightedEdgeTableValue g.val h (fun _ => P.block) pin (fun _ _ => 1) =
      weightedEdgeTableValue signedStarFrameCode signedStarFrame_valid
        (fun i x y => P.block x y ^ copies i) pin (fun _ _ => 1) :=
    weightedEdgeTableValue_replicateEdgeOccurrences signedStarFrame (fun e => copies e) P.block pin (fun _ _ => 1)
  rw [replace, replication]
  let value (a : Fin 3 → Fin l) (b : Fin 1 → Fin r) :=
    ∏ i : Fin 3, P.block (a i) (b 0) ^ copies i
  have readEdge (a : Fin 3 → Fin l) (b : Fin 1 → Fin r) :
      (∏ e : Fin signedStarFrameCode.edges.length,
        P.block (a ⟨(signedStarFrameCode.edges.get e).1, (signedStarFrame_valid e).1⟩)
          (b ⟨(signedStarFrameCode.edges.get e).2, (signedStarFrame_valid e).2⟩) ^ copies e) = value a b := by
    apply Finset.prod_congr rfl
    intro e _
    rw [show (⟨(signedStarFrameCode.edges.get e).1, (signedStarFrame_valid e).1⟩ : Fin 3) = e from Fin.ext (frame_left e),
      show (⟨(signedStarFrameCode.edges.get e).2, (signedStarFrame_valid e).2⟩ : Fin 1) = 0 from Fin.ext (frame_right e)]
  simp only [weightedEdgeTableValue, readEdge, Finset.prod_const_one, mul_one,
    pin, Fintype.prod_ite_zero, ← funext_iff]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r))
  intro b
  rfl

/-- The actual ordered star sums the bundled product over the right
centre colour. Wrong-shore assignments are excluded by its boundary. -/
theorem signedStarResidueGadget_tensor {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) (copies : Fin 3 → ℕ) (neutral : R.rightOrder ∣ ∑ i, copies i)
    (colour : Fin 3 → Fin l) :
    (signedStarResidueGadget R copies neutral).tensor (fun i => Sum.inl (colour i)) =
      ∑ j : Fin r, ∏ i : Fin 3, P.block (colour i) j ^ copies i := by
  exact ((signedStarResidueGadget R copies neutral).tensor_inl_eq_of_ports
    (Equiv.refl (Fin 3)) (fun _ => rfl) colour).trans (signedStar_pinnedValue P copies colour)

end SymPlGH.TwoSorted

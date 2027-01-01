module

public import SymPlGH.Problem.Ribbon.RibbonStripBoundaryPaths

/-!
# The exact intersections of placed strips and vertex disks

Each contact belongs to a named source or target cap. A loop may
have two separate contacts with the same disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Set Kasteleyn unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {e : E} {R : Set Plane} (S : ExactDrawingEdgeStrip C e R)

private theorem capArc_read (b : Bool) (t : I) :
    S.capArc b t = S.chart (if b then 0 else 1,S.width*(2*(t : ℝ)-1)) := rfl

private theorem cap_height_abs (t : I) : |S.width*(2*(t : ℝ)-1)| ≤ S.width := by
  have unit : |2*(t : ℝ)-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [t.prop.1,t.prop.2]
  rw [abs_mul,abs_of_pos S.width_pos]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left unit S.width_pos.le

private theorem cap_height_surjective {y : ℝ} (bounds : |y| ≤ S.width) :
    ∃ t : I, S.width*(2*(t : ℝ)-1) = y := by
  have up : y / S.width ≤ 1 := (div_le_one S.width_pos).mpr (abs_le.mp bounds).2
  have down : -1 ≤ y / S.width := (le_div_iff₀ S.width_pos).mpr (by
    simpa only [neg_mul,one_mul] using (abs_le.mp bounds).1)
  let t : I := ⟨(y / S.width + 1)/2,by constructor <;> linarith⟩
  refine ⟨t,?_⟩
  change S.width * (2*((y / S.width + 1)/2)-1) = y
  rw [show 2*((y / S.width + 1)/2)-1 = y / S.width by ring,
    mul_comm]
  exact div_mul_cancel₀ _ S.width_pos.ne'

/-- A strip intersects a vertex disk exactly in its incident whole
cap intervals, with both ends read separately at a loop. -/
theorem closedStrip_inter_vertexDisk (v : V) :
    S.closedStrip ∩ (C v).disk =
      ⋃ a : {a : Bool // (G.dartPair (e,a)).1 = v}, range (S.capArc a.val) := by
  ext x
  constructor
  · rintro ⟨⟨⟨s,y⟩,⟨sBounds,yBounds⟩,rfl⟩,atVert⟩
    have yFits : |y| ≤ S.width := abs_le.mpr yBounds
    obtain ⟨t,read⟩ := S.cap_height_surjective yFits
    rcases (S.contact v s y sBounds yFits).mp atVert with ⟨atTail,rfl⟩ | ⟨atHead,rfl⟩
    · exact mem_iUnion_of_mem ⟨true,atTail.symm⟩ ⟨t,by rw [capArc_read,read]; rfl⟩
    · exact mem_iUnion_of_mem ⟨false,atHead.symm⟩ ⟨t,by rw [capArc_read,read]; rfl⟩
  · intro inCap
    obtain ⟨a,t,rfl⟩ := mem_iUnion.mp inCap
    rw [S.capArc_read]
    have capIn : (if a.val then (0 : ℝ) else 1) ∈ Icc 0 1 := by cases a.val <;> norm_num
    have atVert : S.chart (if a.val then 0 else 1,S.width*(2*(t : ℝ)-1)) ∈ (C v).disk := by
      apply (S.contact v _ _ capIn (S.cap_height_abs t)).mpr
      obtain ⟨a,ha⟩ := a
      cases a
      · exact Or.inr ⟨ha.symm,rfl⟩
      · exact Or.inl ⟨ha.symm,rfl⟩
    exact ⟨⟨_,⟨capIn,abs_le.mp (S.cap_height_abs t)⟩,rfl⟩,atVert⟩

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

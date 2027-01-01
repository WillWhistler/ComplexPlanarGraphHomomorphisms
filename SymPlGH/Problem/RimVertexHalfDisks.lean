module

public import SymPlGH.Problem.VertexDiskCurveContacts
public import SymPlGH.Problem.ProperVertexStar
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.RedexDiskCrosscutGluing
/-!
# The selected inner half of an original rim vertex disk

The two named original rim arms concatenate to the proper cut.
The working-side chart keeps their actual paths and a named outer
arc of the vertex disk rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingVertexDisk

open Kasteleyn Set unitInterval RibbonDrawing RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {v : V} {U : Set Plane} (C : ExactDrawingVertexDisk D v U)

/-- The original clipped dart as a path with its physical endpoint names. -/
def armPath (a : {a : Dart E // (G.dartPair a).1 = v}) :
    Path (D.point v) (D.dartPath a.val (C.cut a)) :=
  ⟨(D.dartPath a.val).comp (middleParameter 0 (C.cut a) (C.cut_pos a).le),by
    change D.dartPath a.val (middleParameter 0 (C.cut a) (C.cut_pos a).le 0) = _
    rw [middleParameter_zero]
    exact (D.dartArc a.val).source.trans (congrArg D.point a.prop),by
    change D.dartPath a.val (middleParameter 0 (C.cut a) (C.cut_pos a).le 1) = _
    rw [middleParameter_one]⟩

theorem armPath_radius (a : {a : Dart E // (G.dartPair a).1 = v}) (t : I) :
    rayLength (C.coordinates (C.armPath a t)) = C.radius*(t : ℝ) := by
  change rayLength (C.coordinates
    (D.dartPath a.val (middleParameter 0 (C.cut a) (C.cut_pos a).le t))) = _
  rw [C.arm_exact,rayLength_smul,abs_of_nonneg (mul_nonneg C.radius_pos.le t.prop.1),
    C.direction_unit,mul_one]

/-- The complete named star of the exact radial disk. -/
def properStar : ProperVertexStar {a : Dart E // (G.dartPair a).1 = v} C.chart (D.point v)
    (fun a => D.dartPath a.val (C.cut a)) where
  arm := C.armPath
  rootInside := C.root_inside
  exitOn a := C.cut_on_frontier a
  simple a := by
    intro s t same
    have scale := congrArg (fun x => rayLength (C.coordinates x)) same
    rw [C.armPath_radius,C.armPath_radius] at scale
    exact Subtype.ext (mul_left_cancel₀ C.radius_pos.ne' scale)
  inside a t before := by
    have atTime := middleParameter_strictMono _ _ (C.cut_pos a) before
    rw [middleParameter_one] at atTime
    exact C.arm_before a _ atTime
  apart := by
    intro a b distinct x point
    obtain ⟨s,readS⟩ := point.1
    obtain ⟨t,readT⟩ := point.2
    have same := readS.trans readT.symm
    have scale := congrArg (fun x => rayLength (C.coordinates x)) same
    rw [C.armPath_radius,C.armPath_radius] at scale
    have time : s = t := Subtype.ext (mul_left_cancel₀ C.radius_pos.ne' scale)
    subst t
    by_cases start : s = 0
    · subst s
      exact mem_singleton_iff.mpr (readS.symm.trans (C.armPath a).source)
    · have unequal : (s : ℝ) ≠ 0 := fun zero => start (Subtype.ext zero)
      have nonzero : C.radius*(s : ℝ) ≠ 0 := mul_ne_zero C.radius_pos.ne' unequal
      have same := congrArg C.coordinates same
      change C.coordinates (D.dartPath a.val (middleParameter 0 (C.cut a) (C.cut_pos a).le s)) =
        C.coordinates (D.dartPath b.val (middleParameter 0 (C.cut b) (C.cut_pos b).le s)) at same
      rw [C.arm_exact,C.arm_exact] at same
      have equal := congrArg (fun z : Plane => (C.radius*(s : ℝ))⁻¹ • z) same
      have direction : C.direction a = C.direction b := by
        simpa only [inv_smul_smul₀ nonzero] using equal
      exact (distinct (C.direction_injective direction)).elim

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingVertexDisk

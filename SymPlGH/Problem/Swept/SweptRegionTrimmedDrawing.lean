module

public import SymPlGH.Problem.Swept.SweptRegionSeparatedRim

/-!
# The original old graph after separating its rim leads

The interior vertices and edges keep their old occurrence names.
Every rim dart receives one distinct terminal at the original
parameter measured in its contact disk. No new old edge is drawn.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G)
  (W : Plane ≃ₜ Plane) (rim : Set E)

abbrev KeptSite := {v : V // D.point v ∉ frontier (homeomorphicClosedDisk W)}
abbrev KeptEdge := {e : E // e ∉ rim}

/-- Endpoint names after trimming the boundary contacts. -/
def sweptTrimmedEnd (e : KeptEdge rim) (s : Bool) : KeptSite D W ⊕ D.SweptRimLead W rim := by
  classical
  let v := (G.dartPair (e.val,s)).1
  exact if on : D.point v ∈ frontier (homeomorphicClosedDisk W) then
    .inr ⟨(e.val,s),on,e.prop⟩ else .inl ⟨v,on⟩

/-- Restrict to the old-only edges, with separate terminals for
several incident old leads of one crossing vertex. -/
def sweptTrimmedGraph : PlanarHom.MultiGraph (KeptSite D W ⊕ D.SweptRimLead W rim) (KeptEdge rim) where
  src e := D.sweptTrimmedEnd W rim e true
  dst e := D.sweptTrimmedEnd W rim e false

variable {D} {U : V → Set Plane} (plates : ∀ v, ExactDrawingVertexDisk D v (U v))

/-- The original time at each departing cap. -/
def sweptDartTime (a : Dart E) : I :=
  if a.2 then edgeCoreSourceTime plates a.1 else edgeCoreTargetTime plates a.1

/-- Every swept dart time is interior. -/
@[simp] theorem sweptDartTime_range (a : Dart E) : Inside (sweptDartTime plates a) := by
  rcases a with ⟨e,s⟩
  cases s
  · exact inside_edgeCoreTime plates ⟨(edgeCoreTime_lt plates e).le,le_rfl⟩
  · exact inside_edgeCoreTime plates ⟨le_rfl,(edgeCoreTime_lt plates e).le⟩

/-- The cut point of a dart is the edge curve at its swept dart time. -/
theorem sweptDartTime_read (a : Dart E) : originalDartCutPoint plates a = D.curve a.1 (sweptDartTime plates a) := by
  rcases a with ⟨e,s⟩
  cases s <;> rfl

/-- The original parameter interval of an old retained edge. -/
def sweptTrimmedTime (e : E) (s : Bool) : I := by
  classical
  exact if D.point (G.dartPair (e,s)).1 ∈ frontier (homeomorphicClosedDisk W) then
    sweptDartTime plates (e,s) else if s then 0 else 1

/-- The trimmed time at the start end is before the midpoint. -/
theorem sweptTrimmedTime_before_half (e : E) : sweptTrimmedTime W plates e true < half := by
  classical
  unfold sweptTrimmedTime
  split
  · exact edgeCoreSourceTime_lt_half plates e
  · exact half_inside.1

/-- The trimmed time at the finish end is after the midpoint. -/
theorem sweptTrimmedTime_after_half (e : E) : half < sweptTrimmedTime W plates e false := by
  classical
  unfold sweptTrimmedTime
  split
  · exact edgeCoreTargetTime_gt_half plates e
  · exact half_inside.2

/-- The reparametrisation of an edge to its middle part between the two trimming times. -/
def sweptTrimmedParameter (e : E) : C(I,I) :=
  middleParameter (sweptTrimmedTime W plates e true) (sweptTrimmedTime W plates e false)
    ((sweptTrimmedTime_before_half W plates e).trans (sweptTrimmedTime_after_half W plates e)).le

theorem sweptTrimmedParameter_strict (e : E) : StrictMono (sweptTrimmedParameter W plates e) :=
  middleParameter_strictMono _ _ ((sweptTrimmedTime_before_half W plates e).trans (sweptTrimmedTime_after_half W plates e))

/-- At interior times the trimmed parameter lies strictly between the two trimmed end times. -/
theorem sweptTrimmedParameter_interior (e : E) (t : I) (openT : Inside t) :
    sweptTrimmedTime W plates e true < sweptTrimmedParameter W plates e t ∧
      sweptTrimmedParameter W plates e t < sweptTrimmedTime W plates e false := by
  have h : (0 : I) < t := openT.1
  have h' : t < (1 : I) := openT.2
  exact ⟨by simpa only [sweptTrimmedParameter,middleParameter_zero] using
    sweptTrimmedParameter_strict W plates e h,
    by simpa only [sweptTrimmedParameter,middleParameter_one] using sweptTrimmedParameter_strict W plates e h'⟩

/-- The points at the old interior sites and the separated old leads. -/
def sweptTrimmedPoint : KeptSite D W ⊕ D.SweptRimLead W rim → Plane :=
  Sum.elim (fun v => D.point v.val) (sweptRimLeadPoint plates W rim)

theorem sweptTrimmedPoint_injective : Function.Injective (sweptTrimmedPoint W rim plates) := by
  rintro (v | a) (w | b) same
  · exact congrArg Sum.inl (Subtype.ext (D.point_injective same))
  · have pointOn : D.point v.val = D.curve b.val.1 (sweptDartTime plates b.val) := same.trans (sweptDartTime_read plates b.val)
    exact (D.interior_avoids _ _ (sweptDartTime_range plates b.val) v.val pointOn.symm).elim
  · have pointOn : D.curve a.val.1 (sweptDartTime plates a.val) = D.point w.val := (sweptDartTime_read plates a.val).symm.trans same
    exact (D.interior_avoids _ _ (sweptDartTime_range plates a.val) w.val pointOn).elim
  · exact congrArg Sum.inr ((sweptRimLeadPoint plates W rim).injective same)

theorem sweptTrimmedPoint_atEnd (e : KeptEdge rim) (s : Bool) :
    D.curve e.val (sweptTrimmedTime W plates e.val s) =
      sweptTrimmedPoint W rim plates (D.sweptTrimmedEnd W rim e s) := by
  classical
  unfold sweptTrimmedEnd sweptTrimmedTime
  split
  · rename_i on
    rw [dite_eq_left on]
    exact (sweptDartTime_read plates (e.val,s)).symm
  · rename_i off
    rw [dite_eq_right off]
    cases s
    · exact D.curve_one e.val
    · exact D.curve_zero e.val

/-- The exact trimmed drawing keeps the old times, including loops
whose original two leads were at one shared rim point. -/
def sweptTrimmedDrawing : PlaneDrawing (D.sweptTrimmedGraph W rim) where
  point := sweptTrimmedPoint W rim plates
  point_injective := sweptTrimmedPoint_injective W rim plates
  curve e := (D.curve e.val).comp (sweptTrimmedParameter W plates e.val)
  curve_zero e := by
    change D.curve e.val (sweptTrimmedParameter W plates e.val 0) = _
    rw [show sweptTrimmedParameter W plates e.val 0 = sweptTrimmedTime W plates e.val true from middleParameter_zero _ _ _]
    exact sweptTrimmedPoint_atEnd W rim plates e true
  curve_one e := by
    change D.curve e.val (sweptTrimmedParameter W plates e.val 1) = _
    rw [show sweptTrimmedParameter W plates e.val 1 = sweptTrimmedTime W plates e.val false from middleParameter_one _ _ _]
    exact sweptTrimmedPoint_atEnd W rim plates e false
  interior_injective e f t u ht hu same := by
    have before := sweptTrimmedParameter_interior W plates e.val t ht
    have later := sweptTrimmedParameter_interior W plates f.val u hu
    obtain ⟨edges,parameters⟩ := D.interior_injective e.val f.val _ _
      ⟨bot_le.trans_lt before.1, before.2.trans_le le_top⟩
      ⟨bot_le.trans_lt later.1, later.2.trans_le le_top⟩ same
    have eq : e = f := Subtype.ext edges
    subst f
    exact ⟨rfl,(sweptTrimmedParameter_strict W plates e.val).injective parameters⟩
  interior_avoids e t ht vertex same := by
    have between := sweptTrimmedParameter_interior W plates e.val t ht
    have sourceTime : Inside (sweptTrimmedParameter W plates e.val t) :=
      ⟨bot_le.trans_lt between.1, between.2.trans_le le_top⟩
    rcases vertex with localSite | lead
    · exact D.interior_avoids _ _ sourceTime localSite.val same
    · have read : D.curve e.val (sweptTrimmedParameter W plates e.val t) =
          D.curve lead.val.1 (sweptDartTime plates lead.val) := same.trans (sweptDartTime_read plates lead.val)
      obtain ⟨edge,time⟩ := D.interior_injective _ _ _ _ sourceTime (sweptDartTime_range plates lead.val) read
      obtain ⟨⟨f,s⟩,contact,valid⟩ := lead
      change e.val = f at edge
      subst f
      have clipped : sweptTrimmedTime W plates e.val s = sweptDartTime plates (e.val,s) := by
        classical
        unfold sweptTrimmedTime
        rw [ite_eq_left contact]
      change sweptTrimmedParameter W plates e.val t = sweptDartTime plates (e.val,s) at time
      rw [← clipped] at time
      cases s
      · exact between.2.ne time
      · exact between.1.ne time.symm

end PlanarHom.MultiGraph.PlaneDrawing

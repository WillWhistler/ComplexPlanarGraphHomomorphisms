module

public import SymPlGH.Problem.VertexDiskCurveContacts

/-!
# The original middle arc between exact endpoint disks

Its two named cap contacts are the original source and target cuts.
A loop uses the two distinct contacts of its single vertex disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set unitInterval RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} (C : ∀ v : V, ExactDrawingVertexDisk D v (U v))

/-- The actual old source-side parameter of an edge core. -/
def edgeCoreSourceTime (e : E) : I := (C (G.src e)).cut ⟨(e,true),rfl⟩

/-- The original forward parameter of its target-side contact. -/
def edgeCoreTargetTime (e : E) : I := σ ((C (G.dst e)).cut ⟨(e,false),rfl⟩)

/-- The edge core starts at a positive time. -/
theorem edgeCoreSourceTime_pos (e : E) : 0 < edgeCoreSourceTime C e :=
  (C (G.src e)).cut_pos _

/-- The source time of an edge core is below one half. -/
theorem edgeCoreSourceTime_lt_half (e : E) : edgeCoreSourceTime C e < half :=
  (C (G.src e)).cut_short _

/-- The target time of an edge core is above one half. -/
theorem edgeCoreTargetTime_gt_half (e : E) : half < edgeCoreTargetTime C e := by
  change 1/2 < (1 : ℝ) - ((C (G.dst e)).cut ⟨(e,false),rfl⟩ : ℝ)
  have before : ((C (G.dst e)).cut ⟨(e,false),rfl⟩ : ℝ) < 1/2 := (C (G.dst e)).cut_short _
  linarith

/-- The edge core ends before time 1. -/
theorem edgeCoreTargetTime_lt_one (e : E) : edgeCoreTargetTime C e < 1 := by
  change 1 - ((C (G.dst e)).cut ⟨(e,false),rfl⟩ : ℝ) < (1 : ℝ)
  have positive : (0 : ℝ) < ((C (G.dst e)).cut ⟨(e,false),rfl⟩ : ℝ) := (C (G.dst e)).cut_pos _
  linarith

/-- The source time of an edge core is below its target time. -/
theorem edgeCoreTime_lt (e : E) : edgeCoreSourceTime C e < edgeCoreTargetTime C e :=
  (edgeCoreSourceTime_lt_half C e).trans (edgeCoreTargetTime_gt_half C e)

/-- Times in the core interval are inside the unit interval. -/
theorem inside_edgeCoreTime {e : E} {t : I}
    (time : t ∈ Icc (edgeCoreSourceTime C e) (edgeCoreTargetTime C e)) : Inside t :=
  ⟨(edgeCoreSourceTime_pos C e).trans_le time.1, time.2.trans_lt (edgeCoreTargetTime_lt_one C e)⟩

/-- The clipped arc uses affine rescaling of the original forward parameter. -/
def edgeCorePath (e : E) :
    Path (D.curve e (edgeCoreSourceTime C e)) (D.curve e (edgeCoreTargetTime C e)) where
  toContinuousMap := (D.curve e).comp (middleParameter _ _ (edgeCoreTime_lt C e).le)
  source' := congrArg (D.curve e) (middleParameter_zero _ _ _)
  target' := congrArg (D.curve e) (middleParameter_one _ _ _)

/-- The range of the edge core path is the image of the core interval. -/
theorem edgeCorePath_range (e : E) :
    range (edgeCorePath C e) = D.curve e '' Icc (edgeCoreSourceTime C e) (edgeCoreTargetTime C e) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,middleParameter_bounds _ _ _ t,rfl⟩
  · rintro ⟨t,between,rfl⟩
    obtain ⟨s,read⟩ := middleParameter_surjective_Icc _ _ (edgeCoreTime_lt C e) between.1 between.2
    exact ⟨s,congrArg (D.curve e) read⟩

/-- The edge core starts on the boundary of the source vertex disk. -/
theorem edgeCoreSource_on_frontier (e : E) :
    D.curve e (edgeCoreSourceTime C e) ∈ frontier (C (G.src e)).disk :=
  (C (G.src e)).cut_on_frontier ⟨(e,true),rfl⟩

/-- The edge core ends on the boundary of the target vertex disk. -/
theorem edgeCoreTarget_on_frontier (e : E) :
    D.curve e (edgeCoreTargetTime C e) ∈ frontier (C (G.dst e)).disk :=
  (C (G.dst e)).cut_on_frontier ⟨(e,false),rfl⟩

/-- A clipped edge core meets vertex disks only at its named cap endpoints. -/
theorem edgeCore_curve_mem_disk_iff {e : E} {t : I} (v : V)
    (time : t ∈ Icc (edgeCoreSourceTime C e) (edgeCoreTargetTime C e)) :
    D.curve e t ∈ (C v).disk ↔
      (v = G.src e ∧ t = edgeCoreSourceTime C e) ∨ (v = G.dst e ∧ t = edgeCoreTargetTime C e) := by
  constructor
  · intro on
    obtain ⟨a,edge,cut⟩ := ((C v).curve_mem_disk_iff (inside_edgeCoreTime C time)).mp on
    cases forward : a.val.2
    · have atTarget : G.dst e = v := by simpa [dartPair,forward,edge] using a.prop
      subst v
      have named : a = ⟨(e,false),rfl⟩ := Subtype.ext (Prod.ext edge forward)
      have parameter : σ t ≤ (C (G.dst e)).cut ⟨(e,false),rfl⟩ := by
        rw [forward] at cut
        exact named ▸ cut
      have lower : edgeCoreTargetTime C e ≤ t := by
        have read := unitInterval.symm_le_symm.mpr parameter
        rwa [symm_symm] at read
      exact Or.inr ⟨rfl,le_antisymm time.2 lower⟩
    · have atSource : G.src e = v := by simpa [dartPair,forward,edge] using a.prop
      subst v
      have named : a = ⟨(e,true),rfl⟩ := Subtype.ext (Prod.ext edge forward)
      have upper : t ≤ edgeCoreSourceTime C e := by
        rw [forward,named] at cut
        exact cut
      exact Or.inl ⟨rfl,le_antisymm upper time.1⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact (homeomorphicClosedDisk_isCompact _).isClosed.closure_subset (edgeCoreSource_on_frontier C e).1
    · exact (homeomorphicClosedDisk_isCompact _).isClosed.closure_subset (edgeCoreTarget_on_frontier C e).1

/-- At interior times the edge core avoids every vertex disk. -/
theorem edgeCorePath_open_avoids_disks (e : E) (t : I) (proper : Inside t) (v : V) :
    edgeCorePath C e t ∉ (C v).disk := by
  let time := middleParameter (edgeCoreSourceTime C e) (edgeCoreTargetTime C e) (edgeCoreTime_lt C e).le
  have early : time t < edgeCoreTargetTime C e := by
    have shorter := middleParameter_strictMono _ _ (edgeCoreTime_lt C e) (show t < (1 : I) from proper.2)
    rwa [middleParameter_one] at shorter
  have late : edgeCoreSourceTime C e < time t := by
    have longer := middleParameter_strictMono _ _ (edgeCoreTime_lt C e) (show (0 : I) < t from proper.1)
    rwa [middleParameter_zero] at longer
  intro claimed
  have on : D.curve e (time t) ∈ (C v).disk := claimed
  rcases (edgeCore_curve_mem_disk_iff C v ⟨late.le,early.le⟩).mp on with ⟨_,first⟩ | ⟨_,last⟩
  · exact late.ne' first
  · exact early.ne last

/-- The core paths of distinct edges are disjoint. -/
theorem edgeCorePath_pairwise_disjoint :
    Pairwise fun e f : E => Disjoint (range (edgeCorePath C e)) (range (edgeCorePath C f)) := by
  intro e f different
  rw [edgeCorePath_range,edgeCorePath_range,Set.disjoint_left]
  rintro _ ⟨s,inS,rfl⟩ ⟨t,inT,same⟩
  exact different ((D.interior_injective _ _ _ _ (inside_edgeCoreTime C inT)
    (inside_edgeCoreTime C inS) same).1.symm)

end PlanarHom.MultiGraph.PlaneDrawing

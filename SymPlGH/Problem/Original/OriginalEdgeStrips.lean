module

public import SymPlGH.Problem.Original.OriginalEdgeStripWidth
public import SymPlGH.Problem.Original.OriginalEdgeCorridors

/-!
# Disjoint closed strips on the original edge occurrences

The axis and both caps use literal original parameter cuts.
The closed strips are ambient chart disks, and their only
drawing points are their own old core arcs.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Metric unitInterval RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane}

/-- A positive-width rectangular strip comparing an original edge core
to its two named cap intervals. -/
structure ExactDrawingEdgeStrip (C : ∀ v : V, ExactDrawingVertexDisk D v (U v))
    (e : E) (R : Set Plane) where
  chart : Plane ≃ₜ Plane
  width : ℝ
  width_pos : 0 < width
  axis : ∀ t : I, chart (t,0) = edgeCorePath C e t
  within : ∀ x y : ℝ, x ∈ Icc 0 1 → |y| ≤ width → chart (x,y) ∈ R
  contact : ∀ (v : V) (x y : ℝ), x ∈ Icc 0 1 → |y| ≤ width →
    (chart (x,y) ∈ (C v).disk ↔ (v = G.src e ∧ x = 0) ∨ (v = G.dst e ∧ x = 1))
  cap_frontier : ∀ y : ℝ, |y| ≤ width → chart (0,y) ∈ frontier (C (G.src e)).disk ∧
    chart (1,y) ∈ frontier (C (G.dst e)).disk

namespace ExactDrawingEdgeStrip

variable {C : ∀ v : V, ExactDrawingVertexDisk D v (U v)} {e : E} {R : Set Plane}
variable (S : ExactDrawingEdgeStrip C e R)

/-- The closed strip in the old drawing plane. -/
def closedStrip : Set Plane := S.chart '' (Icc 0 1 ×ˢ Icc (-S.width) S.width)

/-- A whole-plane chart with the strip as the closed unit disk. -/
def diskChart : Plane ≃ₜ Plane :=
  ((affineHomeomorph (1/2 : ℝ) (1/2) (by norm_num)).prodCongr
    (Homeomorph.mulLeft₀ S.width S.width_pos.ne')).trans S.chart

/-- The closed strip is the disk of its chart. -/
theorem closedStrip_eq_disk : S.closedStrip = homeomorphicClosedDisk S.diskChart := by
  have normalise (p : Plane) : S.diskChart p = S.chart (p.1/2+1/2,S.width*p.2) := by
    change S.chart ((1/2)*p.1+1/2,S.width*p.2) = _
    congr 1
    apply Prod.ext
    · change (1/2)*p.1+1/2 = p.1/2+1/2
      ring
    · rfl
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨xIn,yIn⟩,rfl⟩
    let p : Plane := (2*x-1,y/S.width)
    refine ⟨p,?_,?_⟩
    · rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
      have yBound : |y| ≤ S.width := abs_le.mpr yIn
      constructor
      · change |2*x-1| ≤ 1
        exact abs_le.mpr ⟨by linarith [xIn.1],by linarith [xIn.2]⟩
      · change |y/S.width| ≤ 1
        rw [abs_div,abs_of_pos S.width_pos]
        exact (div_le_one S.width_pos).mpr yBound
    · rw [normalise]
      congr 1
      apply Prod.ext
      · change (2*x-1)/2+1/2 = x
        ring
      · change S.width*(y/S.width) = y
        rw [mul_comm,div_mul_cancel₀ _ S.width_pos.ne']
  · rintro ⟨p,within,rfl⟩
    rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at within
    rw [normalise]
    refine ⟨(p.1/2+1/2,S.width*p.2),⟨?_,?_⟩,rfl⟩
    · have sides := abs_le.mp within.1
      exact ⟨by linarith,by linarith⟩
    · apply abs_le.mp
      rw [abs_mul,abs_of_pos S.width_pos]
      exact mul_le_of_le_one_right S.width_pos.le within.2

/-- The closed strip lies in the region. -/
theorem closedStrip_subset : S.closedStrip ⊆ R := by
  rintro _ ⟨⟨x,y⟩,⟨xIn,yIn⟩,rfl⟩
  exact S.within x y xIn (abs_le.mpr yIn)

/-- The edge core lies in the closed strip of the edge. -/
theorem core_subset_closedStrip : range (edgeCorePath C e) ⊆ S.closedStrip := by
  rintro _ ⟨t,rfl⟩
  exact ⟨((t : ℝ),0),⟨t.prop,abs_le.mp (by simp [S.width_pos.le])⟩,S.axis t⟩

/-- The closed strip avoids the interior of every vertex disk. -/
theorem closedStrip_avoids_disk_interior (v : V) :
    Disjoint S.closedStrip (interior (C v).disk) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨x,y⟩,⟨xIn,yIn⟩,rfl⟩ inDisk
  have yFits : |y| ≤ S.width := abs_le.mpr yIn
  rcases (S.contact v x y xIn yFits).mp (interior_subset inDisk) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (S.cap_frontier y yFits).1.2 inDisk
  · exact (S.cap_frontier y yFits).2.2 inDisk

end ExactDrawingEdgeStrip

/-- Choose all positive-width strips together in disjoint corridors
and with their full original support reads. -/
theorem exists_exactDrawingEdgeStrips [Finite V] [Finite E]
    (C : ∀ v : V, ExactDrawingVertexDisk D v (U v))
    (allowed : E → Set Plane) (openAllowed : ∀ e, IsOpen (allowed e))
    (coreAllowed : ∀ e, range (edgeCorePath C e) ⊆ allowed e) :
    ∃ strips : ∀ e : E, ExactDrawingEdgeStrip C e (allowed e),
      Pairwise (fun e f => Disjoint (strips e).closedStrip (strips f).closedStrip) ∧
      ∀ e, D.support ∩ (strips e).closedStrip = range (edgeCorePath C e) := by
  obtain ⟨R,openR,fits,apart⟩ := exists_disjoint_edgeCoreCorridors C allowed openAllowed coreAllowed
  have strip (e : E) : Nonempty (ExactDrawingEdgeStrip C e (R e)) := by
    obtain ⟨H,w,positive,axis,wide,contacts,caps⟩ := exists_edgeCore_stripWidth C e (openR e) (fits e).1
    exact ⟨⟨H,w,positive,axis,wide,contacts,caps⟩⟩
  let S (e : E) := Classical.choice (strip e)
  let T (e : E) : ExactDrawingEdgeStrip C e (allowed e) :=
    ⟨(S e).chart,(S e).width,(S e).width_pos,(S e).axis,
      fun x y hx hy => (fits e).2 ((S e).within x y hx hy),(S e).contact,(S e).cap_frontier⟩
  have disjoint : Pairwise (fun e f => Disjoint (T e).closedStrip (T f).closedStrip) := fun e f different =>
    (apart different).mono (S e).closedStrip_subset (S f).closedStrip_subset
  refine ⟨T,disjoint,fun e => ?_⟩
  apply subset_antisymm
  · rintro x ⟨⟨v,rfl⟩ | hit,inStrip⟩
    · exact (Set.disjoint_left.mp ((T e).closedStrip_avoids_disk_interior v) inStrip (C v).root_inside).elim
    obtain ⟨f,t,rfl⟩ := mem_iUnion.mp hit
    by_cases early : t < edgeCoreSourceTime C f
    · have localIn : D.curve f t ∈ interior (C (G.src f)).disk :=
        (C (G.src f)).arm_before ⟨(f,true),rfl⟩ t early
      exact (Set.disjoint_left.mp ((T e).closedStrip_avoids_disk_interior (G.src f)) inStrip localIn).elim
    by_cases late : edgeCoreTargetTime C f < t
    · have rolled : σ t < (C (G.dst f)).cut ⟨(f,false),rfl⟩ := by
        apply unitInterval.symm_lt_symm.mp
        rw [symm_symm]
        exact late
      have localIn := (C (G.dst f)).arm_before ⟨(f,false),rfl⟩ (σ t) rolled
      change D.curve f (σ (σ t)) ∈ interior (C (G.dst f)).disk at localIn
      rw [symm_symm] at localIn
      exact (Set.disjoint_left.mp ((T e).closedStrip_avoids_disk_interior (G.dst f)) inStrip localIn).elim
    have corePoint : D.curve f t ∈ range (edgeCorePath C f) := by
      rw [edgeCorePath_range]
      exact ⟨t,⟨le_of_not_gt early,le_of_not_gt late⟩,rfl⟩
    by_cases equal : f = e
    · exact equal ▸ corePoint
    · exact (Set.disjoint_left.mp (disjoint (Ne.symm equal)) inStrip ((T f).core_subset_closedStrip corePoint)).elim
  · rintro x onCore
    have support : x ∈ D.support := by
      rw [edgeCorePath_range] at onCore
      obtain ⟨t,_,atT⟩ := onCore
      exact Or.inr (mem_iUnion.mpr ⟨e,t,atT⟩)
    exact ⟨support,(T e).core_subset_closedStrip onCore⟩

end PlanarHom.MultiGraph.PlaneDrawing

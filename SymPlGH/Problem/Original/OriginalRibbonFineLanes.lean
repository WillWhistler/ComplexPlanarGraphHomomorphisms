module

public import SymPlGH.Problem.Original.OriginalStripRailGeometry

/-!
# Fine strands of an original directed ribbon

A strand keeps its original edge address and its transverse slot
at both ends. Its endpoints lie on the named original caps. The
zero slot follows the literal clipped original edge.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {R : E → Set Plane}

namespace ExactDrawingEdgeStrip

variable {e : E} (S : ExactDrawingEdgeStrip C e (R e))

/-- Transverse position counted from the old axis. -/
def fineCapParameter {k : ℕ} (i : Fin k) : I :=
  ⟨1/2 + (i.val : ℝ)/(2*((k : ℝ)+1)),by
    have den : 0 < 2*((k : ℝ)+1) := by positivity
    have bound : (i.val : ℝ) < 1/2*(2*((k : ℝ)+1)) := by
      have slot : (i.val : ℝ) < k := by exact_mod_cast i.isLt
      linarith
    have upper := (div_lt_iff₀ den).mpr bound
    exact ⟨by positivity,by linarith⟩⟩

/-- The fine cap parameters are strictly increasing. -/
theorem fineCapParameter_ordered (k : ℕ) : StrictMono (@fineCapParameter k) := by
  intro i j prior
  have earlier : (i.val : ℝ) < j.val := by exact_mod_cast show i.val < j.val from prior
  have den : 0 < 2*((k : ℝ)+1) := by positivity
  exact add_lt_add_right (div_lt_div_of_pos_right earlier den) (1/2 : ℝ)

/-- The first fine cap parameter is one half. -/
theorem fineCapParameter_zero {k : ℕ} (occupied : 0 < k) :
    fineCapParameter (⟨0,occupied⟩ : Fin k) = half := by
  apply Subtype.ext
  simp [fineCapParameter,half]

/-- The directed fine strand uses the original edge-strip chart. -/
def fineLane (p : I) : C(I,Plane) :=
  ⟨fun t => S.chart (t,S.width*(2*(p : ℝ)-1)),
    S.chart.continuous.comp (continuous_subtypeVal.prodMk continuous_const)⟩

/-- The ends of a fine lane are on the cap arcs. -/
theorem fineLane_cap (p : I) (side : Bool) :
    S.fineLane p (if side then 0 else 1) = S.capArc side p := by
  cases side <;> rfl

/-- The middle lane is the edge core path. -/
theorem fineLane_axis (t : I) : S.fineLane half t = edgeCorePath C e t := by
  change S.chart ((t : ℝ),S.width*(2*(1/2 : ℝ)-1)) = _
  rw [show S.width*(2*(1/2 : ℝ)-1) = 0 by ring]
  exact S.axis t

/-- Every fine lane lies in the closed strip. -/
theorem fineLane_within (p t : I) : S.fineLane p t ∈ S.closedStrip := by
  refine ⟨((t : ℝ),S.width*(2*(p : ℝ)-1)),⟨t.prop,?_⟩,rfl⟩
  have low : (-1 : ℝ) ≤ 2*(p : ℝ)-1 := by linarith [p.prop.1]
  have high : 2*(p : ℝ)-1 ≤ 1 := by linarith [p.prop.2]
  exact ⟨by simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left low S.width_pos.le,
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left high S.width_pos.le⟩

/-- Fine lanes meet only at equal parameters. -/
theorem fineLane_eq_iff (p q s t : I) : S.fineLane p s = S.fineLane q t ↔ p = q ∧ s = t := by
  constructor
  · intro same
    have equal := S.chart.injective (show S.chart ((s : ℝ),S.width*(2*(p : ℝ)-1)) =
      S.chart ((t : ℝ),S.width*(2*(q : ℝ)-1)) from same)
    have height := mul_left_cancel₀ S.width_pos.ne' (congrArg Prod.snd equal)
    exact ⟨Subtype.ext (by linarith),Subtype.ext (congrArg Prod.fst equal)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Only the exact directed endpoints meet their named original
vertex disks, including the two different ends of a loop. -/
theorem fineLane_mem_disk_iff (p t : I) (v : V) :
    S.fineLane p t ∈ (C v).disk ↔ (v = G.src e ∧ t = 0) ∨ (v = G.dst e ∧ t = 1) := by
  obtain ⟨⟨x,y⟩,⟨time,height⟩,same⟩ := S.fineLane_within p t
  change S.chart (x,y) = S.chart ((t : ℝ),S.width*(2*(p : ℝ)-1)) at same
  have along : x = (t : ℝ) := congrArg Prod.fst (S.chart.injective same)
  change S.chart ((t : ℝ),S.width*(2*(p : ℝ)-1)) ∈ (C v).disk ↔ _
  rw [← same]
  simpa only [along,Subtype.ext_iff,(show ((0 : I) : ℝ) = 0 from rfl),
    (show ((1 : I) : ℝ) = 1 from rfl)] using S.contact v x y time (abs_le.mpr height)

/-- A fine strand has no points in any original vertex disk
except its prescribed endpoint contacts. -/
theorem fineLane_off_disks (p t : I) (proper : Inside t) (v : V) :
    S.fineLane p t ∉ (C v).disk := by
  rw [S.fineLane_mem_disk_iff]
  exact fun h => h.elim (fun start => proper.1.ne' (congrArg Subtype.val start.2))
    (fun finish => proper.2.ne (congrArg Subtype.val finish.2))

end ExactDrawingEdgeStrip

/-- Fine edge occurrences retain the old occurrence and its
transverse slot. The orientation is the direction of the old edge. -/
def fineRibbonGraph (width : E → ℕ) :
    MultiGraph ((Σ e, Fin (width e)) × Bool) (Σ e, Fin (width e)) where
  src a := (a,true)
  dst a := (a,false)

variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
variable (apart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
variable (width : E → ℕ)

def fineCurve (a : Σ e, Fin (width e)) : C(I,Plane) :=
  (S a.1).fineLane (ExactDrawingEdgeStrip.fineCapParameter a.2)

include apart in
theorem fineCurve_same (a b : Σ e, Fin (width e)) (s t : I)
    (same : fineCurve S width a s = fineCurve S width b t) : a = b ∧ s = t := by
  rcases a with ⟨e,i⟩
  rcases b with ⟨f,j⟩
  by_cases matchEdge : e = f
  · subst f
    have read := ((S e).fineLane_eq_iff _ _ _ _).mp same
    exact ⟨congrArg (Sigma.mk e) ((ExactDrawingEdgeStrip.fineCapParameter_ordered (width e)).injective read.1),read.2⟩
  · exact (disjoint_left.mp (apart matchEdge) ((S e).fineLane_within _ _) (same ▸ (S f).fineLane_within _ _)).elim

/-- Draw every original ribbon's fine strands simultaneously in
its original cleared strip, with one edge per indexed slot. -/
def fineRibbonDrawing : PlaneDrawing (fineRibbonGraph width) where
  point v := fineCurve S width v.1 (if v.2 then 0 else 1)
  point_injective := by
    rintro ⟨a,b⟩ ⟨c,d⟩ same
    obtain ⟨read,side⟩ := fineCurve_same S apart width a c _ _ same
    apply Prod.ext read
    cases b <;> cases d <;> simp_all
  curve := fineCurve S width
  curve_zero _ := rfl
  curve_one _ := rfl
  interior_injective a b s t _ _ same := fineCurve_same S apart width a b s t same
  interior_avoids a t proper := by
    rintro ⟨b,s⟩ same
    have side := (fineCurve_same S apart width a b _ _ same).2
    cases s
    · exact proper.2.ne (congrArg Subtype.val side)
    · exact proper.1.ne' (congrArg Subtype.val side)

/-- The fine ribbon drawing places each lane end. -/
theorem fineRibbonDrawing_point (e : E) (i : Fin (width e)) (side : Bool) :
    (fineRibbonDrawing S apart width).point (⟨e,i⟩,side) =
      (S e).capArc side (ExactDrawingEdgeStrip.fineCapParameter i) :=
  (S e).fineLane_cap _ side

/-- A lane end lies in a vertex disk exactly when it belongs to that vertex. -/
theorem fineRibbonDrawing_point_mem_disk_iff (a : (Σ e, Fin (width e)) × Bool) (v : V) :
    (fineRibbonDrawing S apart width).point a ∈ (C v).disk ↔ (G.dartPair (a.1.1,a.2)).1 = v := by
  rcases a with ⟨a,side⟩
  change (S a.1).fineLane (ExactDrawingEdgeStrip.fineCapParameter a.2) (if side then 0 else 1) ∈
    (C v).disk ↔ _
  rw [(S a.1).fineLane_mem_disk_iff]
  cases side <;> simp [eq_comm,MultiGraph.dartPair]

/-- The first lane of an occupied edge in the fine ribbon drawing is the edge core path. -/
theorem fineRibbonDrawing_axis (e : E) (occupied : 0 < width e) (t : I) :
    (fineRibbonDrawing S apart width).curve ⟨e,⟨0,occupied⟩⟩ t = edgeCorePath C e t := by
  change (S e).fineLane (ExactDrawingEdgeStrip.fineCapParameter (⟨0,occupied⟩ : Fin (width e))) t = _
  rw [ExactDrawingEdgeStrip.fineCapParameter_zero,(S e).fineLane_axis]

/-- Inside the unit interval, fine lanes avoid all vertex disks. -/
theorem fineRibbonDrawing_off_disks (a : Σ e, Fin (width e)) (t : I) (proper : Inside t) (v : V) :
    (fineRibbonDrawing S apart width).curve a t ∉ (C v).disk :=
  (S a.1).fineLane_off_disks _ t proper v

end PlanarHom.MultiGraph.PlaneDrawing

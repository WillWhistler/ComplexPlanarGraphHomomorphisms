module

public import PlanarHom.RadialPottsAssemblyRibbonMiddle

/-!
# Subdivide each edge at its supplied ordered original parameters

A new vertex is named by its original edge and cut index. Each
new edge follows the original curve over one consecutive closed
interval. Its interior misses every original vertex and cut site.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

/-- The original parameter row for each edge, including its endpoints. -/
structure OrderedEdgeCuts (E : Type*) where
  count : E → ℕ
  time : ∀ e, Fin (count e+2) ↪o I
  start : ∀ e, time e 0 = 0
  finish : ∀ e, time e (Fin.last (count e+1)) = 1

namespace OrderedEdgeCuts

variable {V E : Type*} (C : OrderedEdgeCuts E) {G : MultiGraph V E}

/-- An inserted point with its literal original edge address. -/
abbrev Cut := Σ e, Fin (C.count e)

/-- The original edge address and the index of a consecutive interval. -/
abbrev Piece := Σ e, Fin (C.count e+1)

/-- The cut's position in the row that includes both endpoints. -/
def cutIndex (a : C.Cut) : Fin (C.count a.1+2) := a.2.succ.castSucc

/-- Every cut time lies in the open interval. -/
theorem cutTime_inside (a : C.Cut) : Inside (C.time a.1 (C.cutIndex a)) := by
  have lo : (0 : Fin (C.count a.1+2)) < C.cutIndex a := by simp [cutIndex,Fin.lt_def]
  have hi : C.cutIndex a < Fin.last (C.count a.1+1) := by
    have := a.2.isLt
    rw [Fin.lt_def]
    simp only [cutIndex,Fin.val_castSucc,Fin.val_succ,Fin.val_last]
    omega
  have lower : (0 : I) < C.time a.1 (C.cutIndex a) := by simpa only [C.start] using (C.time a.1).strictMono lo
  have upper : C.time a.1 (C.cutIndex a) < (1 : I) := by simpa only [C.finish] using (C.time a.1).strictMono hi
  exact ⟨lower,upper⟩

/-- Read an endpoint of a consecutive piece as an original site or
its exact inserted point. -/
def vertex (G : MultiGraph V E) (e : E) (i : Fin (C.count e+2)) : V ⊕ C.Cut :=
  if start : i = 0 then Sum.inl (G.src e)
  else if finish : i = Fin.last (C.count e+1) then Sum.inl (G.dst e)
  else Sum.inr ⟨e,⟨i.val-1,by
    have before : i.val ≠ C.count e+1 := fun same => finish (Fin.ext same)
    have after : i.val ≠ 0 := fun same => start (Fin.ext same)
    omega⟩⟩

/-- The subdivided incidence graph, with every new row indexed by the
same original edge. -/
def graph (G : MultiGraph V E) : MultiGraph (V ⊕ C.Cut) C.Piece where
  src a := C.vertex G a.1 a.2.castSucc
  dst a := C.vertex G a.1 a.2.succ

theorem time_lt (a : C.Piece) : C.time a.1 a.2.castSucc < C.time a.1 a.2.succ :=
  (C.time a.1).strictMono ((Fin.castSucc_lt_succ_iff).mpr le_rfl)

/-- The affine interval of the named original piece. -/
def parameter (a : C.Piece) : C(I,I) :=
  middleParameter (C.time a.1 a.2.castSucc) (C.time a.1 a.2.succ) (C.time_lt a).le

/-- The parameter of each piece is strictly increasing. -/
theorem parameter_strict (a : C.Piece) : StrictMono (C.parameter a) :=
  middleParameter_strictMono _ _ (C.time_lt a)

/-- At interior times the parameter of a piece lies strictly between its two cut times. -/
theorem parameter_between (a : C.Piece) (t : I) (inside : Inside t) :
    C.time a.1 a.2.castSucc < C.parameter a t ∧ C.parameter a t < C.time a.1 a.2.succ := by
  have lower := C.parameter_strict a (show (0 : I) < t from inside.1)
  have upper := C.parameter_strict a (show t < (1 : I) from inside.2)
  exact ⟨by simpa only [parameter,middleParameter_zero] using lower,
    by simpa only [parameter,middleParameter_one] using upper⟩

/-- The parameter of a piece maps the open interval into itself. -/
theorem parameter_inside (a : C.Piece) (t : I) (inside : Inside t) : Inside (C.parameter a t) := by
  obtain ⟨lower,upper⟩ := C.parameter_between a t inside
  exact ⟨(show (0 : I) < C.parameter a t from bot_le.trans_lt lower),
    (show C.parameter a t < (1 : I) from upper.trans_le le_top)⟩

/-- Inside the open interval, the parameter avoids the cut times. -/
theorem parameter_ne_row (a : C.Piece) (t : I) (inside : Inside t) (i : Fin (C.count a.1+2)) :
    C.parameter a t ≠ C.time a.1 i := by
  obtain ⟨lower,upper⟩ := C.parameter_between a t inside
  rcases Fin.succ_le_or_le_castSucc i a.2 with later | earlier
  · exact ne_of_lt (upper.trans_le ((C.time a.1).monotone later))
  · exact ne_of_gt (((C.time a.1).monotone earlier).trans_lt lower)

theorem piece_eq_of_parameter_eq (e : E) (j k : Fin (C.count e+1)) {s t : I}
    (sInside : Inside s) (tInside : Inside t) (same : C.parameter ⟨e,j⟩ s = C.parameter ⟨e,k⟩ t) : j = k := by
  have before {x y : Fin (C.count e+1)} (less : x < y) : x.succ ≤ y.castSucc :=
    Fin.le_def.mpr (show x.val+1 ≤ y.val from less)
  obtain ⟨jLow,jHigh⟩ := C.parameter_between ⟨e,j⟩ s sInside
  obtain ⟨kLow,kHigh⟩ := C.parameter_between ⟨e,k⟩ t tInside
  by_contra different
  rcases lt_or_gt_of_ne different with lt | gt
  · exact (lt_irrefl _ ((same ▸ jHigh).trans (((C.time e).monotone (before lt)).trans_lt kLow)))
  · exact (lt_irrefl _ ((same.symm ▸ kHigh).trans (((C.time e).monotone (before gt)).trans_lt jLow)))

def site (d : PlaneDrawing G) : V ⊕ C.Cut → Plane := Sum.elim d.point (fun a => d.curve a.1 (C.time a.1 (C.cutIndex a)))

theorem site_vertex (d : PlaneDrawing G) (e : E) (i : Fin (C.count e+2)) :
    C.site d (C.vertex G e i) = d.curve e (C.time e i) := by
  unfold vertex
  split
  · rename_i h
    simpa only [site,Sum.elim_inl,h,C.start] using (d.curve_zero e).symm
  split
  · rename_i h
    simpa only [site,Sum.elim_inl,h,C.finish] using (d.curve_one e).symm
  rename_i after before
  have after' : i.val ≠ 0 := fun same => after (Fin.ext same)
  have read : (⟨i.val-1,by
      have before' : i.val ≠ C.count e+1 := fun same => before (Fin.ext same)
      omega⟩ : Fin (C.count e)).succ.castSucc = i := by
    apply Fin.ext
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  change d.curve e (C.time e _) = d.curve e (C.time e i)
  rw [show C.cutIndex ⟨e,⟨i.val-1,_⟩⟩ = i from read]

/-- Keep the old curves exactly while subdividing at the actual
original parameters. -/
def drawing (d : PlaneDrawing G) : PlaneDrawing (C.graph G) where
  point := C.site d
  point_injective := by
    rintro (v | a) (w | b) same
    · exact congrArg Sum.inl (d.point_injective same)
    · exact (d.interior_avoids b.1 _ (C.cutTime_inside b) v same.symm).elim
    · exact (d.interior_avoids a.1 _ (C.cutTime_inside a) w same).elim
    · obtain ⟨e,j⟩ := a
      obtain ⟨f,k⟩ := b
      obtain ⟨rfl,time⟩ := d.interior_injective e f _ _ (C.cutTime_inside ⟨e,j⟩) (C.cutTime_inside ⟨f,k⟩) same
      have sameRow := (C.time e).injective time
      have eqjk : j = k := Fin.ext (by
        have read := congrArg Fin.val sameRow
        simp only [cutIndex,Fin.val_castSucc,Fin.val_succ] at read
        omega)
      simp only [eqjk]
  curve a := (d.curve a.1).comp (C.parameter a)
  curve_zero := by
    intro a
    change d.curve a.1 (C.parameter a 0) = C.site d (C.vertex G a.1 a.2.castSucc)
    simpa only [parameter,middleParameter_zero] using (C.site_vertex d a.1 a.2.castSucc).symm
  curve_one := by
    intro a
    change d.curve a.1 (C.parameter a 1) = C.site d (C.vertex G a.1 a.2.succ)
    simpa only [parameter,middleParameter_one] using (C.site_vertex d a.1 a.2.succ).symm
  interior_injective := by
    rintro ⟨e,j⟩ ⟨f,k⟩ s t sInside tInside same
    obtain ⟨rfl,time⟩ := d.interior_injective e f _ _
      (C.parameter_inside ⟨e,j⟩ s sInside) (C.parameter_inside ⟨f,k⟩ t tInside) same
    have eqjk := C.piece_eq_of_parameter_eq e j k sInside tInside time
    subst k
    exact ⟨rfl,(C.parameter_strict ⟨e,j⟩).injective time⟩
  interior_avoids := by
    rintro a t tInside (v | b) same
    · exact d.interior_avoids a.1 _ (C.parameter_inside a t tInside) v same
    · obtain ⟨e,j⟩ := a
      obtain ⟨f,k⟩ := b
      obtain ⟨rfl,time⟩ := d.interior_injective e f _ _
        (C.parameter_inside ⟨e,j⟩ t tInside) (C.cutTime_inside ⟨f,k⟩) same
      exact C.parameter_ne_row ⟨e,j⟩ t tInside (C.cutIndex ⟨e,k⟩) time

/-- The subdivided drawing places cut vertices on their edges. -/
theorem drawing_point_cut (d : PlaneDrawing G) (a : C.Cut) :
    (C.drawing d).point (Sum.inr a) = d.curve a.1 (C.time a.1 (C.cutIndex a)) := rfl

/-- The curves of the subdivided drawing are reparametrised pieces. -/
theorem drawing_curve (d : PlaneDrawing G) (a : C.Piece) (t : I) :
    (C.drawing d).curve a t = d.curve a.1 (C.parameter a t) := rfl

end OrderedEdgeCuts
end PlanarHom.MultiGraph

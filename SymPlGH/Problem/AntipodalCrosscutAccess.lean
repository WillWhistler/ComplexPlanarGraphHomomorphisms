module

public import SymPlGH.Problem.ProperDiskArcIsotopy
public import PlanarHom.PolygonalNormals
public import Mathlib.Analysis.Normed.MulAction

/-!
# An access arc alongside an antipodal crosscut

Straightening the crosscut while holding the rim fixed labels its
two sides. Negation interchanges those labels, so squaring is
injective on a single access arc.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval Polygonal

private theorem segment_neg_same_read (p : Plane) (t : I) :
    Path.segment (-p) p t = (2*(t : ℝ)-1) • p := by
  rw [Path.segment_apply,AffineMap.lineMap_apply_module']
  module

private theorem diameter_iff_cross_zero {p x : Plane} {r : ℝ}
    (positive : 0 < r) (radius : ‖p‖ = r) (within : x ∈ closedBall 0 r) :
    x ∈ range (Path.segment (-p) p) ↔ cross p x = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [segment_neg_same_read,cross_smul_right,cross_self,mul_zero]
  · intro parallel
    have pLive : p ≠ 0 := fun zero => positive.ne' (by simpa [zero] using radius.symm)
    obtain ⟨k,read⟩ := exists_smul_of_cross_eq_zero p x pLive parallel
    have length : ‖x‖ ≤ r := by simpa [mem_closedBall] using within
    have bounded : |k| ≤ 1 := by
      rw [read,norm_smul,Real.norm_eq_abs,radius] at length
      exact (mul_le_mul_iff_left₀ positive).mp (length.trans_eq (one_mul r).symm)
    obtain ⟨low,high⟩ := abs_le.mp bounded
    let t : I := ⟨(k+1)/2,by constructor <;> linarith⟩
    have coordinate : 2*(t : ℝ)-1 = k := by dsimp [t]; ring
    exact ⟨t,by rw [segment_neg_same_read,coordinate,← read]⟩

/-- An antipodally invariant proper crosscut through the centre supplies a
simple access arc avoiding both the cut and its own negative except at zero. -/
theorem exists_access_off_antipodalCrosscut {r : ℝ} (positive : 0 < r)
    {p : Plane} (radius : ‖p‖ = r) (cut : Path (-p) p) (simple : Function.Injective cut)
    (cutInside : ∀ t : I, Inside t → cut t ∈ ball 0 r)
    (cutCentre : cut PlaneDrawing.half = 0)
    (negClosed : ∀ x ∈ range cut, -x ∈ range cut) :
    ∃ access : C(I,Plane), access 0 = 0 ∧ Function.Injective access ∧
      (∀ t : I, 0 < t → access t ∉ range cut) ∧
      ∀ s t : I, access s = -access t → s = 0 ∧ t = 0 := by
  let H : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero r positive.ne'
  have disk : homeomorphicClosedDisk H = closedBall 0 r := by
    change (r • · : Plane → Plane) '' closedBall 0 1 = _
    rw [smul_image_closedBall positive.ne',smul_zero,Real.norm_of_nonneg positive.le,mul_one]
  have inner : interior (homeomorphicClosedDisk H) = ball 0 r := by
    rw [disk,interior_closedBall']
  have rim : frontier (homeomorphicClosedDisk H) = sphere 0 r := by
    rw [disk,frontier_closedBall']
  have atRim : p ∈ frontier (homeomorphicClosedDisk H) := by
    rw [rim]
    exact mem_sphere_zero_iff_norm.mpr radius
  have oppRim : -p ∈ frontier (homeomorphicClosedDisk H) := by
    rw [rim]
    exact mem_sphere_zero_iff_norm.mpr (norm_neg p |>.trans radius)
  have pLive : p ≠ 0 := fun zero => positive.ne' (by simpa [zero] using radius.symm)
  let diameter := Path.segment (-p) p
  have diameterSimple : Function.Injective diameter := by
    apply Path.segment_injective_of_ne
    intro equal
    have doubled : (2 : ℝ) • p = 0 := by
      calc
        (2 : ℝ) • p = p + p := two_smul ℝ p
        _ = -p + p := congrArg (fun x => x+p) equal.symm
        _ = 0 := neg_add_cancel p
    exact pLive ((smul_eq_zero.mp doubled).resolve_left (by norm_num))
  have diameterInside (t : I) (ht : Inside t) :
      diameter t ∈ interior (homeomorphicClosedDisk H) := by
    rw [inner,mem_ball_zero_iff,show diameter t = (2*(t : ℝ)-1) • p from segment_neg_same_read p t,
      norm_smul,Real.norm_eq_abs,radius]
    apply mul_lt_of_lt_one_left positive
    exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨slice,_,matchCut,fixed,_,_⟩ := exists_relativeDiskIsotopy_matchingProperArcs H
    cut diameter simple diameterSimple oppRim atRim (fun t ht => inner.symm ▸ cutInside t ht) diameterInside
  let h := slice 1
  have root : h 0 = 0 := by
    have read := matchCut PlaneDrawing.half
    rw [cutCentre] at read
    change h 0 = diameter PlaneDrawing.half at read
    rw [show diameter PlaneDrawing.half = 0 from by
      rw [show diameter PlaneDrawing.half = (2*(PlaneDrawing.half : ℝ)-1) • p
        from segment_neg_same_read p _]
      norm_num [PlaneDrawing.half]] at read
    exact read
  have reads : h '' range cut = range diameter := by
    rw [← Set.range_comp]
    apply congrArg range
    exact funext matchCut
  have fixOut {x : Plane} (outside : x ∉ ball 0 r) : h x = x := fixed 1 (inner.symm ▸ outside)
  have fits (x : Plane) : h x ∈ closedBall 0 r ↔ x ∈ closedBall 0 r := by
    constructor
    · intro hit
      by_contra outside
      rw [fixOut (fun inside => outside (ball_subset_closedBall inside))] at hit
      exact outside hit
    · intro hit
      by_contra outside
      have stays := fixOut (fun inside => outside (ball_subset_closedBall inside))
      apply outside
      rw [h.injective stays]
      exact hit
  let b : Plane := (-p.2,p.1)
  have normB : ‖b‖ = r := by
    change ‖(-p.2,p.1)‖ = _
    rw [Prod.norm_def,norm_neg,max_comm,← Prod.norm_def]
    exact radius
  have signB : 0 < cross p b := by
    change 0 < p.1*p.1 - p.2*(-p.2)
    by_contra! weak
    have eq1 : p.1 = 0 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
    have eq2 : p.2 = 0 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
    exact pLive (Prod.ext eq1 eq2)
  let region := closedBall (0 : Plane) r ∩ {x : Plane | 0 < cross p x}
  let action (x : Plane) := cross p (h (-h.symm x))
  have UOpen : IsOpen {x : Plane | action x < 0} := by
    apply isOpen_lt _ continuous_const
    change Continuous (fun x => cross p (h (-h.symm x)))
    unfold cross
    fun_prop
  have VOpen : IsOpen {x : Plane | 0 < action x} := by
    apply isOpen_lt continuous_const _
    change Continuous (fun x => cross p (h (-h.symm x)))
    unfold cross
    fun_prop
  have bHere : b ∈ region := ⟨mem_closedBall_zero_iff.mpr normB.le,signB⟩
  have bImage : action b < 0 := by
    have fixB : h b = b := fixOut (fun fit => normB.not_lt (mem_ball_zero_iff.mp fit))
    have fixOpp : h (-b) = -b := fixOut (fun fit => (norm_neg b |>.trans normB).not_lt
      (mem_ball_zero_iff.mp fit))
    have undo : h.symm b = b := h.symm_apply_eq.mpr fixB.symm
    change cross p (h (-h.symm b)) < 0
    rw [undo,fixOpp,cross_neg_right]
    exact neg_neg_of_pos signB
  have regionConnected : IsPreconnected region := by
    apply ((convex_closedBall (0 : Plane) r).inter _).isPreconnected
    intro x hx y hy a b ha hb sum
    change 0 < cross p (a • x + b • y)
    rw [cross_add_right,cross_smul_right,cross_smul_right]
    have xPos : 0 < cross p x := hx
    have yPos : 0 < cross p y := hy
    by_cases aPos : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos aPos xPos) (mul_nonneg hb yPos.le)
    · have bPos : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha xPos.le) (mul_pos bPos yPos)
  have actionNonzero (x : Plane) (xHere : x ∈ region) : action x ≠ 0 := by
    have localBall : h.symm x ∈ closedBall 0 r := (fits _).mp (by simpa using xHere.1)
    have reversed : -h.symm x ∈ closedBall 0 r := by simpa [mem_closedBall_zero_iff] using localBall
    intro zero
    have onDiameter := (diameter_iff_cross_zero positive radius ((fits _).mpr reversed)).mpr zero
    have onReversed : -h.symm x ∈ range cut := by
      obtain ⟨y,yOn,eq⟩ := reads.symm ▸ onDiameter
      exact h.injective eq ▸ yOn
    have onSource : h.symm x ∈ range cut := by simpa using negClosed _ onReversed
    have onTarget : x ∈ range diameter := reads ▸ (show x ∈ h '' range cut from
      ⟨h.symm x,onSource,h.apply_symm_apply x⟩)
    exact (ne_of_gt xHere.2) ((diameter_iff_cross_zero positive radius xHere.1).mp onTarget)
  have actionNegative : region ⊆ {x : Plane | action x < 0} := by
    apply (regionConnected.subset_or_subset UOpen VOpen _ _).resolve_right
    · intro h
      exact bImage.not_gt (h bHere)
    · rw [Set.disjoint_left]
      exact fun x first second => lt_asymm (show action x < 0 from first) (show 0 < action x from second)
    · intro x present
      rcases lt_or_gt_of_ne (actionNonzero x present) with low | high
      · exact Or.inl low
      · exact Or.inr high
  let straight := Path.segment (0 : Plane) b
  have straightRead (t : I) : straight t = (t : ℝ) • b := by
    rw [show straight t = AffineMap.lineMap 0 b (t : ℝ) from rfl,AffineMap.lineMap_apply_module',
      sub_zero,add_zero]
  have straightIn (t : I) (live : 0 < t) : straight t ∈ region := by
    rw [straightRead]
    refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg t.prop.1,normB]
      exact mul_le_of_le_one_left positive.le t.prop.2
    · change 0 < cross p ((t : ℝ) • b)
      rw [cross_smul_right]
      exact mul_pos live signB
  let access : C(I,Plane) := ⟨fun t => h.symm (straight t),h.symm.continuous.comp straight.continuous⟩
  have start : access 0 = 0 := by
    change h.symm (straight 0) = 0
    rw [straight.source,h.symm_apply_eq,root]
  have accessSimple : Function.Injective access := h.symm.injective.comp
    (Path.segment_injective_of_ne (fun equal => positive.ne' (by simpa [← equal] using normB.symm)))
  have coord (t : I) : h (access t) = straight t := h.apply_symm_apply _
  refine ⟨access,start,accessSimple,?_,?_⟩
  · intro t live on
    have inDia : straight t ∈ range diameter := reads ▸ ⟨access t,on,coord t⟩
    exact (ne_of_gt (straightIn t live).2)
      ((diameter_iff_cross_zero positive radius (straightIn t live).1).mp inDia)
  · intro s t equal
    by_cases sZero : s = 0
    · subst s
      have tZero : access t = access 0 := by
        rw [start] at equal ⊢
        exact neg_eq_zero.mp equal.symm
      exact ⟨rfl,accessSimple tZero⟩
    by_cases tZero : t = 0
    · subst t
      rw [start,neg_zero,← start] at equal
      exact (sZero (accessSimple equal)).elim
    have sPos : 0 < s := lt_of_le_of_ne bot_le (Ne.symm sZero)
    have tPos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm tZero)
    have positiveSide : 0 < cross p (straight s) := (straightIn s sPos).2
    have negativeSide : action (straight t) < 0 := actionNegative (straightIn t tPos)
    change cross p (h (-h.symm (straight t))) < 0 at negativeSide
    rw [← coord t,h.symm_apply_apply,← equal,coord s] at negativeSide
    exact (lt_asymm positiveSide negativeSide).elim

end PlanarHom.MultiGraph

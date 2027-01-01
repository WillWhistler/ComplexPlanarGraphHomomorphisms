module

public import SymPlGH.Problem.VertexStarLocalChart
public import SymPlGH.Problem.RoundRedexVertexDisk

/-!
# Closed vertex disks with exact original branch cuts

A smaller round disk in the local radial coordinates cuts each original
branch once. Its whole intersection with the drawing consists of those
retained segments.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set unitInterval RibbonDrawing RadialPottsAssemblyGeometry

variable {V E : Type*} {G : MultiGraph V E}

private theorem ray_segment_cut {a : Plane} {r : ℝ}
    (unit : rayLength a = 1) (positive : 0 < r) (small : r ≤ 1) :
    segment ℝ 0 a ∩ {x : Plane | rayLength x ≤ r} = segment ℝ 0 (r • a) := by
  have read (p : Plane) (t : I) : Path.segment 0 p t = (t : ℝ) • p := by
    rw [Path.segment_apply,AffineMap.lineMap_apply_module',sub_zero,add_zero]
  have radius (t : I) : rayLength ((t : ℝ) • a) = (t : ℝ) := by
    rw [rayLength_smul,abs_of_nonneg t.prop.1,unit,mul_one]
  rw [← Path.range_segment,← Path.range_segment]
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,inDisk⟩
    have clipped : (t : ℝ) ≤ r := by
      change rayLength (Path.segment 0 a t) ≤ r at inDisk
      rwa [read,radius] at inDisk
    let s : I := ⟨(t : ℝ)/r,div_nonneg t.prop.1 positive.le,(div_le_one positive).mpr clipped⟩
    refine ⟨s,?_⟩
    rw [read,read,smul_smul]
    change ((t : ℝ)/r * r) • a = (t : ℝ) • a
    rw [div_mul_cancel₀ _ positive.ne']
  · rintro ⟨s,rfl⟩
    have clipped : r*(s : ℝ) ≤ r := mul_le_of_le_one_right positive.le s.prop.2
    let t : I := ⟨r*(s : ℝ),mul_nonneg positive.le s.prop.1,clipped.trans small⟩
    have same : Path.segment 0 a t = Path.segment 0 (r • a) s := by
      rw [read,read,smul_smul]
      change (r*(s : ℝ)) • a = ((s : ℝ)*r) • a
      rw [mul_comm r]
    refine ⟨⟨t,same⟩,?_⟩
    change rayLength (Path.segment 0 (r • a) s) ≤ r
    rw [← same,read,radius]
    exact clipped

/-- A local straight-ray comparison gives an exact smaller closed
disk, retaining the cut times and all named support points. -/
theorem exists_vertexDisk_exactRays_of_chart (D : PlaneDrawing G) (v : V)
    {U : Set Plane}
    (radial :
      ∃ (F : Plane ≃ₜ Plane) (W : Set Plane)
          (direction : {a : Dart E // (G.dartPair a).1 = v} → Plane)
          (c : {a : Dart E // (G.dartPair a).1 = v} → I) (positive : ∀ a, 0 < c a),
          IsOpen W ∧ (0 : Plane) ∈ W ∧ W ⊆ F '' U ∧ F (D.point v) = 0 ∧
          Function.Injective direction ∧
          (∀ a, c a < half ∧ rayLength (direction a) = 1) ∧
          (∀ a (t : I), F (D.dartPath a.val (middleParameter 0 (c a) (positive a).le t)) =
            (t : ℝ) • direction a) ∧
          F '' D.support ∩ W = (⋃ a, segment ℝ (0 : Plane) (direction a)) ∩ W) :
    ∃ (H F : Plane ≃ₜ Plane) (r : ℝ)
      (direction : {a : Dart E // (G.dartPair a).1 = v} → Plane)
      (cut : {a : Dart E // (G.dartPair a).1 = v} → I) (positive : ∀ a, 0 < cut a),
      0 < r ∧
      homeomorphicClosedDisk H ⊆ U ∧
      F '' homeomorphicClosedDisk H = {x : Plane | rayLength x ≤ r} ∧
      D.point v ∈ interior (homeomorphicClosedDisk H) ∧ F (D.point v) = 0 ∧
      Function.Injective direction ∧
      (∀ a, cut a < half ∧ rayLength (direction a) = 1) ∧
      (∀ a (t : I), F (D.dartPath a.val (middleParameter 0 (cut a) (positive a).le t)) =
        ((r * (t : ℝ)) • direction a)) ∧
      (∀ a (t : I), t < cut a → D.dartPath a.val t ∈ interior (homeomorphicClosedDisk H)) ∧
      F '' (D.support ∩ homeomorphicClosedDisk H) = (⋃ a, segment ℝ (0 : Plane) (r • direction a)) ∧
      D.support ∩ frontier (homeomorphicClosedDisk H) = range (fun a => D.dartPath a.val (cut a)) := by
  obtain ⟨F,W,dir,c,cPos,openW,zeroW,insideU,root,dirs,properties,reads,support⟩ :=
    radial
  obtain ⟨δ,δpos,near⟩ := Metric.isOpen_iff.mp openW (0 : Plane) zeroW
  let r := min (δ/2) (1/2)
  have rPos : 0 < r := lt_min (half_pos δpos) (by norm_num)
  have rShort : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have rNear : r < δ := (min_le_left _ _).trans_lt (half_lt_self δpos)
  let B : Set Plane := {x | rayLength x ≤ r}
  have nearB : B ⊆ W := by
    intro x inside
    apply near
    rw [Metric.mem_ball,dist_zero_right]
    exact ((norm_le_rayLength x).trans inside).trans_lt rNear
  let chart := roundVertexDiskChart (0 : Plane) rPos
  let H := chart.trans F.symm
  have chartDisk : homeomorphicClosedDisk chart = B := by
    rw [homeomorphicClosedDisk_roundVertexDiskChart]
    simp only [sub_zero]
    rfl
  have disk : homeomorphicClosedDisk H = F ⁻¹' B := by
    change ((fun x => F.symm (chart x)) '' Metric.closedBall (0 : Plane) 1) = _
    rw [← image_image,← homeomorphicClosedDisk,chartDisk,F.symm.image_eq_preimage_symm]
    rfl
  have preimage_eq_image (A : Set Plane) : F ⁻¹' A = F.symm '' A := by
    simpa only [Homeomorph.symm_symm] using (F.symm.image_eq_preimage_symm A).symm
  have frontierRead : frontier (homeomorphicClosedDisk H) = F ⁻¹' {x : Plane | rayLength x = r} := by
    have rim : frontier (homeomorphicClosedDisk chart) = {x : Plane | rayLength x = r} := by
      rw [frontier_roundVertexDiskChart]
      simp only [sub_zero]
    rw [disk,← chartDisk,preimage_eq_image,← F.symm.image_frontier,rim,← preimage_eq_image]
  have interiorRead : interior (homeomorphicClosedDisk H) = F ⁻¹' {x : Plane | rayLength x < r} := by
    have inner : interior (homeomorphicClosedDisk chart) = {x : Plane | rayLength x < r} := by
      rw [interior_roundVertexDiskChart]
      simp only [sub_zero]
    rw [disk,← chartDisk,preimage_eq_image,← F.symm.image_interior,inner,← preimage_eq_image]
  let τ : I := ⟨r,rPos.le,rShort.le⟩
  let cut (a : {a : Dart E // (G.dartPair a).1 = v}) := middleParameter 0 (c a) (cPos a).le τ
  have increasing (a : {a : Dart E // (G.dartPair a).1 = v}) :
      StrictMono (middleParameter 0 (c a) (cPos a).le) := middleParameter_strictMono _ _ (cPos a)
  have positive (a : {a : Dart E // (G.dartPair a).1 = v}) : 0 < cut a := by
    simpa only [cut,middleParameter_zero] using increasing a (show (0 : I) < τ from rPos)
  have short (a : {a : Dart E // (G.dartPair a).1 = v}) : cut a < half :=
    ((middleParameter_bounds _ _ _ τ).2).trans_lt (properties a).1
  have timeRead (a : {a : Dart E // (G.dartPair a).1 = v}) (t : I) :
      middleParameter 0 (cut a) (positive a).le t =
        middleParameter 0 (c a) (cPos a).le
          ⟨r * (t : ℝ),mul_nonneg rPos.le t.prop.1,
            (mul_le_of_le_one_right rPos.le t.prop.2).trans rShort.le⟩ := by
    apply Subtype.ext
    dsimp [cut,middleParameter,τ]
    ring
  have clippedReads (a : {a : Dart E // (G.dartPair a).1 = v}) (t : I) :
      F (D.dartPath a.val (middleParameter 0 (cut a) (positive a).le t)) =
        (r * (t : ℝ)) • dir a := by
    rw [timeRead]
    exact reads a _
  have cutPoint (a : {a : Dart E // (G.dartPair a).1 = v}) :
      F (D.dartPath a.val (cut a)) = r • dir a := reads a τ
  have localSupport : F '' D.support ∩ B = ⋃ a, segment ℝ (0 : Plane) (r • dir a) := by
    have fit : W ∩ B = B := inter_eq_right.mpr nearB
    calc
      F '' D.support ∩ B = (F '' D.support ∩ W) ∩ B := by rw [inter_assoc,fit]
      _ = (⋃ a, segment ℝ (0 : Plane) (dir a)) ∩ B := by rw [support,inter_assoc,fit]
      _ = _ := by
        rw [iUnion_inter]
        congr 1
        funext a
        exact ray_segment_cut (properties a).2 rPos rShort.le
  refine ⟨H,F,r,dir,cut,positive,rPos,?_,?_,?_,root,dirs,
    fun a => ⟨short a,(properties a).2⟩,clippedReads,?_,?_,?_⟩
  · intro x hx
    rw [disk] at hx
    obtain ⟨y,yIn,equal⟩ := insideU (nearB hx)
    exact F.injective equal ▸ yIn
  · rw [disk,Set.image_preimage_eq _ F.surjective]
  · rw [interiorRead]
    change rayLength (F (D.point v)) < r
    simpa [root,rayLength] using rPos
  · intro a t before
    obtain ⟨s,read⟩ := middleParameter_surjective_Icc 0 (cut a) (positive a) bot_le before.le
    have shortOfOne : (s : ℝ) < 1 := by
      by_contra off
      have atOne : s = 1 := Subtype.ext (le_antisymm s.prop.2 (le_of_not_gt off))
      rw [atOne,middleParameter_one] at read
      exact (ne_of_gt before) read
    rw [interiorRead,← read]
    change rayLength (F (D.dartPath a.val (middleParameter 0 (cut a) (positive a).le s))) < r
    rw [clippedReads,rayLength_smul,abs_of_nonneg (mul_nonneg rPos.le s.prop.1),
      (properties a).2,mul_one]
    simpa only [mul_one] using mul_lt_mul_of_pos_left shortOfOne rPos
  · rw [disk,Set.image_inter F.injective,Set.image_preimage_eq _ F.surjective]
    exact localSupport
  · ext x
    constructor
    · rintro ⟨inSupport,on⟩
      have rad : rayLength (F x) = r := by
        rw [frontierRead] at on
        exact on
      have mapped : F x ∈ F '' D.support ∩ B := ⟨⟨x,inSupport,rfl⟩,rad.le⟩
      rw [localSupport] at mapped
      obtain ⟨a,inRay⟩ := mem_iUnion.mp mapped
      rw [← Path.range_segment] at inRay
      obtain ⟨t,read⟩ := inRay
      rw [Path.segment_apply,AffineMap.lineMap_apply_module',sub_zero,add_zero,smul_smul] at read
      have ht : (t : ℝ) = 1 := by
        rw [← read,rayLength_smul,abs_of_nonneg (mul_nonneg t.prop.1 rPos.le),(properties a).2,
          mul_one] at rad
        exact (mul_left_inj' rPos.ne').mp (rad.trans (one_mul r).symm)
      refine ⟨a,F.injective ?_⟩
      rw [cutPoint,← read,ht,one_mul]
    · rintro ⟨a,rfl⟩
      refine ⟨Or.inr (mem_iUnion.mpr ⟨a.val.1,?_⟩),?_⟩
      · by_cases forward : a.val.2 = true
        · refine ⟨cut a,?_⟩
          change D.curve a.val.1 (cut a) = D.dartPath a.val (cut a)
          simp [PlaneDrawing.dartPath,forward]
        · refine ⟨σ (cut a),?_⟩
          change D.curve a.val.1 (σ (cut a)) = D.dartPath a.val (cut a)
          simp [PlaneDrawing.dartPath,forward]
      · rw [frontierRead]
        change rayLength (F (D.dartPath a.val (cut a))) = r
        rw [cutPoint,rayLength_smul,abs_of_pos rPos,(properties a).2,mul_one]

end PlanarHom.MultiGraph.PlaneDrawing

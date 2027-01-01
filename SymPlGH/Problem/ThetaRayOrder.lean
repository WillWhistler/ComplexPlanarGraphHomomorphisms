module

public import SymPlGH.Problem.PolygonalThetaOrder
public import PlanarHom.OccurrenceKasteleynCircleClippingBridge

/-!
# The theta order on prescribed actual ray directions

Changing the omitted pole of a positively oriented circle chart
does not change the cyclic order of a triple. The polygonal
theta therefore reads the given outgoing germ rays, even when
the two measured charts use different omitted poles.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.CirclePoleChart

open MultiGraph RadialPottsAssemblyGeometry

private theorem cyclicHeightOrder_rotate (a b c : ℝ) :
    CyclicHeightOrder b c a ↔ CyclicHeightOrder a b c := by
  unfold CyclicHeightOrder
  tauto

private theorem increasing_recut_cyclic {a b c cut : ℝ} (ab : a < b) (bc : b < c)
    (aOff : a ≠ cut) (bOff : b ≠ cut) (cOff : c ≠ cut) :
    let h (t : ℝ) := (1+cut*t)/(cut-t)
    CyclicHeightOrder (h a) (h b) (h c) := by
  dsimp only
  rcases lt_or_gt_of_ne aOff with aLow | aHigh
  · rcases lt_or_gt_of_ne bOff with bLow | bHigh
    · rcases lt_or_gt_of_ne cOff with cLow | cHigh
      · exact Or.inl ⟨recutHeight_lt_on_side ab (Or.inl ⟨aLow,bLow⟩),
          recutHeight_lt_on_side bc (Or.inl ⟨bLow,cLow⟩)⟩
      · exact Or.inr (Or.inr ⟨recutHeight_lt_across cHigh aLow,recutHeight_lt_on_side ab (Or.inl ⟨aLow,bLow⟩)⟩)
    · exact Or.inr (Or.inl ⟨recutHeight_lt_on_side bc (Or.inr ⟨bHigh,bHigh.trans bc⟩),
        recutHeight_lt_across (bHigh.trans bc) aLow⟩)
  · exact Or.inl ⟨recutHeight_lt_on_side ab (Or.inr ⟨aHigh,aHigh.trans ab⟩),
      recutHeight_lt_on_side bc (Or.inr ⟨aHigh.trans ab,aHigh.trans (ab.trans bc)⟩)⟩

private theorem cyclic_to_recut {a b c cut : ℝ}
    (old : CyclicHeightOrder a b c) (aOff : a ≠ cut) (bOff : b ≠ cut) (cOff : c ≠ cut) :
    let h (t : ℝ) := (1+cut*t)/(cut-t)
    CyclicHeightOrder (h a) (h b) (h c) := by
  rcases old with ⟨ab,bc⟩ | ⟨bc,ca⟩ | ⟨ca,ab⟩
  · exact increasing_recut_cyclic ab bc aOff bOff cOff
  · exact (cyclicHeightOrder_rotate _ _ _).mp (increasing_recut_cyclic bc ca bOff cOff aOff)
  · exact (cyclicHeightOrder_rotate _ _ _).mpr (increasing_recut_cyclic ca ab cOff aOff bOff)

private theorem cyclicHeightOrder_transport {pole next a b c : Plane}
    (unit : rayLength pole = 1) (nextUnit : rayLength next = 1)
    (aUnit : rayLength a = 1) (bUnit : rayLength b = 1) (cUnit : rayLength c = 1)
    (aOld : a ≠ pole) (bOld : b ≠ pole) (cOld : c ≠ pole)
    (aNew : a ≠ next) (bNew : b ≠ next) (cNew : c ≠ next)
    (read : CyclicHeightOrder (height pole a) (height pole b) (height pole c)) :
    CyclicHeightOrder (height next a) (height next b) (height next c) := by
  by_cases same : next = pole
  · exact same.symm ▸ read
  let cut := height pole next
  have recut (x : Plane) (circle : rayLength x = 1) (oldX : x ≠ pole) (newX : x ≠ next) :
      height pole x ≠ cut ∧ height next x = (1+cut*height pole x)/(cut-height pole x) := by
    have different : height pole x ≠ cut := fun equal => newX (height_injective unit circle nextUnit oldX same equal)
    refine ⟨different,?_⟩
    have formula := height_recut unit different
    rw [poleAtHeight_height unit circle oldX] at formula
    rw [show poleAtHeight pole cut = next from poleAtHeight_height unit nextUnit same] at formula
    exact formula
  have first := recut a aUnit aOld aNew
  have second := recut b bUnit bOld bNew
  have third := recut c cUnit cOld cNew
  rw [first.2,second.2,third.2]
  exact cyclic_to_recut read first.1 second.1 third.1

/-- Changing an omitted pole rotates the finite order and preserves
the oriented comparison of the three actual circle directions. -/
theorem cyclicHeightOrder_pole_iff {pole next a b c : Plane}
    (unit : rayLength pole = 1) (nextUnit : rayLength next = 1)
    (aUnit : rayLength a = 1) (bUnit : rayLength b = 1) (cUnit : rayLength c = 1)
    (aOld : a ≠ pole) (bOld : b ≠ pole) (cOld : c ≠ pole)
    (aNew : a ≠ next) (bNew : b ≠ next) (cNew : c ≠ next) :
    CyclicHeightOrder (height pole a) (height pole b) (height pole c) ↔
      CyclicHeightOrder (height next a) (height next b) (height next c) :=
  ⟨cyclicHeightOrder_transport unit nextUnit aUnit bUnit cUnit aOld bOld cOld aNew bNew cNew,
    cyclicHeightOrder_transport nextUnit unit aUnit bUnit cUnit aNew bNew cNew aOld bOld cOld⟩

end PlanarHom.CirclePoleChart

namespace PlanarHom.MultiGraph.PolygonalDrawing

open Kasteleyn RadialPottsAssemblyGeometry PlanarityLRRealization TwoSidedStripData CirclePoleChart
open unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}

private theorem circleRay_pos_smul (ray : Plane) (r : ℝ) (positive : 0 < r) (nonzero : ray ≠ 0) :
    circleRay (r • ray) = circleRay ray := by
  unfold circleRay
  rw [rayLength_smul,abs_of_pos positive]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp [positive.ne',(rayLength_pos_of_ne_zero nonzero).ne']

private theorem normalizedFan_central_ray {d : PolygonalDrawing G} {D : d.TwoSidedStripData}
    {positive : Bool} {rays : Dart E → Plane} (F : ∀ a, D.EndpointFan positive a (rays a))
    (nonzero : ∀ a, rays a ≠ 0) (a : Dart E) : normalizedFan F a 0 = circleRay (rays a) := by
  change circleRay ((F a).direction 0) = _
  rw [EndpointFan.direction,zero_smul,add_zero]
  exact circleRay_pos_smul _ _ (F a).scale_pos (nonzero a)

private theorem chartHeight_central_ray {d : PolygonalDrawing G} {D : d.TwoSidedStripData}
    {positive : Bool} {rays : Dart E → Plane} (F : ∀ a, D.EndpointFan positive a (rays a))
    (nonzero : ∀ a, rays a ≠ 0) {v : V} (H : HostFanChart F v) (a : HostDart G v) :
    H.height a 0 = height H.pole (circleRay (rays a.val)) := by
  have central := normalizedFan_central_ray F nonzero a.val
  have seen := H.realizes a 0
  change diskMap (0,H.height a 0) = rotate H.pole (normalizedFan F a.val 0) at seen
  rw [central] at seen
  have off := H.gap a 0
  change normalizedFan F a.val 0 ≠ H.pole at off
  rw [central] at off
  exact congrArg Prod.snd (diskMap_injOn (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 0 from le_rfl)
    (seen.trans (height_realizes H.pole_circle (circleRay_rayLength (nonzero a.val)) off).symm))

/-- Given the original polygonal theta and its actual outgoing
germs, any two positively oriented charts omitting those rays
read opposite cyclic orders. The signed strip is derived on the
same drawing by curve-preserving polygonal refinement. -/
theorem theta_cyclicRayOrder (drawing : PolygonalDrawing G) {x y : V} (apart : x ≠ y)
    (edge : Fin 3 → E) (injective : Function.Injective edge)
    (starts : ∀ i, G.src (edge i) = x) (ends : ∀ i, G.dst (edge i) = y)
    (rays : Dart E → Plane) (nonzero : ∀ a, rays a ≠ 0)
    (germs : ∀ a, StraightGerm (drawing.drawing.dartPath a) (drawing.drawing.point (G.dartPair a).1) (rays a))
    (p q : Plane) (pCircle : rayLength p = 1) (qCircle : rayLength q = 1)
    (pAway : ∀ i, circleRay (rays (edge i,true)) ≠ p)
    (qAway : ∀ i, circleRay (rays (edge i,false)) ≠ q) :
    let a (i : Fin 3) := height p (circleRay (rays (edge i,true)))
    let b (i : Fin 3) := height q (circleRay (rays (edge i,false)))
    CyclicHeightOrder (a 0) (a 1) (a 2) ↔ CyclicHeightOrder (b 0) (b 2) (b 1) := by
  obtain ⟨D,F,supply⟩ := drawing.exists_refined_fans_and_circleClippings false rays germs
  obtain ⟨C⟩ := supply (ContinuousMap.id I) Function.injective_id
  obtain ⟨H⟩ := C.exists_hostFanChart x
  obtain ⟨J⟩ := C.exists_hostFanChart y
  let source (i : Fin 3) : HostDart G x := ⟨(edge i,true),starts i⟩
  let target (i : Fin 3) : HostDart G y := ⟨(edge i,false),ends i⟩
  let a (i : Fin 3) := circleRay (rays (edge i,true))
  let b (i : Fin 3) := circleRay (rays (edge i,false))
  have aUnit (i : Fin 3) : rayLength (a i) = 1 := circleRay_rayLength (nonzero _)
  have bUnit (i : Fin 3) : rayLength (b i) = 1 := circleRay_rayLength (nonzero _)
  have aNew (i : Fin 3) : a i ≠ H.pole := by
    have off := H.gap (source i) 0
    change normalizedFan F (edge i,true) 0 ≠ H.pole at off
    rwa [normalizedFan_central_ray F nonzero] at off
  have bNew (i : Fin 3) : b i ≠ J.pole := by
    have off := J.gap (target i) 0
    change normalizedFan F (edge i,false) 0 ≠ J.pole at off
    rwa [normalizedFan_central_ray F nonzero] at off
  have paired := C.theta_cyclicOrder apart H J edge injective starts ends
  change CyclicHeightOrder (H.height (source 0) 0) (H.height (source 1) 0) (H.height (source 2) 0) ↔
    CyclicHeightOrder (J.height (target 0) 0) (J.height (target 2) 0) (J.height (target 1) 0) at paired
  simp only [chartHeight_central_ray F nonzero] at paired
  exact (cyclicHeightOrder_pole_iff pCircle H.pole_circle (aUnit 0) (aUnit 1) (aUnit 2)
    (pAway 0) (pAway 1) (pAway 2) (aNew 0) (aNew 1) (aNew 2)).trans (paired.trans
      (cyclicHeightOrder_pole_iff J.pole_circle qCircle (bUnit 0) (bUnit 2) (bUnit 1)
        (bNew 0) (bNew 2) (bNew 1) (qAway 0) (qAway 2) (qAway 1)))

end PlanarHom.MultiGraph.PolygonalDrawing

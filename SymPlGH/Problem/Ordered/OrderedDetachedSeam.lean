module

public import SymPlGH.Problem.Ordered.OrderedBoundarySeam
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.BasedRimChart
public import SymPlGH.Problem.RoundRimPieceComparison
public import SymPlGH.Problem.ClosedFaceBoundaryExtension
public import SymPlGH.Problem.Ordered.OrderedBoundaryAlignment
public import SymPlGH.Problem.BasedBodyOrientation
public import SymPlGH.Problem.OrientedRibbonCharts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import SymPlGH.Problem.Ordered.OrderedAmbientRimSign
public import SymPlGH.Problem.SquareCornerRimClock

/-!
# Separate the two copies of a marked seam in the same measured room

The two copies of each joined mark are linked by a directed open
connector. Kept marks have the same order as in the ordinary seam.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.OrderedPortDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.CirclePoleChart
open PlanarHom.RadialPottsAssemblyGeometry
open Set unitInterval RibbonDrawing PlaneOrientation

abbrev upper : Set Plane := {p | 0 ≤ p.2}
theorem support_upper {V E : Type} {G : MultiGraph V E} {n : ℕ}
    {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports) : D.drawing.support ⊆ upper := by
  rintro p (⟨v,rfl⟩ | h)
  · exact D.nonnegative v
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h
  rcases eq_or_ne t 0 with rfl | nonzero
  · rw [D.drawing.curve_zero]
    exact D.nonnegative _
  rcases eq_or_ne t 1 with rfl | nonone
  · rw [D.drawing.curve_one]
    exact D.nonnegative _
  exact (D.curves e t (PlaneDrawing.inside_of_ne_endpoints nonzero nonone)).le


def mapOnSupport {V E : Type} {G : MultiGraph V E} (d : PlaneDrawing G)
    (f : Plane → Plane) {s : Set Plane} (continuous : ContinuousOn f s) (injective : InjOn f s)
    (within : d.support ⊆ s) : PlaneDrawing G := by
  have vertex (v : V) : d.point v ∈ s := within (Or.inl (mem_range_self v))
  have edge (e : E) (t : I) : d.curve e t ∈ s :=
    within (Or.inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩))
  exact {
    point := f ∘ d.point
    point_injective := fun _ _ h => d.point_injective (injective (vertex _) (vertex _) h)
    curve := fun e => ⟨f ∘ d.curve e,continuous.comp_continuous (d.curve e).continuous (edge e)⟩
    curve_zero := fun e => congrArg f (d.curve_zero e)
    curve_one := fun e => congrArg f (d.curve_one e)
    interior_injective := fun e g t u ht hu h => d.interior_injective e g t u ht hu
      (injective (edge e t) (edge g u) h)
    interior_avoids := fun e t ht v h => d.interior_avoids e t ht v (injective (edge e t) (vertex v) h) }
theorem mapOnSupport_support {V E : Type} {G : MultiGraph V E} (d : PlaneDrawing G)
    (f : Plane → Plane) {s : Set Plane} (continuous : ContinuousOn f s) (injective : InjOn f s)
    (within : d.support ⊆ s) :
    (mapOnSupport d f continuous injective within).support = f '' d.support := by
  ext p
  constructor
  · rintro (⟨v,rfl⟩ | hit)
    · exact ⟨d.point v,Or.inl (mem_range_self v),rfl⟩
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp hit
      exact ⟨d.curve e t,Or.inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩),rfl⟩
  · rintro ⟨p,(⟨v,rfl⟩ | hit),rfl⟩
    · exact Or.inl ⟨v,rfl⟩
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp hit
      exact Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)

def gutter (face : Bool) (align : C(ℝ,ℝ)) : C(Plane,Plane) :=
  ⟨fun p =>
    let g := quadrant 0 face (align p.1,p.2)
    (g.1 + if face then 1 else -1,g.2), by
      have grid : Continuous (fun p : Plane => (align p.1,p.2)) :=
        (align.continuous.comp continuous_fst).prodMk continuous_snd
      exact (((quadrant 0 face).continuous.comp grid).fst.add continuous_const).prodMk
        ((quadrant 0 face).continuous.comp grid).snd⟩

theorem gutter_injective (face : Bool) {align : C(ℝ,ℝ)}
    (mono : StrictMono align) : Function.Injective (gutter face align) := by
  intro p z eq
  have horizontal := congrArg (fun r : Plane => r.1) eq
  have vertical := congrArg (fun r : Plane => r.2) eq
  have atFold : quadrant 0 face (align p.1,p.2) = quadrant 0 face (align z.1,z.2) :=
    Prod.ext (add_right_cancel horizontal) vertical
  have grid := quadrant_injective 0 face atFold
  have first := congrArg (fun r : Plane => r.1) grid
  have second := congrArg (fun r : Plane => r.2) grid
  exact Prod.ext (mono.injective first) second

def portGrid {a b : ℕ} (i : Fin (a+b)) : ℝ := (i.val : ℝ) - a + 1/2

theorem portGrid_order {a b : ℕ} : StrictMono (@portGrid a b) := by
  intro i j lt
  have h : (i.val : ℝ) < j.val := by exact_mod_cast lt
  unfold portGrid
  linarith

def semiStrip (face : Bool) : Set Plane := {p | 0 ≤ p.2 ∧ if face then 1 ≤ p.1 else p.1 ≤ -1}

theorem gutter_inStrip (face : Bool) (align : C(ℝ,ℝ)) {p : Plane} (h : p ∈ upper) :
    gutter face align p ∈ semiStrip face := by
  have mx : 0 ≤ max (-(align p.1)) 0 := le_max_right _ _
  have my : 0 ≤ max (align p.1) 0 := le_max_right _ _
  cases face
  · change 0 ≤ max (align p.1 - 0) 0 + p.2 ∧ -(max (0 - align p.1) 0 + p.2) + -1 ≤ -1
    simp only [sub_zero,zero_sub]
    exact ⟨add_nonneg my h,by linarith [add_nonneg mx h]⟩
  · change 0 ≤ max (align p.1 - 0) 0 + p.2 ∧ 1 ≤ max (0 - align p.1) 0 + p.2 + 1
    simp only [sub_zero,zero_sub]
    exact ⟨add_nonneg my h,by linarith [add_nonneg mx h]⟩

theorem exists_seamFlank {a b : ℕ} {V E : Type} {G : MultiGraph V E}
    {ports : Fin (a+b) ↪ V} (D : OrderedPortDrawing G ports) (face : Bool) :
    ∃ d : PlaneDrawing G, d.support ⊆ semiStrip face ∧
      (∀ i : Fin a, d.point (ports (Fin.castAdd b i)) =
        (if face then 1 - portGrid (Fin.castAdd b i) else portGrid (Fin.castAdd b i) - 1,0)) ∧
      (∀ j : Fin b, d.point (ports (Fin.natAdd a j)) = (if face then 1 else -1,(j.val : ℝ)+1/2)) := by
  obtain ⟨f,mono,matchPort⟩ := exists_orderedBoundaryAlignment
    (fun i => (D.drawing.point (ports i)).1) portGrid D.order portGrid_order
  let g := gutter face f
  let draw := mapOnSupport D.drawing g g.continuous.continuousOn
    (gutter_injective face mono).injOn (support_upper D)
  refine ⟨draw,?_,?_,?_⟩
  · rw [show draw.support = g '' D.drawing.support from mapOnSupport_support ..]
    rintro _ ⟨p,h,rfl⟩
    exact gutter_inStrip face f (support_upper D h)
  · intro i
    have before : portGrid (Fin.castAdd b i) < 0 := by
      have h : (i.val : ℝ)+1 ≤ a := by exact_mod_cast i.isLt
      change (i.val : ℝ)-a+1/2 < 0
      linarith
    change (let r := quadrant 0 face (f (D.drawing.point (ports (Fin.castAdd b i))).1,
      (D.drawing.point (ports (Fin.castAdd b i))).2)
      (r.1 + if face then 1 else -1,r.2)) = _
    rw [matchPort,D.axis,quadrant_kept rfl before]
    cases face <;> simp [sub_eq_add_neg,add_comm]
  · intro j
    have grid : portGrid (Fin.natAdd a j) = (j.val : ℝ) + 1/2 := by simp [portGrid]
    change (let p : Plane := (f (D.drawing.point (ports (Fin.natAdd a j))).1,
      (D.drawing.point (ports (Fin.natAdd a j))).2)
      let r := quadrant 0 face p
      (r.1 + if face then 1 else -1,r.2)) = _
    rw [matchPort,D.axis,grid]
    have positive : 0 ≤ (j.val : ℝ)+1/2 := by positivity
    let y : ℝ := (j.val : ℝ)+1/2
    change ((if face then max (0-y) 0 + 0 else -(max (0-y) 0 + 0)) + (if face then 1 else -1),
      max (y-0) 0 + 0) = (if face then 1 else -1, y)
    have zero : max (0-y) 0 = 0 := max_eq_right (sub_nonpos.mpr positive)
    have same : max (y-0) 0 = y := by rw [sub_zero,max_eq_left positive]
    rw [zero,same]
    cases face <;> norm_num

def middleCable {b : ℕ} (j : Fin b) : C(I,Plane) :=
  ⟨fun t => (2 * (t : ℝ) - 1, (j.val : ℝ) + 1/2),by fun_prop⟩

def keptTime {a b c : ℕ} (i : Fin (a+c)) : ℝ :=
  Fin.addCases (fun j => portGrid (Fin.castAdd b j)-1)
    (fun j => 1-portGrid (Fin.castAdd b j.rev)) i

theorem keptTime_order {a b c : ℕ} : StrictMono (@keptTime a b c) := by
  intro i j
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;>
    intro lt <;> simp only [keptTime,Fin.addCases_left,Fin.addCases_right]
  · exact sub_lt_sub_right (portGrid_order (show Fin.castAdd b u < Fin.castAdd b v from lt)) _
  · have hu : (u.val : ℝ) + 1 ≤ a := by exact_mod_cast u.isLt
    have hv : (v.rev.val : ℝ) + 1 ≤ c := by exact_mod_cast v.rev.isLt
    change (u.val : ℝ) - a + 1/2 - 1 < 1 - ((v.rev.val : ℝ) - c + 1/2)
    linarith
  · exfalso
    simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at lt
    omega
  · apply sub_lt_sub_left
    apply portGrid_order
    simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd,Fin.val_rev] at *
    omega

theorem disk_trans (H K : Plane ≃ₜ Plane) :
    homeomorphicClosedDisk (H.trans K) = K '' homeomorphicClosedDisk H :=
  (Set.image_image K H _).symm

theorem disk_trans_of_square {S : Plane ≃ₜ Plane}
    (shape : homeomorphicClosedDisk S = homeomorphicClosedDisk (Homeomorph.refl Plane))
    (M : Plane ≃ₜ Plane) :
    homeomorphicClosedDisk (S.trans M) = homeomorphicClosedDisk M := by
  rw [disk_trans,shape]
  change M '' (id '' Metric.closedBall (0 : Plane) 1) = homeomorphicClosedDisk M
  rw [Set.image_id]
  rfl

def boundedAxis (x : ℝ) : ℝ := Real.arctan x / (Real.pi/2)

theorem boundedAxis_mono : StrictMono boundedAxis :=
  fun _ _ h => (div_lt_div_iff_of_pos_right (by positivity)).mpr (Real.arctan_strictMono h)

theorem boundedAxis_between (x : ℝ) : -1 < boundedAxis x ∧ boundedAxis x < 1 := by
  have pos : (0 : ℝ) < Real.pi/2 := by positivity
  exact ⟨(lt_div_iff₀ pos).mpr (by linarith [Real.neg_pi_div_two_lt_arctan x]),
    (div_lt_iff₀ pos).mpr (by linarith [Real.arctan_lt_pi_div_two x])⟩

theorem boundedAxis_neg (x : ℝ) : boundedAxis (-x) = -boundedAxis x := by
  simp [boundedAxis,Real.arctan_neg,neg_div]

theorem boundedAxis_zero : boundedAxis 0 = 0 := by simp [boundedAxis]

theorem boundedAxis_one : boundedAxis 1 = 1/2 := by
  rw [boundedAxis,Real.arctan_one]
  field_simp [Real.pi_pos.ne']
  norm_num

theorem boundedAxis_negOne : boundedAxis (-1) = -(1/2) := by
  rw [boundedAxis_neg,boundedAxis_one]

def boundedPlane : C(Plane,Plane) :=
  ⟨fun p => (boundedAxis p.1,boundedAxis p.2),
    (show Continuous boundedAxis from Real.continuous_arctan.div_const _).prodMap
      (show Continuous boundedAxis from Real.continuous_arctan.div_const _)⟩

theorem boundedPlane_inj : Function.Injective boundedPlane := by
  intro p q eq
  have x := congrArg (fun p : Plane => p.1) eq
  have y := congrArg (fun p : Plane => p.2) eq
  exact Prod.ext (boundedAxis_mono.injective x) (boundedAxis_mono.injective y)

def roomBox (a d : ℝ) (wide : a ≠ 0) : Plane ≃ₜ Plane :=
  (affineHomeomorph a d wide).prodCongr (affineHomeomorph (1/2) (1/2) (by norm_num))

abbrev parentBox : Plane ≃ₜ Plane := roomBox 1 0 one_ne_zero

abbrev childBox (side : Bool) : Plane ≃ₜ Plane :=
  if side then roomBox (-(1/4)) (3/4) (by norm_num) else roomBox (1/4) (-(3/4)) (by norm_num)

theorem positiveRoomBox_sign (a d : ℝ) (positive : 0 < a) :
    planeSign (roomBox a d positive.ne') = 1 := by
  let x := Real.sqrt a
  let y := Real.sqrt (1/2 : ℝ)
  have xp : 0 < x := Real.sqrt_pos.2 positive
  have yp : 0 < y := Real.sqrt_pos.2 (by norm_num)
  let X := affineHomeomorph x (d/(x+1)) xp.ne'
  let Y := affineHomeomorph y ((1/2)/(y+1)) yp.ne'
  let root := X.prodCongr Y
  have root_square : root.trans root = roomBox a d positive.ne' := by
    apply Homeomorph.ext
    intro p
    apply Prod.ext
    · change x*(x*p.1+d/(x+1))+d/(x+1) = a*p.1+d
      have xs : x*x = a := Real.mul_self_sqrt positive.le
      have adjust : x*(d/(x+1))+d/(x+1) = d := by
        field_simp [(by linarith : x+1 ≠ 0)]
      rw [mul_add,← mul_assoc,xs,add_assoc,adjust]
    · change y*(y*p.2+(1/2)/(y+1))+(1/2)/(y+1) = (1/2)*p.2+1/2
      have ys : y*y = (1/2 : ℝ) := Real.mul_self_sqrt (by norm_num)
      have adjust : y*((1/2)/(y+1))+(1/2)/(y+1) = 1/2 := by
        field_simp [(by linarith : y+1 ≠ 0)]
      rw [mul_add,← mul_assoc,ys,add_assoc,adjust]
  rw [← root_square,planeSign_trans]
  rcases planeSign_cases root with sign | sign <;> rw [sign] <;> decide

theorem parentBox_sign : planeSign parentBox = 1 :=
  positiveRoomBox_sign 1 0 (by norm_num)

theorem childBox_sign (s : Bool) : planeSign (childBox s) = if s then -1 else 1 := by
  cases s
  · exact positiveRoomBox_sign (1/4) (-(3/4)) (by norm_num)
  · let swap := Homeomorph.prodComm ℝ ℝ
    let reflectLeft := (swap.symm.trans reflectHeight).trans swap
    have same : childBox true = reflectLeft.trans (roomBox (1/4) (3/4) (by norm_num)) := by
      apply Homeomorph.ext
      intro p
      apply Prod.ext
      · change (-(1/4) : ℝ)*p.1+3/4 = (1/4)*(-p.1)+3/4
        ring
      · rfl
    rw [same,planeSign_trans,planeSign_conjugate,planeSign_reflectHeight,
      positiveRoomBox_sign (1/4) (3/4) (by norm_num),mul_one]
    rfl

theorem roomBox_mem (a d : ℝ) (wide : a ≠ 0) (p : Plane) :
    p ∈ homeomorphicClosedDisk (roomBox a d wide) ↔
      |(p.1-d)/a| ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  let z : Plane := ((p.1-d)/a,2*p.2-1)
  have eval : roomBox a d wide z = p := by
    apply Prod.ext
    · change a*((p.1-d)/a)+d = p.1
      rw [mul_comm a,div_mul_cancel₀ _ wide,sub_add_cancel]
    · change (1/2)*(2*p.2-1)+1/2 = p.2
      ring
  rw [← eval]
  change roomBox a d wide z ∈ (roomBox a d wide) '' Metric.closedBall 0 1 ↔ _
  rw [(roomBox a d wide).injective.mem_set_image,eval,Metric.mem_closedBall,dist_zero_right,
    Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  change (|(p.1-d)/a| ≤ 1 ∧ |2*p.2-1| ≤ 1) ↔ _
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨lo,hi⟩ := abs_le.mp y
    exact ⟨x,by linarith,by linarith⟩
  · rintro ⟨x,lo,hi⟩
    exact ⟨x,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem parentBox_mem (p : Plane) :
    p ∈ homeomorphicClosedDisk parentBox ↔ -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [parentBox,roomBox_mem,sub_zero,div_one,abs_le]
  exact and_assoc

theorem childBox_mem (side : Bool) (p : Plane) :
    p ∈ homeomorphicClosedDisk (childBox side) ↔
      (if side then (1/2 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 else -1 ≤ p.1 ∧ p.1 ≤ -(1/2)) ∧
      0 ≤ p.2 ∧ p.2 ≤ 1 := by
  cases side
  · change p ∈ homeomorphicClosedDisk (roomBox (1/4) (-(3/4)) (by norm_num)) ↔ _
    rw [roomBox_mem,abs_le]
    simp only [Bool.false_eq_true,ite_false]
    constructor
    · rintro ⟨⟨lo,hi⟩,y⟩
      exact ⟨⟨by linarith,by linarith⟩,y⟩
    · rintro ⟨⟨lo,hi⟩,y⟩
      exact ⟨⟨by linarith,by linarith⟩,y⟩
  · change p ∈ homeomorphicClosedDisk (roomBox (-(1/4)) (3/4) (by norm_num)) ↔ _
    rw [roomBox_mem,abs_le]
    simp only [ite_true]
    constructor
    · rintro ⟨⟨lo,hi⟩,y⟩
      exact ⟨⟨by linarith,by linarith⟩,y⟩
    · rintro ⟨⟨lo,hi⟩,y⟩
      exact ⟨⟨by linarith,by linarith⟩,y⟩

theorem childBox_inParent (side : Bool) :
    homeomorphicClosedDisk (childBox side) ⊆ homeomorphicClosedDisk parentBox := by
  intro p h
  rw [childBox_mem] at h
  rw [parentBox_mem]
  cases side
  · exact ⟨h.1.1,h.1.2.trans (by norm_num),h.2⟩
  · exact ⟨(by norm_num : (-1 : ℝ) ≤ 1/2).trans h.1.1,h.1.2,h.2⟩

theorem boundedPlane_parent {p : Plane} (h : p ∈ upper) :
    boundedPlane p ∈ homeomorphicClosedDisk parentBox := by
  rw [parentBox_mem]
  exact ⟨(boundedAxis_between p.1).1.le,(boundedAxis_between p.1).2.le,
    boundedAxis_zero ▸ boundedAxis_mono.monotone h,(boundedAxis_between p.2).2.le⟩

theorem boundedPlane_child (side : Bool) {p : Plane} (h : p ∈ semiStrip side) :
    boundedPlane p ∈ homeomorphicClosedDisk (childBox side) := by
  have y : 0 ≤ boundedAxis p.2 := boundedAxis_zero ▸ boundedAxis_mono.monotone h.1
  rw [childBox_mem]
  cases side
  · exact ⟨⟨(boundedAxis_between p.1).1.le,boundedAxis_negOne ▸ boundedAxis_mono.monotone h.2⟩,
      y,(boundedAxis_between p.2).2.le⟩
  · exact ⟨⟨boundedAxis_one ▸ boundedAxis_mono.monotone h.2,(boundedAxis_between p.1).2.le⟩,
      y,(boundedAxis_between p.2).2.le⟩

theorem boundedPlane_between {p : Plane} (lo : -1 < p.1) (hi : p.1 < 1) (side : Bool) :
    boundedPlane p ∉ homeomorphicClosedDisk (childBox side) := by
  intro h
  rw [childBox_mem] at h
  cases side
  · exact (not_lt_of_ge h.1.2) (boundedAxis_negOne ▸ boundedAxis_mono lo)
  · exact (not_lt_of_ge h.1.1) (boundedAxis_one ▸ boundedAxis_mono hi)

def keptChildX {a b : ℕ} (i : Fin a) : ℝ :=
  4*boundedAxis (portGrid (Fin.castAdd b i)-1) + 3

theorem keptChildX_between {a b : ℕ} (i : Fin a) : -1 < keptChildX (b := b) i ∧ keptChildX (b := b) i < 1 := by
  have before : portGrid (Fin.castAdd b i) < 0 := by
    have lt : (i.val : ℝ)+1 ≤ a := by exact_mod_cast i.isLt
    change (i.val : ℝ)-a+1/2 < 0
    linarith
  have less : boundedAxis (portGrid (Fin.castAdd b i)-1) < -(1/2) :=
    boundedAxis_negOne ▸ boundedAxis_mono (show portGrid (Fin.castAdd b i)-1 < -1 by linarith)
  exact ⟨by unfold keptChildX; linarith [(boundedAxis_between (portGrid (Fin.castAdd b i)-1)).1],
    by unfold keptChildX; linarith⟩

def sharedChildY {b : ℕ} (j : Fin b) : ℝ := 2*boundedAxis ((j.val : ℝ)+1/2)-1

theorem sharedChildY_between {b : ℕ} (j : Fin b) : -1 < sharedChildY j ∧ sharedChildY j < 1 := by
  have high : 0 < boundedAxis ((j.val : ℝ)+1/2) :=
    boundedAxis_zero ▸ boundedAxis_mono (show (0 : ℝ) < (j.val : ℝ)+1/2 by positivity)
  exact ⟨by unfold sharedChildY; linarith,
    by unfold sharedChildY; linarith [(boundedAxis_between ((j.val : ℝ)+1/2)).2]⟩

def childClock {a b : ℕ} : Fin (a+b) → I :=
  Fin.append (fun i : Fin a => (⟨(3+keptChildX (b := b) i)/8,by
    have bounds := keptChildX_between (b := b) i
    constructor <;> linarith [bounds.1,bounds.2]⟩ : I))
    (fun j : Fin b => ⟨(5+sharedChildY j)/8,by
      have bounds := sharedChildY_between j
      constructor <;> linarith [bounds.1,bounds.2]⟩)

theorem childClock_sorted {a b : ℕ} : StrictMono (@childClock a b) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    intro lt <;> simp only [childClock,Fin.append_left,Fin.append_right]
  · have before := boundedAxis_mono (sub_lt_sub_right
      (portGrid_order (show Fin.castAdd b i < Fin.castAdd b j from lt)) 1)
    change (3+keptChildX (b := b) i)/8 < (3+keptChildX (b := b) j)/8
    unfold keptChildX
    linarith
  · change (3+keptChildX (b := b) i)/8 < (5+sharedChildY j)/8
    linarith [(keptChildX_between (b := b) i).2,(sharedChildY_between j).1]
  · exfalso
    simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at lt
    omega
  · have rank : (i.val : ℝ) < j.val := by
      exact_mod_cast Nat.lt_of_add_lt_add_left lt
    have before : boundedAxis ((i.val : ℝ)+1/2) < boundedAxis ((j.val : ℝ)+1/2) :=
      boundedAxis_mono (by linarith [rank])
    change (5+sharedChildY i)/8 < (5+sharedChildY j)/8
    unfold sharedChildY
    linarith

theorem childClock_live {a b : ℕ} (i : Fin (a+b)) : Inside (childClock i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [childClock,Fin.append_left,Fin.append_right]
  · have h := keptChildX_between (b := b) j
    constructor <;> linarith [h.1,h.2]
  · have h := sharedChildY_between j
    constructor <;> linarith [h.1,h.2]

theorem childKeptPoint {a b : ℕ} (S : Plane ≃ₜ Plane)
    (bottom : ∀ t : I, 1/4 ≤ (t : ℝ) → (t : ℝ) ≤ 1/2 →
      roundRimTraversal S 1 t = (-3+8*(t : ℝ),-1)) (side : Bool) (i : Fin a) :
    roundRimTraversal (S.trans (childBox side)) 1 (childClock (Fin.castAdd b i)) =
      boundedPlane (if side then 1-portGrid (Fin.castAdd b i) else portGrid (Fin.castAdd b i)-1,0) := by
  let t := childClock (Fin.castAdd b i)
  have read : (t : ℝ) = (3 + keptChildX (b := b) i)/8 := by simp [t,childClock]
  have h := keptChildX_between (b := b) i
  change childBox side (roundRimTraversal S 1 t) = _
  rw [bottom t (by rw [read]; linarith [h.1]) (by rw [read]; linarith [h.2]),read]
  have norm : -3+8*((3+keptChildX (b := b) i)/8) = keptChildX (b := b) i := by ring
  rw [norm]
  have odd : boundedAxis (1-portGrid (Fin.castAdd b i)) = -boundedAxis (portGrid (Fin.castAdd b i)-1) := by
    rw [← neg_sub, boundedAxis_neg]
  cases side
  · apply Prod.ext
    · change 1/4 * keptChildX (b := b) i + -(3/4) = boundedAxis (portGrid (Fin.castAdd b i)-1)
      unfold keptChildX
      ring
    · change (1/2 : ℝ) * (-1) + 1/2 = boundedAxis 0
      rw [boundedAxis_zero]
      norm_num
  · apply Prod.ext
    · change -(1/4) * keptChildX (b := b) i + 3/4 = boundedAxis (1-portGrid (Fin.castAdd b i))
      rw [odd]
      unfold keptChildX
      ring
    · change (1/2 : ℝ) * (-1) + 1/2 = boundedAxis 0
      rw [boundedAxis_zero]
      norm_num

theorem childSharedPoint {a b : ℕ} (S : Plane ≃ₜ Plane)
    (right : ∀ t : I, 1/2 ≤ (t : ℝ) → (t : ℝ) ≤ 3/4 →
      roundRimTraversal S 1 t = (1,-5+8*(t : ℝ))) (side : Bool) (j : Fin b) :
    roundRimTraversal (S.trans (childBox side)) 1 (childClock (Fin.natAdd a j)) =
      boundedPlane (if side then 1 else -1,(j.val : ℝ)+1/2) := by
  let t := childClock (Fin.natAdd a j)
  have read : (t : ℝ) = (5 + sharedChildY j)/8 := by simp [t,childClock]
  have h := sharedChildY_between j
  change childBox side (roundRimTraversal S 1 t) = _
  rw [right t (by rw [read]; linarith [h.1]) (by rw [read]; linarith [h.2]),read]
  have norm : -5+8*((5+sharedChildY j)/8) = sharedChildY j := by ring
  rw [norm]
  cases side
  · apply Prod.ext
    · change (1/4 : ℝ)*1+ -(3/4) = boundedAxis (-1)
      rw [boundedAxis_negOne]
      norm_num
    · change (1/2 : ℝ)*sharedChildY j + 1/2 = boundedAxis ((j.val : ℝ)+1/2)
      unfold sharedChildY
      ring
  · apply Prod.ext
    · change (-(1/4) : ℝ)*1+3/4 = boundedAxis 1
      rw [boundedAxis_one]
      norm_num
    · change (1/2 : ℝ)*sharedChildY j+1/2 = boundedAxis ((j.val : ℝ)+1/2)
      unfold sharedChildY
      ring

theorem exists_parentBoxAtRim {n : ℕ} (x : Fin n → ℝ)
    (bounds : ∀ i, -1 < x i ∧ x i < 1) (strict : StrictMono x)
    (S : Plane ≃ₜ Plane) (shape : homeomorphicClosedDisk S = homeomorphicClosedDisk (Homeomorph.refl Plane))
    (bottom : ∀ t : I, 1/4 ≤ (t : ℝ) → (t : ℝ) ≤ 1/2 →
      roundRimTraversal S 1 t = (-3+8*(t : ℝ),-1))
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin n → I)
    (live : ∀ i, Inside (time i)) (order : StrictMono time) :
    ∃ M : Plane ≃ₜ Plane,
      M '' homeomorphicClosedDisk parentBox = homeomorphicClosedDisk H ∧
      planeSign ((S.trans parentBox).trans M) = planeSign H ∧
      ∀ i, M (x i,0) = roundRimTraversal H base (time i) := by
  let before (i : Fin n) : I := ⟨(3+x i)/8,by constructor <;> linarith [(bounds i).1,(bounds i).2]⟩
  have beforeLive (i : Fin n) : Inside (before i) := by
    constructor
    · change (0 : ℝ) < (3+x i)/8
      linarith [(bounds i).1]
    · change (3+x i)/8 < (1 : ℝ)
      linarith [(bounds i).2]
  have beforeOrder : StrictMono before := by
    intro i j less
    change (3+x i)/8 < (3+x j)/8
    linarith [strict less]
  let parent := S.trans parentBox
  have parentShape : homeomorphicClosedDisk parent = homeomorphicClosedDisk parentBox :=
    disk_trans_of_square shape parentBox
  have point (i : Fin n) : roundRimTraversal parent 1 (before i) = (x i,0) := by
    change parentBox (roundRimTraversal S 1 (before i)) = _
    rw [bottom (before i) (by change (1/4 : ℝ) ≤ (3+x i)/8; linarith [(bounds i).1])
      (by change (3+x i)/8 ≤ (1/2 : ℝ); linarith [(bounds i).2])]
    apply Prod.ext
    · change 1*(-3+8*((3+x i)/8))+0 = x i
      ring
    · change (1/2 : ℝ)*(-1)+1/2 = 0
      norm_num
  obtain ⟨M, full, sign, read⟩ := exists_orderedAmbientRimMove parent H 1 base before time beforeOrder order beforeLive
      live
  rw [parentShape] at full
  exact ⟨M,full,sign,fun i => (congrArg M (point i).symm).trans (read i)⟩


/-- Both sides of one laid-out seam retain their own measured charts.
Their complete port rows are supplied in the original two contour orders. -/
structure DetachedSeamRooms {a b c : ℕ} {V W E F : Type}
    {G : MultiGraph V E} {J : MultiGraph W F}
    (left : Fin (a+b) ↪ V) (right : Fin (c+b) ↪ W)
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I) where
  first : PlaneDrawing G
  second : PlaneDrawing J
  link : Fin b → C(I,Plane)
  room : Bool → Plane ≃ₜ Plane
  firstTime : Fin (a+b) → I
  secondTime : Fin (c+b) → I
  firstFits : first.support ⊆ homeomorphicClosedDisk (room false)
  secondFits : second.support ⊆ homeomorphicClosedDisk (room true)
  contained : ∀ s, homeomorphicClosedDisk (room s) ⊆ homeomorphicClosedDisk H
  apart : Disjoint (homeomorphicClosedDisk (room false)) (homeomorphicClosedDisk (room true))
  firstClock : StrictMono firstTime
  secondClock : StrictMono secondTime
  firstLive : ∀ i, Inside (firstTime i)
  secondLive : ∀ i, Inside (secondTime i)
  firstRim : ∀ i, first.point (left i) = roundRimTraversal (room false) 1 (firstTime i)
  secondRim : ∀ i, second.point (right i) = roundRimTraversal (room true) 1 (secondTime i)
  firstOuter : ∀ i : Fin a, first.point (left (Fin.castAdd b i)) =
    roundRimTraversal H base (time (Fin.castAdd c i))
  secondOuter : ∀ i : Fin c, second.point (right (Fin.castAdd b i)) =
    roundRimTraversal H base (time (Fin.natAdd a i.rev))
  endpoints : ∀ j, link j 0 = first.point (left (Fin.natAdd a j)) ∧
    link j 1 = second.point (right (Fin.natAdd c j))
  inRoom : ∀ j, range (link j) ⊆ homeomorphicClosedDisk H
  clear : ∀ j t, Inside t → ∀ s, link j t ∉ homeomorphicClosedDisk (room s)
  separate : ∀ j k t u, Inside t → Inside u → link j t = link k u → j = k ∧ t = u

/-- The common band of the printed seam. The two child disks meet
opposite ends of the same closed rectangle. The lane read uses the
original longitudinal parameter of each connector. -/
structure DetachedSeamBand {b : ℕ} (parent : Plane ≃ₜ Plane) (room : Bool → Plane ≃ₜ Plane)
    (link : Fin b → C(I,Plane)) where
  chart : Plane ≃ₜ Plane
  progress : C(I,I)
  progressStrict : StrictMono progress
  progressZero : progress 0 = 0
  progressOne : progress 1 = 1
  level : Fin b → I
  levelStrict : StrictMono level
  levelLive : ∀ j, Inside (level j)
  lane : ∀ j t, link j t = chart (progress t,level j)
  inParent : ∀ x y : I, chart (x,y) ∈ homeomorphicClosedDisk parent
  atChild : ∀ s (x y : I), chart (x,y) ∈ homeomorphicClosedDisk (room s) ↔ x = if s then 1 else 0

def bandParameter (t : I) : ℝ := boundedAxis (2*(t : ℝ)-1)+1/2

theorem bandParameter_mem (t : I) : bandParameter t ∈ Icc (0 : ℝ) 1 := by
  have lo : -1 ≤ 2*(t : ℝ)-1 := by linarith [t.property.1]
  have hi : 2*(t : ℝ)-1 ≤ 1 := by linarith [t.property.2]
  have left := boundedAxis_mono.monotone lo
  have right := boundedAxis_mono.monotone hi
  rw [boundedAxis_negOne] at left
  rw [boundedAxis_one] at right
  exact ⟨by unfold bandParameter; linarith,by unfold bandParameter; linarith⟩

def bandProgress : C(I,I) :=
  ⟨fun t => ⟨bandParameter t,bandParameter_mem t⟩,
    (show Continuous bandParameter by unfold bandParameter boundedAxis; fun_prop).subtype_mk _⟩

theorem bandProgress_strict : StrictMono bandProgress := by
  intro t u before
  change bandParameter t < bandParameter u
  unfold bandParameter
  have original : (t : ℝ) < (u : ℝ) := before
  have linear : 2*(t : ℝ)-1 < 2*(u : ℝ)-1 := by linarith
  linarith [boundedAxis_mono linear]

theorem bandProgress_zero : bandProgress 0 = 0 := by
  apply Subtype.ext
  change boundedAxis (2*0-1)+1/2 = 0
  rw [show (2*0-1 : ℝ) = -1 by norm_num,boundedAxis_negOne]
  ring

theorem bandProgress_one : bandProgress 1 = 1 := by
  apply Subtype.ext
  change boundedAxis (2*1-1)+1/2 = 1
  rw [show (2*1-1 : ℝ) = 1 by norm_num,boundedAxis_one]
  ring

def bandLevel {b : ℕ} (j : Fin b) : I :=
  ⟨boundedAxis ((j.val : ℝ)+1/2),
    ⟨boundedAxis_zero ▸ boundedAxis_mono.monotone (by positivity),(boundedAxis_between _).2.le⟩⟩

theorem bandLevel_strict {b : ℕ} : StrictMono (@bandLevel b) := by
  intro i j before
  change boundedAxis ((i.val : ℝ)+1/2) < boundedAxis ((j.val : ℝ)+1/2)
  have names : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast before
  exact boundedAxis_mono (by linarith)

theorem bandLevel_live {b : ℕ} (j : Fin b) : Inside (bandLevel j) :=
  ⟨boundedAxis_zero ▸ boundedAxis_mono (by positivity),(boundedAxis_between _).2⟩

def bandChart (M : Plane ≃ₜ Plane) : Plane ≃ₜ Plane :=
  ((affineHomeomorph 1 (-(1/2)) one_ne_zero).prodCongr (Homeomorph.refl ℝ)).trans M

theorem bandChart_apply (M : Plane ≃ₜ Plane) (x y : ℝ) : bandChart M (x,y) = M (x-1/2,y) := by
  change M (1*x+(-(1/2)),y) = _
  simp only [one_mul,sub_eq_add_neg]

/-- The two exterior arcs of a detached seam, with every kept mark
strictly between the ends of its own arc. -/
structure DetachedSeamOuterArcs {a c : ℕ} (parent : Plane ≃ₜ Plane)
    (room : Bool → Plane ≃ₜ Plane) (point : Fin (a+c) → Plane) where
  arc : Bool → C(I,Plane)
  simple : ∀ s, Function.Injective (arc s)
  onParent : ∀ s t, arc s t ∈ frontier (homeomorphicClosedDisk parent)
  onChild : ∀ s t, arc s t ∈ frontier (homeomorphicClosedDisk (room s))
  first : ∀ i : Fin a, ∃ t : I, Inside t ∧ arc false t = point (Fin.castAdd c i)
  second : ∀ i : Fin c, ∃ t : I, Inside t ∧ arc true t = point (Fin.natAdd a i)
theorem roomBox_bottom (a d : ℝ) (wide : a ≠ 0) (x : ℝ)
    (bounds : -1 ≤ x ∧ x ≤ 1) :
    roomBox a d wide (x,-1) ∈ frontier (homeomorphicClosedDisk (roomBox a d wide)) := by
  rw [homeomorphicClosedDisk_frontier_eq]
  refine ⟨(x,-1),?_ ,rfl⟩
  rw [Metric.mem_sphere,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  change max |x| |(-1 : ℝ)| = 1
  rw [abs_neg,abs_one,max_eq_right (abs_le.mpr bounds)]

def outerFlankX (s : Bool) (t : ℝ) : ℝ :=
  if s then 1-t/2 else t/2-1

def outerFlank (M : Plane ≃ₜ Plane) (s : Bool) : C(I,Plane) :=
  ⟨fun t => M (outerFlankX s t, 0), M.continuous.comp
      (by cases s <;> simp only [outerFlankX, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop)⟩

theorem outerFlank_simple (M : Plane ≃ₜ Plane) (s : Bool) : Function.Injective (outerFlank M s) := by
  intro t u equal
  have same : outerFlankX s t = outerFlankX s u := congrArg Prod.fst (M.injective equal)
  apply Subtype.ext
  cases s <;> simp only [outerFlankX,Bool.false_eq_true,ite_false,ite_true] at same <;> linarith

theorem outerFlank_onParent (M : Plane ≃ₜ Plane) (s : Bool) (t : I) :
    outerFlank M s t ∈ frontier (M '' homeomorphicClosedDisk parentBox) := by
  have bounds : -1 ≤ outerFlankX s t ∧ outerFlankX s t ≤ 1 := by
    cases s <;> simp only [outerFlankX,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith [t.prop.1,t.prop.2]
  rw [← M.image_frontier]
  refine ⟨parentBox (outerFlankX s t,-1),roomBox_bottom 1 0 one_ne_zero _ bounds,?_⟩
  apply congrArg M
  apply Prod.ext
  · change 1 * outerFlankX s t + 0 = outerFlankX s t
    ring
  · change (1/2 : ℝ) * (-1) + 1/2 = 0
    norm_num

theorem outerFlank_onChild (M : Plane ≃ₜ Plane) (s : Bool) (t : I) :
    outerFlank M s t ∈ frontier (M '' homeomorphicClosedDisk (childBox s)) := by
  have bounds : -1 ≤ 2*(t : ℝ)-1 ∧ 2*(t : ℝ)-1 ≤ 1 := by
    constructor <;> linarith [t.prop.1,t.prop.2]
  rw [← M.image_frontier]
  refine ⟨childBox s (2*(t : ℝ)-1,-1),?_,?_⟩
  · cases s
    · exact roomBox_bottom (1/4) (-(3/4)) (by norm_num) _ bounds
    · exact roomBox_bottom (-(1/4)) (3/4) (by norm_num) _ bounds
  · apply congrArg M
    apply Prod.ext
    · cases s
      · change (1/4 : ℝ)*(2 * (t : ℝ)-1) - 3/4 = (t : ℝ)/2 - 1
        ring
      · change (-(1/4) : ℝ)*(2 * (t : ℝ)-1) + 3/4 = 1 - (t : ℝ)/2
        ring
    · cases s <;> change (1/2 : ℝ) * (-1) + 1/2 = 0 <;> norm_num

theorem exists_outerFlank_atKept (M : Plane ≃ₜ Plane) (s : Bool) {a b : ℕ} (i : Fin a) :
    ∃ t : I, Inside t ∧ outerFlank M s t =
      M (boundedPlane (if s then 1-portGrid (Fin.castAdd b i) else portGrid (Fin.castAdd b i)-1,0)) := by
  let x := boundedAxis (portGrid (Fin.castAdd b i)-1)
  have level := keptChildX_between (b := b) i
  change -1 < 4*x+3 ∧ 4*x+3 < 1 at level
  have lo : 0 < 2*(x+1) := by linarith [level.1]
  have hi : 2*(x+1) < 1 := by linarith [level.2]
  let t : I := ⟨2*(x+1),lo.le,hi.le⟩
  refine ⟨t,⟨lo,hi⟩,?_⟩
  change M (outerFlankX s (2*(x+1)),0) = _
  apply congrArg M
  apply Prod.ext
  · cases s
    · change 2*(x+1)/2-1 = x
      ring
    · change 1-2*(x+1)/2 = boundedAxis (1-portGrid (Fin.castAdd b i))
      rw [show 1-portGrid (Fin.castAdd b i) = -(portGrid (Fin.castAdd b i)-1) by ring,boundedAxis_neg]
      change 1-2*(x+1)/2 = -x
      ring
  · exact boundedAxis_zero.symm


/-- The flank drawings, child rooms, and the full shared band use one
ambient placement of the old rim. -/
theorem exists_detachedSeamAtRoundRim_withArcsAndSign {a b c : ℕ} {V W E F : Type}
    {G : MultiGraph V E} {J : MultiGraph W F}
    {left : Fin (a+b) ↪ V} {right : Fin (c+b) ↪ W}
    (D : OrderedPortDrawing G left) (T : OrderedPortDrawing J right)
    (H : Plane ≃ₜ Plane) (base : Circle) (time : Fin (a+c) → I)
    (live : ∀ i, Inside (time i)) (ordered : StrictMono time) :
    ∃ out : DetachedSeamRooms (G := G) (J := J) left right H base time,
      Nonempty (DetachedSeamBand H out.room out.link) ∧
      Nonempty (DetachedSeamOuterArcs H out.room (roundRimTraversal H base ∘ time)) ∧
      ∀ s, planeSign (out.room s) = if s then -planeSign H else planeSign H := by
  obtain ⟨g,hg,gl,gs⟩ := exists_seamFlank D false
  obtain ⟨h,hh,hr,hs⟩ := exists_seamFlank T true
  obtain ⟨S,shape,_,bottom,rightSide,_⟩ := exists_squareCornerClock
  let originalX := boundedAxis ∘ @keptTime a b c
  obtain ⟨M,parent,sign,atRim⟩ := exists_parentBoxAtRim originalX (fun i => boundedAxis_between _)
    (boundedAxis_mono.comp keptTime_order) S shape bottom H base time live ordered
  let room (s : Bool) := (S.trans (childBox s)).trans M
  have roomRead (s : Bool) : homeomorphicClosedDisk (room s) = M '' homeomorphicClosedDisk (childBox s) := by
    change homeomorphicClosedDisk ((S.trans (childBox s)).trans M) = M '' homeomorphicClosedDisk (childBox s)
    rw [disk_trans,disk_trans_of_square shape (childBox s)]
  let move : C(Plane,Plane) := ⟨M ∘ boundedPlane,M.continuous.comp boundedPlane.continuous⟩
  have injective : Function.Injective move := M.injective.comp boundedPlane_inj
  let GD := mapOnSupport g move move.continuous.continuousOn injective.injOn (subset_univ g.support)
  let HD := mapOnSupport h move move.continuous.continuousOn injective.injOn (subset_univ h.support)
  have readG : GD.support = move '' g.support := mapOnSupport_support ..
  have readH : HD.support = move '' h.support := mapOnSupport_support ..
  let link (j : Fin b) : C(I,Plane) := move.comp (middleCable j)
  refine ⟨{
    first := GD
    second := HD
    link := link
    room := room
    firstTime := childClock
    secondTime := childClock
    firstFits := ?_
    secondFits := ?_
    contained := ?_
    apart := ?_
    firstClock := childClock_sorted
    secondClock := childClock_sorted
    firstLive := childClock_live
    secondLive := childClock_live
    firstRim := ?_
    secondRim := ?_
    firstOuter := ?_
    secondOuter := ?_
    endpoints := ?_
    inRoom := ?_
    clear := ?_
    separate := ?_ },?_,?_,?_⟩
  · rw [readG,roomRead]
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨boundedPlane p,boundedPlane_child false (hg hp),rfl⟩
  · rw [readH,roomRead]
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨boundedPlane p,boundedPlane_child true (hh hp),rfl⟩
  · intro s
    rw [roomRead,← parent]
    exact image_mono (childBox_inParent s)
  · rw [roomRead,roomRead]
    apply disjoint_left.mpr
    intro p
    rintro ⟨p₀,inside,rfl⟩ ⟨p₁,other,equal⟩
    rw [M.injective equal] at other
    have u := ((childBox_mem false p₀).mp inside).1.2
    have v := ((childBox_mem true p₀).mp other).1.1
    linarith
  · intro i
    change M (boundedPlane (g.point (left i))) = M (roundRimTraversal (S.trans (childBox false)) 1 (childClock i))
    apply congrArg M
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [childKeptPoint S bottom false,gl]
    · rw [childSharedPoint S rightSide false,gs]
  · intro i
    change M (boundedPlane (h.point (right i))) = M (roundRimTraversal (S.trans (childBox true)) 1 (childClock i))
    apply congrArg M
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [childKeptPoint S bottom true,hr]
    · rw [childSharedPoint S rightSide true,hs]
  · intro i
    change M (boundedPlane (g.point (left (Fin.castAdd b i)))) = _
    rw [gl]
    simpa only [Bool.false_eq_true,ite_false,originalX,keptTime,Fin.addCases_left,
      Function.comp_apply,boundedPlane,boundedAxis_zero,ContinuousMap.coe_mk] using atRim (Fin.castAdd c i)
  · intro i
    change M (boundedPlane (h.point (right (Fin.castAdd b i)))) = _
    rw [hr]
    simpa only [ite_true,originalX,keptTime,Fin.addCases_right,Fin.rev_rev,
      Function.comp_apply,boundedPlane,boundedAxis_zero,ContinuousMap.coe_mk] using atRim (Fin.natAdd a i.rev)
  · intro j
    constructor
    · change move (middleCable j 0) = move (g.point (left (Fin.natAdd a j)))
      rw [gs]
      congr 1
      norm_num [middleCable]
    · change move (middleCable j 1) = move (h.point (right (Fin.natAdd c j)))
      rw [hs]
      congr 1
      norm_num [middleCable]
  · intro j p mem
    obtain ⟨t,rfl⟩ := mem
    rw [← parent]
    have upper : middleCable j t ∈ upper := by
      change 0 ≤ (j.val : ℝ) + 1/2
      positivity
    exact ⟨boundedPlane (middleCable j t),boundedPlane_parent upper,rfl⟩
  · intro j t ht s inside
    rw [roomRead] at inside
    obtain ⟨p,hp,eq⟩ := inside
    have membership : boundedPlane (middleCable j t) ∈ homeomorphicClosedDisk (childBox s) :=
      M.injective eq ▸ hp
    have lo : -1 < (middleCable j t).1 := by
      change (-1 : ℝ) < 2*(t : ℝ)-1
      linarith [show 0 < (t : ℝ) from ht.1]
    have hi : (middleCable j t).1 < 1 := by
      change 2*(t : ℝ)-1 < (1 : ℝ)
      linarith [show (t : ℝ) < 1 from ht.2]
    exact boundedPlane_between lo hi s membership
  · intro j k t u _ _ eq
    have same := injective eq
    have x : 2*(t : ℝ)-1 = 2*(u : ℝ)-1 := congrArg Prod.fst same
    have y : (j.val : ℝ)+1/2 = (k.val : ℝ)+1/2 := congrArg Prod.snd same
    exact ⟨Fin.ext (by exact_mod_cast add_right_cancel y),Subtype.ext (by linarith)⟩
  · refine ⟨⟨bandChart M,bandProgress,bandProgress_strict,bandProgress_zero,bandProgress_one,
      bandLevel,bandLevel_strict,bandLevel_live,?_,?_,?_⟩⟩
    · intro j t
      change M (boundedAxis (2*(t : ℝ)-1),boundedAxis ((j.val : ℝ)+1/2)) =
        bandChart M (bandParameter t,boundedAxis ((j.val : ℝ)+1/2))
      rw [bandChart_apply]
      exact congrArg (fun x : ℝ => M (x,boundedAxis ((j.val : ℝ)+1/2))) (by unfold bandParameter; ring)
    · intro x y
      rw [bandChart_apply,← parent,M.injective.mem_set_image,parentBox_mem]
      exact ⟨by linarith [x.property.1],by linarith [x.property.2],y.property.1,y.property.2⟩
    · intro s x y
      change bandChart M ((x : ℝ),(y : ℝ)) ∈ homeomorphicClosedDisk (room s) ↔ _
      rw [bandChart_apply,roomRead,M.injective.mem_set_image,childBox_mem]
      cases s
      · simp only [Bool.false_eq_true,ite_false]
        constructor
        · intro atWall
          apply Subtype.ext
          change (x : ℝ) = 0
          exact le_antisymm (by linarith [atWall.1.2]) x.property.1
        · rintro rfl
          exact ⟨by constructor <;> norm_num,y.property.1,y.property.2⟩
      · simp only [ite_true]
        constructor
        · intro atWall
          apply Subtype.ext
          change (x : ℝ) = 1
          exact le_antisymm x.property.2 (by linarith [atWall.1.1])
        · rintro rfl
          exact ⟨by constructor <;> norm_num,y.property.1,y.property.2⟩
  · refine ⟨⟨outerFlank M,outerFlank_simple M,?_,?_,?_,?_⟩⟩
    · intro s t
      rw [← parent]
      exact outerFlank_onParent M s t
    · intro s t
      rw [roomRead]
      exact outerFlank_onChild M s t
    · intro i
      obtain ⟨t,ht,read⟩ := exists_outerFlank_atKept M false (b := b) i
      refine ⟨t,ht,read.trans ?_⟩
      simpa only [Bool.false_eq_true,ite_false,originalX,keptTime,Fin.addCases_left,
        Function.comp_apply,boundedPlane,boundedAxis_zero,ContinuousMap.coe_mk] using atRim (Fin.castAdd c i)
    · intro i
      obtain ⟨t,ht,read⟩ := exists_outerFlank_atKept M true (b := b) i.rev
      refine ⟨t,ht,read.trans ?_⟩
      simpa only [ite_true,originalX,keptTime,Fin.addCases_right,
        Function.comp_apply,boundedPlane,boundedAxis_zero,ContinuousMap.coe_mk] using atRim (Fin.natAdd a i)
  · intro s
    have parent := sign
    rw [planeSign_trans,planeSign_trans,parentBox_sign,mul_one] at parent
    change planeSign ((S.trans (childBox s)).trans M) = _
    rw [planeSign_trans,planeSign_trans,childBox_sign]
    cases s
    · simpa only [Bool.false_eq_true,ite_false,mul_one] using parent
    · simp only [ite_true,Int.mul_neg_one,neg_mul,parent]

end SymPlGH.OrderedPortDrawing

module

public import SymPlGH.Problem.Original.OriginalEdgeCapAxis
public import SymPlGH.Problem.Arc.ArcSweepOriginalWireCap

/-!
# Positive strip widths at the two actual cap windows

The flat cap germs and compact axis give a single positive
width. The whole band misses every vertex disk except its
two named cap intervals, including both intervals of a loop.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Metric unitInterval RibbonDrawing ArcSweepFinger

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} (C : ∀ v : V, ExactDrawingVertexDisk D v (U v))

private theorem frontier_of_axis_access {K : Set Plane} {γ : ℝ → Plane} (continuous : Continuous γ)
    (here : γ 0 ∈ K) {δ : ℝ} (positive : 0 < δ)
    (before : ∀ x ∈ Ioc 0 δ, γ x ∉ K) : γ 0 ∈ frontier K := by
  refine ⟨subset_closure here,?_⟩
  intro roomAtZero
  have openRoom : IsOpen (γ ⁻¹' interior K) := isOpen_interior.preimage continuous
  obtain ⟨ε,live,near⟩ := Metric.isOpen_iff.mp openRoom 0 roomAtZero
  let t := min (ε/2) δ
  have tPos : 0 < t := lt_min (half_pos live) positive
  have tSmall : t ≤ δ := min_le_right _ _
  have inBall : t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos tPos]
    exact (min_le_left _ _).trans_lt (half_lt_self live)
  exact before t ⟨tPos,tSmall⟩ (interior_subset (near inBall))

private theorem edgeCorePath_mem_disk_iff (e : E) (v : V) (t : I) :
    edgeCorePath C e t ∈ (C v).disk ↔ (v = G.src e ∧ t = 0) ∨ (v = G.dst e ∧ t = 1) := by
  let m := middleParameter (edgeCoreSourceTime C e) (edgeCoreTargetTime C e) (edgeCoreTime_lt C e).le
  have increasing : Function.Injective m := (middleParameter_strictMono _ _ (edgeCoreTime_lt C e)).injective
  have low : m 0 = edgeCoreSourceTime C e := middleParameter_zero _ _ _
  have high : m 1 = edgeCoreTargetTime C e := middleParameter_one _ _ _
  change D.curve e (m t) ∈ (C v).disk ↔ _
  have atFirst : m t = edgeCoreSourceTime C e ↔ t = 0 :=
    ⟨fun eq => increasing (eq.trans low.symm),fun eq => eq.symm ▸ low⟩
  have atLast : m t = edgeCoreTargetTime C e ↔ t = 1 :=
    ⟨fun eq => increasing (eq.trans high.symm),fun eq => eq.symm ▸ high⟩
  rw [edgeCore_curve_mem_disk_iff C v (middleParameter_bounds _ _ _ t),atFirst,atLast]

/-- One genuine rectangular strip follows the exact original edge core.
Its two transverse ends lie on the actual cap rims at the prescribed
original cuts. -/
theorem exists_edgeCore_stripWidth [Finite V] (e : E) {R : Set Plane} (openR : IsOpen R)
    (inR : range (edgeCorePath C e) ⊆ R) :
    ∃ (H : Plane ≃ₜ Plane) (w : ℝ), 0 < w ∧
      (∀ t : I, H (t,0) = edgeCorePath C e t) ∧
      (∀ x y : ℝ, x ∈ Icc 0 1 → |y| ≤ w → H (x,y) ∈ R) ∧
      (∀ (v : V) (x y : ℝ), x ∈ Icc 0 1 → |y| ≤ w →
        (H (x,y) ∈ (C v).disk ↔ (v = G.src e ∧ x = 0) ∨ (v = G.dst e ∧ x = 1))) ∧
      (∀ y : ℝ, |y| ≤ w → H (0,y) ∈ frontier (C (G.src e)).disk ∧
        H (1,y) ∈ frontier (C (G.dst e)).disk) := by
  classical
  obtain ⟨H,axis,⟨l,lPos,left⟩,⟨r,rPos,right⟩⟩ := exists_edgeCore_flatCapAxis C e
  let leftWindow : Set Plane := {z | |z.1| < l ∧ |z.2| < l}
  let rightWindow : Set Plane := {z | |1-z.1| < r ∧ |z.2| < r}
  let openLeft (v : V) := if v = G.src e then H '' leftWindow else ∅
  let openRight (v : V) := if v = G.dst e then H '' rightWindow else ∅
  let room (v : V) := (C v).diskᶜ ∪ (openLeft v ∪ openRight v)
  let allRoom := R ∩ ⋂ v, room v
  have leftOpen : IsOpen leftWindow := by
    exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have rightOpen : IsOpen rightWindow := by
    exact (isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have roomsOpen (v : V) : IsOpen (room v) := by
    have lOpen : IsOpen (openLeft v) := by
      by_cases h : v = G.src e
      · simpa [openLeft,h] using H.isOpenMap _ leftOpen
      · simp [openLeft,h]
    have rOpen : IsOpen (openRight v) := by
      by_cases h : v = G.dst e
      · simpa [openRight,h] using H.isOpenMap _ rightOpen
      · simp [openRight,h]
    exact (homeomorphicClosedDisk_isCompact (C v).chart).isClosed.isOpen_compl.union (lOpen.union rOpen)
  have allOpen : IsOpen allRoom := openR.inter (isOpen_iInter_of_finite roomsOpen)
  have axisAllowed (x : ℝ) (inside : x ∈ Icc (0 : ℝ) 1) : H (x,0) ∈ allRoom := by
    let t : I := ⟨x,inside⟩
    refine ⟨inR ⟨t,axis t |>.symm⟩,mem_iInter.mpr ?_⟩
    intro v
    by_cases on : H (x,0) ∈ (C v).disk
    · have hit : edgeCorePath C e t ∈ (C v).disk := axis t ▸ on
      rcases (edgeCorePath_mem_disk_iff C e v t).mp hit with ⟨site,zero⟩ | ⟨site,one⟩
      · have zero' : x = 0 := congrArg Subtype.val zero
        apply Or.inr
        left
        rw [show openLeft v = H '' leftWindow from ite_eq_left site]
        refine ⟨(x,0),?_,rfl⟩
        change |x| < l ∧ |(0 : ℝ)| < l
        simpa [zero'] using And.intro lPos lPos
      · have one' : x = 1 := congrArg Subtype.val one
        apply Or.inr
        right
        rw [show openRight v = H '' rightWindow from ite_eq_left site]
        refine ⟨(x,0),?_,rfl⟩
        change |1-x| < r ∧ |(0 : ℝ)| < r
        simpa [one'] using And.intro rPos rPos
    · exact Or.inl on
  obtain ⟨ε,εPos,readRoom⟩ := exists_rectangularStrip_of_openAxis H allRoom allOpen axisAllowed
  let w := min ε (min l r)
  have positive : 0 < w := lt_min εPos (lt_min lPos rPos)
  have toEps : w ≤ ε := min_le_left _ _
  have toL : w ≤ l := (min_le_right _ _).trans (min_le_left _ _)
  have toR : w ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨H,w,positive,axis,fun x y xIn yIn => (readRoom x y xIn (yIn.trans toEps)).1,?_,?_⟩
  · intro v x y xIn yIn
    constructor
    · intro on
      have roomAt : H (x,y) ∈ room v :=
        mem_iInter.mp (readRoom x y xIn (yIn.trans toEps)).2 v
      rcases (show H (x,y) ∉ (C v).disk ∨ H (x,y) ∈ openLeft v ∨ H (x,y) ∈ openRight v
        from roomAt) with away | atLeft | atRight
      · exact (away on).elim
      · by_cases idx : v = G.src e
        · rw [show openLeft v = H '' leftWindow from ite_eq_left idx] at atLeft
          obtain ⟨z,inWindow,eq⟩ := atLeft
          have near : (x,y) ∈ leftWindow := H.injective eq ▸ inWindow
          change |x| < l ∧ |y| < l at near
          have xLe : x ≤ 0 := (left x y near.1.le near.2.le).mp (idx ▸ on)
          exact Or.inl ⟨idx,le_antisymm xLe xIn.1⟩
        · simp [openLeft,idx] at atLeft
      · by_cases idx : v = G.dst e
        · rw [show openRight v = H '' rightWindow from ite_eq_left idx] at atRight
          obtain ⟨z,inWindow,eq⟩ := atRight
          have near : (x,y) ∈ rightWindow := H.injective eq ▸ inWindow
          change |1-x| < r ∧ |y| < r at near
          have xGe : 1 ≤ x := (right x y near.1.le near.2.le).mp (idx ▸ on)
          exact Or.inr ⟨idx,le_antisymm xIn.2 xGe⟩
        · simp [openRight,idx] at atRight
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact (left 0 y (by simpa using lPos.le) (yIn.trans toL)).mpr le_rfl
      · exact (right 1 y (by simpa using rPos.le) (yIn.trans toR)).mpr le_rfl
  · intro y yIn
    have leftOn := (left 0 y (by simpa using lPos.le) (yIn.trans toL)).mpr le_rfl
    have rightOn := (right 1 y (by simpa using rPos.le) (yIn.trans toR)).mpr le_rfl
    constructor
    · apply frontier_of_axis_access (γ := fun x : ℝ => H (x,y)) (by fun_prop) leftOn lPos
      intro x xIn claimed
      have xLe := (left x y (by rw [abs_of_pos xIn.1]; exact xIn.2) (yIn.trans toL)).mp claimed
      exact xIn.1.not_ge xLe
    · have zeroOn : H ((1 : ℝ)-0,y) ∈ (C (G.dst e)).disk := by simpa using rightOn
      have atZero := frontier_of_axis_access (γ := fun x : ℝ => H (1-x,y)) (by fun_prop) zeroOn rPos
        (fun x xIn claimed => by
          have xShort : |1-(1-x)| ≤ r := by rw [sub_sub_cancel,abs_of_pos xIn.1]; exact xIn.2
          have read := (right (1-x) y xShort (yIn.trans toR)).mp claimed
          linarith [xIn.1])
      simpa using atZero

end PlanarHom.MultiGraph.PlaneDrawing

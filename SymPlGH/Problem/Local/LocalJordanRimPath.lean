module

public import PlanarHom.PolygonalArc
public import PlanarHom.RadialPottsAssemblyRibbonMiddle
public import SymPlGH.Problem.Measured.MeasuredJordanArcPath
public import SymPlGH.Problem.RedexDiskCrosscutGluing

/-!
# A literal local path of a Jordan rim

Two short portions of the complementary rim arcs meet at
the specified point. Their omitted compact tails leave an
open neighbourhood in which the path reads the entire rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval RibbonDrawing

private theorem exists_other_rim_point (K : Plane ≃ₜ Plane) (p : Plane) :
    ∃ q ∈ frontier (homeomorphicClosedDisk K), p ≠ q := by
  have minusOn : K (-1,0) ∈ frontier (homeomorphicClosedDisk K) := by
    rw [homeomorphicClosedDisk_frontier_eq]
    exact ⟨(-1,0),by norm_num [mem_sphere,dist_eq_norm,Prod.norm_def],rfl⟩
  have plusOn : K (1,0) ∈ frontier (homeomorphicClosedDisk K) := by
    rw [homeomorphicClosedDisk_frontier_eq]
    exact ⟨(1,0),by norm_num [mem_sphere,dist_eq_norm,Prod.norm_def],rfl⟩
  by_cases same : p = K (-1,0)
  · refine ⟨K (1,0),plusOn,fun impossible => ?_⟩
    have wrong := congrArg Prod.fst (K.injective (same.symm.trans impossible))
    norm_num at wrong
  · exact ⟨K (-1,0),minusOn,same⟩

private theorem exists_initialPath_room {p q : Plane} (P : Path p q) {W : Set Plane}
    (openW : IsOpen W) (pIn : p ∈ W) :
    ∃ a : I, Inside a ∧ ∀ t ≤ a, P t ∈ W := by
  have regionOpen : IsOpen (P ⁻¹' W) := openW.preimage P.continuous
  have start : (0 : I) ∈ P ⁻¹' W := by change P 0 ∈ W; rw [P.source]; exact pIn
  obtain ⟨δ,positive,inW⟩ := Metric.isOpen_iff.mp regionOpen 0 start
  let r := min δ (1/2 : ℝ)
  have rPos : 0 < r := lt_min positive (by norm_num)
  have rBound : r ≤ (1/2 : ℝ) := min_le_right _ _
  let a : I := ⟨r/2,by constructor <;> linarith⟩
  have aInterior : Inside a := ⟨half_pos rPos,by change r/2 < 1; linarith⟩
  refine ⟨a,aInterior,fun t h => inW ?_⟩
  change dist (t : ℝ) 0 < δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg t.prop.1]
  have ht : (t : ℝ) ≤ r/2 := h
  exact ht.trans_lt ((half_lt_self rPos).trans_le (min_le_left _ _))

private def initialRimPath {p q : Plane} (P : Path p q) (a : I) : Path p (P a) where
  toContinuousMap := P.toContinuousMap.comp (middleParameter 0 a bot_le)
  source' := by change P (middleParameter 0 a bot_le 0) = p; rw [middleParameter_zero,P.source]
  target' := by change P (middleParameter 0 a bot_le 1) = P a; rw [middleParameter_one]

private theorem initialRimPath_range {p q : Plane} (P : Path p q) {a : I} (positive : 0 < a) :
    range (initialRimPath P a) = P '' Icc (0 : I) a := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,middleParameter_bounds 0 a bot_le t,rfl⟩
  · rintro ⟨t,within,rfl⟩
    obtain ⟨u,here⟩ := middleParameter_surjective_Icc 0 a positive within.1 within.2
    exact ⟨u,congrArg P here⟩

/-- A named point on a Jordan rim has a simple local path
through it in any open neighbourhood. The path contains the
whole rim in a smaller open neighbourhood. -/
theorem exists_localClosedDiskRimPath (K : Plane ≃ₜ Plane) {p : Plane} {W : Set Plane}
    (on : p ∈ frontier (homeomorphicClosedDisk K)) (openW : IsOpen W) (pIn : p ∈ W) :
    ∃ (a b : Plane) (P : Path a b) (U : Set Plane),
      Function.Injective P ∧ P PlaneDrawing.half = p ∧
      range P ⊆ frontier (homeomorphicClosedDisk K) ∩ W ∧
      IsOpen U ∧ p ∈ U ∧ U ∩ frontier (homeomorphicClosedDisk K) ⊆ range P := by
  obtain ⟨q,qOn,different⟩ := exists_other_rim_point K p
  obtain ⟨A,B,a,b,cover,contact⟩ := closedDisk_frontier_arcs K on qOn different
  obtain ⟨first,firstSimple,readA⟩ := exists_path_of_isArcBetween a
  obtain ⟨last,lastSimple,readB⟩ := exists_path_of_isArcBetween b
  obtain ⟨s,sInside,firstFits⟩ := exists_initialPath_room first openW pIn
  obtain ⟨t,tInside,lastFits⟩ := exists_initialPath_room last openW pIn
  let L := initialRimPath first s
  let R := initialRimPath last t
  let P := L.symm.trans R
  have leftRead : range L = first '' Icc (0 : I) s := initialRimPath_range first sInside.1
  have rightRead : range R = last '' Icc (0 : I) t := initialRimPath_range last tInside.1
  have full : range P = range L ∪ range R := (Path.trans_range ..).trans (by rw [Path.symm_range])
  have oneToOne : Function.Injective P := by
    apply Polygonal.path_trans_injective L.symm R
    · exact (firstSimple.comp (middleParameter_strictMono 0 s (show (0 : I) < s from sInside.1)).injective).comp
        unitInterval.symm_involutive.injective
    · exact lastSimple.comp (middleParameter_strictMono 0 t (show (0 : I) < t from tInside.1)).injective
    · intro z onLeft onRight
      rw [Path.symm_range,leftRead] at onLeft
      rw [rightRead] at onRight
      have onBoth : z ∈ A ∩ B :=
        ⟨readA ▸ image_subset_range _ _ onLeft,readB ▸ image_subset_range _ _ onRight⟩
      rcases mem_insert_iff.mp (contact ▸ onBoth) with atP | atQ
      · exact atP
      · obtain ⟨u,within,read⟩ := onLeft
        have equivalent : u = 1 := firstSimple (read.trans ((mem_singleton_iff.mp atQ).trans first.target.symm))
        have before : u ≤ s := within.2
        rw [equivalent] at before
        exact (sInside.2.not_ge before).elim
  have atMiddle : P PlaneDrawing.half = p := by
    have read := Path.extend_trans_of_le_half L.symm R (show (1/2 : ℝ) ≤ 1/2 from le_rfl)
    rw [show (2 : ℝ)*(1/2) = 1 by norm_num,L.symm.extend_one] at read
    have equality : P.extend (1/2) = p := read
    exact (P.extend_extends' PlaneDrawing.half).symm.trans equality
  have fits : range P ⊆ frontier (homeomorphicClosedDisk K) ∩ W := by
    rw [full,leftRead,rightRead]
    rintro z (⟨u,within,rfl⟩ | ⟨u,within,rfl⟩)
    · exact ⟨cover ▸ Or.inl (readA ▸ mem_range_self u),firstFits u within.2⟩
    · exact ⟨cover ▸ Or.inr (readB ▸ mem_range_self u),lastFits u within.2⟩
  let omitted := (first '' Ici s) ∪ (last '' Ici t)
  let U := omittedᶜ
  have closedOmitted : IsClosed omitted :=
    ((isClosed_Ici.isCompact.image first.continuous).union (isClosed_Ici.isCompact.image last.continuous)).isClosed
  have kept : p ∈ U := by
    rintro (⟨u,after,read⟩ | ⟨u,after,read⟩)
    · rw [firstSimple (read.trans first.source.symm)] at after
      exact sInside.1.not_ge after
    · rw [lastSimple (read.trans last.source.symm)] at after
      exact tInside.1.not_ge after
  refine ⟨first s,last t,P,U,oneToOne,atMiddle,fits,closedOmitted.isOpen_compl,kept,?_⟩
  rintro z ⟨near,onRim⟩
  rw [full,leftRead,rightRead]
  rcases (cover.symm ▸ onRim : z ∈ A ∪ B) with left | right
  · obtain ⟨u,read⟩ := (readA.symm ▸ left : z ∈ range first)
    exact Or.inl ⟨u,⟨bot_le,le_of_not_ge (fun h => near (Or.inl ⟨u,h,read⟩))⟩,read⟩
  · obtain ⟨u,read⟩ := (readB.symm ▸ right : z ∈ range last)
    exact Or.inr ⟨u,⟨bot_le,le_of_not_ge (fun h => near (Or.inr ⟨u,h,read⟩))⟩,read⟩

end PlanarHom.MultiGraph

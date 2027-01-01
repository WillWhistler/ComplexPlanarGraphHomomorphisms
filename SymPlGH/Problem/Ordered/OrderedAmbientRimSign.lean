module

public import SymPlGH.Problem.Ordered.OrderedBoundaryAlignment
public import SymPlGH.Problem.BasedRimChart
public import SymPlGH.Problem.BasedBodyOrientation

/-!
# Match ordered rim marks by one signed ambient map
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace PlanarHom.MultiGraph

open Set unitInterval PlaneOrientation

private def withEndpoints {n : ℕ} (time : Fin n → I) : Fin (n+2) → I :=
  Fin.snoc (Fin.cons 0 time) 1

private theorem withEndpoints_strict {n : ℕ} (time : Fin n → I)
    (sorted : StrictMono time) (live : ∀ i, Inside (time i)) : StrictMono (withEndpoints time) := by
  let left : Fin (n+1) → I := Fin.cons 0 time
  have leftOrder : StrictMono left := Fin.strictMono_cons.mpr ⟨fun i => (live i).1,sorted⟩
  have below (i : Fin (n+1)) : left i < 1 := by
    refine Fin.cases (motive := fun j => left j < 1) ?_ ?_ i
    · simp only [left,Fin.cons_zero]
      exact zero_lt_one
    · intro j
      simp only [left,Fin.cons_succ]
      exact (live j).2
  intro i j
  refine Fin.lastCases ?_ (fun s => ?_) i
  · intro h
    exact ((Fin.le_last j).not_gt h).elim
  · refine Fin.lastCases ?_ (fun t => ?_) j
    · intro _
      simp only [withEndpoints,Fin.snoc_castSucc,Fin.snoc_last]
      exact below s
    · intro h
      simp only [withEndpoints,Fin.snoc_castSucc]
      exact leftOrder h

private theorem exists_matchedClock {n : ℕ} (before after : Fin n → I)
    (left : StrictMono before) (right : StrictMono after)
    (inBefore : ∀ i, Inside (before i)) (inAfter : ∀ i, Inside (after i)) :
    ∃ time : C(I,I), StrictMono time ∧ Function.Surjective time ∧ time 0 = 0 ∧ time 1 = 1 ∧
      ∀ i, time (before i) = after i := by
  obtain ⟨real,strict,read⟩ := SymPlGH.exists_orderedBoundaryAlignment
    (fun i => ((withEndpoints before i : I) : ℝ)) (fun i => ((withEndpoints after i : I) : ℝ))
    (withEndpoints_strict before left inBefore) (withEndpoints_strict after right inAfter)
  have low : real 0 = 0 := by
    have atFirst := read ((0 : Fin (n+1)).castSucc)
    simp only [withEndpoints,Fin.snoc_castSucc,Fin.cons_zero] at atFirst
    exact atFirst
  have high : real 1 = 1 := by
    have atLast := read (Fin.last (n+1))
    simp only [withEndpoints,Fin.snoc_last] at atLast
    exact atLast
  have fits (t : I) : real t ∈ Icc (0 : ℝ) 1 :=
    ⟨low ▸ strict.monotone t.property.1,high ▸ strict.monotone t.property.2⟩
  let clock : C(I,I) := ⟨fun t => ⟨real t,fits t⟩,(real.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have start : clock 0 = 0 := Subtype.ext low
  have finish : clock 1 = 1 := Subtype.ext high
  refine ⟨clock,fun _ _ h => strict h,?_,start,finish,?_⟩
  · intro s
    have fit : s ∈ Icc (clock 0) (clock 1) := by rw [start,finish]; exact ⟨bot_le,le_top⟩
    obtain ⟨t,_,hit⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) clock.continuous.continuousOn fit
    exact ⟨t,hit⟩
  · intro i
    apply Subtype.ext
    change real (before i) = after i
    simpa only [withEndpoints,Fin.snoc_castSucc,Fin.cons_succ] using read i.succ.castSucc

private def retimedRimWord (H : Plane ≃ₜ Plane) (b : Circle) (time : C(I,I))
    (strict : StrictMono time) (covers : Function.Surjective time)
    (start : time 0 = 0) (finish : time 1 = 1) :
    BasedRimWord (fun _ : Unit => (0 : Plane)) ∅ (frontier (homeomorphicClosedDisk H))
      (roundRimPoint H b) [] where
  path := ⟨(roundRimTraversal H b).comp time,by simp [start],by simp [finish]⟩
  simple := fun s hs t ht eq => strict.injective
    (roundRimTraversal_injOn_before_end H b (Set.mem_ofPred.mpr (finish ▸ strict hs))
      (Set.mem_ofPred.mpr (finish ▸ strict ht))
      (by simpa only [ContinuousMap.toFun_eq_coe, Path.coe_mk', ContinuousMap.comp_apply] using eq))
  boundary := by
    try simp only [Path.coe_mk', ContinuousMap.toFun_eq_coe, ContinuousMap.coe_comp]
    exact (covers.range_comp (roundRimTraversal H b)).trans (roundRimTraversal_range H b)
  time i := i.elim0
  order i := i.elim0
  inside i := i.elim0
  read i := i.elim0
  exactPorts := by simp

private theorem exists_roundChart_withSign (H : Plane ≃ₜ Plane) (b : Circle) (time : C(I,I))
    (strict : StrictMono time) (covers : Function.Surjective time)
    (start : time 0 = 0) (finish : time 1 = 1) :
    ∃ L : Plane ≃ₜ Plane, homeomorphicClosedDisk L = homeomorphicClosedDisk H ∧ planeSign L = planeSign H ∧
      ∀ t : I, roundRimTraversal L 1 t = roundRimTraversal H b (time t) := by
  let rim := retimedRimWord H b time strict covers start finish
  obtain ⟨L,shape,trace⟩ := rim.exists_roundChart
  refine ⟨L,shape,rim.planeSign_eq_of_traversal L 1 shape trace ?_,trace⟩
  intro z inside away
  have disjoint : z ∉ range (roundRimTraversal H b) := by
    rintro ⟨t,rfl⟩
    exact (roundRimTraversal_on_frontier H b t).2 inside
  exact (boundaryPathWinding_eq_of_reparam (roundRimTraversal H b) rim.path.toContinuousMap
    ((roundRimTraversal_one H b).trans (roundRimTraversal_zero H b).symm)
    (rim.path.target.trans rim.path.source.symm) z disjoint away time start finish
    (fun _ => rfl)).symm.trans (boundaryPathWinding_roundRim_inside H b z inside)

/-- A single ambient map matches the marked times in order and
carries the orientation of its source chart to its target chart. -/
theorem exists_orderedAmbientRimMove (H J : Plane ≃ₜ Plane) (base other : Circle)
    {n : ℕ} (before after : Fin n → I) (left : StrictMono before) (right : StrictMono after)
    (inBefore : ∀ i, Inside (before i)) (inAfter : ∀ i, Inside (after i)) :
    ∃ M : Plane ≃ₜ Plane, M '' homeomorphicClosedDisk H = homeomorphicClosedDisk J ∧
      planeSign (H.trans M) = planeSign J ∧
      ∀ i, M (roundRimTraversal H base (before i)) = roundRimTraversal J other (after i) := by
  obtain ⟨clock,strict,covers,zero,one,atClock⟩ := exists_matchedClock before after left right inBefore inAfter
  obtain ⟨L,sourceDisk,sourceSign,source⟩ := exists_roundChart_withSign H base (ContinuousMap.id I)
    strictMono_id Function.surjective_id rfl rfl
  obtain ⟨K,targetDisk,targetSign,target⟩ := exists_roundChart_withSign J other clock strict covers zero one
  let M := L.symm.trans K
  have sourceImage : M '' homeomorphicClosedDisk L = homeomorphicClosedDisk K := by
    unfold homeomorphicClosedDisk
    rw [Set.image_image]
    exact congrArg (fun f : Plane → Plane => f '' Metric.closedBall 0 1)
      (funext fun z => congrArg K (L.symm_apply_apply z))
  refine ⟨M,sourceDisk ▸ targetDisk ▸ sourceImage,?_,?_⟩
  · rw [planeSign_trans,show planeSign M = planeSign L.symm * planeSign K from planeSign_trans _ _,
      planeSign_symm,sourceSign,targetSign]
    rcases planeSign_cases H with positive | negative
    · rw [positive,one_mul,one_mul]
    · rw [negative,neg_one_mul,neg_one_mul,neg_neg]
  · intro i
    have read := source (before i)
    change roundRimTraversal L 1 (before i) = roundRimTraversal H base (before i) at read
    rw [← read,← atClock i,← target]
    change K (L.symm (L _)) = K _
    rw [L.symm_apply_apply]

end PlanarHom.MultiGraph

module

public import SymPlGH.Even.Direct.Seed.SeedBoardCore
public import SymPlGH.Even.Direct.Seed.SeedProgramValue

/-!
# The board records are the records of the seed plan

Lemmas 14.2 and 14.3: read on the site rows, field marks, rotation and
pairing tables and checkerboard bits of an input, `boardCore` gives the records of the vertices of
the seed plan `seedPlanOf` and the drops of its edges (`boardCore_seed`). The face predecessor of a
dart is `pair (rot⁻¹ d)` (`facePred_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap SymPlGH.Algorithm.Pfaffian

/-! ### Lists indexed by position -/

/-- Pairing an indexed map of two maps is the map of the pair. -/
theorem mapIdx_pair_map {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) (d : γ) :
    ((l.map f).mapIdx fun i a => (a,(l.map g)[i]?.getD d)) = l.map fun v => (f v,g v) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_mapIdx,List.getElem_map,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using h2)]
  rfl

/-! ### Darts read through the tables -/

section Map

variable (M : MapCode) (well : M.WellFormed)

/-- The table pair of a dart is its pair. -/
theorem pairOfT_eq (d : ℕ) (hd : d < M.dartCount) :
    pairOfT (numericSuccessorTable M.pairing) d = pairOf M d := by
  simp [pairOfT,numericSuccessorTable,pairOf,hd]

/-- The table rotation predecessor of a dart is its rotation predecessor. -/
theorem rotPredOf_eq (d : ℕ) (hd : d < M.dartCount) :
    rotPredOf (numericSuccessorTable M.rotation) d = rotPred M well d := by
  have inj : Function.Injective fun e : Fin M.dartCount => (M.rotation e).val :=
    fun a b h => well.1.1 (Fin.ext h)
  have nd : (numericSuccessorTable M.rotation).Nodup := List.nodup_ofFn.mpr inj
  have r := rotPred_lt M well hd
  have e : d = (numericSuccessorTable M.rotation)[rotPred M well d]'(by simpa [numericSuccessorTable] using r) := by
    simp only [numericSuccessorTable,List.getElem_ofFn]
    exact (rot_rotPred M well ⟨d,hd⟩).symm
  unfold rotPredOf
  conv_lhs => rw [e]
  exact nd.idxOf_getElem _ _

/-- The face predecessor is the pair of the rotation predecessor. -/
theorem facePred_eq (d : ℕ) (hd : d < M.dartCount) : facePred M well d = pairOf M (rotPred M well d) := by
  have r := rotPred_lt M well hd
  have p := pairOf_lt M r
  have next : faceNext M (pairOf M (rotPred M well d)) = d := by
    simp only [faceNext,p,dite_true,MapCode.faceRotation]
    have pp : M.pairing ⟨pairOf M (rotPred M well d),p⟩ = ⟨rotPred M well d,r⟩ := by
      apply Fin.ext
      have := pairOf_pairOf M well _ r
      simpa [pairOf,r,p] using this
    rw [pp]
    exact rot_rotPred M well ⟨d,hd⟩
  have back := facePred_faceNext M well _ p
  rw [next] at back
  exact back

end Map

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- The bit at an index of a list of a function is its value. -/
theorem bitAt_ofFn (M : MapCode) (f : Fin M.dartCount → Bool) (d : Fin M.dartCount) :
    bitAt (List.ofFn f) d.val = f d := by
  simp [bitAt]

/-- The blacks of a site row are the site blacks. -/
theorem blacksOf_eq (x : Input D) (v : PublicExteriorSite (seedGraph x)) :
    blacksOf (List.ofFn (computedCheckerboardBit (board D x))) ((checkerboardOriginalSiteRow (seedGraph x) v).map Fin.val) =
      siteBlacks x v := by
  rw [blacksOf,siteBlacks,← List.map_reverse,List.filter_map]
  exact congrArg (List.map Fin.val) (List.filter_congr fun d _ => bitAt_ofFn (board D x) _ d)

/-- The site rows in the order of the sites. -/
theorem rows_eq (x : Input D) :
    (List.ofFn fun v : Fin (seedGraph x).toOrdinaryInput.val.vertices =>
      (publicSiteDartRow (seedGraph x).toOrdinaryInput v).map Fin.val) =
      (seedSites x).map fun v => (checkerboardOriginalSiteRow (seedGraph x) v).map Fin.val := by
  have hv : (seedGraph x).toOrdinaryInput.val.vertices = (seedGraph x).val.leftVertices + (seedGraph x).val.rightVertices :=
    rfl
  rw [List.ofFn_congr hv,List.ofFn_add]
  simp only [seedSites,List.map_append,List.map_map,Function.comp_def,checkerboardOriginalSiteRow,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,List.ofFn_eq_map]
  rfl

/-- The marks of the board are the marks of the seed. -/
theorem marks_eq (x : Input D) :
    (List.ofFn fun i => (x.val.val.val.val.leftMarks i).map Fin.val) ++
      (List.ofFn fun i => (x.val.val.val.val.rightMarks i).map Fin.val) = (seedSites x).map (siteMarkList x) := by
  simp [seedSites,siteMarkList,List.ofFn_eq_map,List.map_map,Function.comp_def]

/-- **The sites read on the tables.** -/
theorem sitesOf_eq (x : Input D) :
    sitesOf (List.ofFn fun v : Fin (seedGraph x).toOrdinaryInput.val.vertices =>
        (publicSiteDartRow (seedGraph x).toOrdinaryInput v).map Fin.val)
      (List.ofFn fun i => (x.val.val.val.val.leftMarks i).map Fin.val)
      (List.ofFn fun i => (x.val.val.val.val.rightMarks i).map Fin.val)
      (List.ofFn (computedCheckerboardBit (board D x))) =
      (seedSites x).map fun v => (shoreSide v,siteMarkList x v,siteBlacks x v) := by
  unfold sitesOf
  rw [rows_eq,marks_eq,mapIdx_pair_map]
  have hl : (List.ofFn fun i => (x.val.val.val.val.leftMarks i).map Fin.val).length = (seedGraph x).val.leftVertices := by
    simp
  rw [hl]
  unfold seedSites
  simp only [List.map_append,List.mapIdx_append]
  congr 1
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.length_mapIdx,List.length_map,List.length_finRange] at h1
    simp [List.getElem_mapIdx,blacksOf_eq,shoreSide,Nat.not_le.mpr h1]
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getElem_mapIdx,List.getElem_map,blacksOf_eq,shoreSide]

/-- The site of an input with a given state function. -/
theorem firstOf_eq (bl : List ℕ) : firstOf bl = bl.headD 0 := by cases bl <;> rfl

/-- The last block is the last of the tail with the head as default. -/
theorem lastOf_eq (bl : List ℕ) : lastOf bl = (bl.tail.getLast?).getD (bl.headD 0) := by
  match bl with
  | [] => rfl
  | [a] => rfl
  | a :: b :: r =>
      simp only [lastOf,List.tail_cons,List.headD_cons,List.getLast?_eq_getElem?,List.length_cons]
      simp

/-- **The board records are the records of the seed plan.** With the selector `sel`, the state of
a site is `sel` at its shore, its marks and its number of black darts. -/
theorem boardCore_seed (x : Input D) (well : (board D x).WellFormed) (sel : Bool → List ℕ → ℕ → ℕ) :
    let st := fun v => sel (shoreSide v) (siteMarkList x v) (siteBlacks x v).length
    let S := seedPlanOf x well seedName st
    boardCore sel (List.ofFn fun v : Fin (seedGraph x).toOrdinaryInput.val.vertices =>
        (publicSiteDartRow (seedGraph x).toOrdinaryInput v).map Fin.val)
      (List.ofFn fun i => (x.val.val.val.val.leftMarks i).map Fin.val)
      (List.ofFn fun i => (x.val.val.val.val.rightMarks i).map Fin.val)
      (numericSuccessorTable (board D x).rotation) (numericSuccessorTable (board D x).pairing)
      (List.ofFn (computedCheckerboardBit (board D x))) =
      (S.verts.map S.recordOf,S.edges.map fun e => (S.dropOf seedName e.1,S.dropOf seedName e.2)) := by
  intro st S
  have live := seed_live x
  have firsts : ∀ p, p ∈ (seedSites x).map (fun v => firstOf (siteBlacks x v)) ↔
      S.verts.any (fun v => v.first == p) = true := by
    intro p
    simp only [S,seedPlanOf,List.any_map,List.any_eq_true,List.mem_map,Function.comp_apply,seedVertexOf,firstOf_eq,
      beq_iff_eq]
  have lasts : ∀ p, p ∈ (seedSites x).map (fun v => lastOf (siteBlacks x v)) ↔
      S.verts.any (fun v => SeedPlan.lastDart v == p) = true := by
    intro p
    simp only [S,seedPlanOf,List.any_map,List.any_eq_true,List.mem_map,Function.comp_apply,seedVertexOf,lastOf_eq,
      beq_iff_eq,SeedPlan.lastDart]
  have hin : ∀ d, d < (board D x).dartCount →
      hinOf ((seedSites x).map fun v => firstOf (siteBlacks x v)) (numericSuccessorTable (board D x).rotation)
        (numericSuccessorTable (board D x).pairing) d = S.hin d := by
    intro d hd
    unfold hinOf
    rw [rotPredOf_eq _ well d hd,pairOfT_eq _ _ (rotPred_lt _ well hd),← facePred_eq _ well d hd]
    simp only [S,seedPlanOf]
    by_cases h : facePred (board D x) well d ∈ (seedSites x).map (fun v => firstOf (siteBlacks x v))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact (ite_eq_left_of_eq_true _ _ (eq_true ((firsts _).mp h))).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact (ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ((firsts _).mpr h')))).symm
  have drop : ∀ d, dropOfT ((seedSites x).map fun v => lastOf (siteBlacks x v)) d = S.dropOf seedName d := by
    intro d
    unfold dropOfT SeedPlan.dropOf
    by_cases h : d ∈ (seedSites x).map (fun v => lastOf (siteBlacks x v))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact (ite_eq_left_of_eq_true _ _ (eq_true ((lasts _).mp h))).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact (ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ((lasts _).mpr h')))).symm
  unfold boardCore
  simp only [sitesOf_eq,List.map_map,Function.comp_def]
  refine Prod.ext ?_ ?_
  · simp only [S,seedPlanOf,List.map_map,Function.comp_def]
    refine List.map_congr_left fun v _ => ?_
    simp only [SeedPlan.recordOf,seedVertexOf,st]
    have darts : (siteBlacks x v).headD 0 :: (siteBlacks x v).tail = siteBlacks x v := by
      obtain ⟨a,t,e⟩ := List.exists_cons_of_ne_nil (live v)
      rw [e]; rfl
    simp only [SeedVertex.darts,darts]
    refine congrArg (fun l => (shoreSide v,sel (shoreSide v) (siteMarkList x v) (siteBlacks x v).length,l)) ?_
    refine List.map_congr_left fun d hd => ?_
    obtain ⟨h,_⟩ := (mem_siteBlacks x v d).mp hd
    exact congrArg (Prod.mk d) (hin d h)
  · have hedges : S.edges = ((seedSites x).filter fun v => shoreSide v).flatMap
        (fun v => (siteBlacks x v).map fun b => (b,rotPred (board D x) well (pairOf (board D x) b))) := rfl
    rw [hedges]
    simp only [List.filter_map,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
    refine List.flatMap_congr fun v _ => List.map_congr_left fun b hb => ?_
    obtain ⟨h,_⟩ := (mem_siteBlacks x v b).mp hb
    rw [pairOfT_eq _ b h,rotPredOf_eq _ well _ (pairOf_lt _ h),drop,drop]

end SymPlGH.Record.Direct

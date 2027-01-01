module

public import SymPlGH.Even.Direct.Cut.CutVertices

/-!
# The darts, corners and faces of the live map after a degree-two cut

See Section 14. After the cut the darts of the live map are the
survivors, renumbered in their order: the black darts after the cut are the black survivors, which are the
black darts other than `dz` and `dx` (`cut_blackDarts`, `degreeTwo_blackSurvivors`); a surviving black
dart keeps its face successor unless it is the dart `p` before `dx`, whose successor becomes `dx'`
(`cut_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- Reading the survivors along the range of their length gives them back. -/
theorem survivors_map_getD_range (S : List ℕ) : (List.range S.length).map (fun k => S.getD k 0) = S := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂]

/-- The black darts after a cut step are the black survivors, in their order. -/
theorem LiveMap.CutStep.blackDarts_map {M M' : LiveMap} {S : List ℕ} {rt pt : ℕ → ℕ} (step : M.CutStep M' S rt pt) :
    M'.blackDarts.map (fun k => S.getD k 0) = S.filter fun o => M.black o := by
  have e : M'.blackDarts = (List.range S.length).filter fun k => M.black (S.getD k 0) := by
    unfold LiveMap.blackDarts LiveMap.darts
    rw [step.count]
    refine List.filter_congr fun k hk => ?_
    rw [step.black k (by rw [step.count]; exact List.mem_range.mp hk)]
  rw [e]
  conv_rhs => rw [← survivors_map_getD_range S]
  rw [List.filter_map]
  rfl

/-- A survivor read at an index of the new map is a survivor. -/
theorem LiveMap.CutStep.getD_mem {M M' : LiveMap} {S : List ℕ} {rt pt : ℕ → ℕ} (step : M.CutStep M' S rt pt) (k : ℕ)
    (hk : k < M'.count) : S.getD k 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [← step.count]; exact hk)]
  exact List.getElem_mem _

/-- The index of the survivor read at `k` is `k`. -/
theorem LiveMap.CutStep.idxOf_getD {M M' : LiveMap} {S : List ℕ} {rt pt : ℕ → ℕ} (step : M.CutStep M' S rt pt)
    (nd : S.Nodup) (k : ℕ) (hk : k < M'.count) : S.idxOf (S.getD k 0) = k := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [← step.count]; exact hk),Option.getD_some]
  exact List.get_idxOf nd ⟨k,by rw [← step.count]; exact hk⟩

/-- **The black survivors of a degree-two cut** (Section 14): every black dart but `dz` and `dx`. -/
theorem degreeTwo_blackSurvivors {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    (dartCrosswalk M.count (M.vertexErased d)).filter (fun o => M.black o) =
      M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))]) := by
  unfold dartCrosswalk LiveMap.blackDarts LiveMap.darts
  rw [List.filter_filter,List.filter_filter]
  refine List.filter_congr fun i hi => ?_
  have ilt := List.mem_range.mp hi
  have rlt := col.rotLt d z.lt
  -- the erased darts that are black are `dz` and `dx`
  have key : M.black i = true → (i ∈ M.vertexErased d ↔ i ∈ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))]) := by
    intro bi
    simp only [vertexErased,degreeTwoBlack,List.mem_cons,List.not_mem_nil,or_false]
    cases hb : M.black d
    · simp only [Bool.false_eq_true,↓reduceIte,z.rotRot]
      have bpd : M.black (M.pair d) = true := by rw [col.blackPair d z.lt,hb]; rfl
      have bpr : M.black (M.pair (M.rot d)) = false := by
        rw [col.blackPair _ rlt,col.black_rot d z.lt,hb]; rfl
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · rw [hb] at bi; cases bi
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [bpr] at bi; cases bi
      · rintro (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
    · simp only [↓reduceIte]
      have bpd : M.black (M.pair d) = false := by rw [col.blackPair d z.lt,hb]; rfl
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · rw [col.black_rot d z.lt,hb] at bi; cases bi
        · rw [bpd] at bi; cases bi
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
  by_cases bi : M.black i = true
  · simp only [key bi,bi,Bool.true_and,Bool.and_true]
  · simp [bi]

end SymPlGH.Record.Direct

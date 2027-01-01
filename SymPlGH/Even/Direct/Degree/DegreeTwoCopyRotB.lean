module

public import SymPlGH.Even.Direct.Degree.DegreeTwoCopyRot
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBNodes

/-!
# The COPY legs after the degree-two move of case B follow the rotation

See Section 14. In case B the neighbour `x` has the single black dart
`dx`, and the merged vertex keeps the COPY node of `x'` (`legsB`). Read from `dx'`, the black darts of `x'` are the list
of `vertexCut_merged` with no dart of `x` after `dx`, so the legs of `x'` follow the rotation after the cut
(`tag0WriteB_copyRot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- **The COPY legs after the move of case B follow the rotation** (Section 14). -/
theorem tag0WriteB_copyRot {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {legs : ℕ → List ℕ} {root : ℕ → ℕ} (rot : M.CopyRot legs root)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) :
    M'.CopyRot (legsB M legs d) (fun k => root ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)) := by
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-,vzx',vxx',-,-,-,-,-,-⟩ := D
  have onlyX := tagB_onlyX col legs root (copyLegs_of_copyRot rot) dxB one
  have survB : ∀ o, o ∈ ((dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o) ↔
      o ∈ M.blackDarts ∧ o ≠ M.degreeTwoBlack d ∧ o ≠ M.pair (M.rot (M.degreeTwoBlack d)) := by
    intro o
    rw [degreeTwo_blackSurvivors col z]
    simp
  refine vertexCut_copyRot col col' z step rot _ _ (fun o ho _ _ _ => by simp only [getD_idxOf ho])
    (fun v' _ hm => by unfold legsB; exact ite_eq_right hm) ?_
  -- the merged vertex: the black darts of `x'` read from `dx'`
  obtain ⟨bs',p',l',f'⟩ := rot _ (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dx'B).1)
  obtain ⟨bs,p,-,f⟩ := rot _ (col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dxB).1)
  have nd' : bs'.Nodup := p'.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have ndb : bs.Nodup := p.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  have mem' : ∀ i, i ∈ bs' ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex (M.face (M.degreeTwoBlack d)) := fun i => by
    rw [p'.mem_iff]; simp
  have mem : ∀ i, i ∈ bs ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) :=
    fun i => by rw [p.mem_iff]; simp
  obtain ⟨-,folN⟩ := vertexCut_merged col z ndb nd' mem mem' f f'
  -- `x` has no black dart but `dx`
  have dxIn : M.pair (M.rot (M.degreeTwoBlack d)) ∈ bs := (mem _).mpr ⟨dxB,rfl⟩
  have tailX : (rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs).tail = [] := by
    obtain ⟨B,hB⟩ := rotateAt_head dxIn
    have ndB : (M.pair (M.rot (M.degreeTwoBlack d)) :: B).Nodup := hB ▸ rotateAt_nodup ndb
    rw [hB,List.tail_cons]
    refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
    have yIn : y ∈ bs := by
      have : y ∈ rotateAt (M.pair (M.rot (M.degreeTwoBlack d))) bs := by rw [hB]; exact List.mem_cons_of_mem _ hy
      unfold rotateAt at this
      exact List.mem_rotate.mp this
    have := onlyX y ((mem y).mp yIn).1 ((mem y).mp yIn).2
    subst this
    exact (List.nodup_cons.mp ndB).1 hy
  rw [tailX,List.append_nil] at folN
  have dx'In : M.face (M.degreeTwoBlack d) ∈ bs' := (mem' _).mpr ⟨dx'B,rfl⟩
  obtain ⟨A,hA⟩ := rotateAt_head dx'In
  rw [hA,List.tail_cons] at folN
  have rotl : bs'.IsRotated (M.face (M.degreeTwoBlack d) :: A) := by
    rw [← hA]; exact (rotateAt_isRotated _ _).symm
  have inS : ∀ i ∈ bs', i ∈ dartCrosswalk M.count (M.vertexErased d) := by
    intro i hi
    obtain ⟨iB,iv⟩ := (mem' i).mp hi
    exact (List.mem_filter.mp ((survB i).mpr ⟨iB,fun e => vzx' (by rw [← iv,e]),fun e => vxx' (by rw [← iv,e])⟩)).1
  refine ⟨bs',(List.perm_ext_iff_of_nodup nd' (((dartCrosswalk_nodup _ _).filter _).filter _)).mpr fun i => ?_,
    fun v' _ hm => ?_,fun o ho => ?_⟩
  · rw [mem',List.mem_filter,survB]
    simp only [decide_eq_true_eq,cutClass_merged col z]
    constructor
    · rintro ⟨iB,iv⟩
      exact ⟨⟨iB,fun e => vzx' (by rw [← iv,e]),fun e => vxx' (by rw [← iv,e])⟩,Or.inr iv⟩
    · rintro ⟨⟨iB,-,ix⟩,iv | iv⟩
      · exact absurd (onlyX i iB iv) ix
      · exact ⟨iB,iv⟩
  · unfold legsB
    rw [ite_eq_left hm,l',List.map_map]
    refine List.map_congr_left fun o ho => ?_
    simp only [Function.comp_apply,getD_idxOf (inS o ho)]
  · rw [List.formPerm_eq_of_isRotated nd' rotl]
    exact folN o (rotl.mem_iff.mp ho)

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.CopyRotLists
public import SymPlGH.Even.Direct.SplicedStars
public import SymPlGH.Even.Direct.ShapeCounts
public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten

/-!
# The COPY legs follow the rotation, across a cut of the live map

See Section 14. The clause `LiveMap.CopyRot` of a state: the legs of the COPY node of a vertex are
the roots of a list of the black darts at the vertex in which the dart after `i` is `rot (rot i)`, the next black dart
around the vertex. It is the clause `copy_rot` of the physical material of a state and of its written data.

After a cut step a list of surviving darts in which the dart after `o` is the second rotation target `φ (φ o)` gives,
renumbered by the survivors, a list in which the dart after `k` is the second rotation of the live map after the cut
(`LiveMap.CutStep.formPerm_idxOf`); the black darts at a vertex after the cut are the black survivors of its class
(`LiveMap.CutStep.perm_blackAt`); together they give the clause after the cut from a list at every new vertex
(`LiveMap.CutStep.copy_rot`). The roots of the corners of a written state are distinct (`WrittenData.root_inj`).

* `LiveMap.CopyRot`, `copyRot_nodup`, `copyLegs_of_copyRot`.
* `LiveMap.CutStep.formPerm_idxOf`, `LiveMap.CutStep.perm_blackAt`, `LiveMap.CutStep.vertex_iff_cls`,
  `LiveMap.CutStep.copy_rot`.
* `WrittenData.root_inj`, `WrittenData.legs_nodup_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- **The COPY legs follow the rotation** (Section 14): the legs of the COPY node of every vertex
are the roots of a list
of the black darts at the vertex in which the dart after `i` is `rot (rot i)`, the next black dart around the vertex.
This is the clause `copy_rot` of the physical material of a state and of its written data. -/
def LiveMap.CopyRot (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) : Prop :=
  ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
    legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)

/-- The list of the black darts at a vertex in the clause `copy_rot` has no repetition. -/
theorem copyRot_nodup {M : LiveMap} {legs : ℕ → List ℕ} {root : ℕ → ℕ}
    (h : ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
      legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)) :
    ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Nodup ∧ bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
      legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i) := by
  intro v hv
  obtain ⟨bs,p,l,f⟩ := h v hv
  exact ⟨bs,p.nodup_iff.mpr (M.blackDarts_nodup.filter _),p,l,f⟩

/-- The clause `copy_rot` gives the clause `copyLegs`: the COPY legs are the roots of the black darts at the vertex. -/
theorem copyLegs_of_copyRot {M : LiveMap} {legs : ℕ → List ℕ} {root : ℕ → ℕ} (h : M.CopyRot legs root) :
    ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root) := by
  intro v hv
  obtain ⟨bs,p,l,-⟩ := h v hv
  rw [l]
  exact p.map root

/-- The clause `copy_rot` survives a renaming of the legs and the roots by one map. -/
theorem copyRot_map {M : LiveMap} {legs : ℕ → List ℕ} {root : ℕ → ℕ} (h : M.CopyRot legs root) (g : ℕ → ℕ) :
    M.CopyRot (fun v => (legs v).map g) (fun i => g (root i)) := by
  intro v hv
  obtain ⟨bs,p,l,f⟩ := h v hv
  exact ⟨bs,p,by show (legs v).map g = _; rw [l,List.map_map]; rfl,f⟩

/-- The roots of a list erased at an entry, when the roots are distinct on the list. -/
theorem map_erase_injOn {l : List ℕ} {f : ℕ → ℕ} (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) {a : ℕ} (ha : a ∈ l) :
    (l.map f).erase (f a) = (l.erase a).map f := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
      by_cases hx : x = a
      · subst hx
        simp [List.erase_cons_head]
      · have hxa : f x ≠ f a := fun e => hx (inj x List.mem_cons_self a ha e)
        have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hx)
        rw [List.map_cons,List.erase_cons_tail (by simpa using hxa),List.erase_cons_tail (by simpa using hx),
          List.map_cons,ih (fun y hy z hz e => inj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz) e) ha']

/-- **A cyclic list of surviving darts, renumbered after a cut step**: if the dart after `o` is the second rotation
target `φ (φ o)`, then in the renumbered list the dart after `k` is the second rotation of the live map after the cut. -/
theorem LiveMap.CutStep.formPerm_idxOf {M M' : LiveMap} (col' : M'.Coloured) {S : List ℕ} {φ pt : ℕ → ℕ}
    (step : M.CutStep M' S φ pt) {L : List ℕ} (nd : L.Nodup) (sub : ∀ o ∈ L, o ∈ S)
    (fol : ∀ o ∈ L, L.formPerm o = φ (φ o)) :
    ∀ k ∈ L.map S.idxOf, (L.map S.idxOf).formPerm k = M'.rot (M'.rot k) := by
  intro k hk
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hk
  have inj : ∀ a ∈ L, ∀ b ∈ L, S.idxOf a = S.idxOf b → a = b := fun a ha b hb h => by
    rw [← getD_idxOf (sub a ha),h,getD_idxOf (sub b hb)]
  rw [formPerm_map_injOn nd inj ho,fol o ho]
  have oS := sub o ho
  have lt : S.idxOf o < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem oS
  have φS : φ o ∈ S := step.rot_mem col' oS
  have lt' : S.idxOf (φ o) < M'.count := by rw [step.count]; exact List.idxOf_lt_length_of_mem φS
  rw [step.rot _ lt,getD_idxOf oS,step.rot _ lt',getD_idxOf φS]

/-- **The black darts at a vertex after a cut step**: when the vertex `v'` after the cut is the class `c` of a map `cls`
on the survivors, the black darts at `v'` are the black survivors of the class `c`, renumbered. -/
theorem LiveMap.CutStep.perm_blackAt {M M' : LiveMap} {S : List ℕ} {rt pt : ℕ → ℕ} (step : M.CutStep M' S rt pt)
    (nd : S.Nodup) (cls : ℕ → ℕ) {v' c : ℕ} (hv : ∀ k < M'.count, M'.vertex k = v' ↔ cls (S.getD k 0) = c)
    {L : List ℕ} (hL : L.Perm ((S.filter fun o => M.black o).filter fun o => cls o = c)) :
    (L.map S.idxOf).Perm (M'.blackDarts.filter fun k => M'.vertex k = v') := by
  have lt : ∀ k ∈ M'.blackDarts, k < M'.count := fun k hk => ((M'.mem_blackDarts k).mp hk).1
  have e : (M'.blackDarts.filter fun k => M'.vertex k = v').map (fun k => S.getD k 0) =
      (S.filter fun o => M.black o).filter fun o => cls o = c := by
    rw [← step.blackDarts_map,List.filter_map]
    congr 1
    refine List.filter_congr fun k hk => ?_
    simp only [Function.comp_apply,decide_eq_decide]
    exact hv k (lt k hk)
  have back : ((M'.blackDarts.filter fun k => M'.vertex k = v').map fun k => S.getD k 0).map S.idxOf =
      M'.blackDarts.filter fun k => M'.vertex k = v' := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (M'.blackDarts.filter fun k => M'.vertex k = v')]
    refine List.map_congr_left fun k hk => ?_
    exact step.idxOf_getD nd k (lt k (List.mem_filter.mp hk).1)
  rw [← back,e]
  exact hL.map _

/-- The vertex of a dart after a cut step is the vertex of a representative exactly when their classes agree, when the
classes of the survivors read the vertices after the cut. -/
theorem LiveMap.CutStep.vertex_iff_cls {M M' : LiveMap} {S : List ℕ} {rt pt : ℕ → ℕ} (step : M.CutStep M' S rt pt)
    (nd : S.Nodup) (cls : ℕ → ℕ)
    (hcls : ∀ o ∈ S, ∀ o' ∈ S, M'.vertex (S.idxOf o) = M'.vertex (S.idxOf o') ↔ cls o = cls o') {v' : ℕ}
    (hv' : v' ∈ M'.vertexReps) : ∀ k < M'.count, M'.vertex k = v' ↔ cls (S.getD k 0) = cls (S.getD v' 0) := by
  obtain ⟨vlt,vrep⟩ : v' < M'.count ∧ M'.vertex v' = v' := by
    simpa [LiveMap.vertexReps,LiveMap.darts] using hv'
  intro k hk
  have := hcls _ (step.getD_mem k hk) _ (step.getD_mem v' vlt)
  rw [step.idxOf_getD nd k hk,step.idxOf_getD nd v' vlt,vrep] at this
  exact this

/-- **The clause `copy_rot` after a cut step**: at every vertex `v'` after the cut a list `L` of the black survivors of
its class, in which the dart after `o` is the second rotation target `φ (φ o)`, whose roots, renumbered, are the legs
of the COPY node of `v'`. -/
theorem LiveMap.CutStep.copy_rot {M M' : LiveMap} (col' : M'.Coloured) {S : List ℕ} {φ pt : ℕ → ℕ}
    (step : M.CutStep M' S φ pt) (nd : S.Nodup) (cls : ℕ → ℕ)
    (hcls : ∀ o ∈ S, ∀ o' ∈ S, M'.vertex (S.idxOf o) = M'.vertex (S.idxOf o') ↔ cls o = cls o')
    (legs' : ℕ → List ℕ) (root' : ℕ → ℕ)
    (h : ∀ v' ∈ M'.vertexReps, ∃ L : List ℕ,
      L.Perm ((S.filter fun o => M.black o).filter fun o => cls o = cls (S.getD v' 0)) ∧
      legs' v' = (L.map S.idxOf).map root' ∧ ∀ o ∈ L, L.formPerm o = φ (φ o)) :
    M'.CopyRot legs' root' := by
  intro v' hv'
  obtain ⟨L,hL,hlegs,fol⟩ := h v' hv'
  have ndL : L.Nodup := hL.nodup_iff.mpr ((nd.filter _).filter _)
  have sub : ∀ o ∈ L, o ∈ S := fun o ho => (List.mem_filter.mp (List.mem_filter.mp (hL.subset ho)).1).1
  exact ⟨L.map S.idxOf,step.perm_blackAt nd cls (step.vertex_iff_cls nd cls hcls hv') hL,hlegs,
    step.formPerm_idxOf col' ndL sub fol⟩

section Written

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- **The roots of the corners of a written state are distinct** (for Lemma 14.13): every ribbon has two ports, and the
root of a corner is a port of the COPY node of its vertex and of the first strip of its stem or of its corner. -/
theorem WrittenData.root_inj (W : WrittenData T M m hostIn legs physical old root stem fringe) {i j : ℕ}
    (hi : i ∈ M.blackDarts) (hj : j ∈ M.blackDarts) (h : root i = root j) : i = j := by
  obtain ⟨nd,-⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  by_contra ne
  exact slot_apart (shapePiece M root stem fringe) (shapeSlots M) nd (mem_shapeSlots M 0 i (by omega) hi)
    (mem_shapeSlots M 0 j (by omega) hj) (by simp [ne])
    (show root i ∈ shapePiece M root stem fringe (0,i) from ReplayTable.head_mem_linkLegs _ _)
    (show root i ∈ shapePiece M root stem fringe (0,j) from h ▸ ReplayTable.head_mem_linkLegs _ _)

/-- The roots of a list of black darts without repetition have no repetition. -/
theorem WrittenData.legs_nodup_of (W : WrittenData T M m hostIn legs physical old root stem fringe) {bs : List ℕ}
    (nd : bs.Nodup) (hb : ∀ i ∈ bs, i ∈ M.blackDarts) : (bs.map root).Nodup :=
  nd.map_on fun a ha b hb' e => W.root_inj (hb a ha) (hb b hb') e

end Written

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.BlackLeafAt
public import SymPlGH.Even.Direct.Bigon.BigonPrepare

/-!
# The darts of a black leaf petal in a written state

See Lemma 14.9. At a black leaf petal `{d, e = face d}` with the leaf `v` of `d` of
degree two and a hub of degree at least three, the writer reads the corner `d` at `v`, the corner `e` at the hub and the
bare corner `ay = rot (rot e)` just after `e` at the hub. They are distinct black darts; `v` and the hub are distinct
vertices of opposite shores, and `d` is the only black dart at `v`.

* `blackLeaf_darts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {M : LiveMap}

/-- **The darts of a black leaf petal** (Lemma 14.9): with a hub of degree at least three, `d`,
`e = face d` and the bare
corner `ay = rot (rot e)` of the hub are distinct black darts; `ay` lies at the hub, `v` and the hub are distinct
vertices of opposite shores, and the black darts at `v` are `[d]`. -/
theorem blackLeaf_darts {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    [d,e,ay].Nodup ∧ (∀ i ∈ [d,e,ay], i ∈ M.blackDarts) ∧ M.vertex ay = M.vertex e ∧ M.vertex d ≠ M.vertex e ∧
      M.face e = d ∧ M.shore e = !M.shore d ∧ M.shore ay = M.shore e ∧ M.vertex d ∈ M.vertexReps ∧
      M.vertex e ∈ M.vertexReps ∧ (M.blackDarts.filter fun i => M.vertex i = M.vertex d) = [d] := by
  intro e ay
  have col := W.coloured
  have sh := W.shored
  obtain ⟨ee,elt,eb,fe,ed,rlt,rb,ve,vr⟩ := b.facts col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have r1 := col.rotLt e elt
  have aylt : ay < M.count := col.rotLt _ r1
  have ayb : M.black ay = true := by
    show M.black (M.rot (M.rot e)) = true
    rw [col.black_rot _ r1,col.black_rot e elt,eb]; rfl
  have vay : M.vertex ay = M.vertex e := by
    show M.vertex (M.rot (M.rot e)) = M.vertex e
    rw [col.vertex_rot _ r1,col.vertex_rot e elt]
  have ayd : ay ≠ d := fun h => ve (by rw [← vay,h])
  have se : M.shore e = !M.shore d := by
    show M.shore (M.face d) = !M.shore d
    rw [ee,(sh _ rlt).2,(sh d b.lt).1]
  have say : M.shore ay = M.shore e := by
    show M.shore (M.rot (M.rot e)) = M.shore e
    rw [(sh _ r1).1,(sh e elt).1]
  have only : (M.blackDarts.filter fun i => M.vertex i = M.vertex d) = [d] := by
    set l := M.blackDarts.filter fun i => M.vertex i = M.vertex d with hl
    have nd : l.Nodup := M.blackDarts_nodup.filter _
    have cyc : ∀ k, M.rot^[k] d = d ∨ M.rot^[k] d = M.rot d := by
      intro k
      induction k with
      | zero => left; rfl
      | succ k ih =>
          rcases ih with h | h
          · right; rw [Function.iterate_succ_apply',h]
          · left; rw [Function.iterate_succ_apply',h,b.rotRot]
    have all : ∀ i ∈ l, i = d := by
      intro i hi
      simp only [hl,List.mem_filter,decide_eq_true_eq] at hi
      obtain ⟨hiB,hv⟩ := hi
      obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp hiB
      obtain ⟨n,hn⟩ := col.reach_of_vertex d i b.lt ilt hv.symm
      rcases cyc n with h | h
      · rw [← hn,h]
      · rw [← hn,h,rb] at ib; exact absurd ib (by simp)
    have dIn : d ∈ l := by simp [hl,memB d b.lt b.black]
    obtain ⟨l₁,l₂,hsplit⟩ := List.append_of_mem dIn
    have h₁ : l₁ = [] := by
      rcases l₁ with _ | ⟨x,xs⟩
      · rfl
      · exfalso
        have hx : x = d := all x (by rw [hsplit]; simp)
        have := nd
        rw [hsplit,hx] at this
        simp at this
    have h₂ : l₂ = [] := by
      rcases l₂ with _ | ⟨x,xs⟩
      · rfl
      · exfalso
        have hx : x = d := all x (by rw [hsplit]; simp)
        have := nd
        rw [hsplit,h₁,hx] at this
        simp at this
    rw [hsplit,h₁,h₂]; rfl
  refine ⟨?_,?_,vay,Ne.symm ve,fe,se,say,col.vertex_mem_reps _ b.lt,col.vertex_mem_reps _ elt,only⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨Ne.symm ed,Ne.symm ayd⟩,Ne.symm hub⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact memB _ b.lt b.black
    · exact memB _ elt eb
    · exact memB _ aylt ayb

/-- **The node layout at three black darts** (Section 14): the corners, stems and fringe leaves of three distinct black
darts `d`, `e`, `a` first, then the other corners, the COPY nodes, the other stems and fringe leaves, and the old
nodes. -/
theorem three_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap)
    (nodes : List MacroVertex) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : nodes.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      physical ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (d e a : ℕ) (darts : [d,e,a].Nodup) (inB : ∀ i ∈ [d,e,a], i ∈ M.blackDarts) :
    let S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)
    let F := fun i => (fringe i).flatMap (FringeLeaf.nodes T)
    nodes.Perm (M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e :: M.cornerOf T.L hostIn a ::
      (S d ++ S e ++ S a ++ F d ++ F e ++ F a ++
        (M.blackDarts.filter fun i => decide (i ∉ [d,e,a])).map (M.cornerOf T.L hostIn) ++
        M.copies T.L legs ++
        (M.blackDarts.filter fun i => decide (i ∉ [d,e,a])).flatMap (fun i => S i ++ F i) ++
        old)) := by
  intro S F
  have bSplit := perm_split M.blackDarts [d,e,a] M.blackDarts_nodup darts inB
  have corners : (M.corners T.L hostIn).Perm
      ([d,e,a].map (M.cornerOf T.L hostIn) ++
        (M.blackDarts.filter fun i => decide (i ∉ [d,e,a])).map (M.cornerOf T.L hostIn)) := by
    rw [← List.map_append]; exact bSplit.map _
  have phys : physical.Perm ([d,e,a].flatMap (fun i => S i ++ F i) ++
      (M.blackDarts.filter fun i => decide (i ∉ [d,e,a])).flatMap (fun i => S i ++ F i)) := by
    rw [← List.flatMap_append]; exact hPhys.trans (bSplit.flatMap_right _)
  refine hn.trans ?_
  have big := ((corners.append (List.Perm.refl (M.copies T.L legs))).append
    (List.Perm.refl ([] : List MacroVertex))).append phys |>.append (List.Perm.refl old)
  simp only [List.map_nil,List.append_nil] at big ⊢
  refine big.trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,
    List.count_cons,List.count_nil]
  omega

/-- The nodes of a written state outside the region of a black leaf petal. -/
def blackLeafRest {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) : List MacroVertex :=
  let ds := [d,M.face d,M.rot (M.rot (M.face d))]
  (fringe (M.rot (M.rot (M.face d)))).flatMap (FringeLeaf.nodes T) ++
    (M.blackDarts.filter fun i => decide (i ∉ ds)).map (M.cornerOf T.L hostIn) ++
    (M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.face d)])).map (fun v => copyNode T.L (legs v)) ++
    (M.blackDarts.filter fun i => decide (i ∉ ds)).flatMap (fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
    old

/-- **The node layout at a black leaf petal** (Section 14): the COPY node of the leaf has the one leg `root d`. -/
theorem blackLeaf_layout {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)
    let F := fun i => (fringe i).flatMap (FringeLeaf.nodes T)
    (legs (M.vertex d)).Perm [root d] ∧
    m.2.2.Perm (copyNode T.L (legs (M.vertex d)) :: copyNode T.L (legs (M.vertex e)) ::
      M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e :: M.cornerOf T.L hostIn ay ::
      (S d ++ S e ++ S ay ++ F d ++ F e ++ blackLeafRest T M hostIn legs old root stem fringe d)) := by
  unfold blackLeafRest
  dsimp only
  obtain ⟨nd3,inB,-,vde,-,-,-,vx,vy,only⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d b hub
  set e := M.face d with he
  set ay := M.rot (M.rot e) with hay
  have one : (legs (M.vertex d)).Perm [root d] := by
    have p := W.copyLegs (M.vertex d) vx
    rw [only] at p
    exact p
  refine ⟨one,?_⟩
  have L := three_nodes T M m.2.2 hostIn legs physical old root stem fringe W.nodes W.phys d e ay nd3 inB
  dsimp only at L
  have vs := perm_split M.vertexReps [M.vertex d,M.vertex e] M.vertexReps_nodup (by
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true,not_false_eq_true]
    exact vde) (by
    intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> assumption)
  have copies := vs.map (fun v => copyNode T.L (legs v))
  refine L.trans ?_
  unfold LiveMap.copies
  rw [List.perm_iff_count]; intro v
  have cc := copies.count_eq v
  simp only [List.map_append,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.append_nil] at cc ⊢
  omega

end SymPlGH.Record.Direct

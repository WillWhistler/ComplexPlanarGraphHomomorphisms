module

public import SymPlGH.Even.Direct.Degree.DegreeTwoShape

/-!
# The ribbons of a written state counted at their ports

See Section 14. In a state that writes
the live map, the ports of the corners, the COPY nodes and the physical material are counted ribbon by
ribbon (`shape_ports`): every leg ribbon of a stem, every host ribbon and every leg ribbon of a fringe
leaf has both its ports there, while the `Y` ribbons of the stems and the old ribbons of the fringe
leaves have one port there each. Since a ribbon of a well-formed drawing has two ports in all, the
ribbons of the first kind are distinct and none of them is an old ribbon of the physical material
(`shape_separation`). These ribbons are grouped by slots: the stem legs of a black dart (slot `0`), the
host ribbons written by its corner and its fringe leaves (slot `1`), the legs of its fringe leaves
(slot `2`).

* `shapePiece`, `shapeSlots`, `shapeOld`.
* `shape_ports`, `shape_separation`, `nodup_of_slots`, `slot_apart`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The ribbons of a written state with both ports on the physical skeleton, by slot: the leg ribbons
of the stem of a black dart (`0`), the host ribbons written by its corner and its fringe leaves (`1`),
the leg ribbons of its fringe leaves (`2`). -/
def shapePiece (M : LiveMap) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) :
    ℕ × ℕ → List ℕ
  | (0,j) => linkLegs (root j) (stem j)
  | (1,j) => hostName (M.name j) :: (fringe j).map FringeLeaf.hostOut
  | (_+2,j) => (fringe j).flatMap fun f => linkLegs f.leg f.links

/-- The slots of the black darts. -/
def shapeSlots (M : LiveMap) : List (ℕ × ℕ) := M.blackDarts.flatMap fun j => [(0,j),(1,j),(2,j)]

/-- The old ribbons of the physical material of a black dart: the `Y` ribbons of its stem and the old
ribbons of its fringe leaves. -/
def shapeOld (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (j : ℕ) : List ℕ :=
  chainYs (stem j) ++ (fringe j).flatMap leafOld

/-- The port list of a flat map is the flat map of the port lists. -/
theorem portList_flatMap {α : Type} (g : α → List MacroVertex) : ∀ l : List α,
    portList (l.flatMap g) = l.flatMap fun a => portList (g a)
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons,portList_append,portList_flatMap g l,List.flatMap_cons]

/-- The count in a mapped list is the sum of the singleton counts. -/
theorem count_map_sum {α : Type} (h : α → ℕ) (x : ℕ) : ∀ l : List α,
    (l.map h).count x = (l.map fun a => [h a].count x).sum
  | [] => rfl
  | a :: l => by
      rw [List.map_cons,List.count_cons,List.map_cons,List.sum_cons,count_map_sum h x l]
      simp only [List.count_cons,List.count_nil]
      omega

/-- A host path lists its host ribbons twice: once as inputs, once as outputs. -/
theorem hostPath_ins : ∀ (fs : List FringeLeaf) (a b : ℕ), HostPath a fs b →
    fs.map FringeLeaf.hostIn ++ [b] = a :: fs.map FringeLeaf.hostOut
  | [], _, _, h => by simp only [HostPath] at h; simp [h]
  | f :: fs, _, b, ⟨hin,path⟩ => by
      simp only [List.map_cons,List.cons_append]
      rw [hostPath_ins fs f.hostOut b path,hin]

/-- A flat map over the shape slots, in closed form. -/
theorem shapeSlots_flatMap (M : LiveMap) (P : ℕ × ℕ → List ℕ) :
    (shapeSlots M).flatMap P = M.blackDarts.flatMap fun j => P (0,j) ++ (P (1,j) ++ P (2,j)) := by
  unfold shapeSlots
  rw [List.flatMap_assoc]
  simp

/-- Every slot index below three at a black dart is a shape slot. -/
theorem mem_shapeSlots (M : LiveMap) (k j : ℕ) (hk : k < 3) (hj : j ∈ M.blackDarts) : (k,j) ∈ shapeSlots M := by
  unfold shapeSlots
  refine List.mem_flatMap.mpr ⟨j,hj,?_⟩
  interval_cases k <;> simp

namespace LiveMap

variable {M : LiveMap}

/-- The face successor permutes the black darts. -/
theorem Coloured.face_perm (h : M.Coloured) : (M.blackDarts.map M.face).Perm M.blackDarts := by
  have nd : (M.blackDarts.map M.face).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb e => ?_) M.blackDarts_nodup
    have la := ((M.mem_blackDarts a).mp ha).1
    have lb := ((M.mem_blackDarts b).mp hb).1
    have := h.rotInj _ (h.pairLt _ la) _ (h.pairLt _ lb) e
    rw [← h.pairPair a la,this,h.pairPair b lb]
  have sub : (M.blackDarts.map M.face).Subperm M.blackDarts := by
    refine nd.subperm fun i hi => ?_
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨la,ba⟩ := (M.mem_blackDarts a).mp ha
    exact (M.mem_blackDarts _).mpr ⟨h.rotLt _ (h.pairLt _ la),by rw [h.blackFace a la]; exact ba⟩
  exact sub.perm_of_length_le (by simp)

/-- The black darts listed vertex by vertex. -/
theorem Coloured.vertex_partition (h : M.Coloured) :
    (M.vertexReps.flatMap fun v => M.blackDarts.filter fun i => M.vertex i = v).Perm M.blackDarts := by
  refine (List.perm_ext_iff_of_nodup ?_ M.blackDarts_nodup).mpr fun i => ?_
  · refine List.nodup_flatMap.mpr ⟨fun v _ => M.blackDarts_nodup.filter _,?_⟩
    refine List.Pairwise.imp ?_ M.vertexReps_nodup
    intro a b ab x hx hy
    simp only [List.mem_filter,decide_eq_true_eq] at hx hy
    exact ab (hx.2.symm.trans hy.2)
  · simp only [List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨_,_,hi,_⟩; exact hi
    · intro hi
      exact ⟨M.vertex i,h.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1,hi,rfl⟩

end LiveMap

/-- The legs of the COPY nodes are the roots of the black darts. -/
theorem copies_ports (M : LiveMap) (L : PhysicalLabels) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (col : M.Coloured)
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root)) :
    (portList (M.copies L legs)).Perm (M.blackDarts.map root) := by
  have e : portList (M.copies L legs) = M.vertexReps.flatMap legs := by
    unfold LiveMap.copies portList
    rw [List.flatMap_map]
    exact List.flatMap_congr fun v _ => ports_copyNode L (legs v)
  rw [e]
  refine (List.Perm.flatMap_left _ hLegs).trans ?_
  rw [← List.map_flatMap]
  exact col.vertex_partition.map root

/-- The ports of the strips, corner, COPY leg and fringe leaves of one black dart. -/
theorem dart_ports {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (hostIn : ℕ → ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (j : ℕ)
    (hEnd : linkEnd (root j) (stem j) = legName (M.name j))
    (path : HostPath (hostName (M.name j)) (fringe j) (hostIn (M.face j))) (x : ℕ) :
    ([legName (M.name j),hostIn (M.face j),hostName (M.name j)] ++ ([root j] ++
      (portList (linkNodes (T.strip (M.shore j)) (root j) (stem j)) ++
        portList ((fringe j).flatMap (FringeLeaf.nodes T))))).count x =
      2 * (shapePiece M root stem fringe (0,j) ++ (shapePiece M root stem fringe (1,j) ++
        shapePiece M root stem fringe (2,j))).count x + (shapeOld stem fringe j).count x := by
  have c₁ := (linkNodes_portList (T.strip (M.shore j)) (root j) (stem j)).count_eq x
  have c₂ := congrArg (List.count x) (linkLegs_dropLast_end (root j) (stem j))
  have c₃ := congrArg (List.count x) (linkLegs_eq_cons_tail (root j) (stem j))
  have c₅ := congrArg (List.count x) (hostPath_ins (fringe j) _ _ path)
  have c₄ : (portList ((fringe j).flatMap (FringeLeaf.nodes T))).count x =
      ((fringe j).map FringeLeaf.hostIn).count x + ((fringe j).map FringeLeaf.hostOut).count x +
        2 * ((fringe j).flatMap fun f => linkLegs f.leg f.links).count x + ((fringe j).flatMap leafOld).count x := by
    rw [portList_flatMap,((List.Perm.flatMap_left _ fun f _ => leafNodes_portList T f)).count_eq,
      List.count_flatMap,List.count_flatMap,List.count_flatMap,count_map_sum,count_map_sum]
    simp only [Function.comp_def,List.count_cons,List.count_append,List.count_nil]
    simp only [List.sum_map_add,List.map_const',List.sum_replicate,smul_zero]
    omega
  simp only [shapePiece,shapeOld,chainYs,List.count_append,List.count_cons,List.count_nil] at c₁ c₂ c₃ c₅ ⊢
  rw [hEnd] at c₂
  omega

/-- **The ports of the physical skeleton of a written state** (Section 14): the corners, the COPY nodes and
the physical material carry every slot ribbon twice and every old ribbon of the physical material once. -/
theorem shape_ports {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (col : M.Coloured)
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i))
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (hPath : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i))) (x : ℕ) :
    (portList (M.corners T.L hostIn ++ M.copies T.L legs ++ physical)).count x =
      2 * ((shapeSlots M).flatMap (shapePiece M root stem fringe)).count x +
        (M.blackDarts.flatMap (shapeOld stem fringe)).count x := by
  have corners : portList (M.corners T.L hostIn) =
      M.blackDarts.flatMap fun j => [legName (M.name j),hostIn j,hostName (M.name j)] := by
    unfold LiveMap.corners portList
    rw [List.flatMap_map]
    exact List.flatMap_congr fun j _ => by simp [cornerNode]
  have copies := (copies_ports M T.L legs root col hLegs).count_eq x
  have phys : (portList physical).count x = (M.blackDarts.flatMap fun j =>
      portList (linkNodes (T.strip (M.shore j)) (root j) (stem j)) ++
        portList ((fringe j).flatMap (FringeLeaf.nodes T))).count x := by
    have := (hPhys.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).count_eq x
    change (portList physical).count x = (portList _).count x at this
    rw [this,portList_flatMap]
    exact congrArg (List.count x) (List.flatMap_congr fun j _ => portList_append _ _)
  have per : (M.blackDarts.map fun j => ([legName (M.name j),hostIn (M.face j),hostName (M.name j)] ++ ([root j] ++
      (portList (linkNodes (T.strip (M.shore j)) (root j) (stem j)) ++
        portList ((fringe j).flatMap (FringeLeaf.nodes T))))).count x).sum =
      (M.blackDarts.map fun j => 2 * (shapePiece M root stem fringe (0,j) ++ (shapePiece M root stem fringe (1,j) ++
        shapePiece M root stem fringe (2,j))).count x + (shapeOld stem fringe j).count x).sum :=
    congrArg List.sum (List.map_congr_left fun j hj => dart_ports T M hostIn root stem fringe j (hEnd j hj) (hPath j hj) x)
  have shift : (M.blackDarts.map fun j => [hostIn j].count x).sum =
      (M.blackDarts.map fun j => [hostIn (M.face j)].count x).sum := by
    have := (col.face_perm.map fun j => [hostIn j].count x).sum_eq
    rw [List.map_map] at this
    exact this.symm
  rw [portList_append,portList_append,List.count_append,List.count_append,corners,copies,phys,shapeSlots_flatMap,
    List.count_flatMap,List.count_flatMap,List.count_flatMap,List.count_flatMap,count_map_sum]
  simp only [Function.comp_def,List.count_append,List.count_cons,List.count_nil,List.sum_map_add,
    List.sum_map_mul_left,List.map_const',List.sum_replicate,smul_zero] at per shift ⊢
  omega

/-- **The slot ribbons of a written state are distinct and are not old ribbons of its physical
material** (Section 14): every ribbon of a well-formed drawing has two ports. -/
theorem shape_separation {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (wf : m.WellFormed) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (col : M.Coloured)
    (hn : m.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      physical ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i))
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (hPath : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i))) :
    ((shapeSlots M).flatMap (shapePiece M root stem fringe)).Nodup ∧
      ∀ e ∈ (shapeSlots M).flatMap (shapePiece M root stem fringe), e ∉ M.blackDarts.flatMap (shapeOld stem fringe) := by
  simp only [List.map_nil,List.append_nil] at hn
  have sub : (M.corners T.L hostIn ++ M.copies T.L legs ++ physical).Subperm m.2.2 :=
    (List.sublist_append_left _ old).subperm.trans hn.symm.subperm
  have two := fun x => (shape_ports T M hostIn legs physical root stem fringe col
    hPhys hEnd hLegs hPath x).symm.trans_le (count_le_two wf sub x)
  refine ⟨List.nodup_iff_count_le_one.mpr fun x => by have := two x; omega,fun e he hB => ?_⟩
  have := two e
  have := List.count_pos_iff.mpr he
  have := List.count_pos_iff.mpr hB
  omega

/-- Pointwise sublists up to permutation give flat maps that are sublists up to permutation. -/
theorem subperm_flatMap {α β : Type} (f g : α → List β) : ∀ l : List α, (∀ a ∈ l, (f a).Subperm (g a)) →
    (l.flatMap f).Subperm (l.flatMap g)
  | [], _ => List.Subperm.refl _
  | a :: l, h => by
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (h a List.mem_cons_self).append (subperm_flatMap f g l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **Lists of slot ribbons are duplicate-free** when each part lies in its own slot. -/
theorem nodup_of_slots {α : Type} (P : α → List ℕ) (S : List α) (nd : (S.flatMap P).Nodup)
    (parts : List (α × List ℕ)) (hslots : (parts.map Prod.fst).Nodup) (hin : ∀ p ∈ parts, p.1 ∈ S)
    (hsub : ∀ p ∈ parts, p.2.Subperm (P p.1)) : (parts.flatMap Prod.snd).Nodup := by
  have h₁ : (parts.flatMap Prod.snd).Subperm ((parts.map Prod.fst).flatMap P) := by
    rw [List.flatMap_map]; exact subperm_flatMap _ _ parts hsub
  have h₂ : ((parts.map Prod.fst).flatMap P).Subperm (S.flatMap P) := by
    obtain ⟨l,p,s⟩ := hslots.subperm fun a ha => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      exact hin q hq
    exact (p.symm.flatMap_right P).subperm.trans (s.flatMap P).subperm
  obtain ⟨l,p,s⟩ := h₁.trans h₂
  exact p.nodup_iff.mp (nd.sublist s)

/-- Ribbons of two different slots are different. -/
theorem slot_apart {α : Type} (P : α → List ℕ) (S : List α) (nd : (S.flatMap P).Nodup) {s s' : α} (hs : s ∈ S)
    (hs' : s' ∈ S) (ne : s ≠ s') {e : ℕ} (he : e ∈ P s) (he' : e ∈ P s') : False := by
  have pw := (List.nodup_flatMap.mp nd).2
  have : Std.Symm (Function.onFun List.Disjoint P) := ⟨fun _ _ h => h.symm⟩
  exact pw.forall hs hs' ne he he'

end SymPlGH.Record.Direct

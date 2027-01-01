module

public import SymPlGH.Even.Direct.White.WhiteBigonChordConfig
public import SymPlGH.Even.Direct.NamesLinkedDecide
public import SymPlGH.Even.Direct.WellFormedStep

/-!
# The interior of a white bigon read as one chord is one disk or two

See Theorem 14.10 and Lemma 14.23. In a written drawing in which a white bigon is
read as one chord (`ChordAt`), the interior reads the inner sides `u`, `w` and its own ribbons as distinct names: every
name is read twice in the drawing, and `u` once more by the strip of the deleted `P` (`chordAt_names_nodup`). Outside
the interior the strip of the deleted `P`, the COPY node of `x`, the corners of the surviving `P` and of the deleted `Q`
and the strip of the deleted `Q` join `u` to `w`; so in a plane drawing an interior attached to `u` or `w` through its
own ribbons is one disk on `u, w`, in which `w` is joined to `u`, or the disk of the nodes joined to `u` beside the
disk of the others, reading their own ribbons twice and their inner side once (`chordAt_disks_ports`, from
`Macro.disks_of_attached_ports`; `chordAt_disks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The interior of a chord reads its inner sides and its own ribbons as distinct names**: every name is read twice
in the drawing, the inner sides once more by the strips of the deleted corners. -/
theorem chordAt_names_nodup {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) : (u :: w :: IO).Nodup := by
  have col := W.coloured
  obtain ⟨⟨pB,-,-,-⟩,-,-,-⟩ := b.byShore col W.shored
  have hn := W.nodes
  have subO : Oold.Subperm m.2.2 := C.interior.trans ((List.sublist_append_right _ old).subperm.trans hn.symm.subperm)
  have hO : ∀ a, (portList Oold).count a ≤ 2 := count_le_two W.wf subO
  have cntO : ∀ e, (portList Oold).count e = IO.count e + (IO.count e + [u,w].count e) := fun e => by
    rw [C.ports.count_eq e,List.count_append,List.count_append]
  have uIn : 1 ≤ [u, w].count u := List.count_pos_iff.mpr (by simp)
  have wIn : 1 ≤ [u, w].count w := List.count_pos_iff.mpr (by simp)
  have uIO : u ∉ IO := fun h => by
    have := hO u; have := cntO u; have := List.count_pos_iff.mpr h; omega
  have wIO : w ∉ IO := fun h => by
    have := hO w; have := cntO w; have := List.count_pos_iff.mpr h; omega
  have ndIO : IO.Nodup := List.nodup_iff_count_le_one.mpr fun a => by
    have := hO a; have := cntO a; omega
  have uw : u ≠ w := by
    intro e
    -- the strip of the deleted `P` reads `u` outside the interior
    have split := written_nodes_split T M m.2.2 hostIn legs physical old root stem fringe hn W.phys [M.bigonP d]
      (List.nodup_singleton _) (by simpa using pB)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at split
    have part : ((linkNodes (T.strip (M.shore (M.bigonP d))) (root (M.bigonP d)) (stem (M.bigonP d)) ++
        (fringe (M.bigonP d)).flatMap (FringeLeaf.nodes T)) ++ Oold).Subperm m.2.2 :=
      List.Subperm.trans (List.Subperm.append ((List.sublist_append_right _ _).subperm)
        (C.interior.trans (List.sublist_append_right _ _).subperm)) split.symm.subperm
    have c1 : 1 ≤ (portList (linkNodes (T.strip (M.shore (M.bigonP d))) (root (M.bigonP d)) (stem (M.bigonP d)) ++
        (fringe (M.bigonP d)).flatMap (FringeLeaf.nodes T))).count u := by
      refine List.count_pos_iff.mpr ?_
      rw [C.stemP,C.fringeP]
      simp [linkNodes,portList,stripNode]
    have bound := count_le_two W.wf part u
    rw [portList_append,List.count_append] at bound
    have two : [u, w].count u = 2 := by rw [e]; simp
    have := cntO u
    omega
  exact List.nodup_cons.mpr ⟨by simp [uw, uIO], List.nodup_cons.mpr ⟨wIO, ndIO⟩⟩

include W b in
/-- **The interior of a chord is one disk on its inner sides, or two disks, one on each**
(Theorem 14.10 and Lemma 14.23): outside
the interior the strip of the deleted `P`, the COPY node of `x`, the corners of the surviving `P` and of the deleted `Q`
and the strip of the deleted `Q` join `u` to `w` (`Macro.disks_of_attached_ports`); the disk on `u` is the part joined
to `u`. -/
theorem chordAt_disks_ports {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (attached : ∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1)
    (planar : m.toMap.IsPlanar) :
    (NamesLinked Oold u w ∧ DiskOn Oold [u, w]) ∨
      (¬ NamesLinked Oold u w ∧ Oold.Perm (linkedPart Oold u ++ unlinkedPart Oold u) ∧
        IO.Perm (linkedNames IO Oold u ++ unlinkedNames IO Oold u) ∧
        (Direct.portList (linkedPart Oold u)).Perm (linkedNames IO Oold u ++ (linkedNames IO Oold u ++ [u])) ∧
        (Direct.portList (unlinkedPart Oold u)).Perm (unlinkedNames IO Oold u ++ (unlinkedNames IO Oold u ++ [w])) ∧
        DiskOn (linkedPart Oold u) [u] ∧ DiskOn (unlinkedPart Oold u) [w]) := by
  have col := W.coloured
  obtain ⟨⟨pB,qB,-,pSB⟩,-,-,⟨vxP,-,-⟩⟩ := b.byShore col W.shored
  -- the rest of the drawing
  obtain ⟨l,hl,hsub⟩ := C.interior
  obtain ⟨rest,hrest⟩ := hsub.exists_perm_append
  set X := M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical with hX
  have hn : m.2.2.Perm (Oold ++ (X ++ rest)) := by
    refine W.nodes.trans ?_
    have h₁ : old.Perm (Oold ++ rest) := hrest.trans (hl.append_right rest)
    refine ((List.Perm.refl X).append h₁).trans ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right rest
  have inC : ∀ v ∈ X, v ∈ X ++ rest := fun v hv => List.mem_append_left _ hv
  have inPhys : ∀ i ∈ M.blackDarts, ∀ v ∈ linkNodes (T.strip (M.shore i)) (root i) (stem i), v ∈ X := by
    intro i hi v hv
    refine List.mem_append_right _ (W.phys.symm.subset (List.mem_flatMap.mpr ⟨i,hi,List.mem_append_left _ hv⟩))
  have inCorner : ∀ i ∈ M.blackDarts, M.cornerOf T.L hostIn i ∈ X := fun i hi =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
  -- the nodes on the way from `u` to `w`
  have memSP : stripNode (T.strip (M.shore (M.bigonP d))) (root (M.bigonP d)) e₁ u (legName (M.name (M.bigonP d)))
      ∈ X := inPhys _ pB _ (by rw [C.stemP]; simp [linkNodes])
  have memSQ : stripNode (T.strip (M.shore (M.bigonQ d))) (legName (M.name (M.bigonQ d))) w e₃ (root (M.bigonQ d))
      ∈ X := inPhys _ qB _ (by rw [C.stemQ]; simp [linkNodes])
  have vRep : M.vertex (M.bigonP d) ∈ M.vertexReps := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1
  have memX : copyNode T.L (legs (M.vertex (M.bigonP d))) ∈ X :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,vRep,rfl⟩)))
  have rootP : root (M.bigonP d) ∈ legs (M.vertex (M.bigonP d)) :=
    (W.copyLegs _ vRep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨pB,by simp⟩))
  have rootS : root (M.face (M.bigonQ d)) ∈ legs (M.vertex (M.bigonP d)) :=
    (W.copyLegs _ vRep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨pSB,by simp [vxP]⟩))
  have legS : root (M.face (M.bigonQ d)) = legName (M.name (M.face (M.bigonQ d))) := by
    have := W.ends _ pSB
    rw [C.bareP] at this
    exact this
  have hostS : hostIn (M.face (M.bigonQ d)) = hostName (M.name (M.bigonQ d)) := by
    have := W.paths _ qB
    rw [C.fringeQ] at this
    exact this
  -- outside the interior the strips join `u` to `w`
  have step : ∀ v ∈ X, ∀ a ∈ v.2.map Prod.fst, ∀ c ∈ v.2.map Prod.fst, NamesLinked (X ++ rest) a c :=
    fun v hv a ha c hc => Relation.ReflTransGen.single ⟨v, inC v hv, ha, hc⟩
  have outside : NamesLinked (X ++ rest) u w :=
    (step _ memSP u (by simp [stripNode]) (root (M.bigonP d)) (by simp [stripNode])).trans <|
    (step _ memX (root (M.bigonP d)) (by simpa [copyNode] using rootP) (root (M.face (M.bigonQ d)))
      (by simpa [copyNode] using rootS)).trans <|
    (step _ (inCorner _ pSB) (root (M.face (M.bigonQ d))) (by simp [LiveMap.cornerOf,cornerNode,legS])
      (hostName (M.name (M.bigonQ d))) (by simp [LiveMap.cornerOf,cornerNode,hostS])).trans <|
    (step _ (inCorner _ qB) (hostName (M.name (M.bigonQ d))) (by simp [LiveMap.cornerOf,cornerNode])
      (legName (M.name (M.bigonQ d))) (by simp [LiveMap.cornerOf,cornerNode])).trans <|
    step _ memSQ (legName (M.name (M.bigonQ d))) (by simp [stripNode]) w (by simp [stripNode])
  have nd := chordAt_names_nodup T W b C
  have ndIO : (IO ++ [u, w]).Nodup := (List.perm_append_comm (l₁ := [u, w]) (l₂ := IO)).nodup_iff.mp nd
  exact Macro.disks_of_attached_ports m W.wf planar hn C.ports ndIO attached outside

include W b in
/-- **The interior of a chord is one disk on its inner sides, or two disks, one on each**
(Theorem 14.10 and Lemma 14.23). -/
theorem chordAt_disks {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (attached : ∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1)
    (planar : m.toMap.IsPlanar) :
    DiskOn Oold [u, w] ∨ ∃ Ou Ow, Oold.Perm (Ou ++ Ow) ∧ DiskOn Ou [u] ∧ DiskOn Ow [w] := by
  rcases chordAt_disks_ports T W b C attached planar with ⟨-, h⟩ | ⟨-, split, -, -, -, du, dw⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, _, split, du, dw⟩

end Chord

end SymPlGH.Record.Direct

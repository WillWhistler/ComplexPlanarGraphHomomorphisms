module

public import SymPlGH.Even.Direct.LiveVertex
public import SymPlGH.Even.Direct.Degree.DegreeTwoMove
public import SymPlGH.Even.Direct.RotateAt
public import SymPlGH.Even.Direct.StemPlanar

/-!
# The region of the degree-two move in a written state

See Section 14. In a state that writes the live map
(`Shape`), the nodes of the drawing are the corners of the black darts, the COPY nodes of the vertices,
the stems and fringe leaves of the black darts and the old nodes. At a degree-two cut the corners,
stems and fringe leaves of the three black darts `dz`, `dx`, `dx'` and the COPY nodes of their three
vertices are listed first (`degreeTwo_nodes`); this is the node layout of `degreeTwo_spec`.

* `LiveMap.cornerOf`.
* `degreeTwo_nodes`.
* `ReplayTable.tag0WriteA_degreeTwoHyps`: the hypotheses of the degree-two move after the relisting of the two COPY
  nodes, on a written state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The legs of a COPY node read from one of them, in the rotation: the leg first, then the others. -/
theorem perm_cons_rotateAt_tail {a : ℕ} {l : List ℕ} (h : a ∈ l) : l.Perm (a :: (rotateAt a l).tail) := by
  have e : a :: (rotateAt a l).tail = rotateAt a l := by rw [rotateAt_eq_cons h, List.tail_cons]
  rw [e]
  exact (rotateAt_perm a l).symm

/-- A member of the tail of a rotation is a member of the list. -/
theorem mem_of_mem_rotateAt_tail {a x : ℕ} {l : List ℕ} (h : x ∈ (rotateAt a l).tail) : x ∈ l :=
  (rotateAt_perm a l).subset (List.mem_of_mem_tail h)

/-- A COPY node read from one of its legs is a rotation of it. -/
theorem copyNode_rotateAt (L : PhysicalLabels) {a : ℕ} {l : List ℕ} (h : a ∈ l) :
    (copyNode L l).2.IsRotated (copyNode L (a :: (rotateAt a l).tail)).2 := by
  have e : a :: (rotateAt a l).tail = l.rotate (l.idxOf a) := by
    rw [rotateAt_eq_cons h, List.tail_cons, ← rotateAt_eq_cons h]; rfl
  refine ⟨l.idxOf a, ?_⟩
  simp only [copyNode, e, List.map_rotate]

/-- The corner node of a black dart. -/
def LiveMap.cornerOf (M : LiveMap) (L : PhysicalLabels) (hostIn : ℕ → ℕ) (i : ℕ) : MacroVertex :=
  cornerNode (M.cornerLabel L i) (legName (M.name i)) (hostIn i) (hostName (M.name i))

/-- The corner label of a dart is the corner of its shore. -/
theorem LiveMap.cornerLabel_eq (M : LiveMap) (L : PhysicalLabels) (i : ℕ) : M.cornerLabel L i = L.corner (M.shore
    i) := rfl

/-- **The node layout of a degree-two cut** (Section 14): the nodes of a written state are the
corners, COPY nodes, stems and fringe leaves of the three darts of the move, followed by everything
else. -/
theorem degreeTwo_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (nodes : List MacroVertex)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : nodes.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical
        ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (dz dx dx' vz vx vx' : ℕ) (darts : [dz,dx,dx'].Nodup) (inB : ∀ i ∈ [dz,dx,dx'], i ∈ M.blackDarts)
    (verts : [vz,vx,vx'].Nodup) (inV : ∀ v ∈ [vz,vx,vx'], v ∈ M.vertexReps) :
    let S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)
    let F := fun i => (fringe i).flatMap (FringeLeaf.nodes T)
    nodes.Perm ((copyNode T.L (legs vz) :: (S dz ++ [M.cornerOf T.L hostIn dz])) ++
      ((M.cornerOf T.L hostIn dx :: (F dx ++ F dz)) ++
        ((copyNode T.L (legs vx) :: S dx) ++ ((copyNode T.L (legs vx') :: S dx') ++
          ([M.cornerOf T.L hostIn dx'] ++
            (F dx' ++ ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
              (M.vertexReps.filter fun v => decide (v ∉ [vz,vx,vx'])).map (fun v => copyNode T.L (legs v)) ++
              (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i => S i ++ F i) ++ old))))))) := by
  intro S F
  have bSplit := perm_split M.blackDarts [dz,dx,dx'] M.blackDarts_nodup darts inB
  have vSplit := perm_split M.vertexReps [vz,vx,vx'] M.vertexReps_nodup verts inV
  have corners : (M.corners T.L hostIn).Perm
      ([dz,dx,dx'].map (M.cornerOf T.L hostIn) ++
        (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn)) := by
    rw [← List.map_append]; exact bSplit.map _
  have copies : (M.copies T.L legs).Perm
      ([vz,vx,vx'].map (fun v => copyNode T.L (legs v)) ++
        (M.vertexReps.filter fun v => decide (v ∉ [vz,vx,vx'])).map (fun v => copyNode T.L (legs v))) := by
    rw [← List.map_append]; exact vSplit.map _
  have phys : physical.Perm ([dz,dx,dx'].flatMap (fun i => S i ++ F i) ++
      (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i => S i ++ F i)) := by
    rw [← List.flatMap_append]; exact hPhys.trans (bSplit.flatMap_right _)
  refine hn.trans ?_
  have big := ((corners.append copies).append (List.Perm.refl ([] : List MacroVertex))).append phys |>.append
    (List.Perm.refl old)
  simp only [List.map_nil,List.append_nil] at big ⊢
  refine big.trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,
    List.count_cons,List.count_nil]
  omega

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- Adding the empty word at the end keeps the word of every ribbon name. -/
theorem macroWord_extendEmpty (m : Macro) (wf : m.WellFormed) (e : ℕ) :
    macroWord (m.extendWords [.empty]) e = macroWord m e := by
  by_cases he : e ∈ m.2.1.map Prod.fst
  · exact macroWord_extendWords m wf _ e he
  · unfold macroWord Macro.extendWords
    simp only
    rw [lookup_eq_none_of_not_mem _ e he]
    simp only [Option.getD_none]
    rcases Nat.eq_zero_or_pos m.1.length with h | h
    · have : m.1 = [] := List.eq_nil_of_length_eq_zero h
      rw [this]
      have w := word_snoc ([] : WordProgram) .empty
      simp only [List.nil_append,List.length_nil] at w
      simp only [List.nil_append]
      rw [w]
      rfl
    · exact WordProgram.word_append _ _ h

/-- Relisting the legs of a COPY node keeps every ribbon and its word. -/
theorem macroWord_relist (m : Macro) (R R' : List MacroVertex) (e : ℕ) :
    macroWord (m.replaceRegion R R' [] []) e = macroWord m e :=
  macroWord_replaceRegion m R R' [] [] e (List.not_mem_nil) (List.not_mem_nil)

/-- Replacing an empty region with no names keeps the names. -/
theorem names_relist (m : Macro) (R R' : List MacroVertex) :
    (m.replaceRegion R R' [] []).2.1 = m.2.1 := by
  simp [Macro.replaceRegion]

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The writer of a degree-two move whose neighbours keep other edges**, on the physical data of a
written state (Section 14): append the empty word, list the leg of the corner of `dx` (of `dx'`) first at the
COPY node of its vertex, then contract the stem of `z` and pass, clear and fuse the connection. -/
def tag0WriteA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ)
    (tx' : List (ℕ × ℕ × ℕ)) (By By' : ℕ) (m : Macro) : Macro :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  let dx' := M.face dz
  let m₀ := m.extendWords [.empty]
  let m₁ := (m₀.replaceRegion [copyNode T.L (legs (M.vertex dx))]
      [copyNode T.L (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)] [] []).replaceRegion
    [copyNode T.L (legs (M.vertex dx'))] [copyNode T.L (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail)]
        [] []
  T.degreeTwoWrite m₁ (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz))
    (root dx) ((rotateAt (root dx) (legs (M.vertex dx))).tail) (stem dx) (hostIn dx) (hostName (M.name dx)) (fringe
        dx) (fringe dz)
    (hostIn dx') (root dx') ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (stem dx') (hostName (M.name dx'))
    σ g B B' tx Bx Bx' tx' By By' m.1.length

end ReplayTable

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The relisting of the two COPY nodes prepares the degree-two move** (for Lemma 14.13): after
the empty word is appended and
the legs of the corners of `dx` and `dx'` are listed first at the COPY nodes of their vertices, the hypotheses of the
degree-two move hold over the layout of `degreeTwo_nodes`; the two COPY nodes lie in the drawings they are relisted in,
the relisting keeps the value, and a plane drawing stays plane. -/
theorem tag0WriteA_degreeTwoHyps (M : LiveMap) (m : Macro) (wf : m.WellFormed)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : m.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical
        ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i))
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (hPath : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i)))
    (hChain : ∀ i ∈ M.blackDarts,
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (M.shore i)) (root i) (stem i))
    (hFringe : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m f.input))
    (hostWord : ∀ i ∈ M.blackDarts, macroWord m (hostName (M.name i)) = [(T.L.host,false)])
    (hostInWord : ∀ i ∈ M.blackDarts, macroWord m (hostIn i) = [(T.L.host,false)])
    (hostOutWord : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, macroWord m f.hostOut = [(T.L.host,false)])
    (col : M.Coloured) (d : ℕ) (z : M.DegreeTwoAt d)
    (shoreZ : M.shore (M.degreeTwoBlack d) = !M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (shore_x' : M.shore (M.face (M.degreeTwoBlack d)) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (shoreAt : ∀ j ∈ M.blackDarts, (M.vertex j = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∨
      M.vertex j = M.vertex (M.face (M.degreeTwoBlack d))) → M.shore j = M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (verts : [M.vertex (M.degreeTwoBlack d),M.vertex (M.pair (M.rot (M.degreeTwoBlack d))),
      M.vertex (M.face (M.degreeTwoBlack d))].Nodup)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' : ℕ)
    -- the separation of the ribbons of the region of the move
    (sepZ : let dz := M.degreeTwoBlack d
      (hostIn dz :: hostName (M.name dz) :: (linkLegs (root dz) (stem dz) ++ chainYs (stem dz))).Nodup)
    (sepPath : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons).Nodup)
    (sepX : let dx := M.pair (M.rot (M.degreeTwoBlack d))
      ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))).Nodup)
    (sepX' : let dx' := M.face (M.degreeTwoBlack d)
      ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem
          dx'))).Nodup)
    (sepPhys : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
        ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
        (hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
          [hostName (M.name dx')])).Nodup)
    (sepYs : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ∀ y ∈ chainYs (stem dx) ++ chainYs (stem dx'),
        y ∉ (rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
          ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
          hostName (M.name dx) :: pathInternal (fringe dx ++ fringe dz))
    (sepFixed : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ∀ e ∈ hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
          ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))) ++
          ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem dx')))
              ++
          [hostName (M.name dx')],
        e ∉ linkLegs (root dz) (stem dz) ∧ e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd)
    (fresh : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++ (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles
            tx')))).Nodup)
    (freshOut : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      ∀ x ∈ ((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++ (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))),
        x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ []) (txO : tx.map (·.1) = (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex
        (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) (txOut : chainOut Bx tx = Bx')
    (txne' : tx' ≠ []) (txO' : tx'.map (·.1) = (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face
        (M.degreeTwoBlack d))))).tail) (txOut' : chainOut By tx' = By') :
    let dz := M.degreeTwoBlack d
    let dx := M.pair (M.rot dz)
    let dx' := M.face dz
    let m₀ := m.extendWords [.empty]
    let m₁ := m₀.replaceRegion [copyNode T.L (legs (M.vertex dx))]
      [copyNode T.L (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)] [] []
    let m₂ := m₁.replaceRegion [copyNode T.L (legs (M.vertex dx'))]
      [copyNode T.L (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail)] [] []
    macroDenote T.alphabet m = macroDenote T.alphabet m₂ ∧ (m.toMap.IsPlanar → m₂.toMap.IsPlanar) ∧
      [copyNode T.L (legs (M.vertex dx))].Subperm m₀.2.2 ∧
      (legs (M.vertex dx)).Perm (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail) ∧
      [copyNode T.L (legs (M.vertex dx'))].Subperm m₁.2.2 ∧
      (legs (M.vertex dx')).Perm (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail) ∧
      ∃ X₀, T.DegreeTwoHyps m₂ (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) (root dx)
        ((rotateAt (root dx) (legs (M.vertex dx))).tail) (stem dx) (hostIn dx) (hostName (M.name dx)) (fringe dx)
        (fringe dz) (hostIn dx') (root dx') ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (stem dx')
        (hostName (M.name dx')) σ g B B' tx Bx Bx' tx' By By' m.1.length X₀ := by
  dsimp only at sepZ sepPath sepX sepX' sepPhys sepYs sepFixed fresh freshOut ⊢
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set vz := M.vertex dz with hvz
  set vx := M.vertex dx with hvx
  set vx' := M.vertex dx' with hvx'
  obtain ⟨dzlt,dzb,rr,facedx,dxb,dx'b,-,-,dx'lt⟩ := z.facts col
  have rzlt := col.rotLt dz dzlt
  have dxlt : dx < M.count := col.pairLt _ rzlt
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dzB := memB dz dzlt dzb
  have dxB := memB dx dxlt dxb
  have dx'B := memB dx' dx'lt dx'b
  -- shores
  have hsz : M.shore dz = !M.shore dx := shoreZ
  have hsx' : M.shore dx' = M.shore dx := shore_x'
  set s := M.shore dx with hs
  -- distinct darts and vertices
  have vNd := verts
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at vNd
  have darts : [dz,dx,dx'].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨fun e => vNd.1.1 (by rw [hvz,hvx,e]),fun e => vNd.1.2 (by rw [hvz,hvx',e])⟩,
      fun e => vNd.2 (by rw [hvx,hvx',e])⟩
  have inV : ∀ v ∈ [vz,vx,vx'], v ∈ M.vertexReps := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact col.vertex_mem_reps _ dzlt
    · exact col.vertex_mem_reps _ dxlt
    · exact col.vertex_mem_reps _ dx'lt
  have inB : ∀ i ∈ [dz,dx,dx'], i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  -- the legs of the three COPY nodes
  have legsZ : legs vz = [root dz] := by
    have p := hLegs vz (inV vz (by simp))
    have filt : (M.blackDarts.filter fun i => M.vertex i = vz).Perm [dz] := by
      have nd : (M.blackDarts.filter fun i => M.vertex i = vz).Nodup := M.blackDarts_nodup.filter _
      refine (List.perm_ext_iff_of_nodup nd (List.nodup_singleton _)).mpr fun j => ⟨fun hj => ?_,fun hj => ?_⟩
      · obtain ⟨hjB,hjv⟩ := List.mem_filter.mp hj
        obtain ⟨hjlt,hjb⟩ := (M.mem_blackDarts j).mp hjB
        exact List.mem_singleton.mpr (col.blackAt_degreeTwo dz dzlt rr dzb j hjlt (by simpa using hjv) hjb)
      · rw [List.mem_singleton.mp hj]
        exact List.mem_filter.mpr ⟨dzB,by simp [hvz]⟩
    exact List.perm_singleton.mp (p.trans (filt.map root))
  have rootIn : ∀ i ∈ [dx,dx'], root i ∈ legs (M.vertex i) := by
    intro i hi
    have iB : i ∈ M.blackDarts := inB i (by simp only [List.mem_cons] at hi ⊢; tauto)
    have p := hLegs (M.vertex i) (col.vertex_mem_reps i ((M.mem_blackDarts i).mp iB).1)
    exact p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨iB,by simp⟩))
  have permX : (legs vx).Perm (root dx :: (rotateAt (root dx) (legs vx)).tail) := perm_cons_rotateAt_tail (rootIn dx
      (by simp))
  have permX' : (legs vx').Perm (root dx' :: (rotateAt (root dx') (legs vx')).tail) := perm_cons_rotateAt_tail (rootIn
      dx' (by simp))
  -- the drawing with the empty word appended
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords wf _
  have v₀ : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := (macroDenote_extendWords T.alphabet m wf _).symm
  have layout := degreeTwo_nodes T M m₀.2.2 hostIn legs physical old root stem fringe hn hPhys dz dx dx' vz vx vx'
    darts inB verts inV
  dsimp only at layout
  set S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hS
  set F := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hF
  set Rest := (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
    (M.vertexReps.filter fun v => decide (v ∉ [vz,vx,vx'])).map (fun v => copyNode T.L (legs v)) ++
    (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i => S i ++ F i) ++ old with hRest
  have hn₁ : m₀.2.2.Perm ([copyNode T.L (legs vx)] ++
      ((copyNode T.L (legs vz) :: (S dz ++ [M.cornerOf T.L hostIn dz])) ++
        ((M.cornerOf T.L hostIn dx :: (F dx ++ F dz)) ++ (S dx ++ ((copyNode T.L (legs vx') :: S dx') ++
          ([M.cornerOf T.L hostIn dx'] ++ (F dx' ++ Rest))))))) := by
    refine layout.trans ?_
    simp only [hS,hF,hRest]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  obtain ⟨v₁,wf₁,nodes₁⟩ := T.permCopy_spec m₀ wf₀ (legs vx) _ permX _ hn₁
  set m₁a := m₀.replaceRegion [copyNode T.L (legs vx)] [copyNode T.L (root dx :: (rotateAt (root dx) (legs vx)).tail)]
      [] []
    with hm₁a
  have hn₂ : m₁a.2.2.Perm ([copyNode T.L (legs vx')] ++
      ((copyNode T.L (legs vz) :: (S dz ++ [M.cornerOf T.L hostIn dz])) ++
        ((M.cornerOf T.L hostIn dx :: (F dx ++ F dz)) ++
          ((copyNode T.L (root dx :: (rotateAt (root dx) (legs vx)).tail) :: S dx) ++ (S dx' ++
            ([M.cornerOf T.L hostIn dx'] ++ (F dx' ++ Rest))))))) := by
    refine nodes₁.trans ?_
    simp only [hS,hF,hRest]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  obtain ⟨v₂,wf₂,nodes₂⟩ := T.permCopy_spec m₁a wf₁ (legs vx') _ permX' _ hn₂
  set m₁ := m₁a.replaceRegion [copyNode T.L (legs vx')] [copyNode T.L (root dx' :: (rotateAt (root dx') (legs
      vx')).tail)] [] []
    with hm₁
  -- the words of the written drawing before the move
  have wm : ∀ e, macroWord m₁ e = macroWord m e := fun e => by
    rw [hm₁,macroWord_relist,hm₁a,macroWord_relist,hm₀,macroWord_extendEmpty m wf]
  have wfun : macroWord m₁ = macroWord m := funext wm
  have names₁ : m₁.2.1 = m.2.1 := by rw [hm₁,names_relist,hm₁a,names_relist]; rfl
  -- the node layout of `degreeTwo_spec`
  have eZ : copyNode T.L (legs vz) :: (S dz ++ [M.cornerOf T.L hostIn dz]) =
      T.stemRegion (!s) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) := by
    simp only [stemRegion,hS,legsZ,LiveMap.cornerOf,LiveMap.cornerLabel_eq,hsz,hEnd dz dzB]
  have eX : M.cornerOf T.L hostIn dx = cornerNode (T.L.corner s) (linkEnd (root dx) (stem dx)) (hostIn dx)
      (hostName (M.name dx)) := by
    simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,hs,hEnd dx dxB]
  have eX' : M.cornerOf T.L hostIn dx' = cornerNode (T.L.corner s) (linkEnd (root dx') (stem dx')) (hostIn dx')
      (hostName (M.name dx')) := by
    simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,hsx',hEnd dx' dx'B]
  have eSx : S dx = linkNodes (T.strip s) (root dx) (stem dx) := rfl
  have eSx' : S dx' = linkNodes (T.strip s) (root dx') (stem dx') := by simp only [hS,hsx']
  have eF : F dx ++ F dz = (fringe dx ++ fringe dz).flatMap (FringeLeaf.nodes T) := by
    simp only [hF,List.flatMap_append]
  have hn₃ : m₁.2.2.Perm (T.stemRegion (!s) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) ++
      ((cornerNode (T.L.corner s) (linkEnd (root dx) (stem dx)) (hostIn dx) (hostName (M.name dx)) ::
        (fringe dx ++ fringe dz).flatMap (FringeLeaf.nodes T)) ++
      ((copyNode T.L (root dx :: (rotateAt (root dx) (legs vx)).tail) :: linkNodes (T.strip s) (root dx) (stem dx)) ++
        ((copyNode T.L (root dx' :: (rotateAt (root dx') (legs vx')).tail) :: linkNodes (T.strip s) (root dx') (stem
            dx')) ++
          ([cornerNode (T.L.corner s) (linkEnd (root dx') (stem dx')) (hostIn dx') (hostName (M.name dx'))] ++
            (F dx' ++ Rest)))))) := by
    rw [← eZ,← eX,← eX',← eSx,← eSx',← eF]
    refine nodes₂.trans ?_
    simp only [hS,hF,hRest]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  -- the words of the region
  have strandRoot : ∀ o ∈ (rotateAt (root dx) (legs vx)).tail ++ (rotateAt (root dx') (legs vx')).tail,
      macroWord m o = [(T.L.strand s,false)] := by
    intro o ho
    have ho' : ∃ i ∈ [dx,dx'], o ∈ legs (M.vertex i) := by
      rcases List.mem_append.mp ho with h | h
      · exact ⟨dx,by simp,mem_of_mem_rotateAt_tail h⟩
      · exact ⟨dx',by simp,mem_of_mem_rotateAt_tail h⟩
    obtain ⟨i,hi,hoi⟩ := ho'
    have iB := inB i (by simp only [List.mem_cons] at hi ⊢; tauto)
    have ilt := ((M.mem_blackDarts i).mp iB).1
    have p := hLegs (M.vertex i) (col.vertex_mem_reps i ilt)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (p.subset hoi)
    obtain ⟨hjB,hjv⟩ := List.mem_filter.mp hj
    have hjlt := ((M.mem_blackDarts j).mp hjB).1
    have sj : M.shore j = s := by
      refine shoreAt j hjB ?_
      have hv : M.vertex j = M.vertex i := by simpa using hjv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr hv
    have := (hChain j hjB).1 (root j) (head_mem_linkLegs _ _)
    rw [sj] at this
    exact this
  have leafShape : ∀ f ∈ fringe dx ++ fringe dz, T.LeafShape (macroWord m₁) f := by
    intro f hf
    have hf' : ∃ i ∈ M.blackDarts, f ∈ fringe i := by
      rcases List.mem_append.mp hf with h | h
      · exact ⟨dx,dxB,h⟩
      · exact ⟨dz,dzB,h⟩
    obtain ⟨i,iB,fi⟩ := hf'
    obtain ⟨m1,m2,m3,m4,-⟩ := hFringe i iB f fi
    rw [wfun]
    exact ⟨m1,m2,m3,m4⟩
  have fringeOf : ∀ f ∈ fringe dx ++ fringe dz, ∃ i ∈ M.blackDarts, f ∈ fringe i := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact ⟨dx,dxB,h⟩
    · exact ⟨dz,dzB,h⟩
  refine ⟨v₀.trans (v₁.trans v₂),fun pl => ?_,(List.sublist_append_left _ _).subperm.trans hn₁.symm.subperm,permX,
    (List.sublist_append_left _ _).subperm.trans hn₂.symm.subperm,permX',F dx' ++ Rest,
    ⟨wf₂,hn₃,sepZ,by rw [wfun,← hsz]; exact hChain dz dzB,by rw [wm]; exact hostInWord dz dzB,
      by rw [wm]; exact hostWord dz dzB,by have := hPath dx dxB; rwa [facedx] at this,hPath dz dzB,sepPath,leafShape,
      fun f hf => by obtain ⟨i,iB,fi⟩ := fringeOf f hf; rw [wm]; exact hostOutWord i iB f fi,
      fun f hf => by obtain ⟨i,iB,fi⟩ := fringeOf f hf; rw [wm]; exact (hFringe i iB f fi).2.2.2.2,
      by rw [wm]; exact hostInWord dx dxB,by rw [wm]; exact hostWord dx dxB,
      by rw [wm]; exact hostInWord dx' dx'B,by rw [wm]; exact hostWord dx' dx'B,
      by rw [wfun]; exact hChain dx dxB,by rw [wfun,← hsx']; exact hChain dx' dx'B,
      fun o ho => by rw [wm]; exact strandRoot o (List.mem_append_left _ ho),
      fun o ho => by rw [wm]; exact strandRoot o (List.mem_append_right _ ho),
      sepX,sepX',sepPhys,sepYs,sepFixed,fresh,fun x hx h => freshOut x hx (by rwa [names₁] at h),
      txne,txO,txOut,txne',txO',txOut',
      by show (m.1 ++ [WordNode.empty]).word m.1.length = []; rw [word_snoc]; rfl,
      by show m.1.length < (m.1 ++ [WordNode.empty]).length; simp⟩⟩
  have pl₁a : m₁a.toMap.IsPlanar :=
    Macro.isPlanar_rotateNode m₀ wf₀ _ _ _ hn₁ (copyNode_rotateAt T.L (rootIn dx (by simp))) pl
  exact Macro.isPlanar_rotateNode m₁a wf₁ _ _ _ hn₂ (copyNode_rotateAt T.L (rootIn dx' (by simp))) pl₁a

/-- **The value of the degree-two move on a written state** (Section 14), when both neighbours keep other
edges: from the physical data of the state (`root`, `stem`, `fringe`, the COPY legs and the incoming
host ribbons of the clause of `Shape`), the checkerboard and shores of the live map, and the separation
of the ribbons of the region of the move (`sep*`: the lists of ribbons that the contraction, the pass,
the clearings and the fusion identify or create are duplicate-free and apart), the written drawing has
the value of the state and is well formed. The drawing written from a plane drawing is plane. -/
theorem tag0WriteA_spec_full (M : LiveMap) (m : Macro) (wf : m.WellFormed)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : m.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical
        ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i))
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (hPath : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i)))
    (hChain : ∀ i ∈ M.blackDarts,
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (M.shore i)) (root i) (stem i))
    (hFringe : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m f.input))
    (hostWord : ∀ i ∈ M.blackDarts, macroWord m (hostName (M.name i)) = [(T.L.host,false)])
    (hostInWord : ∀ i ∈ M.blackDarts, macroWord m (hostIn i) = [(T.L.host,false)])
    (hostOutWord : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, macroWord m f.hostOut = [(T.L.host,false)])
    (col : M.Coloured) (d : ℕ) (z : M.DegreeTwoAt d)
    (shoreZ : M.shore (M.degreeTwoBlack d) = !M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (shore_x' : M.shore (M.face (M.degreeTwoBlack d)) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (shoreAt : ∀ j ∈ M.blackDarts, (M.vertex j = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∨
      M.vertex j = M.vertex (M.face (M.degreeTwoBlack d))) → M.shore j = M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (verts : [M.vertex (M.degreeTwoBlack d),M.vertex (M.pair (M.rot (M.degreeTwoBlack d))),
      M.vertex (M.face (M.degreeTwoBlack d))].Nodup)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' : ℕ)
    -- the separation of the ribbons of the region of the move
    (sepZ : let dz := M.degreeTwoBlack d
      (hostIn dz :: hostName (M.name dz) :: (linkLegs (root dz) (stem dz) ++ chainYs (stem dz))).Nodup)
    (sepPath : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons).Nodup)
    (sepX : let dx := M.pair (M.rot (M.degreeTwoBlack d))
      ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))).Nodup)
    (sepX' : let dx' := M.face (M.degreeTwoBlack d)
      ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem
          dx'))).Nodup)
    (sepPhys : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
        ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
        (hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
          [hostName (M.name dx')])).Nodup)
    (sepYs : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ∀ y ∈ chainYs (stem dx) ++ chainYs (stem dx'),
        y ∉ (rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
          ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
          hostName (M.name dx) :: pathInternal (fringe dx ++ fringe dz))
    (sepFixed : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ∀ e ∈ hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
          ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))) ++
          ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem dx')))
              ++
          [hostName (M.name dx')],
        e ∉ linkLegs (root dz) (stem dz) ∧ e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd)
    (fresh : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++ (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles
            tx')))).Nodup)
    (freshOut : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      ∀ x ∈ ((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++ (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))),
        x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ []) (txO : tx.map (·.1) = (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex
        (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) (txOut : chainOut Bx tx = Bx')
    (txne' : tx' ≠ []) (txO' : tx'.map (·.1) = (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face
        (M.degreeTwoBlack d))))).tail) (txOut' : chainOut By tx' = By')
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet
        (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By' m) ∧
      (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By' m).WellFormed ∧
      (m.toMap.IsPlanar → (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By'
          m).toMap.IsPlanar) := by
  obtain ⟨v,pl,-,-,-,-,X₀,H⟩ := T.tag0WriteA_degreeTwoHyps M m wf hostIn legs physical old root stem fringe hn hPhys
    hEnd hLegs hPath hChain hFringe hostWord hostInWord hostOutWord col d z shoreZ shore_x' shoreAt verts σ g B B' tx Bx
    Bx' tx' By By' sepZ sepPath sepX sepX' sepPhys sepYs sepFixed fresh freshOut txne txO txOut txne' txO' txOut'
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set m₁ := ((m.extendWords [.empty]).replaceRegion [copyNode T.L (legs (M.vertex dx))]
      [copyNode T.L (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)] [] []).replaceRegion
    [copyNode T.L (legs (M.vertex dx'))] [copyNode T.L (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail)]
      [] [] with hm₁
  have spec := T.degreeTwo_spec_full m₁ H.wf (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz))
    (root dx) ((rotateAt (root dx) (legs (M.vertex dx))).tail) (stem dx) (hostIn dx) (hostName (M.name dx)) (fringe dx)
    (fringe dz) (hostIn dx') (root dx') ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (stem dx')
    (hostName (M.name dx')) σ g B B' tx Bx Bx' tx' By By' m.1.length X₀ H.hn H.ndz H.cwz H.waz H.wbz H.pathx H.pathz
    H.ndPath H.shapes H.hostsOld H.inputsBased H.wax H.whx H.wbx H.whx' H.cwx H.cwx' H.wOx H.wOx' H.ndx H.ndx' H.phys
    H.ysPhys H.fixed H.fresh H.freshOut H.txne H.txO H.txOut H.txne' H.txO' H.txOut' H.empty H.helen mates
  refine ⟨v.trans spec.1,spec.2.1,fun p => spec.2.2 ?_⟩
  exact mergeStem_isPlanar T m₁ H.wf (!M.shore dx) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) _ H.hn H.ndz
    (pl p)

end ReplayTable

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace LiveMap

variable {M : LiveMap}

/-- Darts with the same vertex lie on one rotation orbit. -/
theorem Coloured.reach_of_vertex (h : M.Coloured) (a b : ℕ) (_ha : a < M.count) (hb : b < M.count)
    (v : M.vertex a = M.vertex b) : ∃ n, M.rot^[n] a = b := by
  obtain ⟨k,hk⟩ := h.vertex_reached a
  obtain ⟨l,hl⟩ := h.vertex_reached b
  obtain ⟨p,pp,_,per⟩ := h.exists_period b hb
  refine ⟨(p * (l + 1) - l) + k,?_⟩
  rw [Function.iterate_add_apply,hk,v,← hl,← Function.iterate_add_apply]
  have : p * (l + 1) - l + l = p * (l + 1) := by
    have : l ≤ p * (l + 1) := le_trans (Nat.le_succ l) (Nat.le_mul_of_pos_left _ pp)
    omega
  rw [this]
  clear hl
  induction l + 1 with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ,Function.iterate_add_apply,per,ih]

/-- The orbit of a dart of a vertex of degree two. -/
theorem Coloured.orbit_two (dz : ℕ) (rr : M.rot (M.rot dz) = dz) :
    ∀ n, M.rot^[n] dz = dz ∨ M.rot^[n] dz = M.rot dz := by
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e <;> rw [e]
      · exact Or.inr rfl
      · exact Or.inl rr

/-- **The three vertices of a degree-two move are distinct** (Section 14): `z`, `x` and `x'`. -/
theorem DegreeTwoAt.vertices (h : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    [M.vertex (M.degreeTwoBlack d),M.vertex (M.pair (M.rot (M.degreeTwoBlack d))),
      M.vertex (M.face (M.degreeTwoBlack d))].Nodup := by
  set dz := M.degreeTwoBlack d with hdz
  obtain ⟨dzlt,-,rr,-,-,-,-,-,-⟩ := z.facts h
  have rlt := h.rotLt d z.lt
  have rzlt := h.rotLt dz dzlt
  have pzlt := h.pairLt dz dzlt
  have prlt := h.pairLt _ rzlt
  -- the two mates of `z` are on distinct vertices
  have apartZ : ∀ n, M.rot^[n] (M.pair dz) ≠ M.pair (M.rot dz) := by
    have hz : dz = d ∨ dz = M.rot d := by
      unfold dz degreeTwoBlack; cases M.black d <;> simp
    rcases hz with e | e <;> rw [e]
    · exact fun n => (z.apart n).1
    · rw [z.rotRot]; exact fun n => (z.apart n).2
  have xx' : M.vertex (M.pair dz) ≠ M.vertex (M.pair (M.rot dz)) := by
    intro v
    obtain ⟨n,hn⟩ := h.reach_of_vertex _ _ pzlt prlt v
    exact apartZ n hn
  -- a mate of `z` at `z` makes the two mates one vertex
  have offZ : ∀ t, t = M.pair dz ∨ t = M.pair (M.rot dz) → M.vertex t ≠ M.vertex dz := by
    intro t ht v
    have tlt : t < M.count := by rcases ht with rfl | rfl <;> assumption
    obtain ⟨n,hn⟩ := h.reach_of_vertex _ _ dzlt tlt v.symm
    have onZ : t = dz ∨ t = M.rot dz := by rw [← hn]; exact Coloured.orbit_two dz rr n
    have both : M.pair dz = M.rot dz ∨ M.pair (M.rot dz) = dz := by
      rcases ht with rfl | rfl <;> rcases onZ with e | e
      · exact absurd e (h.pair_ne dz dzlt)
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd e (h.pair_ne _ rzlt)
    apply xx'
    rcases both with e | e
    · have e' : M.pair (M.rot dz) = dz := by
        have := congrArg M.pair e; rw [h.pairPair dz dzlt] at this; exact this.symm
      rw [e,e',h.vertex_rot dz dzlt]
    · have e' : M.pair dz = M.rot dz := by
        have := congrArg M.pair e; rw [h.pairPair _ rzlt] at this; exact this.symm
      rw [e',e,h.vertex_rot dz dzlt]
  have vx' : M.vertex (M.face dz) = M.vertex (M.pair dz) := h.vertex_rot _ pzlt
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true]
  refine ⟨⟨fun e => offZ _ (Or.inr rfl) e.symm,fun e => offZ _ (Or.inl rfl) (by rw [← vx']; exact e.symm)⟩,
    fun e => xx' (by rw [← vx',← e])⟩

end LiveMap

/-- The last host ribbon of a host path carries the host word when the first one and every leaf's
outgoing host ribbon do. -/
theorem hostPath_word (word : ℕ → Word) (w : Word) : ∀ (fs : List FringeLeaf) (a b : ℕ), HostPath a fs b →
    word a = w → (∀ f ∈ fs, word f.hostOut = w) → word b = w
  | [], a, b, h, ha, _ => by simp only [HostPath] at h; rw [h]; exact ha
  | f :: fs, _, b, ⟨_,path⟩, _, hf =>
      hostPath_word word w fs f.hostOut b path (hf f List.mem_cons_self) fun g hg => hf g (List.mem_cons_of_mem _ hg)

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

namespace LiveMap

variable {M : LiveMap}

/-- Every dart is the face successor of a dart. -/
theorem Coloured.face_surj (h : M.Coloured) (i : ℕ) (hi : i < M.count) : ∃ p < M.count, M.face p = i := by
  obtain ⟨p,hp,e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range M.count) (t := Finset.range M.count)
    (fun a _ => M.face a) (fun a ha => Finset.mem_range.mpr (h.rotLt _ (h.pairLt a (Finset.mem_range.mp ha))))
    (fun a₁ a₂ h₁ h₂ e => by
      have l₁ := Finset.mem_range.mp h₁
      have l₂ := Finset.mem_range.mp h₂
      have := h.rotInj _ (h.pairLt _ l₁) _ (h.pairLt _ l₂) e
      rw [← h.pairPair a₁ l₁,this,h.pairPair a₂ l₂]) (le_refl _) i (Finset.mem_range.mpr hi)
  exact ⟨p,Finset.mem_range.mp hp,e.symm⟩

end LiveMap

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The value of the degree-two move on a written state** (Section 14), with the three vertices of the
move distinct and the incoming host ribbons read from the host paths. The drawing written from a plane drawing is plane.
-/
theorem tag0WriteA_value_full (M : LiveMap) (m : Macro) (wf : m.WellFormed)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : m.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical
        ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i))
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (hPath : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i)))
    (hChain : ∀ i ∈ M.blackDarts,
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (M.shore i)) (root i) (stem i))
    (hFringe : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m f.input))
    (hostWord : ∀ i ∈ M.blackDarts, macroWord m (hostName (M.name i)) = [(T.L.host,false)])
    (hostOutWord : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, macroWord m f.hostOut = [(T.L.host,false)])
    (col : M.Coloured) (d : ℕ) (z : M.DegreeTwoAt d)
    (shoreZ : M.shore (M.degreeTwoBlack d) = !M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (shore_x' : M.shore (M.face (M.degreeTwoBlack d)) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (shoreAt : ∀ j ∈ M.blackDarts, (M.vertex j = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∨
      M.vertex j = M.vertex (M.face (M.degreeTwoBlack d))) → M.shore j = M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' : ℕ)
    -- the separation of the ribbons of the region of the move
    (sepZ : let dz := M.degreeTwoBlack d
      (hostIn dz :: hostName (M.name dz) :: (linkLegs (root dz) (stem dz) ++ chainYs (stem dz))).Nodup)
    (sepPath : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons).Nodup)
    (sepX : let dx := M.pair (M.rot (M.degreeTwoBlack d))
      ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))).Nodup)
    (sepX' : let dx' := M.face (M.degreeTwoBlack d)
      ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem
          dx'))).Nodup)
    (sepPhys : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
        ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
        (hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
          [hostName (M.name dx')])).Nodup)
    (sepYs : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ∀ y ∈ chainYs (stem dx) ++ chainYs (stem dx'),
        y ∉ (rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
          ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
          hostName (M.name dx) :: pathInternal (fringe dx ++ fringe dz))
    (sepFixed : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
      ∀ e ∈ hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
          ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))) ++
          ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem dx')))
              ++
          [hostName (M.name dx')],
        e ∉ linkLegs (root dz) (stem dz) ∧ e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd)
    (fresh : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      (((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++ (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles
            tx')))).Nodup)
    (freshOut : let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz)
      ∀ x ∈ ((fringe dx ++ fringe dz).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bx :: Bx' :: (tx.map (·.2.1) ++ chainMiddles tx) ++ (By :: By' :: (tx'.map (·.2.1) ++ chainMiddles tx'))),
        x ∉ m.2.1.map Prod.fst)
    (txne : tx ≠ []) (txO : tx.map (·.1) = (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex
        (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) (txOut : chainOut Bx tx = Bx')
    (txne' : tx' ≠ []) (txO' : tx'.map (·.1) = (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face
        (M.degreeTwoBlack d))))).tail) (txOut' : chainOut By tx' = By')
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet
        (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By' m) ∧
      (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By' m).WellFormed ∧
      (m.toMap.IsPlanar → (T.tag0WriteA M hostIn legs root stem fringe d σ g B B' tx Bx Bx' tx' By By'
          m).toMap.IsPlanar) := by
  have hostInWord : ∀ i ∈ M.blackDarts, macroWord m (hostIn i) = [(T.L.host,false)] := by
    intro i hi
    obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp hi
    obtain ⟨p,plt,hp⟩ := col.face_surj i ilt
    have pb : M.black p = true := by rw [← col.blackFace p plt,hp]; exact ib
    have pB : p ∈ M.blackDarts := (M.mem_blackDarts p).mpr ⟨plt,pb⟩
    have path := hPath p pB
    rw [hp] at path
    exact hostPath_word (macroWord m) _ (fringe p) _ _ path (hostWord p pB) (hostOutWord p pB)
  exact T.tag0WriteA_spec_full M m wf hostIn legs physical old root stem fringe hn hPhys hEnd hLegs hPath hChain hFringe
    hostWord hostInWord hostOutWord col d z shoreZ shore_x' shoreAt (z.vertices col) σ g B B' tx Bx Bx' tx' By By'
    sepZ sepPath sepX sepX' sepPhys sepYs sepFixed fresh freshOut txne txO txOut txne' txO' txOut' mates

end ReplayTable

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

namespace LiveMap

variable {M : LiveMap}

/-- Iterating the rotation keeps the shore. -/
theorem shore_iterate (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (col : M.Coloured) (i : ℕ) (hi : i < M.count) : ∀ n, M.shore (M.rot^[n] i) = M.shore i
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply',(sh _ (col.iterate_lt i hi n)).1]
      exact shore_iterate sh col i hi n

/-- **The shores at a degree-two cut** (Section 14): from the coherence of the shores of the live map,
the corner of `z` is of the other shore than the corners of `x` and `x'`, and every black dart at the
vertices of `x` and `x'` is of the shore of `x`. -/
theorem DegreeTwoAt.shores (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) :
    M.shore (M.degreeTwoBlack d) = !M.shore (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      M.shore (M.face (M.degreeTwoBlack d)) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      ∀ j ∈ M.blackDarts, (M.vertex j = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∨
        M.vertex j = M.vertex (M.face (M.degreeTwoBlack d))) →
          M.shore j = M.shore (M.pair (M.rot (M.degreeTwoBlack d))) := by
  set dz := M.degreeTwoBlack d
  obtain ⟨dzlt,-,-,-,-,-,-,-,dx'lt⟩ := z.facts col
  have rzlt := col.rotLt dz dzlt
  have pzlt := col.pairLt dz dzlt
  have dxlt := col.pairLt _ rzlt
  have a : M.shore dz = !M.shore (M.pair (M.rot dz)) := by
    rw [(sh _ rzlt).2,(sh dz dzlt).1]; simp
  have b : M.shore (M.face dz) = M.shore (M.pair (M.rot dz)) := by
    rw [LiveMap.face,(sh _ pzlt).1,(sh dz dzlt).2,a]; simp
  refine ⟨a,b,fun j hj hv => ?_⟩
  have jlt := ((M.mem_blackDarts j).mp hj).1
  rcases hv with hv | hv
  · obtain ⟨n,hn⟩ := col.reach_of_vertex _ _ jlt dxlt hv
    rw [← shore_iterate sh col j jlt n,hn]
  · obtain ⟨n,hn⟩ := col.reach_of_vertex _ _ jlt dx'lt hv
    rw [← shore_iterate sh col j jlt n,hn,b]

end LiveMap

end SymPlGH.Record.Direct

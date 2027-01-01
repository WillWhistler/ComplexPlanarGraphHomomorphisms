module

public import SymPlGH.Even.Direct.Degree.DegreeTwoSeparation

/-!
# The degree-two move on a written state

See Section 14. `WrittenData` collects the clauses of a state
that writes the live map, read on its physical material (the clauses of `Shape` with no detached vertex,
and the coherence of the shores of the live map). On such data the degree-two move has its value and
writes a well-formed drawing in its three forms: both neighbours keep other edges (`tag0WriteA_written`,
the connection is passed, cleared and fused), the neighbour `x` before `z` in the black face has degree two
(`tag0WriteB_value`, the two stems contract), the neighbour `x'` after `z` has degree two
(`tag0WriteC_value`, the two stems contract and the corner of `x` takes over the names of the corner of
`x'`, the surviving dart of the cut).

* `WrittenData`, `hostInWord_of`, `legs_single`, `legs_degreeTwo`.
* `ReplayTable.tag0WriteB`, `ReplayTable.tag0WriteC`, the hypotheses of `degreeTwoLeaf_spec` after their empty word
  (`ReplayTable.tag0WriteB_leafHyps`, `ReplayTable.tag0WriteC_leafHyps`), their value theorems, `tag0WriteA_written`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The data of a state that writes the live map** (Section 14): a well-formed drawing whose nodes
are the corners of the black darts, the COPY nodes of the vertices, the physical material (stems of strips
from the COPY legs to the corners, fringe leaves on the host paths) and old nodes; a coloured live map
with coherent shores; the stem legs and host ribbons carry their one-letter words, the old ribbons of the
physical material old words based at the source one; the outgoing host ribbon of every fringe leaf
carries the host word; the COPY legs follow the rotation at the vertex; the `Y` ribbons of one stem are distinct, stems
at different vertices share no `Y` ribbon, the old ribbons of the fringe leaves are distinct and are not `Y` ribbons of
stems. -/
structure WrittenData {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) : Prop where
  wf : m.WellFormed
  coloured : M.Coloured
  shored : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i
  nodes : m.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
    physical ++ old)
  phys : physical.Perm (M.blackDarts.flatMap fun i =>
    linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T))
  ends : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i)
  copyLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root)
  copy_rot : ∀ v ∈ M.vertexReps, ∃ bs : List ℕ, bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧
    legs v = bs.map root ∧ ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)
  paths : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i))
  chains : ∀ i ∈ M.blackDarts,
    ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand (M.shore i)) (root i) (stem i)
  leaves : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
    ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand f.shore) f.leg f.links ∧
    (∀ a ∈ macroWord m f.input, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m f.input)
  hostWord : ∀ i ∈ M.blackDarts, macroWord m (hostName (M.name i)) = [(T.L.host,false)]
  hostOutWord : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, macroWord m f.hostOut = [(T.L.host,false)]
  stemOld : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ (stem i).flatMap (fun l => [l.1,l.2.1]),
    y ∉ f.input :: f.links.flatMap fun l => [l.1,l.2.1]
  stemYs : ∀ i ∈ M.blackDarts, ((stem i).flatMap fun l => [l.1,l.2.1]).Nodup
  stemsApart : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, M.vertex i ≠ M.vertex j →
    ∀ y ∈ (stem i).flatMap (fun l => [l.1,l.2.1]), y ∉ (stem j).flatMap fun l => [l.1,l.2.1]
  leafOlds : (M.blackDarts.flatMap fun i =>
    (fringe i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup

/-- Every host ribbon read by a corner carries the host word. -/
theorem hostInWord_of {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (col : M.Coloured)
    (hPath : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i)))
    (hostWord : ∀ i ∈ M.blackDarts, macroWord m (hostName (M.name i)) = [(T.L.host,false)])
    (hostOutWord : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, macroWord m f.hostOut = [(T.L.host,false)]) :
    ∀ i ∈ M.blackDarts, macroWord m (hostIn i) = [(T.L.host,false)] := by
  intro i hi
  obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨p,plt,hp⟩ := col.face_surj i ilt
  have pb : M.black p = true := by rw [← col.blackFace p plt,hp]; exact ib
  have pB : p ∈ M.blackDarts := (M.mem_blackDarts p).mpr ⟨plt,pb⟩
  have path := hPath p pB
  rw [hp] at path
  exact hostPath_word (macroWord m) _ (fringe p) _ _ path (hostWord p pB) (hostOutWord p pB)

/-- A COPY node with one leg has the root of the black dart at its vertex. -/
theorem legs_single (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (col : M.Coloured)
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (j : ℕ) (hj : j ∈ M.blackDarts) (one : (legs (M.vertex j)).length = 1) : legs (M.vertex j) = [root j] := by
  have p := hLegs (M.vertex j) (col.vertex_mem_reps j ((M.mem_blackDarts j).mp hj).1)
  have mem : root j ∈ legs (M.vertex j) := p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,by simp⟩))
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp one
  rw [ha] at mem ⊢
  rw [List.mem_singleton.mp mem]

/-- The COPY node of a vertex of degree two has the one leg of its black dart. -/
theorem legs_degreeTwo (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (col : M.Coloured)
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (j : ℕ) (hj : j ∈ M.blackDarts) (rr : M.rot (M.rot j) = j) : legs (M.vertex j) = [root j] := by
  obtain ⟨jlt,jb⟩ := (M.mem_blackDarts j).mp hj
  have p := hLegs (M.vertex j) (col.vertex_mem_reps j jlt)
  have filt : (M.blackDarts.filter fun i => M.vertex i = M.vertex j).Perm [j] := by
    have nd : (M.blackDarts.filter fun i => M.vertex i = M.vertex j).Nodup := M.blackDarts_nodup.filter _
    refine (List.perm_ext_iff_of_nodup nd (List.nodup_singleton _)).mpr fun i => ⟨fun hi => ?_,fun hi => ?_⟩
    · obtain ⟨hiB,hiv⟩ := List.mem_filter.mp hi
      obtain ⟨hilt,hib⟩ := (M.mem_blackDarts i).mp hiB
      exact List.mem_singleton.mpr (col.blackAt_degreeTwo j jlt rr jb i hilt (by simpa using hiv) hib)
    · rw [List.mem_singleton.mp hi]
      exact List.mem_filter.mpr ⟨hj,by simp⟩
  exact List.perm_singleton.mp (p.trans (filt.map root))

/-- The stem region of a black dart whose COPY node has one leg. -/
theorem stemRegion_of {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (j : ℕ)
    (hEnd : linkEnd (root j) (stem j) = legName (M.name j)) (single : legs (M.vertex j) = [root j]) :
    copyNode T.L (legs (M.vertex j)) :: (linkNodes (T.strip (M.shore j)) (root j) (stem j) ++
      [M.cornerOf T.L hostIn j]) =
      T.stemRegion (M.shore j) (root j) (hostIn j) (hostName (M.name j)) (stem j) := by
  simp only [stemRegion,single,LiveMap.cornerOf,LiveMap.cornerLabel_eq,hEnd]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The writer of a degree-two move whose neighbour `x` before `z` has degree two** (for Lemma 14.13): append the
empty word, contract the stem of `z`, then the stem of `x`. -/
def tag0WriteB (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro) :
    Macro :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  T.degreeTwoWriteLeaf (m.extendWords [.empty]) (M.shore dx) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz))
    (root dx) (stem dx) (hostIn dx) (hostName (M.name dx))

/-- **The writer of a degree-two move whose neighbour `x'` after `z` has degree two** (for Lemma 14.13): append the
empty word, contract the stem of `x'`, then the stem of `z`, and give the corner of `x` the names of the
corner of `x'`. -/
def tag0WriteC (M : LiveMap) (hostIn : ℕ → ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro) :
    Macro :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  let dx' := M.face dz
  (T.degreeTwoWriteLeaf (m.extendWords [.empty]) (M.shore dz) (root dx') (stem dx') (hostIn dx')
    (hostName (M.name dx')) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz))).rename
    ((Equiv.swap (legName (M.name dx)) (legName (M.name dx'))).trans
      (Equiv.swap (hostName (M.name dx)) (hostName (M.name dx'))))

/-- **The degree-two move on a written state when both neighbours keep other edges** (Section 14): the
separation hypotheses of `tag0WriteA_value` hold on written data (`degreeTwo_separation`). The drawing written from a
plane drawing is plane. -/
theorem tag0WriteA_written_full (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tx : List (ℕ × ℕ × ℕ)) (Bx Bx' : ℕ) (tx' : List (ℕ × ℕ × ℕ)) (By By' : ℕ)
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
  obtain ⟨sZ,sPath,sX,sX',sPhys,sYs,sFixed,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,shX',shAt⟩ := z.shores W.coloured W.shored
  exact T.tag0WriteA_value_full M m W.wf hostIn legs physical old root stem fringe W.nodes W.phys W.ends W.copyLegs
    W.paths W.chains W.leaves W.hostWord W.hostOutWord W.coloured d z shZ shX' shAt σ g B B' tx Bx Bx' tx' By By'
    sZ sPath sX sX' sPhys sYs sFixed fresh freshOut txne txO txOut txne' txO' txOut' mates

/-- The other nodes of a written state beside the stem regions of `z` and `x` in the degree-two move of case B, for
the black darts `dz`, `dx`, `dx'`: the fringe leaves of `x` and `z`, the COPY node and strips of `x'`, its corner and
fringe leaves, and the corners, COPY nodes, strips, fringe leaves and old nodes away from the three darts. -/
def tag0RestB (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (dz dx dx' : ℕ) : List MacroVertex :=
  ((fringe dx).flatMap (FringeLeaf.nodes T) ++ (fringe dz).flatMap (FringeLeaf.nodes T)) ++
    ((copyNode T.L (legs (M.vertex dx')) :: linkNodes (T.strip (M.shore dx')) (root dx') (stem dx')) ++
      ([M.cornerOf T.L hostIn dx'] ++ ((fringe dx').flatMap (FringeLeaf.nodes T) ++
        ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
          (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx'])).map
            (fun v => copyNode T.L (legs v)) ++
          (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i =>
            linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
          old))))

/-- **The hypotheses of the degree-two move of case B, with the other nodes** (Section 14): after the empty word, the
drawing of a written state holds the stem regions of `z` and `x` with the other nodes `tag0RestB`, with the facts of
`degreeTwoLeaf_spec`. -/
theorem tag0WriteB_leafHyps_at (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) :
    T.DegreeTwoLeafHyps (m.extendWords [.empty]) (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
      (root (M.degreeTwoBlack d)) (stem (M.degreeTwoBlack d)) (hostIn (M.degreeTwoBlack d))
      (hostName (M.name (M.degreeTwoBlack d))) (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (stem (M.pair (M.rot (M.degreeTwoBlack d)))) (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
      (T.tag0RestB M hostIn legs root stem fringe old (M.degreeTwoBlack d) (M.pair (M.rot (M.degreeTwoBlack d)))
        (M.face (M.degreeTwoBlack d))) := by
  obtain ⟨sZ,-,-,-,-,-,-,sCx,-,fixedX,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,-,-⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  have col := W.coloured
  obtain ⟨dzlt,dzb,rr,-,dxb,dx'b,-,-,dx'lt⟩ := z.facts col
  have verts := z.vertices col
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have rzlt := col.rotLt dz dzlt
  have dxlt : dx < M.count := col.pairLt _ rzlt
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dzB := memB dz dzlt dzb
  have dxB := memB dx dxlt dxb
  have dx'B := memB dx' dx'lt dx'b
  have vNd := verts
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at vNd
  have darts : [dz,dx,dx'].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨fun e => vNd.1.1 (by rw [e]),fun e => vNd.1.2 (by rw [e])⟩,fun e => vNd.2 (by rw [e])⟩
  have inV : ∀ v ∈ [M.vertex dz,M.vertex dx,M.vertex dx'], v ∈ M.vertexReps := by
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
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have v₀ : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := (macroDenote_extendWords T.alphabet m W.wf _).symm
  have wm : ∀ e, macroWord m₀ e = macroWord m e := fun e => macroWord_extendEmpty m W.wf e
  have wfun : macroWord m₀ = macroWord m := funext wm
  have layout := degreeTwo_nodes T M m₀.2.2 hostIn legs physical old root stem fringe W.nodes W.phys dz dx dx'
    (M.vertex dz) (M.vertex dx) (M.vertex dx') darts inB verts inV
  dsimp only at layout
  have eZ := stemRegion_of T M hostIn legs root stem dz (W.ends dz dzB)
    (legs_degreeTwo M legs root col W.copyLegs dz dzB rr)
  have eX := stemRegion_of T M hostIn legs root stem dx (W.ends dx dxB) (legs_single M legs root col W.copyLegs dx dxB
      one)
  have hn' : m₀.2.2.Perm (T.stemRegion (M.shore dz) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) ++
      (T.stemRegion (M.shore dx) (root dx) (hostIn dx) (hostName (M.name dx)) (stem dx) ++
        T.tag0RestB M hostIn legs root stem fringe old dz dx dx')) := by
    rw [← eZ,← eX]
    refine layout.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [tag0RestB,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  exact ⟨(by rw [← shZ]; exact hn'),sZ,(by rw [wfun,← shZ]; exact W.chains dz dzB),
    (by rw [wm]; exact hostIn' dz dzB),(by rw [wm]; exact W.hostWord dz dzB),sCx,(by rw [wfun]; exact W.chains dx dxB),
    (by rw [wm]; exact hostIn' dx dxB),(by rw [wm]; exact W.hostWord dx dxB),fixedX⟩

/-- **The hypotheses of the degree-two move of case B** (for Lemma 14.13): after the empty word, the
drawing of a written
state holds the stem regions of `z` and `x` with the other nodes, with the facts of `degreeTwoLeaf_spec`. -/
theorem tag0WriteB_leafHyps (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) :
    ∃ X₀, T.DegreeTwoLeafHyps (m.extendWords [.empty]) (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))) (root
        (M.degreeTwoBlack d))
      (stem (M.degreeTwoBlack d)) (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d))) (root (M.pair
          (M.rot (M.degreeTwoBlack d))))
      (stem (M.pair (M.rot (M.degreeTwoBlack d)))) (hostIn (M.pair (M.rot (M.degreeTwoBlack d)))) (hostName (M.name
          (M.pair (M.rot (M.degreeTwoBlack d))))) X₀ :=
  ⟨_, T.tag0WriteB_leafHyps_at M m hostIn legs physical old root stem fringe W d z one⟩

/-- **The degree-two move when the neighbour `x` before `z` has degree two** (for Lemma 14.13): value and
well-formedness on a written state. -/
theorem tag0WriteB_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag0WriteB M hostIn root stem d m) ∧
      (T.tag0WriteB M hostIn root stem d m).WellFormed := by
  obtain ⟨X₀,h⟩ := T.tag0WriteB_leafHyps M m hostIn legs physical old root stem fringe W d z one
  have spec := T.degreeTwoLeaf_spec _ (m.wellFormed_extendWords W.wf _) _ _ _ _ _ _ _ _ _ X₀ h.nodes h.ndz h.cwz
    h.waz h.wbz h.ndy h.cwy h.way h.why h.fixed
  exact ⟨(macroDenote_extendWords T.alphabet m W.wf _).symm.trans spec.1,spec.2.1⟩

/-- The other nodes of a written state beside the stem regions of `x'` and `z` in the degree-two move of case C, for
the black darts `dz`, `dx`, `dx'`: the corner of `x` with the fringe leaves of `x` and `z`, the COPY node and strips of
`x`, the fringe leaves of `x'`, and the corners, COPY nodes, strips, fringe leaves and old nodes away from the three
darts. -/
def tag0RestC (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (dz dx dx' : ℕ) : List MacroVertex :=
  (M.cornerOf T.L hostIn dx ::
      ((fringe dx).flatMap (FringeLeaf.nodes T) ++ (fringe dz).flatMap (FringeLeaf.nodes T))) ++
    ((copyNode T.L (legs (M.vertex dx)) :: linkNodes (T.strip (M.shore dx)) (root dx) (stem dx)) ++
      ((fringe dx').flatMap (FringeLeaf.nodes T) ++
        ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
          (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx'])).map
            (fun v => copyNode T.L (legs v)) ++
          (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i =>
            linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
          old)))

/-- **The hypotheses of the degree-two move of case C, with the other nodes** (Section 14): after the empty word, the
drawing of a written state holds the stem regions of `x'` and `z` with the other nodes `tag0RestC`, with the facts of
`degreeTwoLeaf_spec`. -/
theorem tag0WriteC_leafHyps_at (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) :
    T.DegreeTwoLeafHyps (m.extendWords [.empty]) (M.shore (M.degreeTwoBlack d)) (root (M.face (M.degreeTwoBlack d)))
      (stem (M.face (M.degreeTwoBlack d))) (hostIn (M.face (M.degreeTwoBlack d)))
      (hostName (M.name (M.face (M.degreeTwoBlack d)))) (root (M.degreeTwoBlack d)) (stem (M.degreeTwoBlack d))
      (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (T.tag0RestC M hostIn legs root stem fringe old (M.degreeTwoBlack d) (M.pair (M.rot (M.degreeTwoBlack d)))
        (M.face (M.degreeTwoBlack d))) := by
  obtain ⟨sZ,-,-,-,-,-,-,-,sCx',-,fixedZ'⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,shX',-⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  have col := W.coloured
  obtain ⟨dzlt,dzb,rr,-,dxb,dx'b,-,-,dx'lt⟩ := z.facts col
  have verts := z.vertices col
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have rzlt := col.rotLt dz dzlt
  have dxlt : dx < M.count := col.pairLt _ rzlt
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dzB := memB dz dzlt dzb
  have dxB := memB dx dxlt dxb
  have dx'B := memB dx' dx'lt dx'b
  have vNd := verts
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at vNd
  have darts : [dz,dx,dx'].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨fun e => vNd.1.1 (by rw [e]),fun e => vNd.1.2 (by rw [e])⟩,fun e => vNd.2 (by rw [e])⟩
  have inV : ∀ v ∈ [M.vertex dz,M.vertex dx,M.vertex dx'], v ∈ M.vertexReps := by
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
  have sx'z : M.shore dx' = !M.shore dz := by rw [shX',shZ,Bool.not_not]
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have v₀ : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := (macroDenote_extendWords T.alphabet m W.wf _).symm
  have wm : ∀ e, macroWord m₀ e = macroWord m e := fun e => macroWord_extendEmpty m W.wf e
  have wfun : macroWord m₀ = macroWord m := funext wm
  have layout := degreeTwo_nodes T M m₀.2.2 hostIn legs physical old root stem fringe W.nodes W.phys dz dx dx'
    (M.vertex dz) (M.vertex dx) (M.vertex dx') darts inB verts inV
  dsimp only at layout
  have eZ := stemRegion_of T M hostIn legs root stem dz (W.ends dz dzB)
    (legs_degreeTwo M legs root col W.copyLegs dz dzB rr)
  have eX' := stemRegion_of T M hostIn legs root stem dx' (W.ends dx' dx'B)
    (legs_single M legs root col W.copyLegs dx' dx'B one)
  have hn' : m₀.2.2.Perm (T.stemRegion (M.shore dx') (root dx') (hostIn dx') (hostName (M.name dx')) (stem dx') ++
      (T.stemRegion (M.shore dz) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) ++
        T.tag0RestC M hostIn legs root stem fringe old dz dx dx')) := by
    rw [← eZ,← eX']
    refine layout.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [tag0RestC,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  exact ⟨(by rw [← sx'z]; exact hn'),sCx',(by rw [wfun,← sx'z]; exact W.chains dx' dx'B),
    (by rw [wm]; exact hostIn' dx' dx'B),(by rw [wm]; exact W.hostWord dx' dx'B),sZ,
    (by rw [wfun]; exact W.chains dz dzB),(by rw [wm]; exact hostIn' dz dzB),(by rw [wm]; exact W.hostWord dz dzB),
    fixedZ'⟩

/-- **The hypotheses of the degree-two move of case C** (for Lemma 14.13): after the empty word, the
drawing of a written
state holds the stem regions of `x'` and `z` with the other nodes, with the facts of `degreeTwoLeaf_spec`. -/
theorem tag0WriteC_leafHyps (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) :
    ∃ X₀, T.DegreeTwoLeafHyps (m.extendWords [.empty]) (M.shore (M.degreeTwoBlack d)) (root (M.face (M.degreeTwoBlack
        d)))
      (stem (M.face (M.degreeTwoBlack d))) (hostIn (M.face (M.degreeTwoBlack d))) (hostName (M.name (M.face
          (M.degreeTwoBlack d)))) (root (M.degreeTwoBlack d))
      (stem (M.degreeTwoBlack d)) (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d))) X₀ :=
  ⟨_, T.tag0WriteC_leafHyps_at M m hostIn legs physical old root stem fringe W d z one⟩

/-- **The degree-two move when the neighbour `x'` after `z` has degree two** (for Lemma 14.13): value and
well-formedness on a written state. -/
theorem tag0WriteC_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag0WriteC M hostIn root stem d m) ∧
      (T.tag0WriteC M hostIn root stem d m).WellFormed := by
  obtain ⟨X₀,h⟩ := T.tag0WriteC_leafHyps M m hostIn legs physical old root stem fringe W d z one
  have spec := T.degreeTwoLeaf_spec _ (m.wellFormed_extendWords W.wf _) _ _ _ _ _ _ _ _ _ X₀ h.nodes h.ndz h.cwz
    h.waz h.wbz h.ndy h.cwy h.way h.why h.fixed
  have R := T.renameTwo_spec _ spec.2.1 (legName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
    (legName (M.name (M.face (M.degreeTwoBlack d)))) (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
    (hostName (M.name (M.face (M.degreeTwoBlack d))))
  exact ⟨(macroDenote_extendWords T.alphabet m W.wf _).symm.trans (spec.1.trans R.1),R.2⟩

end ReplayTable

end SymPlGH.Record.Direct

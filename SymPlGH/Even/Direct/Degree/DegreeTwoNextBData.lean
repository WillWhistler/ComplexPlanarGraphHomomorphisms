module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextB

/-!
# The data written after a degree-two move whose neighbour `x` has degree two

See Section 14. `ReplayTable.tag0WriteB_written`: after the move of
`tag0WriteB` the drawing writes the live map after the cut, with the data read from the data before it.

* `renameB`, `hostInB`, `legsB`, `fringeB`, `physicalB`: the data after the move.
* `KeptB`, `keptB_of_written`: the ribbons untouched by the two contractions.
* `tag0WriteB_nodes`, `tag0WriteB_copyLegs`, `tag0WriteB_paths`, `tag0WriteB_leafOlds`: the clauses of the
  written data after the move that read the cut.
* `ReplayTable.tag0WriteB_written`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## The data after the move -/

/-- The renaming of case B: the contraction of the stem of `dz`, then that of `dx`. -/
def renameB (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) : ℕ → ℕ :=
  mergeRename (stemPairs (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) (stem (M.pair (M.rot (M.degreeTwoBlack d))))) ∘
    mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d)))

/-- The host ribbon read by the corner of a dart after the move of case B. -/
def hostInB (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (d k : ℕ) : ℕ :=
  renameB M hostIn stem d (hostIn ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))

/-- The legs of the COPY nodes after the move of case B: the merged vertex keeps the legs of `x'`. -/
def legsB (M : LiveMap) (legs : ℕ → List ℕ) (d v : ℕ) : List ℕ :=
  if M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v 0) = M.vertex (M.pair d) then
    legs (M.vertex (M.face (M.degreeTwoBlack d)))
  else legs (M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v 0))

/-- The fringe leaves after the move of case B: the dart before `dx` in the black face receives the fringe
leaves of `dx` and `dz` after its own, all renamed. -/
def fringeB (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d k : ℕ) : List FringeLeaf :=
  (fringe ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) ++
    (if M.face ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) = M.pair (M.rot (M.degreeTwoBlack d)) then
      fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++ fringe (M.degreeTwoBlack d) else [])).map
    (FringeLeaf.renameAll (renameB M hostIn stem d))

/-- The physical material after the move of case B. -/
def physicalB {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (hostIn root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) : List MacroVertex :=
  M'.blackDarts.flatMap fun k => linkNodes (T.strip (M'.shore k)) (root ((dartCrosswalk M.count (M.vertexErased d)).getD k 0))
    (stem ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)) ++
    (fringeB M hostIn stem fringe d k).flatMap (FringeLeaf.nodes T)

/-- A ribbon untouched by the two contractions of case B: no leg of the stems of `dz` and `dx`, and no
ribbon renamed by them. -/
def KeptB (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d e : ℕ) : Prop :=
  e ∉ linkLegs (root (M.degreeTwoBlack d)) (stem (M.degreeTwoBlack d)) ∧
    e ∉ (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d))).map Prod.snd ∧
    e ∉ linkLegs (root (M.pair (M.rot (M.degreeTwoBlack d)))) (stem (M.pair (M.rot (M.degreeTwoBlack d)))) ∧
    e ∉ (stemPairs (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) (stem (M.pair (M.rot (M.degreeTwoBlack d))))).map
        Prod.snd

/-- A ribbon kept by the move of case B is fixed by its renaming. -/
theorem KeptB.rename {M : LiveMap} {hostIn root : ℕ → ℕ} {stem : ℕ → List StripLink} {d e : ℕ}
    (h : KeptB M hostIn root stem d e) : renameB M hostIn stem d e = e := by
  show mergeRename _ (mergeRename _ e) = e
  rw [mergeRename_off_snd _ e h.2.1,mergeRename_off_snd _ e h.2.2.2]

/-- A ribbon kept by the move of case B keeps its word. -/
theorem KeptB.word {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M : LiveMap} {hostIn root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {d e : ℕ} (m : Macro) (wf : m.WellFormed) (h : KeptB M hostIn root stem d e) :
    macroWord (T.tag0WriteB M hostIn root stem d m) e = macroWord m e := by
  show macroWord (T.degreeTwoWriteLeaf (m.extendWords [.empty]) _ _ _ _ _ _ _ _ _) e = _
  rw [macroWord_degreeTwoWriteLeaf T _ _ _ _ _ _ _ _ _ _ e h.1 h.2.1 h.2.2.1 h.2.2.2,macroWord_extendEmpty m wf e]

/-- A chain of kept ribbons keeps its chain words. -/
theorem KeptB.chain {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M : LiveMap} {hostIn root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {d : ℕ} (m : Macro) (wf : m.WellFormed) (r : ℕ) (links : List StripLink) (x : ℕ)
    (hk : ∀ e ∈ linkLegs r links ++ chainYs links, KeptB M hostIn root stem d e)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath x r links) :
    ChainWords (macroWord (T.tag0WriteB M hostIn root stem d m)) T.oldLetters T.letterPath x r links := by
  have kw : ∀ e ∈ linkLegs r links ++ chainYs links, macroWord (T.tag0WriteB M hostIn root stem d m) e =
      macroWord m e := fun e he => (hk e he).word T m wf
  refine ⟨fun e he => by rw [kw e (List.mem_append_left _ he)]; exact cw.1 e he,fun l hl => ?_⟩
  have y₁ : l.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have y₂ : l.2.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  rw [kw _ (List.mem_append_right _ y₁),kw _ (List.mem_append_right _ y₂)]
  exact cw.2 l hl

/-! ## The darts of the move -/

/-- The three darts of a degree-two move and the two mates of `d`. -/
theorem tagB_darts {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    let dz := M.degreeTwoBlack d
    let dx := M.pair (M.rot dz)
    let dx' := M.face dz
    dz ∈ M.blackDarts ∧ dx ∈ M.blackDarts ∧ dx' ∈ M.blackDarts ∧
      M.vertex dz ≠ M.vertex dx ∧ M.vertex dz ≠ M.vertex dx' ∧ M.vertex dx ≠ M.vertex dx' ∧
      M.face dx = dz ∧ M.vertex dx' = M.vertex (M.pair dz) ∧ M.vertex dz = M.vertex d ∧
      M.rot (M.rot dz) = dz ∧ M.black (M.pair dz) = false ∧
      ((M.pair dz = M.pair d ∧ dx = M.pair (M.rot d)) ∨ (M.pair dz = M.pair (M.rot d) ∧ dx = M.pair d)) := by
  intro dz dx dx'
  obtain ⟨dzlt,dzb,rr,facedx,dxb,dx'b,-,-,dx'lt⟩ := z.facts col
  have verts := z.vertices col
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at verts
  obtain ⟨⟨vzx,vzx'⟩,vxx'⟩ := verts
  have rzlt := col.rotLt dz dzlt
  have dxlt : dx < M.count := col.pairLt _ rzlt
  have pzlt := col.pairLt dz dzlt
  refine ⟨(M.mem_blackDarts _).mpr ⟨dzlt,dzb⟩,(M.mem_blackDarts _).mpr ⟨dxlt,dxb⟩,
    (M.mem_blackDarts _).mpr ⟨dx'lt,dx'b⟩,vzx,vzx',vxx',facedx,col.vertex_rot _ pzlt,?_,rr,
    by rw [col.blackPair dz dzlt,dzb]; rfl,?_⟩
  · show M.vertex (M.degreeTwoBlack d) = M.vertex d
    unfold degreeTwoBlack; cases M.black d
    · simp only [Bool.false_eq_true,↓reduceIte]; exact col.vertex_rot d z.lt
    · rfl
  · show (M.pair (M.degreeTwoBlack d) = M.pair d ∧ M.pair (M.rot (M.degreeTwoBlack d)) = M.pair (M.rot d)) ∨
      (M.pair (M.degreeTwoBlack d) = M.pair (M.rot d) ∧ M.pair (M.rot (M.degreeTwoBlack d)) = M.pair d)
    unfold degreeTwoBlack
    cases M.black d
    · right; simp [z.rotRot]
    · left; exact ⟨rfl,rfl⟩

/-- The black dart at the neighbour `x` of one leg is `dx`. -/
theorem tagB_onlyX {M : LiveMap} (col : M.Coloured) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (copyLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    {dx : ℕ} (dxB : dx ∈ M.blackDarts) (one : (legs (M.vertex dx)).length = 1) :
    ∀ o ∈ M.blackDarts, M.vertex o = M.vertex dx → o = dx := by
  intro o ho vo
  have p := copyLegs (M.vertex dx) (col.vertex_mem_reps dx ((M.mem_blackDarts dx).mp dxB).1)
  have len := p.length_eq
  rw [one,List.length_map] at len
  have hdx : dx ∈ M.blackDarts.filter fun i => M.vertex i = M.vertex dx := List.mem_filter.mpr ⟨dxB,by simp⟩
  have hoo : o ∈ M.blackDarts.filter fun i => M.vertex i = M.vertex dx := List.mem_filter.mpr ⟨ho,by simp [vo]⟩
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp len.symm
  rw [ha,List.mem_singleton] at hdx hoo
  rw [hoo,hdx]

/-- The dart before `dx` in the black face. -/
theorem tagB_before {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) :
    let dz := M.degreeTwoBlack d
    let dx := M.pair (M.rot dz)
    ∃ p ∈ M.blackDarts, p ≠ dz ∧ p ≠ dx ∧ M.face p = dx ∧ ∀ o ∈ M.blackDarts, M.face o = dx → o = p := by
  intro dz dx
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-,vxx',facedx,-⟩ := D
  obtain ⟨dxlt,dxb⟩ := (M.mem_blackDarts _).mp dxB
  obtain ⟨p,plt,hp⟩ := col.face_surj dx dxlt
  have faceInj : ∀ a b, a < M.count → b < M.count → M.face a = M.face b → a = b := by
    intro a b ha hb e
    have := col.rotInj _ (col.pairLt a ha) _ (col.pairLt b hb) e
    rw [← col.pairPair a ha,this,col.pairPair b hb]
  refine ⟨p,(M.mem_blackDarts p).mpr ⟨plt,by rw [← col.blackFace p plt,hp]; exact dxb⟩,fun e => ?_,fun e => ?_,hp,
    fun o ho e => faceInj o p ((M.mem_blackDarts o).mp ho).1 plt (by rw [e,hp])⟩
  · have h2 : M.face dz = dx := e ▸ hp
    exact vxx' (congrArg M.vertex h2.symm)
  · have h2 : M.face dx = dx := e ▸ hp
    have h3 : dz = dx := facedx.symm.trans h2
    exact vzx (congrArg M.vertex h3)

/-! ## The ribbons kept by the move -/

/-- **The ribbons kept by the move of case B**: the ribbons of every fringe leaf, the legs and `Y` ribbons
of every other stem, and the names of every other black dart are untouched by the two contractions. -/
theorem keptB_of_written {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) :
    (∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ e ∈ leafRibbons f, KeptB M hostIn root stem d e) ∧
    (∀ o ∈ M.blackDarts, o ≠ M.degreeTwoBlack d → o ≠ M.pair (M.rot (M.degreeTwoBlack d)) →
      ∀ e ∈ linkLegs (root o) (stem o) ++ chainYs (stem o), KeptB M hostIn root stem d e) ∧
    (∀ o ∈ M.blackDarts, o ≠ M.degreeTwoBlack d → o ≠ M.pair (M.rot (M.degreeTwoBlack d)) →
      KeptB M hostIn root stem d (legName (M.name o)) ∧ KeptB M hostIn root stem d (hostName (M.name o))) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-,-,-,-,-,-,-,rr,-,-⟩ := D
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  have onlyX := tagB_onlyX col legs root W.copyLegs dxB one
  have onlyZ : ∀ o ∈ M.blackDarts, M.vertex o = M.vertex dz → o = dz := fun o ho vo =>
    col.blackAt_degreeTwo dz ((M.mem_blackDarts _).mp dzB).1 rr ((M.mem_blackDarts _).mp dzB).2 o
      ((M.mem_blackDarts o).mp ho).1 vo ((M.mem_blackDarts o).mp ho).2
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys
    W.ends W.copyLegs W.paths
  set P := shapePiece M root stem fringe with hP
  set SL := shapeSlots M with hSL
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ SL := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j k' j' e, k < 3 → j ∈ M.blackDarts → k' < 3 → j' ∈ M.blackDarts → (k,j) ≠ (k',j') →
      e ∈ P (k,j) → e ∈ P (k',j') → False := fun k j k' j' _ hk hj hk' hj' ne he he' =>
    slot_apart P SL ndG (slotIn k j hk hj) (slotIn k' j' hk' hj') ne he he'
  have pieceNd : ∀ k j, k < 3 → j ∈ M.blackDarts → (P (k,j)).Nodup := fun k j hk hj =>
    (List.nodup_flatMap.mp ndG).1 _ (slotIn k j hk hj)
  have GO : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → e ∉ O := fun k j e hk hj he =>
    sepG e (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,he⟩)
  have ysO : ∀ j ∈ M.blackDarts, ∀ y ∈ chainYs (stem j), y ∈ O := fun j hj y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_left _ hy⟩
  have leafO : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ leafOld f, y ∈ O := fun j hj f hf y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hy⟩)⟩
  have P1 : ∀ j, P (1,j) = hostName (M.name j) :: (fringe j).map FringeLeaf.hostOut := fun j => rfl
  have outMem : ∀ j, ∀ f ∈ fringe j, f.hostOut ∈ P (1,j) := fun j f hf =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
  have legMem : ∀ j, ∀ f ∈ fringe j, ∀ e ∈ linkLegs f.leg f.links, e ∈ P (2,j) := fun j f hf e he =>
    List.mem_flatMap.mpr ⟨f,hf,he⟩
  have headMem : ∀ j, hostName (M.name j) ∈ P (1,j) := fun j => List.mem_cons_self
  have pairsMem : ∀ j e, e ∈ (stemPairs (hostIn j) (hostName (M.name j)) (stem j)).map Prod.snd →
      e = hostName (M.name j) ∨ e ∈ chainYs (stem j) := by
    intro j e he
    simp only [stemPairs,List.map_cons,List.map_map,List.mem_cons,List.mem_map,Function.comp_def] at he
    rcases he with h | ⟨l,hl,rfl⟩
    · exact Or.inl h
    · exact Or.inr (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have keepG : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → (k,j) ≠ (0,dz) → (k,j) ≠ (0,dx) →
      e ≠ hostName (M.name dz) → e ≠ hostName (M.name dx) → KeptB M hostIn root stem d e := by
    intro k j e hk hj he n₁ n₂ h₁ h₂
    refine ⟨fun h => apart k j 0 dz e hk hj (by omega) dzB n₁ he h,fun h => ?_,
      fun h => apart k j 0 dx e hk hj (by omega) dxB n₂ he h,fun h => ?_⟩
    · rcases pairsMem dz e h with h | h
      · exact h₁ h
      · exact GO k j e hk hj he (ysO dz dzB e h)
    · rcases pairsMem dx e h with h | h
      · exact h₂ h
      · exact GO k j e hk hj he (ysO dx dxB e h)
  have keepO : ∀ e ∈ O, e ∉ chainYs (stem dz) → e ∉ chainYs (stem dx) → KeptB M hostIn root stem d e := by
    intro e eO n₁ n₂
    refine ⟨fun h => GO 0 dz e (by omega) dzB h eO,fun h => ?_,fun h => GO 0 dx e (by omega) dxB h eO,fun h => ?_⟩
    · rcases pairsMem dz e h with h | h
      · exact GO 1 dz e (by omega) dzB (h ▸ headMem dz) eO
      · exact n₁ h
    · rcases pairsMem dx e h with h | h
      · exact GO 1 dx e (by omega) dxB (h ▸ headMem dx) eO
      · exact n₂ h
  have headNe : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → ∀ i ∈ M.blackDarts, (k,j) ≠ (1,i) →
      e ≠ hostName (M.name i) := fun k j e hk hj he i hi n h =>
    apart k j 1 i e hk hj (by omega) hi n he (h ▸ headMem i)
  have outNe : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ i ∈ M.blackDarts, f.hostOut ≠ hostName (M.name i) := by
    intro j hj f hf i hi h
    by_cases ji : j = i
    · subst ji
      have := pieceNd 1 j (by omega) hj
      rw [P1] at this
      exact (List.nodup_cons.mp this).1 (h ▸ List.mem_map_of_mem hf)
    · exact headNe 1 j _ (by omega) hj (outMem j f hf) i hi (by simp [ji]) h
  have stemKeep : ∀ o ∈ M.blackDarts, o ≠ dz → o ≠ dx →
      ∀ e ∈ linkLegs (root o) (stem o) ++ chainYs (stem o), KeptB M hostIn root stem d e := by
    intro o oB oz ox e he
    have voz : M.vertex o ≠ M.vertex dz := fun v => oz (onlyZ o oB v)
    have vox : M.vertex o ≠ M.vertex dx := fun v => ox (onlyX o oB v)
    rcases List.mem_append.mp he with he | he
    · exact keepG 0 o e (by omega) oB he (by simp [oz]) (by simp [ox])
        (headNe 0 o e (by omega) oB he dz dzB (by simp)) (headNe 0 o e (by omega) oB he dx dxB (by simp))
    · exact keepO e (ysO o oB e he) (W.stemsApart o oB dz dzB voz e he) (W.stemsApart o oB dx dxB vox e he)
  refine ⟨?_,stemKeep,fun o oB oz ox => ⟨?_,?_⟩⟩
  · intro j hj f hf e he
    rcases mem_leafRibbons he with rfl | he | he
    · exact keepG 1 j _ (by omega) hj (outMem j f hf) (by simp) (by simp) (outNe j hj f hf dz dzB)
        (outNe j hj f hf dx dxB)
    · exact keepG 2 j e (by omega) hj (legMem j f hf e he) (by simp) (by simp)
        (headNe 2 j e (by omega) hj (legMem j f hf e he) dz dzB (by simp))
        (headNe 2 j e (by omega) hj (legMem j f hf e he) dx dxB (by simp))
    · exact keepO e (leafO j hj f hf e he) (fun hY => W.stemOld dz dzB j hj f hf e hY he)
        (fun hY => W.stemOld dx dxB j hj f hf e hY he)
  · rw [← W.ends o oB]
    exact stemKeep o oB oz ox _ (List.mem_append_left _ (linkEnd_mem _ _))
  · exact keepG 1 o _ (by omega) oB (headMem o) (by simp) (by simp)
      (fun h => headNe 1 o _ (by omega) oB (headMem o) dz dzB (by simp [oz]) h)
      (fun h => headNe 1 o _ (by omega) oB (headMem o) dx dxB (by simp [ox]) h)

/-- The fringe leaves of the data before the move are renamed only at the host ribbon they read. -/
theorem keptB_leaf {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) :
    ∀ j ∈ M.blackDarts, ∀ g ∈ fringe j,
      g.renameAll (renameB M hostIn stem d) = { g with hostIn := renameB M hostIn stem d g.hostIn } :=
  fun j hj g hg => FringeLeaf.renameAll_eq_hostIn _ g fun e he =>
    ((keptB_of_written T M m hostIn legs physical old root stem fringe W d z one).1 j hj g hg e he).rename

/-! ## The survivors of the cut -/

/-- The black darts after the cut, read back, are the black darts but `dz` and `dx`. -/
theorem tagB_survivors {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.blackDarts.map (fun k => (dartCrosswalk M.count (M.vertexErased d)).getD k 0) =
      M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))]) := by
  rw [step.blackDarts_map,degreeTwo_blackSurvivors col z]

/-- A black dart after the cut reads back to a black dart other than `dz` and `dx`. -/
theorem tagB_survivor {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {k : ℕ} (hk : k ∈ M'.blackDarts) :
    k < M'.count ∧ (dartCrosswalk M.count (M.vertexErased d)).getD k 0 ∈ M.blackDarts ∧
      (dartCrosswalk M.count (M.vertexErased d)).getD k 0 ≠ M.degreeTwoBlack d ∧
      (dartCrosswalk M.count (M.vertexErased d)).getD k 0 ≠ M.pair (M.rot (M.degreeTwoBlack d)) := by
  refine ⟨((M'.mem_blackDarts k).mp hk).1,?_⟩
  have : (dartCrosswalk M.count (M.vertexErased d)).getD k 0 ∈
      M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))]) := by
    rw [← tagB_survivors col z step]; exact List.mem_map_of_mem hk
  simpa using this

/-- Every black dart other than `dz` and `dx` survives the cut. -/
theorem tagB_inCrosswalk {M : LiveMap} (col : M.Coloured) {d : ℕ} (z : M.DegreeTwoAt d) {o : ℕ}
    (oB : o ∈ M.blackDarts) (oz : o ≠ M.degreeTwoBlack d) (ox : o ≠ M.pair (M.rot (M.degreeTwoBlack d))) :
    o ∈ dartCrosswalk M.count (M.vertexErased d) := by
  have : o ∈ (dartCrosswalk M.count (M.vertexErased d)).filter fun o => M.black o := by
    rw [degreeTwo_blackSurvivors col z]; simp [oB,oz,ox]
  exact (List.mem_filter.mp this).1

end SymPlGH.Record.Direct

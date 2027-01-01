module

public import SymPlGH.Even.Direct.Tag2Record
public import SymPlGH.Even.Direct.Tag1WhiteLegs

/-!
# The names after the move of tag 2

Lemmas 14.9 and 14.23 (the count). The black leaf
petal at `d` reads the darts `d`, `e = face d` and `rot (rot e)`, black darts of the live map
(`LiveMap.BlackLeafAt.readDarts`), so the names of the data it reads are names of the written data of the state. Its
slots `sweepName base k j` take the steps up to ten plus twice the leaves of the interval and the indices up to a
multiple of the weight of the interval and of the material read by the preparation. So:

* the names after the move are below the base of the state and its slots (`ReplayTable.tag2State_nameBound`);
* every ribbon after the move is a ribbon of the state or `2 (mod 3)` (`ReplayTable.tag2State_ribbons`), this
  property passing every step of the writer (`names_tag2WriteHub_in`, `names_tag2WriteDigon_in`);
* the leg name of a white dart of the live map after the cut names no ribbon after the move when it named none before
  (`ReplayTable.tag2State_whiteLegs`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Source

/-- **The darts the black leaf petal reads are black darts** (Lemma 14.9): `d`, `e = face d` and the corner
`rot (rot e)` of the hub after `e`. -/
theorem LiveMap.BlackLeafAt.readDarts {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (bl : M.BlackLeafAt d) : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], o ∈ M.blackDarts := by
  obtain ⟨-, elt, eb, -⟩ := bl.facts col sh
  have r1 := col.rotLt _ elt
  have aylt : M.rot (M.rot (M.face d)) < M.count := col.rotLt _ r1
  have ayb : M.black (M.rot (M.rot (M.face d))) = true := by
    rw [col.black_rot _ r1, col.black_rot _ elt, eb]
    rfl
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact (M.mem_blackDarts _).mpr ⟨bl.lt, bl.black⟩
  · exact (M.mem_blackDarts _).mpr ⟨elt, eb⟩
  · exact (M.mem_blackDarts _).mpr ⟨aylt, ayb⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The names after the black leaf petal** are below the base of the state and the slots of the move: at most ten
plus twice the leaves of the interval for the steps, a multiple of the weight of the interval and of the material read
by the preparation for the indices. -/
theorem tag2State_nameBound (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bl : M.BlackLeafAt d) :
    (T.tag2State M hostIn legs root stem fringe d s).nameBound ≤ s.freshBase +
      3 * (10 + 2 * (tag1Interval M hostIn fringe d s.freshBase).length +
        (4 * ((tag1Interval M hostIn fringe d s.freshBase).map fun f => f.links.length + 2).sum +
          4 * tag2PrepCount M legs root stem fringe d) + 1) ^ 2 := by
  obtain ⟨Kk, hKk⟩ : ∃ Kk, Kk = 10 + 2 * (tag1Interval M hostIn fringe d s.freshBase).length := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 4 * ((tag1Interval M hostIn fringe d s.freshBase).map fun f => f.links.length + 2).sum +
      4 * tag2PrepCount M legs root stem fringe d := ⟨_, rfl⟩
  rw [← hKk, ← hJ]
  obtain ⟨X, hX⟩ : ∃ X, X = s.freshBase + 3 * (Kk + J + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hX]
  have hs : ∀ k ≤ Kk, ∀ j ≤ J, sweepName s.freshBase k j ≤ X := fun k hk j hj => by
    have h₁ := sweepName_le s.freshBase k j
    have h₂ : (k + j + 1) ^ 2 ≤ (Kk + J + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hNB : s.nameBound ≤ X := by
    have : s.freshBase = 3 * (s.nameBound + 1) + 2 := rfl
    omega
  have hm : NamesLe X s.1 := fun e he => (mem_le_foldr_max (List.mem_append_left _ he)).trans hNB
  have NB : NamesBelow M X ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  have inB := bl.readDarts W.coloured W.shored
  have hd := inB d (by simp)
  have he := inB (M.face d) (by simp)
  have hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))],
      root o ≤ X ∧ ∀ l ∈ stem o, l.1 ≤ X ∧ l.2.1 ≤ X ∧ l.2.2.1 ≤ X :=
    fun o ho => ⟨NB.root o (inB o ho), fun l hl => NB.stem o (inB o ho) l hl⟩
  have hst' : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))], root o ≤ X ∧ ∀ l ∈ stem o, l.2.2.1 ≤ X :=
    fun o ho => ⟨(hst o ho).1, fun l hl => ((hst o ho).2 l hl).2.2⟩
  have hfd : ∀ f ∈ fringe d, LeafNamesLe X f := fun f hf => NB.fringe d hd f hf
  have hfe : ∀ f ∈ fringe (M.face d), LeafNamesLe X f := fun f hf => NB.fringe _ he f hf
  have hold : ∀ e ∈ recordNames s.wiring, e ≤ X :=
    fun e he' => (mem_le_foldr_max (List.mem_append_right _ he')).trans hNB
  unfold tag2State
  split_ifs
  · exact nameBound_le_of (T.names_tag2WriteDigon_in (P := (· ≤ X)) M hostIn legs root stem fringe d s.freshBase s.1
      hm (NB.hostIn d hd) (NB.names d hd).2 hfd hfe hst' hs (by omega) (by omega))
      (names_le_append hold (T.names_tag2EventsDigon_le M hostIn legs root stem fringe d s.freshBase s.1
        (NB.hostIn d hd) (NB.names d hd).2 hfd hfe hs (by omega) (by omega)))
  · exact nameBound_le_of (T.names_tag2WriteHub_in (P := (· ≤ X)) M hostIn legs root stem fringe d s.freshBase s.1
      hm (NB.hostIn d hd) (NB.names d hd).2 hfd hfe hst' hs (by omega) (by omega))
      (names_le_append hold (T.names_tag2EventsHub_le M hostIn legs root stem fringe d s.freshBase s.1
        (NB.hostIn d hd) (NB.names d hd).2 hfd hfe hst hs (by omega) (by omega)))

/-- **After the black leaf petal every ribbon is a ribbon of the state or a slot of the move**
(Lemmas 14.9 and 14.23): the
names of the written data the move reads are ribbons of the state, and the slots of the move are `2 (mod 3)`. -/
theorem tag2State_ribbons (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bl : M.BlackLeafAt d) :
    ∀ e ∈ (T.tag2State M hostIn legs root stem fringe d s).1.2.1.map Prod.fst,
      e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2 := by
  have inB := bl.readDarts W.coloured W.shored
  have hd := inB d (by simp)
  -- the leaves of a black dart have their names among the ribbons
  have leafIn : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i,
      LeafNamesIn (fun e => e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2) f := by
    intro i hi f hf
    have rib : ∀ x ∈ leafRibbons f, x ∈ s.1.2.1.map Prod.fst :=
      fun x hx => W.fringe_names hi x (List.mem_flatMap.mpr ⟨f, hf, hx⟩)
    have node : cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut ∈ s.1.2.2 :=
      W.nodeIn hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, by simp [FringeLeaf.nodes]⟩))
    refine ⟨Or.inl (rib _ (by simp [leafRibbons])), Or.inl (rib _ (by simp [leafRibbons, head_mem_linkLegs])),
      Or.inl (W.wf.ports _ node (f.hostIn, false) (by simp [cornerNode])), Or.inl (rib _ (by simp [leafRibbons])),
      fun l hl => ⟨Or.inl (rib _ ?_), Or.inl (rib _ ?_), Or.inl (rib _ ?_)⟩⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (mem_linkLegs_of_mem _ _ l hl)))
  have hcorner : M.cornerOf T.L hostIn d ∈ s.1.2.2 := W.nodes.symm.subset (by
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hd)))))
  have hhd : hostIn d ∈ s.1.2.1.map Prod.fst ∨ hostIn d % 3 = 2 :=
    Or.inl (W.wf.ports _ hcorner (hostIn d, false) (by simp [LiveMap.cornerOf, cornerNode]))
  have hst : ∀ o ∈ [d, M.face d, M.rot (M.rot (M.face d))],
      (root o ∈ s.1.2.1.map Prod.fst ∨ root o % 3 = 2) ∧
        ∀ l ∈ stem o, l.2.2.1 ∈ s.1.2.1.map Prod.fst ∨ l.2.2.1 % 3 = 2 := fun o ho => by
    have hob := inB o ho
    exact ⟨Or.inl (W.stemNames hob _ (List.mem_append_left _ (head_mem_linkLegs _ _))),
      fun l hl => Or.inl (W.stemNames hob _ (List.mem_append_left _ (mem_linkLegs_of_mem _ _ l hl)))⟩
  have hs : ∀ k ≤ 10 + 2 * (tag1Interval M hostIn fringe d s.freshBase).length,
      ∀ j ≤ 4 * ((tag1Interval M hostIn fringe d s.freshBase).map fun f => f.links.length + 2).sum +
        4 * tag2PrepCount M legs root stem fringe d,
      sweepName s.freshBase k j ∈ s.1.2.1.map Prod.fst ∨ sweepName s.freshBase k j % 3 = 2 :=
    fun k _ j _ => Or.inr (by
      have := s.freshBase_mod
      unfold sweepName
      omega)
  unfold tag2State
  split_ifs
  · exact T.names_tag2WriteDigon_in M hostIn legs root stem fringe d s.freshBase s.1
      (P := fun e => e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2) (fun _ he => Or.inl he) hhd
      (Or.inl (W.names_of_black T hd).2) (leafIn d hd) (leafIn (M.face d) (inB (M.face d) (by simp))) hst hs le_rfl
      le_rfl
  · exact T.names_tag2WriteHub_in M hostIn legs root stem fringe d s.freshBase s.1
      (P := fun e => e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2) (fun _ he => Or.inl he) hhd
      (Or.inl (W.names_of_black T hd).2) (leafIn d hd) (leafIn (M.face d) (inB (M.face d) (by simp))) hst hs le_rfl
      le_rfl

/-- **The leg name of a white dart names no ribbon after the black leaf petal** (Section 14): a white dart of
the live map after the cut is a white dart of the live map with its name; its leg name, `0 (mod 3)`, is neither a
ribbon of the state nor a slot of the move. -/
theorem tag2State_whiteLegs (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bl : M.BlackLeafAt d)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ s.1.ribbonNames) :
    ∀ i < M'.count, M'.black i = false →
      legName (M'.name i) ∉ (T.tag2State M hostIn legs root stem fringe d s).1.ribbonNames :=
  cut.whiteLegs white (T.tag2State_ribbons M s hostIn legs W bl)

end ReplayTable

end SymPlGH.Record.Direct

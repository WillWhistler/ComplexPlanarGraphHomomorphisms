module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNodesA

/-!
# The data written after the degree-two move of case A

See Section 14. After the connection pass of case A the live map after the cut
is written as follows. The survivor `dx'` carries the fused corner: its leg is the leg of `x'`, its stem is empty
(the fused COPY node reads the leg directly), it reads the host ribbon read by the corner of `x` after the pass. A
dart at `x` (resp. `x'`) other than `dx` (resp. `dx'`) receives the strip moved through the COPY node by the clearing:
its root is the new leg of the clearing chain at its old root, and its stem begins with the moved strip
(`clearLinks`). The dart before `dx` in the black face receives the passed leaves, shifted between the host ribbons
read and written by the corner of `x` (`shiftedA`). The merged vertex keeps the fused COPY node. The old nodes are
renamed by the contraction of `z`, and the junctions of the pass and of the two clearings are old nodes.

* `clearLeg`, `clearLinks`, `KeptZ`, `keptZ_of_written`.
* `srcA`, `hostInA`, `rootA`, `stemA`, `shiftedA`, `fringeA`, `legsA`, `physicalA`, `junctionsA`, `oldA`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The new leg of a clearing chain at the old leg `r`. -/
def clearLeg (ts : List (ℕ × ℕ × ℕ)) (r : ℕ) : ℕ := ((ts.find? fun t => t.1 = r).map (·.2.1)).getD r

/-- The strip links written by a clearing chain from its incoming bundle wire, each keyed by its old leg: the strip
`(yIn, w)` from the new leg to the old leg. -/
def clearLinks : ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × StripLink)
  | _, [] => []
  | yIn, (o,_,w) :: rest => (o,(yIn,w,o,false)) :: clearLinks w rest

/-- A ribbon untouched by the contraction of the stem of `dz`. -/
def KeptZ (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d e : ℕ) : Prop :=
  e ∉ linkLegs (root (M.degreeTwoBlack d)) (stem (M.degreeTwoBlack d)) ∧
    e ∉ (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d))).map Prod.snd

/-- A ribbon kept by the move is fixed by the stem merge renaming. -/
theorem KeptZ.rename {M : LiveMap} {hostIn root : ℕ → ℕ} {stem : ℕ → List StripLink} {d e : ℕ}
    (h : KeptZ M hostIn root stem d e) :
    mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d))) e = e := mergeRename_off_snd _ e h.2

/-- **The ribbons kept by the contraction of `z`**: the ribbons of every fringe leaf, the legs and `Y` ribbons of
every stem other than that of `dz`, and the names of every black dart other than `dz`, when `dz` is a black dart alone
at its vertex (`rot (rot dz) = dz`): the black dart of a degree-two vertex of case A, or the black dart at the leaf of a
white petal (Lemma 14.11). -/
theorem keptZ_of_written {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (dzB : M.degreeTwoBlack d ∈ M.blackDarts) (rr : M.rot (M.rot (M.degreeTwoBlack d)) = M.degreeTwoBlack d) :
    (∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ e ∈ leafRibbons f, KeptZ M hostIn root stem d e) ∧
    (∀ o ∈ M.blackDarts, o ≠ M.degreeTwoBlack d →
      ∀ e ∈ linkLegs (root o) (stem o) ++ chainYs (stem o), KeptZ M hostIn root stem d e) ∧
    (∀ o ∈ M.blackDarts, o ≠ M.degreeTwoBlack d →
      KeptZ M hostIn root stem d (legName (M.name o)) ∧ KeptZ M hostIn root stem d (hostName (M.name o))) := by
  have col := W.coloured
  set dz := M.degreeTwoBlack d with hdz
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
  have keepG : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → (k,j) ≠ (0,dz) →
      e ≠ hostName (M.name dz) → KeptZ M hostIn root stem d e := by
    intro k j e hk hj he n₁ h₁
    refine ⟨fun h => apart k j 0 dz e hk hj (by omega) dzB n₁ he h,fun h => ?_⟩
    rcases pairsMem dz e h with h | h
    · exact h₁ h
    · exact GO k j e hk hj he (ysO dz dzB e h)
  have keepO : ∀ e ∈ O, e ∉ chainYs (stem dz) → KeptZ M hostIn root stem d e := by
    intro e eO n₁
    refine ⟨fun h => GO 0 dz e (by omega) dzB h eO,fun h => ?_⟩
    rcases pairsMem dz e h with h | h
    · exact GO 1 dz e (by omega) dzB (h ▸ headMem dz) eO
    · exact n₁ h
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
  have stemKeep : ∀ o ∈ M.blackDarts, o ≠ dz →
      ∀ e ∈ linkLegs (root o) (stem o) ++ chainYs (stem o), KeptZ M hostIn root stem d e := by
    intro o oB oz e he
    have voz : M.vertex o ≠ M.vertex dz := fun v => oz (onlyZ o oB v)
    rcases List.mem_append.mp he with he | he
    · exact keepG 0 o e (by omega) oB he (by simp [oz]) (headNe 0 o e (by omega) oB he dz dzB (by simp))
    · exact keepO e (ysO o oB e he) (W.stemsApart o oB dz dzB voz e he)
  refine ⟨?_,stemKeep,fun o oB oz => ⟨?_,?_⟩⟩
  · intro j hj f hf e he
    rcases mem_leafRibbons he with rfl | he | he
    · exact keepG 1 j _ (by omega) hj (outMem j f hf) (by simp) (outNe j hj f hf dz dzB)
    · exact keepG 2 j e (by omega) hj (legMem j f hf e he) (by simp)
        (headNe 2 j e (by omega) hj (legMem j f hf e he) dz dzB (by simp))
    · exact keepO e (leafO j hj f hf e he) (fun hY => W.stemOld dz dzB j hj f hf e hY he)
  · rw [← W.ends o oB]
    exact stemKeep o oB oz _ (List.mem_append_left _ (linkEnd_mem _ _))
  · exact keepG 1 o _ (by omega) oB (headMem o) (by simp)
      (fun h => headNe 1 o _ (by omega) oB (headMem o) dz dzB (by simp [oz]) h)

/-! ## The data after the move -/

section Data

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b : ℕ)

/-- The dart before the cut of the dart `k` after the cut. -/
def srcA (k : ℕ) : ℕ := (dartCrosswalk M.count (M.vertexErased d)).getD k 0

/-- The stem of `x` after the pass. -/
def stemXA : List StripLink :=
  passLinks (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d)))) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2)

/-- The clearing chain at `x`. -/
def chainXA : List (ℕ × ℕ × ℕ) :=
  clearChain b 2 ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) 0

/-- The clearing chain at `x'`. -/
def chainX'A : List (ℕ × ℕ × ℕ) :=
  clearChain b 3 ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail) 0

/-- The host ribbon read by the corner of a dart after the move of case A. -/
def hostInA (k : ℕ) : ℕ :=
  if srcA M d k = M.face (M.degreeTwoBlack d) then
    passIn (tag0PathA M hostIn stem fringe d) (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
  else hostIn (srcA M d k)

/-- The root of the stem of a dart after the move of case A. -/
def rootA (k : ℕ) : ℕ :=
  if srcA M d k = M.face (M.degreeTwoBlack d) then legName (M.name (M.face (M.degreeTwoBlack d)))
  else if M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      stemXA M hostIn stem fringe d b ≠ [] then
    clearLeg (revChain (chainXA M legs root d b)) (root (srcA M d k))
  else if M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ [] then
    clearLeg (revChain (chainX'A M legs root d b)) (root (srcA M d k))
  else root (srcA M d k)

/-- The stem of a dart after the move of case A. -/
def stemA (k : ℕ) : List StripLink :=
  if srcA M d k = M.face (M.degreeTwoBlack d) then []
  else if M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧
      stemXA M hostIn stem fringe d b ≠ [] then
    ((clearLinks (sweepName b 2 0) (revChain (chainXA M legs root d b))).lookup (root (srcA M d k))).toList ++ stem (srcA M d k)
  else if M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ [] then
    ((clearLinks (sweepName b 3 0) (revChain (chainX'A M legs root d b))).lookup (root (srcA M d k))).toList ++ stem (srcA M d k)
  else stem (srcA M d k)

/-- The passed leaves of case A, shifted between the host ribbons read and written by the corner of `x`. -/
def shiftedA : List FringeLeaf :=
  if tag0PathA M hostIn stem fringe d = [] then [] else
    shiftPath (hostIn (M.pair (M.rot (M.degreeTwoBlack d)))) (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
      ((tag0PathA M hostIn stem fringe d).map (renameLeaf fun e => tag0Rename M hostIn stem fringe d b e))

/-- The fringe leaves after the move of case A: the dart before `dx` receives the shifted passed leaves. -/
def fringeA (k : ℕ) : List FringeLeaf :=
  fringe (srcA M d k) ++ (if M.face (srcA M d k) = M.pair (M.rot (M.degreeTwoBlack d)) then
    shiftedA M hostIn stem fringe d b else [])

/-- The legs of the COPY nodes after the move of case A: the merged vertex has the fused COPY node, reading the other
legs of `x'` before those of `x`. -/
def legsA (v : ℕ) : List ℕ :=
  if M.cutClass d (srcA M d v) = M.vertex (M.pair d) then
    legName (M.name (M.face (M.degreeTwoBlack d))) ::
      (clearOthers (stem (M.face (M.degreeTwoBlack d))) ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail) (chainX'A M legs root d b) ++
        clearOthers (stemXA M hostIn stem fringe d b) ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) (chainXA M legs root d b))
  else legs (M.cutClass d (srcA M d v))

end Data

section Cases

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (d b k : ℕ)

/-- The root of a dart coming from `x'` is the leg of the face dart. -/
theorem rootA_dx' (h : srcA M d k = M.face (M.degreeTwoBlack d)) :
    rootA M hostIn legs root stem fringe d b k = legName (M.name (M.face (M.degreeTwoBlack d))) := by
  unfold rootA; rw [ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The stem of a dart coming from `x'` is empty. -/
theorem stemA_dx' (h : srcA M d k = M.face (M.degreeTwoBlack d)) : stemA M hostIn legs root stem fringe d b k = [] := by
  unfold stemA; rw [ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The root of a dart at the vertex `x` with a stem is the root given by the move. -/
theorem rootA_x (h₀ : srcA M d k ≠ M.face (M.degreeTwoBlack d))
    (h : M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ []) :
    rootA M hostIn legs root stem fringe d b k = clearLeg (revChain (chainXA M legs root d b)) (root (srcA M d k)) := by
  unfold rootA
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The stem of a dart at the vertex `x` with a stem is the stem given by the move. -/
theorem stemA_x (h₀ : srcA M d k ≠ M.face (M.degreeTwoBlack d))
    (h : M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ []) :
    stemA M hostIn legs root stem fringe d b k =
      ((clearLinks (sweepName b 2 0) (revChain (chainXA M legs root d b))).lookup (root (srcA M d k))).toList ++
        stem (srcA M d k) := by
  unfold stemA
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The root of a dart at the vertex `x` without such a stem is the root given by the move. -/
theorem rootA_x' (h₀ : srcA M d k ≠ M.face (M.degreeTwoBlack d))
    (h₁ : ¬(M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ []))
    (h : M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ []) :
    rootA M hostIn legs root stem fringe d b k = clearLeg (revChain (chainX'A M legs root d b)) (root (srcA M d k)) := by
  unfold rootA
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_right_iff.mpr fun h' => absurd h' h₁,
    ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The stem of a dart at the vertex `x` without such a stem is the stem given by the move. -/
theorem stemA_x' (h₀ : srcA M d k ≠ M.face (M.degreeTwoBlack d))
    (h₁ : ¬(M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ []))
    (h : M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ []) :
    stemA M hostIn legs root stem fringe d b k =
      ((clearLinks (sweepName b 3 0) (revChain (chainX'A M legs root d b))).lookup (root (srcA M d k))).toList ++
        stem (srcA M d k) := by
  unfold stemA
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_right_iff.mpr fun h' => absurd h' h₁,
    ite_eq_left_iff.mpr fun h' => absurd h h']

/-- The root of any other dart is its old root. -/
theorem rootA_else (h₀ : srcA M d k ≠ M.face (M.degreeTwoBlack d))
    (h₁ : ¬(M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ []))
    (h₂ : ¬(M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ [])) :
    rootA M hostIn legs root stem fringe d b k = root (srcA M d k) := by
  unfold rootA
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_right_iff.mpr fun h' => absurd h' h₁,
    ite_eq_right_iff.mpr fun h' => absurd h' h₂]

/-- The stem of any other dart is its old stem. -/
theorem stemA_else (h₀ : srcA M d k ≠ M.face (M.degreeTwoBlack d))
    (h₁ : ¬(M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ []))
    (h₂ : ¬(M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ [])) :
    stemA M hostIn legs root stem fringe d b k = stem (srcA M d k) := by
  unfold stemA
  rw [ite_eq_right_iff.mpr fun h' => absurd h' h₀,ite_eq_right_iff.mpr fun h' => absurd h' h₁,
    ite_eq_right_iff.mpr fun h' => absurd h' h₂]

end Cases

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical material after the move of case A. -/
def physicalA (M M' : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : List MacroVertex :=
  M'.blackDarts.flatMap fun k => linkNodes (T.strip (M'.shore k)) (rootA M hostIn legs root stem fringe d b k)
    (stemA M hostIn legs root stem fringe d b k) ++ (fringeA M hostIn stem fringe d b k).flatMap (FringeLeaf.nodes T)

/-- The junctions written by the move of case A: those of the pass and of the two clearings. -/
def junctionsA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List MacroVertex :=
  let fs := tag0PathA M hostIn stem fringe d
  let mz := T.tag0ZA M hostIn legs root stem d m
  let mP := T.tag0PassA M hostIn legs root stem fringe d b m
  let m₂ := T.tag0ClearXA M hostIn legs root stem fringe d b m
  let Lx₁ := stemXA M hostIn stem fringe d b
  let Lx' := stem (M.face (M.degreeTwoBlack d))
  (if fs = [] then [] else
    [bundleNode m.1.length (mz.crossAt (pathCrossings fs)) (sweepName b 0 2) (pathCrossings fs),
      unbundleNode m.1.length (mz.crossAt (pathCrossings fs)) (sweepName b 0 1) (tag0Rename M hostIn stem fringe d b)
        (pathCrossings fs)]) ++
  (if Lx₁ = [] then [] else
    [bundleNode m.1.length (mP.crossAt (chainCross Lx₁)) (chainOut (sweepName b 2 0) (chainXA M legs root d b))
        (chainCross Lx₁),
      unbundleNode m.1.length (mP.crossAt (chainCross Lx₁)) (sweepName b 2 0)
        (chainPartner Lx₁) (chainCross Lx₁)]) ++
  (if Lx' = [] then [] else
    [bundleNode m.1.length (m₂.crossAt (chainCross Lx')) (chainOut (sweepName b 3 0) (chainX'A M legs root d b))
        (chainCross Lx'),
      unbundleNode m.1.length (m₂.crossAt (chainCross Lx')) (sweepName b 3 0)
        (chainPartner Lx') (chainCross Lx')])

/-- The old nodes after the move of case A: the old nodes renamed by the contraction of `z`, and the junctions. -/
def oldA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d b : ℕ) (m : Macro) : List MacroVertex :=
  (old.map (renameNode (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d))))) ++ T.junctionsA M hostIn legs root stem fringe d b m).map
    (renameNode (Equiv.swap (tag0LegA M hostIn root stem fringe d b)
      (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))))))

end ReplayTable

end SymPlGH.Record.Direct

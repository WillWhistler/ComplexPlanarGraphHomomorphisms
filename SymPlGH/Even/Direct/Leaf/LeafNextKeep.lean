module

public import SymPlGH.Even.Direct.Leaf.LeafNextCopy

/-!
# The words kept by the writer of the black leaf petal

See Lemma 14.9. A port of a node among the other nodes of the state of the sweep
after the preparation of the black leaf petal, renamed along the sweep and by the merge of the host identity of `ay`,
is a ribbon of the written drawing with the word it had in the prepared drawing (`tag2Write_trackWord`,
`tag2WriteBare_trackWord`, `tag2WriteHub_trackWord`): the sweep carries the node, renamed, among its other nodes
(`sweep2_trackWord`); the closing keeps every name outside the ribbons of the face and of its two clearings
(`tag2Close_keep`, `tag2BareClose_data`), and the merge keeps every name but the merged ribbon, which reads the host
word as the ribbon it is merged into (`removeHostCopy_spec`). A ribbon below the base that the preparation does not
rewrite keeps its word through the preparation (`tag2Prepare_keepWord`). So the stems and the fringe leaves away from
the move keep their words (`tag2_restWord`, `tag2_leafWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The renaming of one name into another, evaluated. -/
theorem mergeRename_one (a u e : ℕ) : mergeRename [(a,u)] e = if e = u then a else e := by
  unfold mergeRename
  by_cases h : e = u
  · subst h
    simp
  · have h' : ¬ u = e := fun h' => h h'.symm
    simp [h,h']

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ports of the other nodes of the sweep are carried to the drawing written by the black leaf petal with
grafts** (Lemma 14.9): a port of a node among the other nodes of the state of the sweep after the preparation, renamed
along the sweep and by the merge of the host identity of `ay`, is a ribbon of the written drawing with the word it had
in the prepared drawing. -/
theorem tag2Write_trackWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    ∀ v ∈ X, ∀ p ∈ v.2,
      tag2Merge M hostIn legs root stem fringe d b (tag2Track M hostIn legs root stem fringe d b p.1) ∈
          (T.tag2Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Write M hostIn legs root stem fringe d b m)
            (tag2Merge M hostIn legs root stem fringe d b (tag2Track M hostIn legs root stem fringe d b p.1)) =
          macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) p.1 := by
  intro v vX p hp
  have hry := W.tag2_hry bl hub
  have K₀ := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St
  have val := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  have Dm := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  dsimp only at K₀ val Dm
  obtain ⟨X',Sf₀,tr₀,-,keepC₀,-⟩ := K₀
  obtain ⟨-,wfC,-⟩ := val
  obtain ⟨cC,wy,w₂,a₂⟩ := Dm
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  have Sf : T.SweepState2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' := Sf₀
  have tr : ∀ v ∈ X, sweepTrack2 se b n 8 fs U V v ∈ X' := tr₀
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (τ p.1) = macroWord m₈ p.1 :=
    T.sweep2_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  -- the port of the tracked node, kept by the closing
  have tv := tr v vX
  have pIn : (τ p.1,p.2) ∈ (sweepTrack2 se b n 8 fs U V v).2 := by
    rw [sweepTrack2_eq]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have outX : τ p.1 ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] := by
    intro h
    refine Sf.xPorts T _ tv _ pIn ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;>
      simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have kC := keepC _ (Sf.xName T _ tv _ pIn) outX
  -- the merge of the host identity of `ay` carries it
  obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec mC wfC hy hy' _ (List.perm_cons_erase cC) wy w₂ a₂
  have hw : T.tag2Write M hostIn legs root stem fringe d b m = mC.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')] :=
    rfl
  have hM : tag2Merge M hostIn legs root stem fringe d b (tag2Track M hostIn legs root stem fringe d b p.1) =
      mergeRename [(hy,hy')] (τ p.1) := rfl
  rw [hw,hM,mergeRename_one]
  by_cases hx : τ p.1 = hy'
  · rw [ite_eq_left hx]
    have hyIn : hy ∈ mC.2.1.map Prod.fst := wfC.ports _ cC (hy,false) (by simp [copyNode])
    have k := keep₂ hy hyIn a₂
    refine ⟨k.1,?_⟩
    rw [k.2,wy,← trW v vX p hp,← kC.2,hx,w₂]
  · rw [ite_eq_right hx]
    have k := keep₂ _ kC.1 hx
    exact ⟨k.1,k.2.trans (kC.2.trans (trW v vX p hp))⟩

/-- **The ports of the other nodes of the sweep are carried to the drawing written by the black leaf petal without
grafts** (Lemma 14.9): as with grafts, for a port other than the second `Y` ribbon of the strip of the leaf, which the
closing merges. -/
theorem tag2WriteBare_trackWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    ∀ v ∈ X, ∀ p ∈ v.2, p.1 ≠ sweepName b 1 2 →
      tag2Merge M hostIn legs root stem fringe d b (tag2Track M hostIn legs root stem fringe d b p.1) ∈
          (T.tag2WriteBare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteBare M hostIn legs root stem fringe d b m)
            (tag2Merge M hostIn legs root stem fringe d b (tag2Track M hostIn legs root stem fringe d b p.1)) =
          macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) p.1 := by
  intro v vX p hp p12
  have hry := W.tag2_hry bl hub
  have Dm := T.tag2BareMerge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
    bare
  have D := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
    bare X St
  dsimp only at Dm D
  obtain ⟨cC,wy,w₂,a₂⟩ := Dm
  obtain ⟨X',Sf₀,tr₀,eV,-,wfC,-,keepC₀,-⟩ := D
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  have Sf : T.SweepState2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' := Sf₀
  have tr : ∀ v ∈ X, sweepTrack2 se b n 8 fs U V v ∈ X' := tr₀
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst,
      x ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (τ p.1) = macroWord m₈ p.1 :=
    T.sweep2_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have y₂Eq : E.2.1.y₂ = sweepName b 1 2 := by rw [eV]; rfl
  have fix12 : τ (sweepName b 1 2) = sweepName b 1 2 :=
    sweepTrackName2_fix se b n 8 fs U V _ (fun k' _ h => by have := (sweepName_injective b h).2; omega)
      (fun h => by have := (sweepName_injective b h).2; omega)
  -- the port of the tracked node, kept by the closing
  have tv := tr v vX
  have pIn : (τ p.1,p.2) ∈ (sweepTrack2 se b n 8 fs U V v).2 := by
    rw [sweepTrack2_eq]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have outX : τ p.1 ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] := by
    intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h | h
    · refine Sf.xPorts T _ tv _ pIn ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ tv _ pIn ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ tv _ pIn ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · rw [y₂Eq,← fix12] at h
      exact p12 (sweepTrackName2_injective se b n 8 fs U V h)
    · refine Sf.xPorts T _ tv _ pIn ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ tv _ pIn ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ tv _ pIn ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have kC := keepC _ (Sf.xName T _ tv _ pIn) outX
  -- the merge of the host identity of `ay` carries it
  obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec mC wfC hy hy' _ (List.perm_cons_erase cC) wy w₂ a₂
  have hw : T.tag2WriteBare M hostIn legs root stem fringe d b m =
      mC.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')] := rfl
  have hM : tag2Merge M hostIn legs root stem fringe d b (tag2Track M hostIn legs root stem fringe d b p.1) =
      mergeRename [(hy,hy')] (τ p.1) := rfl
  rw [hw,hM,mergeRename_one]
  by_cases hx : τ p.1 = hy'
  · rw [ite_eq_left hx]
    have hyIn : hy ∈ mC.2.1.map Prod.fst := wfC.ports _ cC (hy,false) (by simp [copyNode])
    have k := keep₂ hy hyIn a₂
    refine ⟨k.1,?_⟩
    rw [k.2,wy,← trW v vX p hp,← kC.2,hx,w₂]
  · rw [ite_eq_right hx]
    have k := keep₂ _ kC.1 hx
    exact ⟨k.1,k.2.trans (kC.2.trans (trW v vX p hp))⟩

/-- **The ports of the other nodes of the sweep are carried to the drawing written by the black leaf petal**
(Lemma 14.9), with or without grafts. -/
theorem tag2WriteHub_trackWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    ∀ v ∈ X, ∀ p ∈ v.2, p.1 ≠ sweepName b 1 2 →
      tag2Merge M hostIn legs root stem fringe d b (tag2Track M hostIn legs root stem fringe d b p.1) ∈
          (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
            (tag2Merge M hostIn legs root stem fringe d b (tag2Track M hostIn legs root stem fringe d b p.1)) =
          macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) p.1 := by
  intro v vX p hp p12
  unfold tag2WriteHub
  split_ifs with h
  · exact T.tag2WriteBare_trackWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates h X St v vX p
      hp p12
  · push Not at h
    exact T.tag2Write_trackWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates h X St v vX p hp

/-- The renaming of the merge that ends the black leaf petal fixes every name other than the merged ribbon. -/
theorem tag2Merge_fix (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b x : ℕ)
    (hx : x ≠ tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)) :
    tag2Merge M hostIn legs root stem fringe d b x = x := by
  unfold tag2Merge
  rw [mergeRename_one,ite_eq_right hx]

/-- **The ports of the other nodes of the sweep that the sweep does not rename keep their words to the drawing written
by the black leaf petal** (Lemma 14.9): a port fixed by the renaming along the sweep, other than the
fresh host ribbon of
step `0` and the second `Y` ribbon of the strip of the leaf, keeps its name and its word. -/
theorem tag2WriteHub_keepX (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    ∀ v ∈ X, ∀ p ∈ v.2, tag2Track M hostIn legs root stem fringe d b p.1 = p.1 → p.1 ≠ sweepName b 0 4 →
      p.1 ≠ sweepName b 1 2 →
      p.1 ∈ (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) p.1 =
          macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) p.1 := by
  intro v vX p hp fixp n04 n12
  have k := T.tag2WriteHub_trackWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates X St v vX p hp
    n12
  have hM : tag2Merge M hostIn legs root stem fringe d b p.1 = p.1 :=
    tag2Merge_fix M hostIn legs root stem fringe d b p.1 fun e =>
      n04 (sweepTrackName2_injective _ b _ 8 _ _ _ (fixp.trans e))
  rw [fixp,hM] at k
  exact k

/-- **A ribbon away from the black leaf petal keeps its name and its word through the preparation** (Lemma 14.9): it is
none of the host ribbons of the passed path, no leg and no `Y` ribbon of the stem of the leaf, and no leg of the stems
of `e` and `ay`. -/
theorem tag2Prepare_keepWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∉ linkLegs (root d) (stem d) → x ∉ chainYs (stem d) →
      x ∉ linkLegs (root (M.face d)) (stem (M.face d)) →
      x ∉ linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) →
      x ∈ (T.tag2Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Prepare M hostIn legs root stem fringe d b m) x = macroWord m x := by
  intro x hx nP nD nY nE nAy
  have hry := W.tag2_hry bl hub
  have lt := hb x hx
  have notS : ∀ k j, x ≠ sweepName b k j := fun k j h => by have := sweepName_ge b k j; omega
  have P := T.tag2_passStage M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Kf := T.tag2Prepare_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at P Kf
  obtain ⟨-,-,-,keep₄,-,-,-,-,-,-,-,-,-⟩ := P
  have k₄ := keep₄ x hx nP
  have k₈ := Kf x k₄.1 (fun h => by
      unfold passLinks at h
      split_ifs at h
      · exact nD (List.dropLast_subset _ h)
      · rw [linkLegs_append_single] at h
        rcases List.mem_append.mp (List.dropLast_subset _ h) with h | h
        · exact nD h
        · exact notS 0 0 (List.mem_singleton.mp h)) (fun h => by
      simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at h
      obtain ⟨l,hl,e⟩ := h
      unfold passLinks at hl
      split_ifs at hl
      · exact nY (List.mem_flatMap.mpr ⟨l,hl,by simp [← e]⟩)
      · rcases List.mem_append.mp hl with hl | hl
        · exact nY (List.mem_flatMap.mpr ⟨l,hl,by simp [← e]⟩)
        · rw [List.mem_singleton.mp hl] at e
          exact notS 0 2 e.symm) (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact nE h
      · rcases List.mem_cons.mp h with h | h
        · exact notS 5 _ h
        · exact nAy h)
  exact ⟨k₈.1,k₈.2.trans k₄.2⟩

end ReplayTable

end SymPlGH.Record.Direct

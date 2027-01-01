module

public import SymPlGH.Even.Direct.StemBundleStep
public import SymPlGH.Even.Direct.Degree.DegreeTwoWordsA
public import SymPlGH.Even.Direct.White.WhiteBigonClear

/-!
# The written drawing after the bundling of the stem of a black dart

Theorem 14.10 and Lemma 14.23. In a written drawing (Section 14) the chain
of strips on the stem of a black dart `i` is bundled into one strip, read from the root (`bundleRoot_written`) or read
from the corner (`bundleCorner_written`). The drawing after the step writes the same live map: the stem of `i` is the
one new strip, the two junctions join the old nodes, and every other ribbon keeps its name and its word.

* `WrittenData.bundleLayout`: the nodes of a written drawing with the chain of `i` listed first.
* `WrittenData.bundle_kept`: the ribbons of the physical skeleton other than the inner legs of the stem of `i`.
* `ReplayTable.bundleRoot_written`, `ReplayTable.bundleCorner_written`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- **The nodes of a written drawing with the chain of a black dart first** (Section 14). -/
theorem WrittenData.bundleLayout (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) :
    m.2.2.Perm (linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      (M.corners T.L hostIn ++ M.copies T.L legs ++ ((fringe i).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k =>
          linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T))) ++ old)) := by
  have p := W.phys.trans (T.stemPhysical_split M root stem fringe hi)
  refine W.nodes.trans ?_
  have big := ((List.Perm.refl (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L))).append p).append
    (List.Perm.refl old)
  refine big.trans ?_
  rw [List.perm_iff_count]; intro z
  simp only [List.map_nil,List.append_nil,List.count_append]
  omega

/-- The slot facts of a written drawing used by a step on the stem of `i`: the inner legs of the stem of `i` are not
legs of other stems, host ribbons, legs of fringe leaves or old ribbons of the physical material. -/
theorem WrittenData.innerLegs_apart (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) :
    (linkLegs (root i) (stem i)).Nodup ∧
    (∀ e ∈ linkLegs (root i) (stem i), e ∉ chainYs (stem i)) ∧
    ∀ e ∈ (linkLegs (root i) (stem i)).tail.dropLast,
      (∀ k ∈ M.blackDarts, k ≠ i → e ∉ linkLegs (root k) (stem k)) ∧
      (∀ k ∈ M.blackDarts, e ∉ chainYs (stem k)) ∧
      (∀ k ∈ M.blackDarts, e ≠ hostName (M.name k)) ∧
      (∀ k ∈ M.blackDarts, ∀ f ∈ fringe k, e ∉ leafRibbons f) ∧
      e ≠ root i ∧ e ≠ legName (M.name i) := by
  have col := W.coloured
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys
    W.ends W.copyLegs W.paths
  set P := shapePiece M root stem fringe with hP
  set SL := shapeSlots M with hSL
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ SL := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j k' j' e, k < 3 → j ∈ M.blackDarts → k' < 3 → j' ∈ M.blackDarts → (k,j) ≠ (k',j') →
      e ∈ P (k,j) → e ∈ P (k',j') → False := fun k j k' j' e hk hj hk' hj' n h h' =>
    slot_apart P SL ndG (slotIn k j hk hj) (slotIn k' j' hk' hj') n h h'
  have GO : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → e ∉ O := fun k j e hk hj he =>
    sepG e (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,he⟩)
  have ys : ∀ k ∈ M.blackDarts, ∀ e ∈ chainYs (stem k), e ∈ O := fun k hk e he =>
    List.mem_flatMap.mpr ⟨k,hk,List.mem_append_left _ he⟩
  have leafO : ∀ k ∈ M.blackDarts, ∀ f ∈ fringe k, ∀ e ∈ leafOld f, e ∈ O := fun k hk f hf e he =>
    List.mem_flatMap.mpr ⟨k,hk,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,he⟩)⟩
  have ndL : (linkLegs (root i) (stem i)).Nodup := (List.nodup_flatMap.mp ndG).1 _ (slotIn 0 i (by omega) hi)
  have inProgram : ∀ e ∈ (linkLegs (root i) (stem i)).tail.dropLast, e ∈ P (0,i) := fun e he =>
    List.mem_of_mem_tail (List.dropLast_subset _ he)
  refine ⟨ndL,fun e he hy => GO 0 i e (by omega) hi he (ys i hi e hy),fun e he => ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro k hk ki h
    exact apart 0 i 0 k e (by omega) hi (by omega) hk (by simp [Ne.symm ki]) (inProgram e he) h
  · intro k hk h
    exact GO 0 i e (by omega) hi (inProgram e he) (ys k hk e h)
  · intro k hk h
    exact apart 0 i 1 k e (by omega) hi (by omega) hk (by simp) (inProgram e he) (by rw [h]; exact List.mem_cons_self)
  · intro k hk f hf h
    rcases mem_leafRibbons h with h | h | h
    · exact apart 0 i 1 k e (by omega) hi (by omega) hk (by simp) (inProgram e he)
        (by rw [h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    · exact apart 0 i 2 k e (by omega) hi (by omega) hk (by simp) (inProgram e he) (List.mem_flatMap.mpr ⟨f,hf,h⟩)
    · exact GO 0 i e (by omega) hi (inProgram e he) (leafO k hk f hf e h)
  · intro h
    rw [linkLegs_eq_cons_tail] at ndL
    have mem : e ∈ (linkLegs (root i) (stem i)).tail := List.dropLast_subset _ he
    exact (List.nodup_cons.mp ndL).1 (h ▸ mem)
  · intro h
    rw [← W.ends i hi] at h
    exact linkEnd_not_tail_dropLast _ _ ndL (h ▸ he)

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf}

/-- **A word crossing ribbons of the stem of a black dart** carries old letters and is based at the source one: the
`Y` ribbons of a stem of a written drawing carry old words based at the source one (Section 14). -/
theorem WrittenData.crossWord_props (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) {ξ : List (ℕ × Bool)} (hξ : ∀ e ∈ ξ.map Prod.fst, e ∈ chainYs (stem i)) :
    (∀ a ∈ crossWord (macroWord m) ξ, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (crossWord (macroWord m) ξ) := by
  have each : ∀ e ∈ ξ.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord m e) := by
    intro e he
    obtain ⟨l,hl,he'⟩ := List.mem_flatMap.mp (hξ e he)
    have c := (W.chains i hi).2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
    rcases he' with rfl | rfl
    · exact ⟨c.2.1,c.2.2⟩
    · rw [c.1]; exact ⟨c.2.1,c.2.2⟩
  exact ⟨old_crossWord _ _ _ fun e he => (each e he).1,pathChain_crossWord _ _ _ fun e he => (each e he).2⟩

/-- The crossings of a stem name its `Y` ribbons. -/
theorem chainCross_ys (links : List StripLink) : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ chainYs links := by
  intro e he
  simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
  obtain ⟨l,hl,rfl⟩ := he
  rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩

/-- **The stem of a black dart replaced by one new strip** (Section 14): a drawing whose nodes are those of a written
drawing with the chain of `i` replaced by one strip `link` from the root of `i` to its corner leg, and with new old
nodes `J`, writes the same live map with the new stem, when the two `Y` ribbons of the strip are new and distinct,
carry one word of old letters based at the source one, the drawing is well formed, and every ribbon other than the
inner legs of the old chain keeps its word. -/
theorem WrittenData.replaceStem (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) (m' : Macro) (wf' : m'.WellFormed) (link : StripLink) (J : List MacroVertex)
    (n' : m'.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ((fringe i).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k =>
          linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T))) ++ old ++
      (linkNodes (T.strip (M.shore i)) (root i) [link] ++ J)))
    (hend : link.2.2.1 = legName (M.name i))
    (keep : ∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs (root i) (stem i)).tail.dropLast → macroWord m' e = macroWord m e)
    (y₁New : link.1 ∉ m.2.1.map Prod.fst) (y₂New : link.2.1 ∉ m.2.1.map Prod.fst) (y₁₂ : link.1 ≠ link.2.1)
    (wy : macroWord m' link.2.1 = macroWord m' link.1) (oldY : ∀ a ∈ macroWord m' link.1, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord m' link.1)) :
    WrittenData T M m' hostIn legs (T.stemPhysical M root (bundledStem stem i link) fringe) (old ++ J) root
      (bundledStem stem i link) fringe := by
  have col := W.coloured
  obtain ⟨-,-,apart⟩ := W.innerLegs_apart hi
  set I := (linkLegs (root i) (stem i)).tail.dropLast with hI
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have namesB := fun k (hk : k ∈ M.blackDarts) => W.names_of_black T hk
  have offLegs : ∀ k ∈ M.blackDarts, k ≠ i → ∀ e ∈ linkLegs (root k) (stem k), e ∉ I :=
    fun k hk ki e he hI' => (apart e hI').1 k hk ki he
  have offYs : ∀ k ∈ M.blackDarts, ∀ e ∈ chainYs (stem k), e ∉ I := fun k hk e he hI' => (apart e hI').2.1 k hk he
  have offHost : ∀ k ∈ M.blackDarts, hostName (M.name k) ∉ I := fun k hk hI' => (apart _ hI').2.2.1 k hk rfl
  have offLeaf : ∀ k ∈ M.blackDarts, ∀ f ∈ fringe k, ∀ e ∈ leafRibbons f, e ∉ I :=
    fun k hk f hf e he hI' => (apart e hI').2.2.2.1 k hk f hf he
  have offRoot : root i ∉ I := fun hI' => (apart _ hI').2.2.2.2.1 rfl
  have offEnd : legName (M.name i) ∉ I := fun hI' => (apart _ hI').2.2.2.2.2 rfl
  have cwI := W.chains i hi
  have newChain : ChainWords (macroWord m') T.oldLetters T.letterPath (T.L.strand (M.shore i)) (root i) [link] := by
    obtain ⟨y₁,y₂,nx,fr⟩ := link
    simp only at hend
    subst hend
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · simp only [linkLegs,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · rw [keep _ (stem_in i hi _ (List.mem_append_left _ (head_mem_linkLegs _ _))) offRoot]
        exact cwI.1 _ (head_mem_linkLegs _ _)
      · rw [keep _ (namesB i hi).1 offEnd,← W.ends i hi]
        exact cwI.1 _ (linkEnd_mem _ _)
    · simp only [List.mem_singleton] at hl
      subst hl
      exact ⟨wy,oldY,basedY⟩
  have ys : chainYs [link] = [link.1,link.2.1] := by simp [chainYs]
  refine {
    wf := wf'
    coloured := col
    shored := W.shored
    nodes := ?_
    phys := List.Perm.refl _
    ends := fun k hk => ?_
    copyLegs := W.copyLegs
    copy_rot := W.copy_rot
    paths := W.paths
    chains := fun k hk => ?_
    leaves := fun k hk f hf => ?_
    hostWord := fun k hk => by rw [keep _ (namesB k hk).2 (offHost k hk)]; exact W.hostWord k hk
    hostOutWord := fun k hk f hf => by
      rw [keep _ (leafIn k hk f hf _ List.mem_cons_self) (offLeaf k hk f hf _ List.mem_cons_self)]
      exact W.hostOutWord k hk f hf
    stemOld := fun k hk j hj f hf y hy => ?_
    stemYs := fun k hk => ?_
    stemsApart := fun k hk j hj vne y hy => ?_
    leafOlds := W.leafOlds }
  · -- the nodes
    refine n'.trans ?_
    have p := T.stemPhysical_bundled M root stem fringe hi link
    have big := ((List.Perm.refl (M.corners T.L hostIn ++ M.copies T.L legs ++
      ([] : List (List ℕ)).map (copyNode T.L))).append p.symm).append (List.Perm.refl (old ++ J))
    refine List.Perm.trans ?_ big
    rw [List.perm_iff_count]; intro z
    simp only [List.map_nil,List.append_nil,List.count_append]
    omega
  · by_cases ki : k = i
    · subst ki; simp [bundledStem,linkEnd,hend]
    · simp only [bundledStem,ki,↓reduceIte]; exact W.ends k hk
  · by_cases ki : k = i
    · subst ki; simpa [bundledStem] using newChain
    · simp only [bundledStem,ki,↓reduceIte]
      refine chainWords_congr _ _ _ _ _ _ _ (fun e he => ?_) (W.chains k hk)
      rcases List.mem_append.mp he with h | h
      · exact keep e (stem_in k hk e (List.mem_append_left _ h)) (offLegs k hk ki e h)
      · exact keep e (stem_in k hk e (List.mem_append_right _ h)) (offYs k hk e h)
  · obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := W.leaves k hk f hf
    have inL : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∈ leafRibbons f := by
      intro e he
      simp only [leafRibbons,List.mem_cons,List.mem_append]
      rcases List.mem_append.mp he with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨d₁,d₂,chainWords_congr _ _ _ _ _ _ _ (fun e he => keep e (leafIn k hk f hf e (inL e he))
      (offLeaf k hk f hf e (inL e he))) d₃,?_,?_⟩
    · rw [keep _ (leafIn k hk f hf _ inputIn) (offLeaf k hk f hf _ inputIn)]; exact d₄
    · rw [keep _ (leafIn k hk f hf _ inputIn) (offLeaf k hk f hf _ inputIn)]; exact d₅
  · have leafOldIn : ∀ y ∈ f.input :: f.links.flatMap (fun l => [l.1,l.2.1]), y ∈ m.2.1.map Prod.fst := by
      intro y h
      refine leafIn j hj f hf _ ?_
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    by_cases ki : k = i
    · subst ki
      have hy' : y ∈ chainYs [link] := by simpa [bundledStem,chainYs] using hy
      rw [ys] at hy'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy'
      rcases hy' with rfl | rfl
      · exact fun h => y₁New (leafOldIn _ h)
      · exact fun h => y₂New (leafOldIn _ h)
    · simp only [bundledStem,ki,↓reduceIte] at hy
      exact W.stemOld k hk j hj f hf y hy
  · by_cases ki : k = i
    · subst ki
      have e : (bundledStem stem k link k).flatMap (fun l => [l.1,l.2.1]) = [link.1,link.2.1] := by
        simp [bundledStem]
      rw [e]
      simp [y₁₂]
    · simp only [bundledStem,ki,↓reduceIte]; exact W.stemYs k hk
  · -- stems at different vertices share no `Y` ribbon
    have newYs : ∀ y, y = link.1 ∨ y = link.2.1 → ∀ j ∈ M.blackDarts, y ∉ chainYs (stem j) := by
      rintro y (rfl | rfl) j hj h
      · exact y₁New (stem_in j hj _ (List.mem_append_right _ h))
      · exact y₂New (stem_in j hj _ (List.mem_append_right _ h))
    have e : ∀ k, (bundledStem stem i link k).flatMap (fun l => [l.1,l.2.1]) =
        if k = i then [link.1,link.2.1] else chainYs (stem k) := by
      intro k; by_cases ki : k = i <;> simp [bundledStem,ki,chainYs]
    rw [e] at hy ⊢
    by_cases ki : k = i
    · have ji' : j ≠ i := fun e' => vne (by rw [e',ki])
      simp only [ki,ji',↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
      exact newYs y hy j hj
    · by_cases ji : j = i
      · simp only [ki,ji,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
        rintro (rfl | rfl)
        · exact newYs _ (Or.inl rfl) k hk hy
        · exact newYs _ (Or.inr rfl) k hk hy
      · simp only [ki,ji,↓reduceIte] at hy ⊢
        exact W.stemsApart k hk j hj vne y hy

namespace ReplayTable

variable (T)

/-- **Bundling the stem of a black dart, read from the root** (Theorem 14.10 and Lemma 14.23): in a
written drawing the chain of
strips on the stem of `i` becomes one strip `(B, B', legName i, true)` read from the root; the drawing after the step
writes the live map with that stem, the two junctions joining the old nodes. -/
theorem bundleRoot_written (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : stem i ≠ []) (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst)
    (BB' : B ≠ B') (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.bundleChainStep m (M.shore i) (root i) (stem i) B B' e₀) ∧
      WrittenData T M (T.bundleChainStep m (M.shore i) (root i) (stem i) B B' e₀) hostIn legs
        (T.stemPhysical M root (bundledStem stem i (B,B',legName (M.name i),true)) fringe)
        (old ++ bundleJunctions m (stem i) B B' e₀) root (bundledStem stem i (B,B',legName (M.name i),true)) fringe ∧
      (∃ more : WordProgram, (T.bundleChainStep m (M.shore i) (root i) (stem i) B B' e₀).1 = m.1 ++ more) ∧
      (∀ e, e ∈ (T.bundleChainStep m (M.shore i) (root i) (stem i) B B' e₀).2.1.map Prod.fst ↔
        (e ∈ m.2.1.map Prod.fst ∧ e ∉ (linkLegs (root i) (stem i)).tail.dropLast) ∨ e = B ∨ e = B') ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs (root i) (stem i)).tail.dropLast →
        macroWord (T.bundleChainStep m (M.shore i) (root i) (stem i) B B' e₀) e = macroWord m e) ∧
      macroWord (T.bundleChainStep m (M.shore i) (root i) (stem i) B B' e₀) B =
        crossWord (macroWord m) (chainCross (stem i)) ∧
      macroWord (T.bundleChainStep m (M.shore i) (root i) (stem i) B B' e₀) B' =
        crossWord (macroWord m) (chainCross (stem i)) := by
  obtain ⟨ndL,LY,-⟩ := W.innerLegs_apart hi
  have ndY : (chainYs (stem i)).Nodup := W.stemYs i hi
  have nd : (linkLegs (root i) (stem i) ++ chainYs (stem i)).Nodup :=
    List.nodup_append.mpr ⟨ndL,ndY,fun a ha b hb e => LY a ha (e ▸ hb)⟩
  obtain ⟨v,wf',n',ext,names,kept,wB,wB'⟩ := T.bundleChain_layout m W.wf (M.shore i) (root i) (stem i) ne _
    (W.bundleLayout hi) nd (W.chains i hi) B B' e₀ BNew B'New BB' empty helen
  rw [W.ends i hi] at n'
  have cross := W.crossWord_props hi (chainCross_ys (stem i))
  refine ⟨v,W.replaceStem hi _ wf' (B,B',legName (M.name i),true) (bundleJunctions m (stem i) B B' e₀) ?_ rfl kept
    BNew B'New BB' (by simp only; rw [wB,wB']) (by simp only; rw [wB]; exact cross.1)
    (by simp only; rw [wB]; exact cross.2),ext,names,kept,wB,wB'⟩
  refine n'.trans ?_
  rw [List.perm_iff_count]; intro z
  simp only [linkNodes,↓reduceIte,List.count_append,List.count_cons,List.count_nil]
  omega

end ReplayTable

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The inner legs of the reversed chain are those of the chain, in the reverse order. -/
theorem revLinks_inner (prev : ℕ) (links : List StripLink) :
    (linkLegs (linkEnd prev links) (revLinks prev links)).tail.dropLast =
      ((linkLegs prev links).tail.dropLast).reverse := by
  rw [revLinks_legs,List.tail_reverse,List.dropLast_reverse,List.tail_dropLast]

/-- The reversed links of a chain are nonempty. -/
theorem revLinks_ne_nil {prev : ℕ} {links : List StripLink} (ne : links ≠ []) : revLinks prev links ≠ [] := by
  obtain ⟨⟨y₁,y₂,next,fr⟩,rest,rfl⟩ := List.exists_cons_of_ne_nil ne
  simp [revLinks]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Bundling the stem of a black dart, read from the corner** (Theorem 14.10 and Lemma 14.23): in
a written drawing the chain of
strips on the stem of `i`, read from the corner leg (`revLinks`), becomes one strip `(B, B', legName i, false)` reading
its leg from the corner, `B` on the outer side and `B'` on the inner side; the drawing after the step writes the live
map with that stem, the two junctions joining the old nodes. -/
theorem bundleCorner_written (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : stem i ≠ []) (B B' e₀ : ℕ) (BNew : B ∉ m.2.1.map Prod.fst) (B'New : B' ∉ m.2.1.map Prod.fst)
    (BB' : B ≠ B') (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    let m' := T.bundleChainStep m (M.shore i) (legName (M.name i)) (revLinks (root i) (stem i)) B B' e₀
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧
      WrittenData T M m' hostIn legs (T.stemPhysical M root (bundledStem stem i (B,B',legName (M.name i),false)) fringe)
        (old ++ bundleJunctions m (revLinks (root i) (stem i)) B B' e₀) root
        (bundledStem stem i (B,B',legName (M.name i),false)) fringe ∧
      (∃ more : WordProgram, m'.1 = m.1 ++ more) ∧
      (∀ e, e ∈ m'.2.1.map Prod.fst ↔
        (e ∈ m.2.1.map Prod.fst ∧ e ∉ (linkLegs (root i) (stem i)).tail.dropLast) ∨ e = B ∨ e = B') ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs (root i) (stem i)).tail.dropLast → macroWord m' e = macroWord m e) ∧
      macroWord m' B = crossWord (macroWord m) (chainCross (revLinks (root i) (stem i))) ∧
      macroWord m' B' = crossWord (macroWord m) (chainCross (revLinks (root i) (stem i))) := by
  intro m'
  have hend : linkEnd (root i) (stem i) = legName (M.name i) := W.ends i hi
  obtain ⟨ndL,LY,-⟩ := W.innerLegs_apart hi
  have ndY : (chainYs (stem i)).Nodup := W.stemYs i hi
  obtain ⟨nodesRev,endRev⟩ := linkNodes_revLinks (T.strip (M.shore i)) (root i) (stem i)
  rw [hend] at nodesRev endRev
  have legsRev := revLinks_legs (root i) (stem i)
  rw [hend] at legsRev
  have innerRev := revLinks_inner (root i) (stem i)
  rw [hend] at innerRev
  have ysRev := revLinks_ys (root i) (stem i)
  have nd : (linkLegs (legName (M.name i)) (revLinks (root i) (stem i)) ++ chainYs (revLinks (root i) (stem i))).Nodup := by
    rw [legsRev]
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr ndL,ysRev.nodup_iff.mpr ndY,fun a ha b hb e => ?_⟩
    subst e
    exact LY a (List.mem_reverse.mp ha) (ysRev.subset hb)
  have cw := revLinks_chainWords (W.chains i hi)
  rw [hend] at cw
  have hn : m.2.2.Perm (linkNodes (T.strip (M.shore i)) (legName (M.name i)) (revLinks (root i) (stem i)) ++
      (M.corners T.L hostIn ++ M.copies T.L legs ++ ((fringe i).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k =>
          linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T))) ++ old)) := by
    rw [nodesRev]
    exact (W.bundleLayout hi).trans ((List.reverse_perm _).symm.append_right _)
  obtain ⟨v,wf',n',ext,names,kept,wB,wB'⟩ := T.bundleChain_layout m W.wf (M.shore i) (legName (M.name i))
    (revLinks (root i) (stem i)) (revLinks_ne_nil ne) _ hn nd cw B B' e₀ BNew B'New BB' empty helen
  rw [endRev] at n'
  have memInner : ∀ e, e ∈ (linkLegs (legName (M.name i)) (revLinks (root i) (stem i))).tail.dropLast ↔
      e ∈ (linkLegs (root i) (stem i)).tail.dropLast := fun e => by rw [innerRev,List.mem_reverse]
  have kept' : ∀ e ∈ m.2.1.map Prod.fst, e ∉ (linkLegs (root i) (stem i)).tail.dropLast →
      macroWord m' e = macroWord m e := fun e he hI => kept e he (fun h => hI ((memInner e).mp h))
  have cross := W.crossWord_props hi (fun e he => ysRev.subset (chainCross_ys _ e he))
  refine ⟨v,W.replaceStem hi _ wf' (B,B',legName (M.name i),false)
    (bundleJunctions m (revLinks (root i) (stem i)) B B' e₀) ?_ rfl kept' BNew B'New BB'
    (by simp only; rw [wB,wB']) (by simp only; rw [wB]; exact cross.1) (by simp only; rw [wB]; exact cross.2),ext,
    fun e => by rw [names e,memInner e],kept',wB,wB'⟩
  refine n'.trans ?_
  rw [List.perm_iff_count]; intro z
  simp only [linkNodes,Bool.false_eq_true,↓reduceIte,List.count_append,List.count_cons,List.count_nil]
  omega

end ReplayTable

end SymPlGH.Record.Direct

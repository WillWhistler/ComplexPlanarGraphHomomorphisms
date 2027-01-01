module

public import SymPlGH.Even.Direct.StemInsertPlanar
public import SymPlGH.Even.Direct.StemBundleFaces
public import SymPlGH.Even.Direct.OldSteps
public import SymPlGH.Even.Direct.CopyRotCut
public import SymPlGH.Even.Direct.StepReplayKeep

/-!
# The written drawing after a strip on the empty word at the root of a stem

See Section 14. A strip on the empty word inserted at the root of the
stem of a black dart `i` (`insertStrip` at the leg `root i` of the COPY node of the vertex of `i`) is the first strip of
the stem of `i`, read towards the root from the new root `ra'`; its two wires are closed by the junctions of the empty
word, which join the old nodes. The drawing after the step writes the same live map (`insertRoot_written`), with the face
assignment extended to the two wires: the outer one on the face after `i`, the inner one on the face before `i`
(`insertRoot_faces`).

* `stemPhysical_update`, `copies_update_perm`, `ReplayTable.insertRoot_written`, `insertRoot_faces`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical material with the root and the stem of one black dart replaced: the other darts keep theirs. -/
theorem stemPhysical_update (M : LiveMap) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    {i : ℕ} (hi : i ∈ M.blackDarts) (r : ℕ) (L : List StripLink) :
    (T.stemPhysical M (Function.update root i r) (Function.update stem i L) fringe).Perm
      (linkNodes (T.strip (M.shore i)) r L ++
        ((fringe i).flatMap (FringeLeaf.nodes T) ++ (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap fun k =>
          linkNodes (T.strip (M.shore k)) (root k) (stem k) ++ (fringe k).flatMap (FringeLeaf.nodes T))) := by
  refine (T.stemPhysical_split M _ _ fringe hi).trans ?_
  simp only [Function.update_self]
  refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.of_eq (List.flatMap_congr fun k hk => ?_)))
  have hk' : k ≠ i := of_decide_eq_true (List.mem_filter.mp hk).2
  simp [Function.update_of_ne hk']

end ReplayTable

/-- The COPY nodes with the legs of one vertex replaced: that COPY node first, the others kept. -/
theorem copies_update_perm (M : LiveMap) (L : PhysicalLabels) (legs : ℕ → List ℕ) {v : ℕ} (hv : v ∈ M.vertexReps)
    (l : List ℕ) :
    (M.copies L (Function.update legs v l)).Perm (copyNode L l ::
      (M.vertexReps.filter fun x => decide (x ∉ [v])).map fun x => copyNode L (legs x)) := by
  have sp := perm_split M.vertexReps [v] M.vertexReps_nodup (List.nodup_singleton _) (by simpa using hv)
  unfold LiveMap.copies
  refine (sp.map _).trans ?_
  simp only [List.map_append, List.map_cons, List.map_nil, Function.update_self, List.singleton_append]
  refine List.Perm.cons _ (List.Perm.of_eq (List.map_congr_left fun x hx => ?_))
  have hx' : x ≠ v := by simpa using (List.mem_filter.mp hx).2
  simp [Function.update_of_ne hx']

/-- The copies of a map are a permutation of the copy at `v` and the copies of the other vertices. -/
theorem copies_perm (M : LiveMap) (L : PhysicalLabels) (legs : ℕ → List ℕ) {v : ℕ} (hv : v ∈ M.vertexReps) :
    (M.copies L legs).Perm (copyNode L (legs v) ::
      (M.vertexReps.filter fun x => decide (x ∉ [v])).map fun x => copyNode L (legs x)) := by
  have := copies_update_perm M L legs hv (legs v)
  rwa [Function.update_eq_self] at this

/-- **The legs of a COPY node with one root replaced** (Section 14). -/
theorem copyLegs_update (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun k => M.vertex k = v).map root))
    {i : ℕ} (hi : i ∈ M.blackDarts) (others : List ℕ) (hl : legs (M.vertex i) = root i :: others) (r : ℕ) :
    ∀ v ∈ M.vertexReps, (Function.update legs (M.vertex i) (r :: others) v).Perm
      ((M.blackDarts.filter fun k => M.vertex k = v).map (Function.update root i r)) := by
  intro v hv
  by_cases e : v = M.vertex i
  · subst e
    rw [Function.update_self]
    set F := M.blackDarts.filter fun k => M.vertex k = M.vertex i with hF
    have iF : i ∈ F := List.mem_filter.mpr ⟨hi, by simp⟩
    have ndF : F.Nodup := M.blackDarts_nodup.filter _
    have pF : F.Perm (i :: F.erase i) := List.perm_cons_erase iF
    have off : ∀ k ∈ F.erase i, Function.update root i r k = root k := by
      intro k hk
      have : k ≠ i := fun h => (List.Nodup.not_mem_erase ndF) (h ▸ hk)
      simp [Function.update_of_ne this]
    have p₁ : (F.map root).Perm (root i :: (F.erase i).map root) := by
      simpa using pF.map root
    have p₂ : (F.map (Function.update root i r)).Perm (r :: (F.erase i).map root) := by
      have := pF.map (Function.update root i r)
      simp only [List.map_cons, Function.update_self] at this
      rwa [List.map_congr_left off] at this
    have h₀ := hLegs _ hv
    rw [hl] at h₀
    have o : others.Perm ((F.erase i).map root) := (h₀.trans p₁).cons_inv
    exact (o.cons r).trans p₂.symm
  · rw [Function.update_of_ne e]
    refine (hLegs v hv).trans (List.Perm.of_eq (List.map_congr_left fun k hk => ?_))
    have : k ≠ i := fun h => e (by rw [← h]; exact (of_decide_eq_true (List.mem_filter.mp hk).2).symm)
    simp [Function.update_of_ne this]

/-- **The COPY legs follow the rotation after the leg of one dart is replaced in place**
(Section 14): when the COPY node
of the vertex of `i` reads the root of `i` first, a new root of `i` at that leg keeps the order of the legs. -/
theorem copyRot_update {M : LiveMap} {legs : ℕ → List ℕ} {root : ℕ → ℕ} (h : M.CopyRot legs root)
    (rinj : ∀ j ∈ M.blackDarts, ∀ k ∈ M.blackDarts, root j = root k → j = k)
    {i : ℕ} (hi : i ∈ M.blackDarts) (others : List ℕ) (hl : legs (M.vertex i) = root i :: others) (r : ℕ) :
    M.CopyRot (Function.update legs (M.vertex i) (r :: others)) (Function.update root i r) := by
  intro v hv
  obtain ⟨bs,p,l,f⟩ := h v hv
  have memb : ∀ k ∈ bs, k ∈ M.blackDarts ∧ M.vertex k = v := fun k hk => by
    have := p.subset hk
    simp only [List.mem_filter,decide_eq_true_eq] at this
    exact this
  have ndb : bs.Nodup := p.nodup_iff.mpr (M.blackDarts_nodup.filter _)
  by_cases e : v = M.vertex i
  · subst e
    rw [hl] at l
    obtain ⟨b₀,rest,rfl⟩ : ∃ b₀ rest, bs = b₀ :: rest := by
      cases bs with
      | nil => simp at l
      | cons b₀ rest => exact ⟨b₀,rest,rfl⟩
    simp only [List.map_cons,List.cons.injEq] at l
    have hb₀ : b₀ = i := rinj _ (memb b₀ List.mem_cons_self).1 _ hi l.1.symm
    subst hb₀
    have iRest : b₀ ∉ rest := (List.nodup_cons.mp ndb).1
    refine ⟨b₀ :: rest,p,?_,f⟩
    rw [Function.update_self,List.map_cons,Function.update_self,l.2]
    congr 1
    exact List.map_congr_left fun k hk => by
      rw [Function.update_of_ne (fun h : k = b₀ => iRest (h ▸ hk))]
  · refine ⟨bs,p,?_,f⟩
    rw [Function.update_of_ne e,l]
    exact List.map_congr_left fun k hk => by
      rw [Function.update_of_ne (fun h : k = i => e (by rw [← (memb k hk).2,h]))]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A strip on the empty word at the root of a stem** (Section 14): in a written drawing whose COPY node of the
vertex of `i` reads the root of `i` first, the strip on the empty word inserted at that leg is the first strip of the
stem of `i`, read towards the root from the new root `ra'`; its two junctions join the old nodes. The value is kept and
the drawing after the step writes the same live map. -/
theorem insertRoot_written (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts)
    (others : List ℕ) (hl : legs (M.vertex i) = root i :: others) (ra' y y' e₀ : ℕ)
    (new : ∀ e ∈ [ra', y, y'], e ∉ m.2.1.map Prod.fst) (nd : [ra', y, y'].Nodup) (empty : m.1.word e₀ = [])
    (helen : e₀ < m.1.length) :
    let m' := T.insertStrip m (M.shore i) (root i) ra' y y' e₀ others
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧
      WrittenData T M m' hostIn (Function.update legs (M.vertex i) (ra' :: others))
        (T.stemPhysical M (Function.update root i ra') (Function.update stem i ((y,y',root i,false) :: stem i)) fringe)
        (old ++ stripJ e₀ y y') (Function.update root i ra') (Function.update stem i ((y,y',root i,false) :: stem i))
        fringe ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∧
      (∀ e ∈ m'.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ [ra', y, y']) ∧
      macroWord m' ra' = [(T.L.strand (M.shore i),false)] ∧ macroWord m' y = [] ∧ macroWord m' y' = [] ∧
      m'.1 = m.1 := by
  intro m'
  have col := W.coloured
  have vi : M.vertex i ∈ M.vertexReps := col.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1
  have wra : macroWord m (root i) = [(T.L.strand (M.shore i),false)] :=
    (W.chains i hi).1 _ (head_mem_linkLegs _ _)
  -- the nodes of the written drawing with the COPY node of the vertex of `i` first
  set CR := (M.vertexReps.filter fun x => decide (x ∉ [M.vertex i])).map fun x => copyNode T.L (legs x) with hCR
  have hn : m.2.2.Perm (copyNode T.L (root i :: others) :: (M.corners T.L hostIn ++ CR ++ physical ++ old)) := by
    refine W.nodes.trans ?_
    have c := copies_perm M T.L legs vi
    rw [hl] at c
    have big := (((List.Perm.refl (M.corners T.L hostIn)).append c).append (List.Perm.refl
      (([] : List (List ℕ)).map (copyNode T.L)))).append (List.Perm.refl physical) |>.append (List.Perm.refl old)
    refine big.trans ?_
    rw [List.perm_iff_count]; intro z
    simp only [hCR, List.map_nil, List.append_nil, List.count_append, List.count_cons]
    omega
  obtain ⟨v, wf', n', keep, names, wra', wy, wy', prog⟩ := T.insertStrip_spec m W.wf (M.shore i) (root i) ra' y y' e₀
    others _ hn wra new nd empty helen
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at nd'
  obtain ⟨⟨ray, ray'⟩, yy', -⟩ := nd'
  have raNew : ra' ∉ m.2.1.map Prod.fst := new ra' (by simp)
  have yNew : y ∉ m.2.1.map Prod.fst := new y (by simp)
  have y'New : y' ∉ m.2.1.map Prod.fst := new y' (by simp)
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have namesB := fun k (hk : k ∈ M.blackDarts) => W.names_of_black T hk
  have kw : ∀ e ∈ m.2.1.map Prod.fst, macroWord m' e = macroWord m e := fun e he => (keep e he).2
  set link : StripLink := (y,y',root i,false) with hlink
  set root' := Function.update root i ra' with hroot'
  set stem' := Function.update stem i (link :: stem i) with hstem'
  have newChain : ChainWords (macroWord m') T.oldLetters T.letterPath (T.L.strand (M.shore i)) ra'
      (link :: stem i) := by
    have cw := W.chains i hi
    refine ⟨fun e he => ?_, fun l hl' => ?_⟩
    · simp only [hlink, linkLegs, List.mem_cons] at he
      rcases he with rfl | he
      · exact wra'
      · rw [kw e (stem_in i hi e (List.mem_append_left _ he))]; exact cw.1 e he
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · simp only [hlink]
        rw [wy, wy']
        exact ⟨rfl, fun a ha => absurd ha List.not_mem_nil, rfl⟩
      · have ys : l.1 ∈ chainYs (stem i) ∧ l.2.1 ∈ chainYs (stem i) :=
          ⟨List.mem_flatMap.mpr ⟨l, hl', by simp⟩, List.mem_flatMap.mpr ⟨l, hl', by simp⟩⟩
        rw [kw _ (stem_in i hi _ (List.mem_append_right _ ys.1)), kw _ (stem_in i hi _ (List.mem_append_right _ ys.2))]
        exact cw.2 l hl'
  have ysStem : ∀ k, (stem' k).flatMap (fun l => [l.1,l.2.1]) =
      if k = i then y :: y' :: chainYs (stem i) else chainYs (stem k) := by
    intro k
    by_cases ki : k = i
    · subst ki; simp [hstem', hlink, chainYs]
    · simp [hstem', ki, Function.update_of_ne ki, chainYs]
  refine ⟨v, {
    wf := wf'
    coloured := col
    shored := W.shored
    nodes := ?_
    phys := List.Perm.refl _
    ends := fun k hk => ?_
    copyLegs := copyLegs_update M legs root W.copyLegs hi others hl ra'
    copy_rot := copyRot_update W.copy_rot (fun j hj k hk e => W.root_inj hj hk e) hi others hl ra'
    paths := W.paths
    chains := fun k hk => ?_
    leaves := fun k hk f hf => ?_
    hostWord := fun k hk => by rw [kw _ (namesB k hk).2]; exact W.hostWord k hk
    hostOutWord := fun k hk f hf => by
      rw [kw _ (leafIn k hk f hf _ List.mem_cons_self)]
      exact W.hostOutWord k hk f hf
    stemOld := fun k hk j hj f hf z hz => ?_
    stemYs := fun k hk => ?_
    stemsApart := fun k hk j hj vne z hz => ?_
    leafOlds := W.leafOlds }, keep, names, wra', wy, wy', prog⟩
  · -- the nodes
    refine n'.trans ?_
    have c := copies_update_perm M T.L legs vi (ra' :: others)
    have p := T.stemPhysical_update M root stem fringe hi ra' (link :: stem i)
    have p₀ := W.phys.trans (T.stemPhysical_split M root stem fringe hi)
    have big := ((((List.Perm.refl (M.corners T.L hostIn)).append c).append (List.Perm.refl
      (([] : List (List ℕ)).map (copyNode T.L)))).append p).append (List.Perm.refl (old ++ stripJ e₀ y y'))
    refine List.Perm.trans ?_ big.symm
    have phys₀ := (List.Perm.refl (M.corners T.L hostIn ++ CR)).append p₀ |>.append (List.Perm.refl old)
    refine ((phys₀.append (List.Perm.refl _))).trans ?_
    rw [List.perm_iff_count]; intro z
    simp only [hCR, hlink, stripJ, linkNodes, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil,
      List.count_append, List.count_cons, List.count_nil]
    omega
  · by_cases ki : k = i
    · subst ki
      simp only [hstem', hroot', Function.update_self, hlink, linkEnd]
      exact W.ends k hk
    · simp only [hstem', hroot', Function.update_of_ne ki]; exact W.ends k hk
  · by_cases ki : k = i
    · subst ki
      simp only [hstem', hroot', Function.update_self]
      exact newChain
    · simp only [hstem', hroot', Function.update_of_ne ki]
      refine chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (stem_in k hk e he)) (W.chains k hk)
  · obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := W.leaves k hk f hf
    have inL : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∈ leafRibbons f := by
      intro e he
      simp only [leafRibbons,List.mem_cons,List.mem_append]
      rcases List.mem_append.mp he with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    refine ⟨d₁,d₂,chainWords_congr _ _ _ _ _ _ _ (fun e he => kw e (leafIn k hk f hf e (inL e he))) d₃,?_,?_⟩
    · rw [kw _ (leafIn k hk f hf _ inputIn)]; exact d₄
    · rw [kw _ (leafIn k hk f hf _ inputIn)]; exact d₅
  · have leafOldIn : ∀ z ∈ f.input :: f.links.flatMap (fun l => [l.1,l.2.1]), z ∈ m.2.1.map Prod.fst := by
      intro z h
      refine leafIn j hj f hf _ ?_
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    rw [ysStem k] at hz
    by_cases ki : k = i
    · subst ki
      simp only [↓reduceIte, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact fun h => yNew (leafOldIn _ h)
      · exact fun h => y'New (leafOldIn _ h)
      · exact W.stemOld k hk j hj f hf z hz
    · simp only [ki, ↓reduceIte] at hz
      exact W.stemOld k hk j hj f hf z hz
  · rw [ysStem k]
    by_cases ki : k = i
    · subst ki
      simp only [↓reduceIte, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨yy', fun h => yNew (stem_in k hk _ (List.mem_append_right _ h))⟩,
        fun h => y'New (stem_in k hk _ (List.mem_append_right _ h)), W.stemYs k hk⟩
    · simp only [ki, ↓reduceIte]; exact W.stemYs k hk
  · rw [ysStem k] at hz
    rw [ysStem j]
    have newYs : ∀ z, z = y ∨ z = y' → ∀ j ∈ M.blackDarts, z ∉ chainYs (stem j) := by
      rintro z (rfl | rfl) j hj h
      · exact yNew (stem_in j hj _ (List.mem_append_right _ h))
      · exact y'New (stem_in j hj _ (List.mem_append_right _ h))
    by_cases ki : k = i
    · have ji : j ≠ i := fun e' => vne (by rw [e',ki])
      subst ki
      simp only [↓reduceIte, ji, List.mem_cons] at hz ⊢
      rcases hz with rfl | rfl | hz
      · exact newYs _ (Or.inl rfl) j hj
      · exact newYs _ (Or.inr rfl) j hj
      · exact W.stemsApart k hk j hj vne z hz
    · simp only [ki, ↓reduceIte] at hz
      by_cases ji : j = i
      · subst ji
        simp only [↓reduceIte, List.mem_cons, not_or]
        refine ⟨fun h => newYs y (Or.inl rfl) k hk (h ▸ hz), fun h => newYs y' (Or.inr rfl) k hk (h ▸ hz),
          W.stemsApart k hk j hj vne z hz⟩
      · simp only [ji, ↓reduceIte]
        exact W.stemsApart k hk j hj vne z hz

/-- **The faces after a strip on the empty word at the root of a stem** (Section 14): the outer wire of the new
strip (its first `Y` ribbon, the strip reading its leg towards the root) on the face after `i`, the inner wire on the
face before `i`; the junctions of the empty word have one port each. -/
theorem insertRoot_faces (M : LiveMap) (m m' : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (rf : ℕ → ℕ) (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (F : StemFaces T M m old stem fringe rf) {i : ℕ} (hi : i ∈ M.blackDarts) (ra' y y' e₀ : ℕ)
    (names' : ∀ e ∈ m'.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ [ra', y, y'])
    (kw : ∀ e ∈ m.2.1.map Prod.fst, macroWord m' e = macroWord m e)
    (wra' : macroWord m' ra' = [(T.L.strand (M.shore i),false)]) (wy : macroWord m' y = []) (wy' : macroWord m' y' = [])
    (yNew : y ∉ m.2.1.map Prod.fst) (y'New : y' ∉ m.2.1.map Prod.fst) (yy' : y ≠ y') :
    StemFaces T M m' (old ++ stripJ e₀ y y') (Function.update stem i ((y,y',root i,false) :: stem i)) fringe
      (fun e => if e = y then M.pair i else if e = y' then M.rotBefore i else rf e) := by
  have col := W.coloured
  set rf' : ℕ → ℕ := fun e => if e = y then M.pair i else if e = y' then M.rotBefore i else rf e with hrf'
  have off : ∀ e ∈ m.2.1.map Prod.fst, rf' e = rf e := by
    intro e he
    have e1 : e ≠ y := fun h => yNew (h ▸ he)
    have e2 : e ≠ y' := fun h => y'New (h ▸ he)
    simp [hrf', e1, e2]
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have oldIn : ∀ v ∈ old, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp =>
    W.wf.ports v (W.nodes.symm.subset (List.mem_append_right _ hv)) p hp
  refine ⟨fun hc e he hold => ?_, fun v hv p hp p' hp' => ?_, fun k hk f hf => ?_, fun k hk link hl => ?_⟩
  · rcases names' e he with h | h
    · rw [off e h]
      rw [kw e h] at hold
      exact F.darts hc e h hold
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨a, ha, hao⟩ := hold
      rcases h with rfl | rfl | rfl
      · rw [wra', List.mem_singleton] at ha
        rw [ha] at hao
        exact absurd hao (T.strand_notOld _)
      · rw [wy] at ha; exact absurd ha List.not_mem_nil
      · rw [wy'] at ha; exact absurd ha List.not_mem_nil
  · rcases List.mem_append.mp hv with hv | hv
    · rw [off _ (oldIn v hv p hp), off _ (oldIn v hv p' hp')]
      exact F.olds v hv p hp p' hp'
    · simp only [stripJ, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp only [bundleNode, List.reverse_nil, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp hp'
        rw [hp, hp']; exact ⟨0, rfl⟩
      · simp only [unbundleNode, List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp hp'
        rw [hp, hp']; exact ⟨0, rfl⟩
  · obtain ⟨a, b⟩ := F.leaves k hk f hf
    have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
    have linkIn : ∀ l ∈ f.links, l.1 ∈ leafRibbons f ∧ l.2.1 ∈ leafRibbons f := by
      intro l hl
      have h₁ : l.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      have h₂ : l.2.1 ∈ chainYs f.links := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      simp only [leafRibbons, List.mem_cons, List.mem_append]
      exact ⟨Or.inr (Or.inr (Or.inr h₁)), Or.inr (Or.inr (Or.inr h₂))⟩
    refine ⟨by rw [off _ (leafIn k hk f hf _ inputIn)]; exact a, fun l hl => ?_⟩
    rw [off _ (leafIn k hk f hf _ (linkIn l hl).1), off _ (leafIn k hk f hf _ (linkIn l hl).2)]
    exact b l hl
  · have oldLink : ∀ l ∈ stem k, rf' l.1 = rf l.1 ∧ rf' l.2.1 = rf l.2.1 := by
      intro l hl
      have h₁ : l.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      have h₂ : l.2.1 ∈ chainYs (stem k) := List.mem_flatMap.mpr ⟨l, hl, by simp⟩
      exact ⟨off _ (stem_in k hk _ (List.mem_append_right _ h₁)), off _ (stem_in k hk _ (List.mem_append_right _ h₂))⟩
    have viaOld : ∀ l ∈ stem k, ∃ w ∈ M.darts, M.rot w = k ∧
        M.SameFace (M.pair k) (rf' (if l.2.2.2 then l.2.1 else l.1)) ∧
        M.SameFace w (rf' (if l.2.2.2 then l.1 else l.2.1)) := by
      intro l hl
      obtain ⟨w, wD, rw', a, b⟩ := F.stems k hk l hl
      obtain ⟨o₁, o₂⟩ := oldLink l hl
      refine ⟨w, wD, rw', ?_, ?_⟩ <;> split_ifs <;> simp_all
    by_cases ki : k = i
    · subst ki
      rw [Function.update_self] at hl
      rcases List.mem_cons.mp hl with rfl | hl
      · obtain ⟨lt, r⟩ := col.rot_rotBefore k ((M.mem_blackDarts k).mp hk).1
        refine ⟨M.rotBefore k, List.mem_range.mpr lt, r, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hrf']; exact ⟨0, rfl⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hrf', Ne.symm yy']
          exact ⟨0, rfl⟩
      · exact viaOld link hl
    · rw [Function.update_of_ne ki] at hl
      exact viaOld link hl

end ReplayTable

end SymPlGH.Record.Direct

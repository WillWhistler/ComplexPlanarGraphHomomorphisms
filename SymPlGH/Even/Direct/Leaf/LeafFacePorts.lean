module

public import SymPlGH.Even.Direct.Leaf.LeafFaceLayers
public import SymPlGH.Even.Direct.Tag2Record

/-!
# The grouping junctions of the black leaf petal on one face

See Section 14. After the cut of a black leaf petal the ribbons are read
through `ReplayTable.tag2Face`. The white face of the petal runs through `pair d`, `rot d = pair e` and `rot e`
(`blackLeaf_whiteFace`); every ribbon read on it before the cut is read on the face of `rot e` after it, at the reading
`A₀` of `pair d`. The old nodes keep their ports on one face (`tag2_oldPorts`). The writer of the black leaf petal adds
grouping junctions whose ports lie on one face: the pass of the corner of `d`, the clearings of the hub and the sweep
read the white face, the clearing of the bare corner `ay` bundles on the face after `ay` (`tag2Prepare_ports`); the
contraction of the chain of the leaf merges the two `Y` ribbons of its strips, which lie on the white face, so the
merge keeps the ports on one face up to the faces of the merged names (`PortsOnFaces.rename_face`); the sweep
(`sweep2_portsOnFaces`), the closings (`PortsOnFaces.close2`, `PortsOnFaces.closeBare`) and the last merge stay on the
white face (`tag2Write_ports`, `tag2WriteBare_ports`, `tag2WriteHub_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The white face of a black leaf petal** (Lemma 14.9): `pair e = rot d`; `pair d`, `rot d` and
`rot e` lie on one face;
`pair d` is the dart before `e` in the rotation, `rot d` the dart before `d`, and `rot e` the dart before `ay`. -/
theorem blackLeaf_whiteFace {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (bl : M.BlackLeafAt d) :
    M.pair (M.face d) = M.rot d ∧ M.SameFace (M.pair d) (M.rot d) ∧ M.SameFace (M.pair d) (M.rot (M.face d)) ∧
      M.rotBefore (M.face d) = M.pair d ∧ M.rotBefore d = M.rot d ∧
      M.rotBefore (M.rot (M.rot (M.face d))) = M.rot (M.face d) := by
  obtain ⟨ee,elt,-,-,-,rlt,-,-,-⟩ := bl.facts col sh
  refine ⟨by rw [ee,col.pairPair _ rlt],⟨1,?_⟩,⟨2,?_⟩,col.rotBefore_eq _ _ (col.pairLt d bl.lt) rfl,
    col.rotBefore_eq _ _ rlt bl.rotRot,col.rotBefore_eq _ _ (col.rotLt _ elt) rfl⟩
  · show M.rot (M.pair (M.pair d)) = M.rot d
    rw [col.pairPair _ bl.lt]
  · show M.rot (M.pair (M.rot (M.pair (M.pair d)))) = M.rot (M.face d)
    rw [col.pairPair _ bl.lt,← ee]

section Ports

variable {M' : LiveMap} {F : ℕ → ℕ}

/-- **A renaming that moves every name within its face keeps the ports of every node on one face.** -/
theorem PortsOnFaces.rename_face {L : List MacroVertex} (h : PortsOnFaces M' F L) {σ : ℕ → ℕ}
    (hσ : ∀ x, M'.SameFace (F (σ x)) (F x) ∧ M'.SameFace (F x) (F (σ x))) :
    PortsOnFaces M' F (L.map (renameNode σ)) := by
  intro v hv p hp p' hp'
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  simp only [renameNode,List.mem_map] at hp hp'
  obtain ⟨q,hq,rfl⟩ := hp
  obtain ⟨q',hq',rfl⟩ := hp'
  exact ((hσ q.1).1.trans (h u hu q hq q' hq')).trans (hσ q'.1).2

/-- A merge of pairs of names with one face each keeps the face assignment. -/
theorem face_mergeRename_list {pairs : List (ℕ × ℕ)} (h : ∀ p ∈ pairs, F p.1 = F p.2) (x : ℕ) :
    F (mergeRename pairs x) = F x := by
  rcases mergeRename_mem pairs x with e | ⟨p,hp,e₁,e₂⟩
  · rw [e]
  · rw [e₂,← e₁]; exact h p hp

/-- The `Y` ribbons of a strip, from its outer and inner ribbons. -/
theorem onFace_ys {A : ℕ} {l : StripLink} (ho : OnFace M' F A (linkOuter l)) (hi : OnFace M' F A (linkInner l)) :
    OnFace M' F A l.1 ∧ OnFace M' F A l.2.1 := by
  unfold linkOuter at ho
  unfold linkInner at hi
  split_ifs at ho hi
  · exact ⟨hi,ho⟩
  · exact ⟨ho,hi⟩

/-- Two ribbons on the face of one dart lie on one face both ways. -/
theorem OnFace.pair {A x y : ℕ} (hx : OnFace M' F A x) (hy : OnFace M' F A y) :
    M'.SameFace (F x) (F y) ∧ M'.SameFace (F y) (F x) :=
  ⟨hx.2.trans hy.1,hy.2.trans hx.1⟩

end Ports

/-- The outgoing wire of a clearing chain of a step is a name of the step. -/
theorem chainOut_step (base K : ℕ) (os : List ℕ) :
    ∃ j, chainOut (sweepName base K 0) (clearChain base K os 0) = sweepName base K j := by
  rcases chainOut_mem_out (sweepName base K 0) (clearChain base K os 0) with e | ⟨t,ht,e⟩
  · exact ⟨0,e⟩
  · obtain ⟨j,hj,-⟩ := clearChain_wires base K os t.2.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
    exact ⟨j,e.trans hj⟩

/-! ## The sweep of the black leaf petal -/

section SweepEnd

variable {M' : LiveMap} {F : ℕ → ℕ}

/-- **The renaming of the sweep of the black leaf petal keeps the face assignment** when every swap of a slide
exchanges names on one face. -/
theorem sweepTrackName2_face (s : Bool) (base : ℕ) {c₀ : ℕ} (odd : ∀ k, F (sweepName base k 1) = c₀) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide), F U.bin = c₀ →
      ∀ x, F (sweepTrackName2 s base n k fs U V x) = F x := by
  intro n
  induction n with
  | zero => intro k fs U V _ x; simp [sweepTrackName2]
  | succ n ih =>
      intro k fs U V hU x
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepTrackName2]
      by_cases hs : f.shore = s
      · simp only [sweepTrackName2,hs,↓reduceIte]
        rw [ih (k+1) rest { U with y₁ := sweepName base k 0 } V hU,face_swap ((odd k).trans hU.symm)]
      · simp only [sweepTrackName2,hs,↓reduceIte]
        exact ih (k+2) _ U _ hU x

/-- **The wires of the two strips at the end of the sweep of the black leaf petal** lie on the face of `A`, when they
do at its start and every name of its steps does. -/
theorem sweepEnd2_onFace (s : Bool) (base : ℕ) {A : ℕ} :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide) (vIn : ℕ),
      (∀ k' j, k ≤ k' → k' < k + 2 * n → OnFace M' F A (sweepName base k' j)) →
      OnFace M' F A U.y₁ → OnFace M' F A V.y₂ →
      OnFace M' F A (sweepEnd2 s base n k fs U V vIn).1.y₁ ∧
        OnFace M' F A (sweepEnd2 s base n k fs U V vIn).2.1.y₂ := by
  intro n
  induction n with
  | zero => intro k fs U V vIn _ hU hV; exact ⟨hU,hV⟩
  | succ n ih =>
      intro k fs U V vIn new hU hV
      rcases fs with _ | ⟨f,rest⟩
      · exact ⟨hU,hV⟩
      by_cases hs : f.shore = s
      · simp only [sweepEnd2,hs,↓reduceIte]
        exact ih (k+1) rest _ V vIn (fun k' j h₁ h₂ => new k' j (by omega) (by omega)) (new k 0 le_rfl (by omega)) hV
      · simp only [sweepEnd2,hs,↓reduceIte]
        exact ih (k+2) _ U _ _ (fun k' j h₁ h₂ => new k' j (by omega) (by omega)) hU
          (new (k+1) 0 (by omega) (by omega))

end SweepEnd

/-- The sweep of the black leaf petal keeps the second wire of the strip of the hub and the first wire of the strip of
the leaf. -/
alias sweepEnd2_fixed := SymPlGH.Record.Direct.sweepEnd2_ys

/-- **Without a leaf of the other shore the sweep keeps the host ribbon read by the corner of the leaf.** -/
theorem sweepEnd2_vIn_bare (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ), (∀ f ∈ fs, f.shore = s) → (sweepEnd2 s base n k fs U V vIn).2.2 = vIn
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _, _ => rfl
  | n + 1, k, f :: rest, U, V, vIn, h => by
      simp only [sweepEnd2,h f List.mem_cons_self,↓reduceIte]
      exact sweepEnd2_vIn_bare s base n (k+1) rest _ V vIn fun g hg => h g (List.mem_cons_of_mem _ hg)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M' : LiveMap} {F : ℕ → ℕ}

/-- **The sweep of the black leaf petal keeps the ports on one face** (Lemma 14.9): every name of its steps and every
old ribbon of the interval lie on the face of one dart `A`, and the fresh names swapped by the slides share the face of
the host ribbon they are swapped with; the grafts add no grouping junction. -/
theorem sweep2_portsOnFaces (s : Bool) (base e₀ : ℕ) {A c₀ : ℕ} (odd : ∀ k, F (sweepName base k 1) = c₀) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn vIn : ℕ),
      F U.bin = c₀ →
      (∀ k' j, k ≤ k' → k' < k + 2 * n → OnFace M' F A (sweepName base k' j)) →
      (∀ f ∈ fs, f.decoder ∈ T.decoders f.shore ∧ ∀ x ∈ leafOld f, OnFace M' F A x) →
      PortsOnFaces M' F (T.nonPhys m.2.2) →
      PortsOnFaces M' F (T.nonPhys (T.sweep2 s base e₀ n k fs m U V uIn vIn).2.2) := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn vIn _ _ _ h; simpa [sweep2] using h
  | succ n ih =>
      intro k fs m U V uIn vIn hbin new leaves h
      rcases fs with _ | ⟨f,rest⟩
      · simpa [sweep2] using h
      have hf := leaves f List.mem_cons_self
      have hrest : ∀ g ∈ rest, g.decoder ∈ T.decoders g.shore ∧ ∀ x ∈ leafOld g, OnFace M' F A x :=
        fun g hg => leaves g (List.mem_cons_of_mem _ hg)
      by_cases hs : f.shore = s
      · simp only [sweep2,hs,↓reduceIte]
        refine ih (k+1) rest _ _ V uIn vIn hbin (fun k' j h₁ h₂ => new k' j (by omega) (by omega)) hrest ?_
        unfold slideAfterJ
        refine PortsOnFaces.junctionAfter T ?_ _ _ _ _ _ _ _ (new k 0 le_rfl (by omega)) (new k 3 le_rfl (by omega))
        rw [T.nonPhys_slideAfterPlane (dec := hf.1)]
        exact h.rename (face_swap ((odd k).trans hbin.symm))
      · simp only [sweep2,hs,↓reduceIte]
        have hσ : ∀ x, OnFace M' F A (sweepPassName base k rest x) := fun x =>
          new k _ le_rfl (by omega)
        have restOld : ∀ x ∈ rest.flatMap leafOld, OnFace M' F A x := by
          intro x hx
          obtain ⟨g,hg,hx⟩ := List.mem_flatMap.mp hx
          exact (hrest g hg).2 x hx
        refine ih (k+2) _ _ U _ uIn _ hbin (fun k' j h₁ h₂ => new k' j (by omega) (by omega)) ?_ ?_
        · intro g hg
          obtain ⟨g₀,hg₀,eg⟩ := shift_mem (sweepPassName base k rest) f.hostOut rest f.hostIn g hg
          rw [eg]
          refine ⟨by simpa [renameLeaf] using (hrest g₀ hg₀).1,fun x hx => ?_⟩
          have hx' : x ∈ leafOld (renameLeaf (sweepPassName base k rest) g₀) := hx
          rw [leafOld_renameLeaf] at hx'
          obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx'
          exact hσ y
        · rw [T.nonPhys_graftBefore _ _ (passedLeaf rest f (sweepName base k 3) (sweepName base k 4)
            (sweepName base k 5) vIn) _ _ _ _ _ _ _ _ _ _ hf.1]
          exact h.passOpt T _ _ _ _ _ _ _ _ _ _ _ (fun g hg => (hrest g hg).1) (new k 5 le_rfl (by omega)) restOld
            (new k 4 le_rfl (by omega)) (fun x _ => hσ x)

end ReplayTable

/-! ## The closings -/

section Close

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M' : LiveMap} {F : ℕ → ℕ}

/-- The outer and inner ribbons of one strip whose two wires lie on the face of `A`. -/
theorem onFace_oneLink {A y₁ y₂ ℓ : ℕ} (h₁ : OnFace M' F A y₁) (h₂ : OnFace M' F A y₂) :
    (∀ l ∈ [(y₁,y₂,ℓ,false)], OnFace M' F A (linkOuter l)) ∧
      ∀ l ∈ [(y₁,y₂,ℓ,false)], OnFace M' F A (linkInner l) := by
  refine ⟨fun l hl => ?_,fun l hl => ?_⟩ <;> rw [List.mem_singleton.mp hl] <;> simpa [linkOuter,linkInner]

/-- **The closing with grafts keeps the ports on one face** (Lemma 14.9): the junctions of its two clearings. -/
theorem PortsOnFaces.close2 {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (s : Bool) (U : SlideSide)
    (V : GraftSide) (uIn w base k e₀ : ℕ) {A : ℕ}
    (hV : OnFace M' F A (chainOut (sweepName base k 0) (clearChain base k V.others 0)))
    (hV₀ : OnFace M' F A (sweepName base k 0)) (hV₁ : OnFace M' F A V.y₁) (hV₂ : OnFace M' F A V.y₂)
    (hU : OnFace M' F A (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)))
    (hU₀ : OnFace M' F A (sweepName base (k+1) 0)) (hU₁ : OnFace M' F A U.y₁) (hU₂ : OnFace M' F A U.y₂) :
    PortsOnFaces M' F (T.nonPhys (T.close2 m s U V uIn w base k e₀).2.2) := by
  unfold ReplayTable.close2
  rw [T.nonPhys_deleteFace]
  exact (h.clearOpt T _ _ _ _ _ _ _ hV (onFace_oneLink hV₁ hV₂).1 hV₀ (onFace_oneLink hV₁ hV₂).2).clearOpt T
    _ _ _ _ _ _ _ hU (onFace_oneLink hU₁ hU₂).1 hU₀ (onFace_oneLink hU₁ hU₂).2

/-- **The closing without grafts keeps the ports on one face** (Lemma 14.9): the merge of the endpoint of degree two
identifies names on one face, and the junctions of the clearing of the hub. -/
theorem PortsOnFaces.closeBare {m : Macro} (h : PortsOnFaces M' F (T.nonPhys m.2.2)) (s : Bool) (U : SlideSide)
    (V : GraftSide) (uIn w base k e₀ : ℕ) {A : ℕ} (hw : F w = F uIn) (hy : F V.y₁ = F V.y₂)
    (hU : OnFace M' F A (chainOut (sweepName base k 0) (clearChain base k (U.r :: U.others) 0)))
    (hU₀ : OnFace M' F A (sweepName base k 0)) (hU₁ : OnFace M' F A U.y₁) (hU₂ : OnFace M' F A U.y₂) :
    PortsOnFaces M' F (T.nonPhys (T.closeBare m s U V uIn w base k e₀).2.2) := by
  unfold ReplayTable.closeBare
  rw [T.nonPhys_deleteLoop]
  refine PortsOnFaces.clearOpt T ?_ _ _ _ _ _ _ _ hU (onFace_oneLink hU₁ hU₂).1 hU₀ (onFace_oneLink hU₁ hU₂).2
  rw [T.nonPhys_mergeRegion _ _ _ _ (fun v hv => by
    simp only [stemRegion,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact T.physNode_copy _
    · exact T.physNode_linkNodes _ _ _ v hv
    · exact T.physNode_corner _ _ _ _)]
  refine h.rename (face_mergeRename_list fun p hp => ?_)
  simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact hw
  · exact hy

end Close

/-! ## The face assignment through the writer -/

section Faces

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M M' : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
  (bl : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) {b : ℕ} (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
  {midY : List ℕ} (D : HubDarts M legs root d midY) (rf : ℕ → ℕ)
  (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)

include W bl hub step in
/-- A ribbon on the face of a dart `c` before the cut lies on the face of the reading of `c` after it. -/
theorem tag2Face_anchor (c : ℕ) {x : ℕ}
    (h : M.SameFace c (tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) x)) :
    OnFace M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY)
      ((dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d c)) x :=
  leafRep_sameFace W.coloured W.shored bl hub step h

include W bl hub hb D in
/-- **The old ribbons of a stem keep their faces before the cut** (Theorem 14.10): the outer one on
the face after the dart,
the inner one on the face before it. -/
theorem tag2_stemSides (F : StemFaces T M m old stem fringe rf) {k : ℕ} (hk : k ∈ M.blackDarts) {l : StripLink}
    (hl : l ∈ stem k) :
    M.SameFace (M.pair k)
        (tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) (linkOuter l)) ∧
      M.SameFace (M.rotBefore k)
        (tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) (linkInner l)) :=
  F.stemSides_of W (fun hx hw => tag2Face₁_old W bl hub hb D rf hx hw) hk hl

include W bl hub hb D in
/-- **The old ribbons of a fringe leaf keep their faces before the cut** (Section 14): on the face of the mate of its
dart. -/
theorem tag2_leafSides (F : StemFaces T M m old stem fringe rf) {k : ℕ} (hk : k ∈ M.blackDarts) {f : FringeLeaf}
    (hf : f ∈ fringe k) {x : ℕ} (hx : x ∈ leafOld f) :
    M.SameFace (M.pair k) (tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) x) ∧
      tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b) x = rf x :=
  F.leafSides_of W (fun hx hw => tag2Face₁_old W bl hub hb D rf hx hw) hk hf hx

include W bl hub hb D step in
/-- **The old nodes keep their ports on one face** (Section 14): their ports carry old words below the base. -/
theorem tag2_oldPorts (F : StemFaces T M m old stem fringe rf) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    PortsOnFaces M' (T.tag2Face M m hostIn legs root stem fringe rf d b midY) (T.nonPhys m.2.2) :=
  F.oldPorts_of W (G := tag2Face₁ M hostIn legs root stem fringe d b midY (T.tag1Face₀ M m rf d b))
    (R := fun a => (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.leafRep d a))
    (fun hx hw => tag2Face₁_old W bl hub hb D rf hx hw)
    (fun h => (leafRep_sameFace W.coloured W.shored bl hub step h).1) oldNP oldPorts

end Faces

end SymPlGH.Record.Direct

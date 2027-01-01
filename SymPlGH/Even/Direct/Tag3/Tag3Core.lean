module

public import SymPlGH.Even.Direct.GatherBigonNext

/-!
# The clearing and the gather of a white bigon read only the drawing data

Theorem 14.10 and Lemma 14.23. The old nodes and the face assignment of the
data of a written state serve the proofs only: no step of the clearing or of the gather reads them to write the
drawing, the host ribbons, the COPY legs, the roots, the stems or the fringe leaves, and none reads the list `rest` of
the other old nodes for these. Data with the same drawing data (`ClearData.SameCore`) keep it through every step, and
their events, the step of the bundling, the gathered owners and the born wires agree; so the state after the clearing
and the gather and the chord it reads are functions of the drawing data of the state (`tag3GatherState_eq`,
`tag3Gathered_sameCore`, `tag3GatherPre_step`, `tag3GatherIO_eq`, `tag3GatherInterior_eq`, `tag3InteriorEvents_eq`,
`tag3Born_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **Two data with the same drawing data**: the drawing, the host ribbons, the COPY legs, the roots, the stems and the
fringe leaves agree; the old nodes and the face assignment may differ. -/
structure ClearData.SameCore (D D' : ClearData) : Prop where
  m : D.m = D'.m
  hostIn : D.hostIn = D'.hostIn
  legs : D.legs = D'.legs
  root : D.root = D'.root
  stem : D.stem = D'.stem
  fringe : D.fringe = D'.fringe

/-- A conditional of data with the same core has the same core. -/
theorem ClearData.SameCore.ite {c : Prop} [Decidable c] {A A' B B' : ClearData} (hA : A.SameCore A')
    (hB : B.SameCore B') : (if c then A else B).SameCore (if c then A' else B') := by
  split_ifs
  · exact hA
  · exact hB

/-- The data of a written state before the clearing read only the state and its drawing data. -/
theorem clearData₀_sameCore (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (old old' : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (rf rf' : ℕ → ℕ) :
    (clearData₀ s hostIn legs old root stem fringe rf).SameCore (clearData₀ s hostIn legs old' root stem fringe rf') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Ungluing keeps the core. -/
theorem unglueD_sameCore {D D' : ClearData} (h : D.SameCore D') (v : MacroVertex) (rest rest' : List MacroVertex)
    (vb J : Expr) (κ ω x y r f : ℕ) :
    (unglueD D v rest vb J κ ω x y r f).SameCore (unglueD D' v rest' vb J κ ω x y r f) :=
  ⟨by simp only [unglueD, h.m], h.hostIn, h.legs, h.root, h.stem, h.fringe⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## The steps of the clearing and of the gather -/

/-- The exit keeps the core. -/
theorem exitD_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i : ℕ) (pre : List StripLink)
    (y₁ y₂ ω r x r'' : ℕ) :
    (T.exitD M D i pre y₁ y₂ ω r x r'').SameCore (T.exitD M D' i pre y₁ y₂ ω r x r'') :=
  ⟨by simp only [exitD, h.m, h.root], h.hostIn, h.legs, h.root, by simp only [exitD, h.stem], h.fringe⟩

/-- Rotating keeps the core. -/
theorem rotateD_sameCore {D D' : ClearData} (h : D.SameCore D') (v : ℕ) {l l' : List ℕ} (hl : l = l') :
    (T.rotateD D v l).SameCore (T.rotateD D' v l') := by
  subst hl
  exact ⟨by simp only [rotateD, h.m, h.legs], h.hostIn, by simp only [rotateD, h.legs], h.root, h.stem, h.fringe⟩

/-- The clearing pass keeps the core. -/
theorem clearPassD_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i b kk e₀ : ℕ) :
    (T.clearPassD M D i b kk e₀).SameCore (T.clearPassD M D' i b kk e₀) := by
  unfold clearPassD
  rw [h.fringe]
  split_ifs
  · exact h
  · exact ⟨by simp only [h.m, h.hostIn], by simp only [h.hostIn], by simp only [h.legs], by simp only [h.root],
      by simp only [h.stem], by simp only [h.hostIn]⟩

/-- Clearing a root keeps the core. -/
theorem clearRootD_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i : ℕ) (ds : List ℕ)
    (b kk e₀ : ℕ) : (T.clearRootD M D i ds b kk e₀).SameCore (T.clearRootD M D' i ds b kk e₀) := by
  unfold clearRootD
  rw [h.stem]
  split_ifs
  · exact h
  · exact ⟨by simp only [h.m, h.root], h.hostIn, by simp only [h.legs, h.root], by simp only [h.root],
      by simp only [h.root], h.fringe⟩

/-- Inserting a root keeps the core. -/
theorem insertRootD_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i : ℕ) {o o' : List ℕ}
    (ho : o = o') (b kk e₀ : ℕ) : (T.insertRootD M D i o b kk e₀).SameCore (T.insertRootD M D' i o' b kk e₀) := by
  subst ho
  exact ⟨by simp only [insertRootD, h.m, h.root], h.hostIn, by simp only [insertRootD, h.legs],
    by simp only [insertRootD, h.root], by simp only [insertRootD, h.root, h.stem], h.fringe⟩

/-- Bundling a root keeps the core. -/
theorem bundleRootD_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i b kk e₀ : ℕ) :
    (T.bundleRootD M D i b kk e₀).SameCore (T.bundleRootD M D' i b kk e₀) :=
  ⟨by simp only [bundleRootD, h.m, h.root, h.stem], h.hostIn, h.legs, h.root, by simp only [bundleRootD, h.stem],
    h.fringe⟩

/-- Bundling a corner keeps the core. -/
theorem bundleCornerD_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i b kk e₀ : ℕ) :
    (T.bundleCornerD M D i b kk e₀).SameCore (T.bundleCornerD M D' i b kk e₀) :=
  ⟨by simp only [bundleCornerD, h.m, h.root, h.stem], h.hostIn, h.legs, h.root,
    by simp only [bundleCornerD, h.stem], h.fringe⟩

/-- Reading the COPY node of the vertex of `i` from `i`, the darts `ds` after it. -/
theorem rotateRoot_sameCore {D D' : ClearData} (h : D.SameCore D') (M : LiveMap) (i : ℕ) (ds : List ℕ) :
    (T.rotateD D (M.vertex i) ((i :: ds).map D.root)).SameCore (T.rotateD D' (M.vertex i) ((i :: ds).map D'.root)) :=
  T.rotateD_sameCore h _ (by rw [h.root])

/-- A strip on the empty word at the root of `i`, the COPY node read from the root. -/
theorem rotateInsert_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i b kk e₀ : ℕ) :
    (T.insertRootD M (T.rotateD D (M.vertex i) (rotateAt (D.root i) (D.legs (M.vertex i)))) i
      (rotateAt (D.root i) (D.legs (M.vertex i))).tail b kk e₀).SameCore
    (T.insertRootD M (T.rotateD D' (M.vertex i) (rotateAt (D'.root i) (D'.legs (M.vertex i)))) i
      (rotateAt (D'.root i) (D'.legs (M.vertex i))).tail b kk e₀) :=
  T.insertRootD_sameCore M (T.rotateD_sameCore h _ (by rw [h.root, h.legs])) i (by rw [h.root, h.legs]) b kk e₀

/-- **The clearing of a white bigon up to the bundling of `pD` reads only the drawing data** (Theorem 14.10). -/
theorem tag3ClearP_sameCore (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀') (d b e₀ : ℕ)
    (dsx dsy : List ℕ) : (T.tag3ClearP M D₀ d b e₀ dsx dsy).SameCore (T.tag3ClearP M D₀' d b e₀ dsx dsy) := by
  have h₄ := T.clearRootD_sameCore M (T.rotateRoot_sameCore (T.clearRootD_sameCore M (T.rotateRoot_sameCore
    (T.clearPassD_sameCore M (T.clearPassD_sameCore M h (M.bigonP d) b 0 e₀) (M.bigonQ d) b 1 e₀) M
      (M.face (M.bigonQ d)) dsx) (M.face (M.bigonQ d)) dsx b 2 e₀) M (M.face (M.bigonP d)) dsy)
    (M.face (M.bigonP d)) dsy b 3 e₀
  unfold tag3ClearP
  dsimp only
  rw [← h₄.stem]
  exact ClearData.SameCore.ite (T.bundleRootD_sameCore M (T.rotateInsert_sameCore M h₄ (M.bigonP d) b 4 e₀)
    (M.bigonP d) b 5 e₀) (T.bundleRootD_sameCore M h₄ (M.bigonP d) b 5 e₀)

/-- **The clearing of a white bigon reads only the drawing data** (Theorem 14.10). -/
theorem tag3ClearD_sameCore (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀') (d b e₀ : ℕ)
    (dsx dsy : List ℕ) : (T.tag3ClearD M D₀ d b e₀ dsx dsy).SameCore (T.tag3ClearD M D₀' d b e₀ dsx dsy) := by
  have h₅ := T.tag3ClearP_sameCore M h d b e₀ dsx dsy
  unfold tag3ClearD
  dsimp only
  rw [← h₅.stem]
  exact ClearData.SameCore.ite (T.rotateInsert_sameCore M h₅ (M.bigonQ d) b 6 e₀)
    (T.bundleCornerD_sameCore M h₅ (M.bigonQ d) b 7 e₀)

/-- The cleared writes depend only on the core. -/
theorem tag3ClearW_eq (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀') (d b e₀ : ℕ) (dsx dsy : List ℕ) :
    T.tag3ClearW M D₀ d b e₀ dsx dsy = T.tag3ClearW M D₀' d b e₀ dsx dsy := by
  unfold tag3ClearW
  rw [(T.tag3ClearP_sameCore M h d b e₀ dsx dsy).stem]

/-- The pass events depend only on the core. -/
theorem passEventsD_eq {D D' : ClearData} (h : D.SameCore D') (i b kk : ℕ) :
    passEventsD D i b kk = passEventsD D' i b kk := by
  unfold passEventsD
  rw [h.fringe, h.m]

/-- The bundle events depend only on the core. -/
theorem tag3BundleEventsP_eq (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i b e₀ : ℕ) :
    T.tag3BundleEventsP M D i b e₀ = T.tag3BundleEventsP M D' i b e₀ := by
  have hi := T.rotateInsert_sameCore M h i b 4 e₀
  unfold tag3BundleEventsP
  rw [h.stem, hi.m, hi.stem, h.m]

/-- **The events of the clearing read only the drawing data** (for Lemma 14.13). -/
theorem tag3ClearEvents_eq (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀') (d b e₀ : ℕ)
    (dsx dsy : List ℕ) : T.tag3ClearEvents M D₀ d b e₀ dsx dsy = T.tag3ClearEvents M D₀' d b e₀ dsx dsy := by
  have h₁ := T.clearPassD_sameCore M h (M.bigonP d) b 0 e₀
  have h₂ := T.clearPassD_sameCore M h₁ (M.bigonQ d) b 1 e₀
  have h₂r := T.rotateRoot_sameCore h₂ M (M.face (M.bigonQ d)) dsx
  have h₃ := T.clearRootD_sameCore M h₂r (M.face (M.bigonQ d)) dsx b 2 e₀
  have h₃r := T.rotateRoot_sameCore h₃ M (M.face (M.bigonP d)) dsy
  have h₄ := T.clearRootD_sameCore M h₃r (M.face (M.bigonP d)) dsy b 3 e₀
  unfold tag3ClearEvents tag3ClearEventsP tag3BundleEventsQ
  dsimp only
  rw [passEventsD_eq h, passEventsD_eq h₁, h₂r.m, h₂r.root, h₂r.stem, h₃r.m, h₃r.root, h₃r.stem,
    T.tag3BundleEventsP_eq M h₄, (T.tag3ClearP_sameCore M h d b e₀ dsx dsy).stem,
    (T.tag3ClearP_sameCore M h d b e₀ dsx dsy).m, (T.tag3ClearP_sameCore M h d b e₀ dsx dsy).root]

/-! ## The gather -/

namespace FoldedExtraction

variable {T} (X : T.FoldedExtraction)

/-- Fusion keeps the core. -/
theorem fuseD_sameCore {D D' : ClearData} (h : D.SameCore D') (O rest rest' : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : (X.fuseD D O rest IO Bd).SameCore (X.fuseD D' O rest' IO Bd) :=
  ⟨by simp only [fuseD, h.m], h.hostIn, h.legs, h.root, h.stem, h.fringe⟩

/-- The owner after the fusion depends only on the core. -/
theorem ownerAfter_eq {D D' : ClearData} (h : D.SameCore D') (b kk : ℕ) (O rest rest' : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) : X.ownerAfter D b kk O rest IO Bd = X.ownerAfter D' b kk O rest' IO Bd := by
  unfold ownerAfter
  rw [(X.fuseD_sameCore h O rest rest' IO Bd).m, h.m]

/-- **The gather of a fused disk reads only the drawing data** (for Lemma 14.13). -/
theorem ownerGatherD_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b kk : ℕ)
    (O rest rest' : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    (X.ownerGatherD M D d b kk O rest IO Bd).1.SameCore (X.ownerGatherD M D' d b kk O rest' IO Bd).1 ∧
      (X.ownerGatherD M D d b kk O rest IO Bd).2 = (X.ownerGatherD M D' d b kk O rest' IO Bd).2 := by
  unfold ownerGatherD
  rw [← h.m, ← h.stem]
  rcases hfa : (X.fusedNode D.m O IO Bd).2.fa with _ | ω
  · exact ⟨X.fuseD_sameCore h O rest rest' IO Bd, rfl⟩
  · exact ⟨T.exitD_sameCore M (unglueD_sameCore (X.fuseD_sameCore h O rest rest' IO Bd) _ rest rest' _ _ _ _ _ _ _ _)
      _ _ _ _ _ _ _ _, rfl⟩

/-- **The gather of an interior on two disks reads only the drawing data.** -/
theorem chordGatherTwo_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b u w : ℕ)
    (Ou Ow rest rest' : List MacroVertex) (IOu IOw : List ℕ) :
    (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).1.SameCore (X.chordGatherTwo M D' d b u w Ou Ow rest' IOu IOw).1 ∧
      (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).2.1 = (X.chordGatherTwo M D' d b u w Ou Ow rest' IOu IOw).2.1 ∧
      (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).2.2 =
        (X.chordGatherTwo M D' d b u w Ou Ow rest' IOu IOw).2.2 := by
  obtain ⟨hw, kw⟩ := X.ownerGatherD_sameCore M h d b 8 Ow (Ou ++ rest) (Ou ++ rest') IOw [(w, true)]
  obtain ⟨hu, ku⟩ := X.ownerGatherD_sameCore M hw d b (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).2 Ou
    (X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w, true)]) (X.ownerRest D' b 8 Ow (Ou ++ rest') rest' IOw [(w, true)])
    IOu [(u, false)]
  unfold chordGatherTwo
  dsimp only
  rw [← kw]
  refine ⟨hu, ku, ?_⟩
  rw [X.ownerAfter_eq h b 8 Ow (Ou ++ rest) (Ou ++ rest') IOw [(w, true)],
    X.ownerAfter_eq hw b _ Ou (X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w, true)])
      (X.ownerRest D' b 8 Ow (Ou ++ rest') rest' IOw [(w, true)]) IOu [(u, false)]]

/-- **The gather of the interior of a chord reads only the drawing data.** -/
theorem chordGatherPre_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b u w : ℕ)
    (O rest rest' : List MacroVertex) (IO : List ℕ) :
    (X.chordGatherPre M D d b u w O rest IO).1.SameCore (X.chordGatherPre M D' d b u w O rest' IO).1 ∧
      (X.chordGatherPre M D d b u w O rest IO).2.1 = (X.chordGatherPre M D' d b u w O rest' IO).2.1 ∧
      (X.chordGatherPre M D d b u w O rest IO).2.2 = (X.chordGatherPre M D' d b u w O rest' IO).2.2 := by
  unfold chordGatherPre
  split_ifs
  · obtain ⟨h₁, k₁⟩ := X.ownerGatherD_sameCore M h d b 8 O rest rest' IO [(u, false), (w, true)]
    exact ⟨h₁, k₁, by rw [X.ownerAfter_eq h b 8 O rest rest' IO [(u, false), (w, true)]]⟩
  · exact X.chordGatherTwo_sameCore M h d b u w _ _ rest rest' _ _

/-- **The scale of the gather of the interior of a chord reads only the drawing data.** -/
theorem chordGatherScale_eq (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b u w : ℕ)
    (O rest rest' : List MacroVertex) (IO : List ℕ) :
    X.chordGatherScale M D d b u w O rest IO = X.chordGatherScale M D' d b u w O rest' IO := by
  unfold chordGatherScale
  split_ifs
  · rw [h.m]
  · rw [h.m, (X.ownerGatherD_sameCore M h d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (linkedPart O u ++ rest')
      (unlinkedNames IO O u) [(w, true)]).1.m]

/-- The born ribbons of the owner depend only on the core. -/
theorem ownerBorn_eq {D D' : ClearData} (h : D.SameCore D') (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : X.ownerBorn D b kk O IO Bd = X.ownerBorn D' b kk O IO Bd := by
  unfold ownerBorn
  rw [h.m]

/-- **The born wires of the gather of an interior on two disks read only the drawing data.** -/
theorem chordBornTwo_eq (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b u w : ℕ)
    (Ou Ow rest rest' : List MacroVertex) (IOu IOw : List ℕ) :
    X.chordBornTwo M D d b u w Ou Ow rest IOu IOw = X.chordBornTwo M D' d b u w Ou Ow rest' IOu IOw := by
  obtain ⟨hw, kw⟩ := X.ownerGatherD_sameCore M h d b 8 Ow (Ou ++ rest) (Ou ++ rest') IOw [(w, true)]
  unfold chordBornTwo
  rw [X.ownerBorn_eq h b 8 Ow IOw [(w, true)], X.ownerBorn_eq hw, kw]

/-- **The born wires of the gather of the interior of a chord read only the drawing data.** -/
theorem chordBorn_eq (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b u w : ℕ)
    (O rest rest' : List MacroVertex) (IO : List ℕ) :
    X.chordBorn M D d b u w O rest IO = X.chordBorn M D' d b u w O rest' IO := by
  unfold chordBorn
  rw [X.ownerBorn_eq h b 8 O IO [(u, false), (w, true)], X.chordBornTwo_eq M h d b u w _ _ rest rest' _ _]

/-- The owner events depend only on the core. -/
theorem ownerEvents_eq {D D' : ClearData} (h : D.SameCore D') (b kk : ℕ) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) : X.ownerEvents D b kk O IO Bd = X.ownerEvents D' b kk O IO Bd := by
  unfold ownerEvents
  rw [h.m]

/-- **The events of the gather of an interior on two disks read only the drawing data.** -/
theorem chordEventsTwo_eq (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b u w : ℕ)
    (Ou Ow rest rest' : List MacroVertex) (IOu IOw : List ℕ) :
    X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw = X.chordEventsTwo M D' d b u w Ou Ow rest' IOu IOw := by
  obtain ⟨hw, kw⟩ := X.ownerGatherD_sameCore M h d b 8 Ow (Ou ++ rest) (Ou ++ rest') IOw [(w, true)]
  unfold chordEventsTwo
  rw [X.ownerEvents_eq h b 8 Ow IOw [(w, true)], X.ownerEvents_eq hw, kw]

/-- **The events of the gather of the interior of a chord read only the drawing data.** -/
theorem chordEvents_eq (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (d b u w : ℕ)
    (O rest rest' : List MacroVertex) (IO : List ℕ) :
    X.chordEvents M D d b u w O rest IO = X.chordEvents M D' d b u w O rest' IO := by
  unfold chordEvents
  rw [X.ownerEvents_eq h b 8 O IO [(u, false), (w, true)], X.chordEventsTwo_eq M h d b u w _ _ rest rest' _ _]

end FoldedExtraction

/-! ## The clearing and the gather of a white bigon -/

/-- The cleared data of tag 3 keep the core. -/
theorem tag3ClearedD_sameCore (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀') (d b e₀ : ℕ) :
    (T.tag3ClearedD M D₀ d b e₀).SameCore (T.tag3ClearedD M D₀' d b e₀) :=
  T.tag3ClearD_sameCore M h d b e₀ _ _

/-- The cleared writes of tag 3 depend only on the core. -/
theorem tag3ClearedW_eq (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀') (d b e₀ : ℕ) :
    T.tag3ClearedW M D₀ d b e₀ = T.tag3ClearedW M D₀' d b e₀ :=
  T.tag3ClearW_eq M h d b e₀ _ _

/-- The interior of tag 3 depends only on the core. -/
theorem tag3Interior_eq (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀') (d b e₀ : ℕ) :
    T.tag3Interior M D₀ d b e₀ = T.tag3Interior M D₀' d b e₀ := by
  unfold tag3Interior
  rw [(T.tag3ClearedD_sameCore M h d b e₀).m, T.tag3ClearedW_eq M h d b e₀]

/-- The preparation of the gather keeps the core and its step. -/
theorem tag3GatherPre_sameCore (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    (T.tag3GatherPre X M D₀ d b e₀ rest).1.SameCore (T.tag3GatherPre X M D₀' d b e₀ rest').1 ∧
      (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 = (T.tag3GatherPre X M D₀' d b e₀ rest').2.1 ∧
      (T.tag3GatherPre X M D₀ d b e₀ rest).2.2 = (T.tag3GatherPre X M D₀' d b e₀ rest').2.2 := by
  unfold tag3GatherPre
  rw [T.tag3Interior_eq M h d b e₀, T.tag3ClearedW_eq M h d b e₀]
  exact X.chordGatherPre_sameCore M (T.tag3ClearedD_sameCore M h d b e₀) d b _ _ _ rest rest' _

/-- The step of the preparation of the gather depends only on the core. -/
theorem tag3GatherPre_step (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 = (T.tag3GatherPre X M D₀' d b e₀ rest').2.1 :=
  (T.tag3GatherPre_sameCore X M h d b e₀ rest rest').2.1

/-- **The scale of the gather of a white bigon reads only the drawing data**, whatever the other old nodes. -/
theorem tag3GatherScale_eq (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    T.tag3GatherScale X M D₀ d b e₀ rest = T.tag3GatherScale X M D₀' d b e₀ rest' := by
  unfold tag3GatherScale
  rw [T.tag3Interior_eq M h d b e₀, T.tag3ClearedW_eq M h d b e₀]
  exact X.chordGatherScale_eq M (T.tag3ClearedD_sameCore M h d b e₀) d b _ _ _ rest rest' _

/-- The gathered data of tag 3 keep the core. -/
theorem tag3Gathered_sameCore (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    (T.tag3Gathered X M D₀ d b e₀ rest).SameCore (T.tag3Gathered X M D₀' d b e₀ rest') := by
  obtain ⟨h₁, k₁, -⟩ := T.tag3GatherPre_sameCore X M h d b e₀ rest rest'
  unfold tag3Gathered
  rw [k₁]
  exact T.bundleCornerD_sameCore M h₁ _ b _ e₀

/-- The interior events of tag 3 depend only on the core. -/
theorem tag3InteriorEvents_eq (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    T.tag3InteriorEvents X M D₀ d b e₀ rest = T.tag3InteriorEvents X M D₀' d b e₀ rest' := by
  unfold tag3InteriorEvents
  rw [T.tag3Interior_eq M h d b e₀, T.tag3ClearedW_eq M h d b e₀]
  exact X.chordEvents_eq M (T.tag3ClearedD_sameCore M h d b e₀) d b _ _ _ rest rest' _

/-- The gather events of tag 3 depend only on the core. -/
theorem tag3GatherEvents_eq (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    T.tag3GatherEvents X M D₀ d b e₀ rest = T.tag3GatherEvents X M D₀' d b e₀ rest' := by
  obtain ⟨h₁, k₁, -⟩ := T.tag3GatherPre_sameCore X M h d b e₀ rest rest'
  unfold tag3GatherEvents
  rw [T.tag3ClearEvents_eq M h, T.tag3InteriorEvents_eq X M h d b e₀ rest rest', h₁.m, h₁.root, h₁.stem, k₁]

/-- The gather ribbons of tag 3 depend only on the core. -/
theorem tag3GatherIO_eq (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    T.tag3GatherIO X M D₀ d b e₀ rest = T.tag3GatherIO X M D₀' d b e₀ rest' := by
  unfold tag3GatherIO
  rw [(T.tag3GatherPre_sameCore X M h d b e₀ rest rest').1.stem]

/-- The gather interior of tag 3 depends only on the core. -/
theorem tag3GatherInterior_eq (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    T.tag3GatherInterior X M D₀ d b e₀ rest = T.tag3GatherInterior X M D₀' d b e₀ rest' := by
  obtain ⟨h₁, k₁, o₁⟩ := T.tag3GatherPre_sameCore X M h d b e₀ rest rest'
  unfold tag3GatherInterior gatherJunction
  rw [o₁, k₁, h₁.m, h₁.root, h₁.stem]

/-- The born ribbons of tag 3 depend only on the core. -/
theorem tag3Born_eq (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d b e₀ : ℕ) (rest rest' : List MacroVertex) :
    T.tag3Born X M D₀ d b e₀ rest = T.tag3Born X M D₀' d b e₀ rest' := by
  unfold tag3Born
  rw [T.tag3Interior_eq M h d b e₀, T.tag3ClearedW_eq M h d b e₀]
  exact X.chordBorn_eq M (T.tag3ClearedD_sameCore M h d b e₀) d b _ _ _ rest rest' _

/-- The gather state of tag 3 depends only on the core. -/
theorem tag3GatherState_eq (X : T.FoldedExtraction) (M : LiveMap) {D₀ D₀' : ClearData} (h : D₀.SameCore D₀')
    (d : ℕ) (rest rest' : List MacroVertex) (s : MacroState) :
    T.tag3GatherState X M D₀ d rest s = T.tag3GatherState X M D₀' d rest' s := by
  unfold tag3GatherState
  rw [(T.tag3Gathered_sameCore X M h d _ _ rest rest').m, T.tag3GatherEvents_eq X M h d _ _ rest rest',
    T.tag3Born_eq X M h d _ _ rest rest']

end ReplayTable

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearLeafRuns
public import SymPlGH.Even.Direct.Tag3.Tag3Clear

@[expose] public section

attribute [local simp] Function.swap

/-!
# The leaf-labelled run of the clearing of a white bigon

See Lemma 14.7, Theorem 14.10 and Lemma 14.23. The facts of the steps of the clearing come with the
leaf-labelled run of their events from
the data before the clearing, nothing being prescribed on the slots of the steps (`ReplayTable.LeafStepFacts`). Every
step of the clearing carries both: the corner pass, the reading of a COPY node from another leg, the clearing through
a COPY node, the strip on the empty word at a root and the bundlings from the root and from the corner
(`ReplayTable.LeafStepFacts.pass`, `.rotate`, `.clearRoot`, `.insertRoot`, `.bundleRoot`, `.bundleCorner`); so do the
eight steps of the clearing of a white bigon to two strips (`ReplayTable.tag3ClearD_leafFacts`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The facts of the steps of the clearing with their leaf-labelled run** (Theorem 14.10 and Lemmas 14.23 and 14.34):
the facts
of the steps before `kk` from the data `D₀`, and the leaf-labelled run of their events from the drawing of `D₀`,
nothing being prescribed on the slots of the steps. -/
def LeafStepFacts (ws : WordProgram) (M : LiveMap) (D₀ D : ClearData) (b kk e₀ : ℕ) (E : List WiringEvent) :
    Prop :=
  T.StepFacts ws M D₀ D b kk e₀ E ∧
    LeafRun T.oldLetters (SweepFrom b 0) (SweepFrom b kk) (fun _ => []) D₀.m D.m E

variable {T}

/-- The facts before the first step. -/
theorem LeafStepFacts.start {M : LiveMap} {D₀ : ClearData} (hW : D₀.Written T M) (hF : D₀.Faces T M)
    {ws : WordProgram} {b e₀ : ℕ} (slots : SlotsBelow b 0 D₀.m) (empty : D₀.m.1.word e₀ = [])
    (helen : e₀ < D₀.m.1.length) (pre : ∃ more, D₀.m.1 = ws ++ more) : T.LeafStepFacts ws M D₀ D₀ b 0 e₀ [] :=
  ⟨StepFacts.start T hW hF slots empty helen pre, LeafRun.refl _ _ _⟩

/-- The facts after the steps before `kk` hold after the steps before any later step. -/
theorem LeafStepFacts.mono {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.LeafStepFacts ws M D₀ D b kk e₀ E) {kk' : ℕ} (le : kk ≤ kk') :
    T.LeafStepFacts ws M D₀ D b kk' e₀ E :=
  ⟨StepFacts.mono T S.1 le, S.2.weaken (fun _ hx => hx) fun _ hx => sweepFrom_mono le hx⟩

/-- **A corner pass carries the facts and the run** to the next step; the corner has no fringe leaf after it. -/
theorem LeafStepFacts.pass {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.LeafStepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts) :
    T.LeafStepFacts ws M D₀ (T.clearPassD M D i b kk e₀) b (kk + 1) e₀ (E ++ passEventsD D i b kk) ∧
      (T.clearPassD M D i b kk e₀).fringe i = [] := by
  obtain ⟨S', fr⟩ := StepFacts.pass T S.1 hi
  exact ⟨⟨S', S.2.trans (T.clearPassD_leafRun M D S.1.written hi b kk e₀ S.1.slots S.1.empty S.1.helen ws
    S.1.pre)⟩, fr⟩

/-- **Reading a COPY node from another leg carries the facts and the run.** -/
theorem LeafStepFacts.rotate {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.LeafStepFacts ws M D₀ D b kk e₀ E) {v : ℕ} (hv : v ∈ M.vertexReps)
    (l' : List ℕ) (rot : (D.legs v).IsRotated l') : T.LeafStepFacts ws M D₀ (T.rotateD D v l') b kk e₀ E :=
  ⟨StepFacts.rotate T S.1 hv l' rot,
    (S.2.trans (T.rotateD_leafRun M D S.1.written hv l' rot ws e₀ b kk)).congrE (List.append_nil E)⟩

/-- **A clearing through a COPY node carries the facts and the run** to the next step; the cleared stem is bare. -/
theorem LeafStepFacts.clearRoot {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.LeafStepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ds : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: ds.map D.root)
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (dsne : ds ≠ [])
    (adj : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), i :: ds = pre ++ a :: c :: post → M.rot (M.rot a) = c)
    (last : ∀ z, ds.getLast? = some z → M.rot (M.rot z) = i) :
    T.LeafStepFacts ws M D₀ (T.clearRootD M D i ds b kk e₀) b (kk + 1) e₀
        (E ++ clearStepEvents D.m b kk (ds.map D.root) (D.stem i)) ∧
      (T.clearRootD M D i ds b kk e₀).stem i = [] := by
  obtain ⟨S', bare⟩ := StepFacts.clearRoot T S.1 hi ds hl hds dsne adj last
  exact ⟨⟨S', S.2.trans (T.clearRootD_leafRun M D S.1.written hi ds hl hds dsne b kk e₀ S.1.slots S.1.empty
    S.1.helen ws S.1.pre)⟩, bare⟩

/-- **A strip on the empty word at a root carries the facts and the run** to the next step. -/
theorem LeafStepFacts.insertRoot {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.LeafStepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts)
    (others : List ℕ) (hl : D.legs (M.vertex i) = D.root i :: others) :
    T.LeafStepFacts ws M D₀ (T.insertRootD M D i others b kk e₀) b (kk + 1) e₀ E ∧
      (T.insertRootD M D i others b kk e₀).stem i =
        (sweepName b kk 1, sweepName b kk 2, D.root i, false) :: D.stem i := by
  obtain ⟨S', st⟩ := StepFacts.insertRoot T S.1 hi others hl
  exact ⟨⟨S', (S.2.trans (T.insertRootD_leafRun M D S.1.written hi others hl b kk e₀ S.1.slots S.1.empty
    S.1.helen ws)).congrE (List.append_nil E)⟩, st⟩

/-- **A bundling from the root carries the facts and the run** to the next step. -/
theorem LeafStepFacts.bundleRoot {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.LeafStepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) :
    T.LeafStepFacts ws M D₀ (T.bundleRootD M D i b kk e₀) b (kk + 1) e₀ (E ++ bundleEventsD D.m (D.stem i) b kk) ∧
      (T.bundleRootD M D i b kk e₀).stem i = [(sweepName b kk 3, sweepName b kk 4, legName (M.name i), true)] := by
  obtain ⟨S', st⟩ := StepFacts.bundleRoot T S.1 hi ne
  exact ⟨⟨S', S.2.trans (T.bundleRootD_leafRun M D S.1.written hi ne b kk e₀ S.1.slots S.1.empty S.1.helen ws
    S.1.pre)⟩, st⟩

/-- **A bundling from the corner carries the facts and the run** to the next step. -/
theorem LeafStepFacts.bundleCorner {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.LeafStepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) :
    T.LeafStepFacts ws M D₀ (T.bundleCornerD M D i b kk e₀) b (kk + 1) e₀
        (E ++ bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk) ∧
      (T.bundleCornerD M D i b kk e₀).stem i = [(sweepName b kk 3, sweepName b kk 4, legName (M.name i), false)] := by
  obtain ⟨S', st⟩ := StepFacts.bundleCorner T S.1 hi ne
  exact ⟨⟨S', S.2.trans (T.bundleCornerD_leafRun M D S.1.written hi ne b kk e₀ S.1.slots S.1.empty S.1.helen ws
    S.1.pre)⟩, st⟩

variable (T)

/-- **The clearing of a white bigon to two strips carries the leaf-labelled run** (Lemma 14.7,
Theorem 14.10 and Lemmas 14.23 and 14.34): its eight steps, by the steps of `tag3ClearD`, the passes
of the deleted corners, the clearings
at the
roots of the surviving corners and the bundlings of the stems of the deleted corners. -/
theorem tag3ClearD_leafFacts (M : LiveMap) (D₀ : ClearData) (hW : D₀.Written T M) (hF : D₀.Faces T M) {d : ℕ}
    (bg : M.WhiteBigonAt d) (b e₀ : ℕ) (slots : SlotsBelow b 0 D₀.m) (empty : D₀.m.1.word e₀ = [])
    (helen : e₀ < D₀.m.1.length) (ws : WordProgram) (pre : ∃ more, D₀.m.1 = ws ++ more) (dsx bsx : List ℕ)
    (hx : D₀.legs (M.vertex (M.face (M.bigonQ d))) = bsx.map D₀.root)
    (rx : bsx.IsRotated (M.face (M.bigonQ d) :: dsx))
    (hdsx : (M.face (M.bigonQ d) :: dsx).Perm
      (M.blackDarts.filter fun k => M.vertex k = M.vertex (M.face (M.bigonQ d))))
    (adjx : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), M.face (M.bigonQ d) :: dsx = pre ++ a :: c :: post →
      M.rot (M.rot a) = c)
    (lastx : ∀ z, dsx.getLast? = some z → M.rot (M.rot z) = M.face (M.bigonQ d))
    (dsy bsy : List ℕ) (hy : D₀.legs (M.vertex (M.face (M.bigonP d))) = bsy.map D₀.root)
    (ry : bsy.IsRotated (M.face (M.bigonP d) :: dsy))
    (hdsy : (M.face (M.bigonP d) :: dsy).Perm
      (M.blackDarts.filter fun k => M.vertex k = M.vertex (M.face (M.bigonP d))))
    (adjy : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), M.face (M.bigonP d) :: dsy = pre ++ a :: c :: post →
      M.rot (M.rot a) = c)
    (lasty : ∀ z, dsy.getLast? = some z → M.rot (M.rot z) = M.face (M.bigonP d)) :
    T.LeafStepFacts ws M D₀ (T.tag3ClearD M D₀ d b e₀ dsx dsy) b 8 e₀ (T.tag3ClearEvents M D₀ d b e₀ dsx dsy) := by
  have col := hW.coloured
  have sh := hW.shored
  obtain ⟨⟨pDB, qDB, qSB, pSB⟩, -, nd4, ⟨vxP, vyQ, vxy⟩⟩ := bg.byShore col sh
  set pD := M.bigonP d with hpD
  set qD := M.bigonQ d with hqD
  set pS := M.face qD with hpS
  set qS := M.face pD with hqS
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at nd4
  obtain ⟨⟨-, -, ppS⟩, ⟨qqS, -⟩, -⟩ := nd4
  have S₀ := LeafStepFacts.start hW hF slots empty helen pre
  -- steps 0 and 1: the passes of `pD` and `qD`
  set D₁ := T.clearPassD M D₀ pD b 0 e₀ with hD₁
  obtain ⟨S₁, -⟩ := S₀.pass pDB
  rw [List.nil_append] at S₁
  set D₂ := T.clearPassD M D₁ qD b 1 e₀ with hD₂
  obtain ⟨S₂, -⟩ := S₁.pass qDB
  have legs₂x : D₂.legs (M.vertex pS) = bsx.map D₂.root := T.clearPassD_legs M D₁ qD b 1 e₀ _ bsx
    (T.clearPassD_legs M D₀ pD b 0 e₀ _ bsx hx)
  have legs₂y : D₂.legs (M.vertex qS) = bsy.map D₂.root := T.clearPassD_legs M D₁ qD b 1 e₀ _ bsy
    (T.clearPassD_legs M D₀ pD b 0 e₀ _ bsy hy)
  -- step 2: the clearing of `pS` at `x`
  have xRep : M.vertex pS ∈ M.vertexReps := col.vertex_mem_reps pS ((M.mem_blackDarts _).mp pSB).1
  have yRep : M.vertex qS ∈ M.vertexReps := col.vertex_mem_reps qS ((M.mem_blackDarts _).mp qSB).1
  set D₂r := T.rotateD D₂ (M.vertex pS) ((pS :: dsx).map D₂.root) with hD₂r
  have S₂r := S₂.rotate xRep ((pS :: dsx).map D₂.root) (by rw [legs₂x]; exact rx.map _)
  have pDdsx : pD ∈ dsx := by
    have := hdsx.symm.subset (List.mem_filter.mpr ⟨pDB, by simp [vxP]⟩)
    rcases List.mem_cons.mp this with h | h
    · exact absurd h ppS
    · exact h
  have dsxne : dsx ≠ [] := List.ne_nil_of_mem pDdsx
  have hl₂ : D₂r.legs (M.vertex pS) = D₂r.root pS :: dsx.map D₂r.root := by
    simp [hD₂r, rotateD]
  set D₃ := T.clearRootD M D₂r pS dsx b 2 e₀ with hD₃
  obtain ⟨S₃, -⟩ := S₂r.clearRoot pSB dsx hl₂ hdsx dsxne adjx lastx
  have offX : ∀ k ∈ M.blackDarts, M.vertex k ≠ M.vertex pS → D₃.root k = D₂.root k := by
    intro k hk vk
    obtain ⟨r, -, -⟩ := T.clearRootD_off M D₂r S₂r.1.written dsx hdsx b 2 e₀ hk vk
    exact r
  have yx : M.vertex qS ≠ M.vertex pS := by rw [← vyQ, ← vxP]; exact Ne.symm vxy
  have legs₃y : D₃.legs (M.vertex qS) = bsy.map D₃.root := by
    obtain ⟨-, -, lg⟩ := T.clearRootD_off M D₂r S₂r.1.written dsx hdsx b 2 e₀ qSB yx
    rw [lg _ yx]
    show Function.update D₂.legs (M.vertex pS) _ (M.vertex qS) = _
    rw [Function.update_of_ne yx, legs₂y]
    refine List.map_congr_left fun k hk => ?_
    have hkm := ry.perm.subset hk
    have hkf := List.mem_filter.mp (hdsy.subset hkm)
    exact (offX k hkf.1 (by rw [of_decide_eq_true hkf.2]; exact yx)).symm
  -- step 3: the clearing of `qS` at `y`
  set D₃r := T.rotateD D₃ (M.vertex qS) ((qS :: dsy).map D₃.root) with hD₃r
  have S₃r := S₃.rotate yRep ((qS :: dsy).map D₃.root) (by rw [legs₃y]; exact ry.map _)
  have qDdsy : qD ∈ dsy := by
    have := hdsy.symm.subset (List.mem_filter.mpr ⟨qDB, by simp [vyQ]⟩)
    rcases List.mem_cons.mp this with h | h
    · exact absurd h qqS
    · exact h
  have dsyne : dsy ≠ [] := List.ne_nil_of_mem qDdsy
  have hl₃ : D₃r.legs (M.vertex qS) = D₃r.root qS :: dsy.map D₃r.root := by
    simp [hD₃r, rotateD]
  set D₄ := T.clearRootD M D₃r qS dsy b 3 e₀ with hD₄
  obtain ⟨S₄, -⟩ := S₃r.clearRoot qSB dsy hl₃ hdsy dsyne adjy lasty
  -- steps 4 and 5: a strip on the empty word if the stem of `pD` is bare, then its bundling
  have S₅ : T.LeafStepFacts ws M D₀ (T.tag3ClearP M D₀ d b e₀ dsx dsy) b 6 e₀
      (T.tag3ClearEventsP M D₀ d b e₀ dsx dsy) := by
    have hP : T.tag3ClearP M D₀ d b e₀ dsx dsy = (if D₄.stem pD = [] then
        T.bundleRootD M (T.insertRootD M (T.rotateD D₄ (M.vertex pD) (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))))
          pD (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))).tail b 4 e₀) pD b 5 e₀
        else T.bundleRootD M D₄ pD b 5 e₀) := rfl
    rw [hP]
    by_cases hs : D₄.stem pD = []
    · have hE : T.tag3BundleEventsP M D₄ pD b e₀ = bundleEventsD
          (T.insertRootD M (T.rotateD D₄ (M.vertex pD) (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD)))) pD
            (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))).tail b 4 e₀).m
          ((T.insertRootD M (T.rotateD D₄ (M.vertex pD) (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD)))) pD
            (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))).tail b 4 e₀).stem pD) b 5 := ite_eq_left hs
      simp only [hs, ↓reduceIte]
      have vRep : M.vertex pD ∈ M.vertexReps := col.vertex_mem_reps pD ((M.mem_blackDarts _).mp pDB).1
      have rootIn : D₄.root pD ∈ D₄.legs (M.vertex pD) :=
        (S₄.1.written.copyLegs _ vRep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨pDB, by simp⟩))
      set lr := rotateAt (D₄.root pD) (D₄.legs (M.vertex pD)) with hlr
      have Sr := S₄.rotate vRep lr (rotateAt_isRotated _ _).symm
      obtain ⟨mid, hmid⟩ := rotateAt_head rootIn
      have hl : (T.rotateD D₄ (M.vertex pD) lr).legs (M.vertex pD) =
          (T.rotateD D₄ (M.vertex pD) lr).root pD :: lr.tail := by
        simp only [rotateD, Function.update_self]
        rw [hlr, hmid]; rfl
      obtain ⟨Si, stemi⟩ := Sr.insertRoot pDB lr.tail hl
      have nei : (T.insertRootD M (T.rotateD D₄ (M.vertex pD) lr) pD lr.tail b 4 e₀).stem pD ≠ [] := by
        rw [stemi]; simp
      obtain ⟨Sb, -⟩ := Si.bundleRoot pDB nei
      show T.LeafStepFacts ws M D₀ _ b 6 e₀ (_ ++ T.tag3BundleEventsP M D₄ pD b e₀)
      rw [hE]
      exact Sb
    · have hE : T.tag3BundleEventsP M D₄ pD b e₀ = bundleEventsD D₄.m (D₄.stem pD) b 5 := ite_eq_right hs
      simp only [hs, ↓reduceIte]
      obtain ⟨Sb, -⟩ := (S₄.mono (Nat.le_succ 4)).bundleRoot pDB hs
      show T.LeafStepFacts ws M D₀ _ b 6 e₀ (_ ++ T.tag3BundleEventsP M D₄ pD b e₀)
      rw [hE]
      exact Sb
  set D₅ := T.tag3ClearP M D₀ d b e₀ dsx dsy with hD₅
  -- steps 6 and 7: a strip on the empty word if the stem of `qD` is bare, else its bundling from the corner
  have hD : T.tag3ClearD M D₀ d b e₀ dsx dsy = (if D₅.stem qD = [] then
      T.insertRootD M (T.rotateD D₅ (M.vertex qD) (rotateAt (D₅.root qD) (D₅.legs (M.vertex qD)))) qD
        (rotateAt (D₅.root qD) (D₅.legs (M.vertex qD))).tail b 6 e₀
      else T.bundleCornerD M D₅ qD b 7 e₀) := rfl
  have hE : T.tag3ClearEvents M D₀ d b e₀ dsx dsy =
      T.tag3ClearEventsP M D₀ d b e₀ dsx dsy ++ tag3BundleEventsQ D₅ qD b := rfl
  by_cases hq : D₅.stem qD = []
  · have hQ : tag3BundleEventsQ D₅ qD b = [] := ite_eq_left hq
    rw [hD, hE, hQ, List.append_nil]
    simp only [hq, ↓reduceIte]
    have vRep : M.vertex qD ∈ M.vertexReps := col.vertex_mem_reps qD ((M.mem_blackDarts _).mp qDB).1
    have rootIn : D₅.root qD ∈ D₅.legs (M.vertex qD) :=
      (S₅.1.written.copyLegs _ vRep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨qDB, by simp⟩))
    set lr := rotateAt (D₅.root qD) (D₅.legs (M.vertex qD)) with hlr
    have Sr := S₅.rotate vRep lr (rotateAt_isRotated _ _).symm
    obtain ⟨mid, hmid⟩ := rotateAt_head rootIn
    have hl : (T.rotateD D₅ (M.vertex qD) lr).legs (M.vertex qD) =
        (T.rotateD D₅ (M.vertex qD) lr).root qD :: lr.tail := by
      simp only [rotateD, Function.update_self]
      rw [hlr, hmid]; rfl
    exact (Sr.insertRoot qDB lr.tail hl).1.mono (Nat.le_succ 7)
  · have hQ : tag3BundleEventsQ D₅ qD b = bundleEventsD D₅.m (revLinks (D₅.root qD) (D₅.stem qD)) b 7 :=
      ite_eq_right hq
    rw [hD, hE, hQ]
    simp only [hq, ↓reduceIte]
    exact ((S₅.mono (Nat.le_succ 6)).bundleCorner qDB hq).1

end ReplayTable

end SymPlGH.Record.Direct

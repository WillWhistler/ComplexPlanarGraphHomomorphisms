module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearOff
public import SymPlGH.Even.Direct.Tag3.Tag3ClearFacts

/-!
# The clearing of a white bigon to two strips

See Theorem 14.10 and Lemma 14.7: on each black host the corner to be deleted is passed across the whole
interval up to the surviving corner, which puts the interval before the deleted corner, outside the white disk, and
leaves a strip on its stem; at each root the surviving stem is cleared through COPY, visiting all other legs in
cyclic order, including any mark and the strip just formed. This leaves strips at the two deleted corners and no
other physical points or visits facing into the disk. On the data of a written drawing at a
white bigon `d` (`pD`, `qD` the deleted corners, `pS = face qD`, `qS = face pD` the surviving ones): the corners of `pD`
and `qD` pass their intervals (steps `0`, `1`), the stems of `pS` and `qS` are cleared through the COPY nodes of their
vertices read from their roots (steps `2`, `3`), the stem of `pD` is bundled into one strip read from the root (step `5`,
after a strip on the empty word, step `4`, when it is bare), and the stem of `qD` into one strip read from the corner
(step `7`, or a strip on the empty word, step `6`, when it is bare) (`tag3ClearD`). The drawing after the clearing writes
the same live map with the same value, it is plane when the drawing before is, its steps form a run with the record
clauses whose events are those of the steps in order (`tag3ClearEvents`), and the stems and fringes of the four corners
are those of a white bigon read as one chord (`tag3ClearD_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The events of the strip of `i` read from the corner: none for a strip on the empty word, those of the bundling at
the step `7` otherwise. -/
def tag3BundleEventsQ (D : ClearData) (i b : ℕ) : List WiringEvent :=
  if D.stem i = [] then [] else bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b 7

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The data after the passes and the clearings at a white bigon, with the stem of `pD` bundled (steps `0` to `5`). -/
def tag3ClearP (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ) : ClearData :=
  let pD := M.bigonP d
  let qD := M.bigonQ d
  let pS := M.face qD
  let qS := M.face pD
  let D₁ := T.clearPassD M D₀ pD b 0 e₀
  let D₂ := T.clearPassD M D₁ qD b 1 e₀
  let D₃ := T.clearRootD M (T.rotateD D₂ (M.vertex pS) ((pS :: dsx).map D₂.root)) pS dsx b 2 e₀
  let D₄ := T.clearRootD M (T.rotateD D₃ (M.vertex qS) ((qS :: dsy).map D₃.root)) qS dsy b 3 e₀
  if D₄.stem pD = [] then
    T.bundleRootD M (T.insertRootD M (T.rotateD D₄ (M.vertex pD) (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD)))) pD
      (rotateAt (D₄.root pD) (D₄.legs (M.vertex pD))).tail b 4 e₀) pD b 5 e₀
  else T.bundleRootD M D₄ pD b 5 e₀

/-- **The clearing of a white bigon** (Theorem 14.10): the data after the eight steps. -/
def tag3ClearD (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ) : ClearData :=
  let qD := M.bigonQ d
  let D₅ := T.tag3ClearP M D₀ d b e₀ dsx dsy
  if D₅.stem qD = [] then
    T.insertRootD M (T.rotateD D₅ (M.vertex qD) (rotateAt (D₅.root qD) (D₅.legs (M.vertex qD)))) qD
      (rotateAt (D₅.root qD) (D₅.legs (M.vertex qD))).tail b 6 e₀
  else T.bundleCornerD M D₅ qD b 7 e₀

/-- The inner `Y` ribbon of the strip of the deleted `Q` after the clearing. -/
def tag3ClearW (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ) : ℕ :=
  if (T.tag3ClearP M D₀ d b e₀ dsx dsy).stem (M.bigonQ d) = [] then sweepName b 6 1 else sweepName b 7 3

/-- The outer `Y` ribbon of the strip of the deleted `Q` after the clearing. -/
def tag3ClearE₃ (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ) : ℕ :=
  if (T.tag3ClearP M D₀ d b e₀ dsx dsy).stem (M.bigonQ d) = [] then sweepName b 6 2 else sweepName b 7 4

/-- The events of the bundling of the stem of `i` read from the root at the step `5`, after a strip on the empty word
at the step `4` when the stem is bare. -/
def tag3BundleEventsP (M : LiveMap) (D : ClearData) (i b e₀ : ℕ) : List WiringEvent :=
  if D.stem i = [] then
    bundleEventsD (T.insertRootD M (T.rotateD D (M.vertex i) (rotateAt (D.root i) (D.legs (M.vertex i)))) i
      (rotateAt (D.root i) (D.legs (M.vertex i))).tail b 4 e₀).m
      ((T.insertRootD M (T.rotateD D (M.vertex i) (rotateAt (D.root i) (D.legs (M.vertex i)))) i
        (rotateAt (D.root i) (D.legs (M.vertex i))).tail b 4 e₀).stem i) b 5
  else bundleEventsD D.m (D.stem i) b 5

/-- The events of the clearing up to the bundling of the stem of the deleted `P` (steps `0` to `5`). -/
def tag3ClearEventsP (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ) : List WiringEvent :=
  let pD := M.bigonP d
  let qD := M.bigonQ d
  let pS := M.face qD
  let qS := M.face pD
  let D₁ := T.clearPassD M D₀ pD b 0 e₀
  let D₂ := T.clearPassD M D₁ qD b 1 e₀
  let D₂r := T.rotateD D₂ (M.vertex pS) ((pS :: dsx).map D₂.root)
  let D₃ := T.clearRootD M D₂r pS dsx b 2 e₀
  let D₃r := T.rotateD D₃ (M.vertex qS) ((qS :: dsy).map D₃.root)
  let D₄ := T.clearRootD M D₃r qS dsy b 3 e₀
  passEventsD D₀ pD b 0 ++ passEventsD D₁ qD b 1 ++ clearStepEvents D₂r.m b 2 (dsx.map D₂r.root) (D₂r.stem pS) ++
    clearStepEvents D₃r.m b 3 (dsy.map D₃r.root) (D₃r.stem qS) ++ T.tag3BundleEventsP M D₄ pD b e₀

/-- **The events of the clearing of a white bigon** (for Lemma 14.13): the events of its steps, in order. -/
def tag3ClearEvents (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (dsx dsy : List ℕ) : List WiringEvent :=
  T.tag3ClearEventsP M D₀ d b e₀ dsx dsy ++ tag3BundleEventsQ (T.tag3ClearP M D₀ d b e₀ dsx dsy) (M.bigonQ d) b

set_option maxHeartbeats 3200000 in
/-- **The clearing of a white bigon to two strips** (Theorem 14.10). -/
theorem tag3ClearD_spec (M : LiveMap) (D₀ : ClearData) (hW : D₀.Written T M) (hF : D₀.Faces T M) {d : ℕ}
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
    let D := T.tag3ClearD M D₀ d b e₀ dsx dsy
    T.StepFacts ws M D₀ D b 8 e₀ (T.tag3ClearEvents M D₀ d b e₀ dsx dsy) ∧
      D.stem (M.bigonP d) = [(sweepName b 5 3, sweepName b 5 4, legName (M.name (M.bigonP d)), true)] ∧
      D.stem (M.bigonQ d) = [(T.tag3ClearW M D₀ d b e₀ dsx dsy, T.tag3ClearE₃ M D₀ d b e₀ dsx dsy,
        legName (M.name (M.bigonQ d)), false)] ∧
      D.stem (M.face (M.bigonQ d)) = [] ∧ D.stem (M.face (M.bigonP d)) = [] ∧
      D.fringe (M.bigonP d) = [] ∧ D.fringe (M.bigonQ d) = [] ∧
      (∃ v ∈ D.old, sweepName b 5 4 ∈ v.2.map Prod.fst) ∧
      (∃ v ∈ D.old, T.tag3ClearW M D₀ d b e₀ dsx dsy ∈ v.2.map Prod.fst) := by
  intro D
  have col := hW.coloured
  have sh := hW.shored
  obtain ⟨⟨pDB, qDB, qSB, pSB⟩, -, nd4, ⟨vxP, vyQ, vxy⟩⟩ := bg.byShore col sh
  set pD := M.bigonP d with hpD
  set qD := M.bigonQ d with hqD
  set pS := M.face qD with hpS
  set qS := M.face pD with hqS
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at nd4
  obtain ⟨⟨pq, pqS, ppS⟩, ⟨qqS, qpS⟩, qSpS⟩ := nd4
  -- the dart before `qD` in its black face is not `pD`
  have jQ : M.pair (M.rotBefore qD) ≠ pD := by
    intro e
    have := (col.face_prev qDB).2
    rw [e] at this
    exact qqS (this.symm ▸ rfl) |>.elim
  have S₀ := StepFacts.start T hW hF slots empty helen pre
  -- step 0: the pass of `pD`
  set D₁ := T.clearPassD M D₀ pD b 0 e₀ with hD₁
  obtain ⟨S₁, fr₁⟩ := StepFacts.pass T S₀ pDB
  rw [List.nil_append] at S₁
  -- step 1: the pass of `qD`
  set D₂ := T.clearPassD M D₁ qD b 1 e₀ with hD₂
  obtain ⟨S₂, fr₂⟩ := StepFacts.pass T S₁ qDB
  have legs₂x : D₂.legs (M.vertex pS) = bsx.map D₂.root := T.clearPassD_legs M D₁ qD b 1 e₀ _ bsx
    (T.clearPassD_legs M D₀ pD b 0 e₀ _ bsx hx)
  have legs₂y : D₂.legs (M.vertex qS) = bsy.map D₂.root := T.clearPassD_legs M D₁ qD b 1 e₀ _ bsy
    (T.clearPassD_legs M D₀ pD b 0 e₀ _ bsy hy)
  have fP₂ : D₂.fringe pD = [] := by
    rw [T.clearPassD_fringe M D₁ qD b 1 e₀ pq (Ne.symm jQ)]; exact fr₁
  -- step 2: the clearing of `pS` at `x`
  have xRep : M.vertex pS ∈ M.vertexReps := col.vertex_mem_reps pS ((M.mem_blackDarts _).mp pSB).1
  have yRep : M.vertex qS ∈ M.vertexReps := col.vertex_mem_reps qS ((M.mem_blackDarts _).mp qSB).1
  set D₂r := T.rotateD D₂ (M.vertex pS) ((pS :: dsx).map D₂.root) with hD₂r
  have S₂r := StepFacts.rotate T S₂ xRep ((pS :: dsx).map D₂.root) (by rw [legs₂x]; exact rx.map _)
  have pDdsx : pD ∈ dsx := by
    have := hdsx.symm.subset (List.mem_filter.mpr ⟨pDB, by simp [vxP]⟩)
    rcases List.mem_cons.mp this with h | h
    · exact absurd h ppS
    · exact h
  have dsxne : dsx ≠ [] := List.ne_nil_of_mem pDdsx
  have hl₂ : D₂r.legs (M.vertex pS) = D₂r.root pS :: dsx.map D₂r.root := by
    simp [hD₂r, rotateD]
  set D₃ := T.clearRootD M D₂r pS dsx b 2 e₀ with hD₃
  obtain ⟨S₃, bareP₃⟩ := StepFacts.clearRoot T S₂r pSB dsx hl₂ hdsx dsxne adjx lastx
  -- the darts at `y` keep their roots and stems through the clearing at `x`
  have offX : ∀ k ∈ M.blackDarts, M.vertex k ≠ M.vertex pS →
      D₃.root k = D₂.root k ∧ D₃.stem k = D₂.stem k := by
    intro k hk vk
    obtain ⟨r, s, -⟩ := T.clearRootD_off M D₂r S₂r.written dsx hdsx b 2 e₀ hk vk
    exact ⟨r, s⟩
  have yx : M.vertex qS ≠ M.vertex pS := by rw [← vyQ, ← vxP]; exact Ne.symm vxy
  have legs₃y : D₃.legs (M.vertex qS) = bsy.map D₃.root := by
    obtain ⟨-, -, lg⟩ := T.clearRootD_off M D₂r S₂r.written dsx hdsx b 2 e₀ qSB yx
    rw [lg _ yx]
    show Function.update D₂.legs (M.vertex pS) _ (M.vertex qS) = _
    rw [Function.update_of_ne yx, legs₂y]
    refine List.map_congr_left fun k hk => ?_
    have hkm := ry.perm.subset hk
    have hkf := List.mem_filter.mp (hdsy.subset hkm)
    exact ((offX k hkf.1 (by rw [of_decide_eq_true hkf.2]; exact yx)).1).symm
  -- step 3: the clearing of `qS` at `y`
  set D₃r := T.rotateD D₃ (M.vertex qS) ((qS :: dsy).map D₃.root) with hD₃r
  have S₃r := StepFacts.rotate T S₃ yRep ((qS :: dsy).map D₃.root) (by rw [legs₃y]; exact ry.map _)
  have qDdsy : qD ∈ dsy := by
    have := hdsy.symm.subset (List.mem_filter.mpr ⟨qDB, by simp [vyQ]⟩)
    rcases List.mem_cons.mp this with h | h
    · exact absurd h qqS
    · exact h
  have dsyne : dsy ≠ [] := List.ne_nil_of_mem qDdsy
  have hl₃ : D₃r.legs (M.vertex qS) = D₃r.root qS :: dsy.map D₃r.root := by
    simp [hD₃r, rotateD]
  set D₄ := T.clearRootD M D₃r qS dsy b 3 e₀ with hD₄
  obtain ⟨S₄, bareQ₄⟩ := StepFacts.clearRoot T S₃r qSB dsy hl₃ hdsy dsyne adjy lasty
  have offY : ∀ k ∈ M.blackDarts, M.vertex k ≠ M.vertex qS →
      D₄.root k = D₃.root k ∧ D₄.stem k = D₃.stem k := by
    intro k hk vk
    obtain ⟨r, s, -⟩ := T.clearRootD_off M D₃r S₃r.written dsy hdsy b 3 e₀ hk vk
    exact ⟨r, s⟩
  have bareP₄ : D₄.stem pS = [] := by
    rw [(offY pS pSB (Ne.symm yx)).2]; exact bareP₃
  -- the step of the deleted `P`: a strip on the empty word if its stem is bare, then the bundling
  have P₅ : T.StepFacts ws M D₀ (T.tag3ClearP M D₀ d b e₀ dsx dsy) b 6 e₀ (T.tag3ClearEventsP M D₀ d b e₀ dsx dsy) ∧
      (T.tag3ClearP M D₀ d b e₀ dsx dsy).stem pD = [(sweepName b 5 3, sweepName b 5 4, legName (M.name pD), true)] ∧
      (∀ k, k ≠ pD → (T.tag3ClearP M D₀ d b e₀ dsx dsy).stem k = D₄.stem k) ∧
      (T.tag3ClearP M D₀ d b e₀ dsx dsy).fringe = D₄.fringe ∧
      (∃ v ∈ (T.tag3ClearP M D₀ d b e₀ dsx dsy).old, sweepName b 5 4 ∈ v.2.map Prod.fst) := by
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
        (S₄.written.copyLegs _ vRep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨pDB, by simp⟩))
      set lr := rotateAt (D₄.root pD) (D₄.legs (M.vertex pD)) with hlr
      have Sr := StepFacts.rotate T S₄ vRep lr (rotateAt_isRotated _ _).symm
      obtain ⟨mid, hmid⟩ := rotateAt_head rootIn
      have hl : (T.rotateD D₄ (M.vertex pD) lr).legs (M.vertex pD) =
          (T.rotateD D₄ (M.vertex pD) lr).root pD :: lr.tail := by
        simp only [rotateD, Function.update_self]
        rw [hlr, hmid]; rfl
      obtain ⟨Si, stemi⟩ := StepFacts.insertRoot T Sr pDB lr.tail hl
      have nei : (T.insertRootD M (T.rotateD D₄ (M.vertex pD) lr) pD lr.tail b 4 e₀).stem pD ≠ [] := by
        rw [stemi]; simp
      obtain ⟨Sb, stemb⟩ := StepFacts.bundleRoot T Si pDB nei
      refine ⟨?_, stemb, fun k kp => ?_, rfl, ?_⟩
      · show T.StepFacts ws M D₀ _ b 6 e₀ (_ ++ T.tag3BundleEventsP M D₄ pD b e₀)
        rw [hE]
        exact Sb
      · simp [bundleRootD, insertRootD, rotateD, bundledStem, kp, Function.update_of_ne kp]
      · refine ⟨_, List.mem_append_right _ (List.mem_cons_self), ?_⟩
        simp [bundleNode]
    · have hE : T.tag3BundleEventsP M D₄ pD b e₀ = bundleEventsD D₄.m (D₄.stem pD) b 5 := ite_eq_right hs
      simp only [hs, ↓reduceIte]
      obtain ⟨Sb, stemb⟩ := StepFacts.bundleRoot T (StepFacts.mono T S₄ (Nat.le_succ 4)) pDB hs
      refine ⟨?_, stemb, fun k kp => ?_, rfl, ?_⟩
      · show T.StepFacts ws M D₀ _ b 6 e₀ (_ ++ T.tag3BundleEventsP M D₄ pD b e₀)
        rw [hE]
        exact Sb
      · simp [bundleRootD, bundledStem, kp]
      · refine ⟨_, List.mem_append_right _ (List.mem_cons_self), ?_⟩
        simp [bundleNode]
  obtain ⟨S₅, stemP₅, other₅, fringe₅, junc₅⟩ := P₅
  set D₅ := T.tag3ClearP M D₀ d b e₀ dsx dsy with hD₅
  -- the step of the deleted `Q`: a strip on the empty word if its stem is bare, else the bundling from the corner
  have hD : D = (if D₅.stem qD = [] then
      T.insertRootD M (T.rotateD D₅ (M.vertex qD) (rotateAt (D₅.root qD) (D₅.legs (M.vertex qD)))) qD
        (rotateAt (D₅.root qD) (D₅.legs (M.vertex qD))).tail b 6 e₀
      else T.bundleCornerD M D₅ qD b 7 e₀) := rfl
  have hE : T.tag3ClearEvents M D₀ d b e₀ dsx dsy =
      T.tag3ClearEventsP M D₀ d b e₀ dsx dsy ++ tag3BundleEventsQ D₅ qD b := rfl
  -- the fringes are those after the passes
  have fr₄ : D₄.fringe = D₂.fringe := by
    have e₁ : D₂r.fringe = D₂.fringe := rfl
    have e₂ : D₃.fringe = D₂r.fringe := by
      simp only [hD₃, clearRootD]; split_ifs <;> rfl
    have e₃ : D₃r.fringe = D₃.fringe := rfl
    have e₄ : D₄.fringe = D₃r.fringe := by
      simp only [hD₄, clearRootD]; split_ifs <;> rfl
    rw [e₄, e₃, e₂, e₁]
  have pSpD : pS ≠ pD := Ne.symm ppS
  have qSpD : qS ≠ pD := Ne.symm pqS
  have W₅d := S₅.written
  by_cases hq : D₅.stem qD = []
  · have hQ : tag3BundleEventsQ D₅ qD b = [] := ite_eq_left hq
    rw [hD, hE, hQ, List.append_nil]
    simp only [hq, ↓reduceIte]
    have vRep : M.vertex qD ∈ M.vertexReps := col.vertex_mem_reps qD ((M.mem_blackDarts _).mp qDB).1
    have rootIn : D₅.root qD ∈ D₅.legs (M.vertex qD) :=
      (W₅d.copyLegs _ vRep).symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨qDB, by simp⟩))
    set lr := rotateAt (D₅.root qD) (D₅.legs (M.vertex qD)) with hlr
    have Sr := StepFacts.rotate T S₅ vRep lr (rotateAt_isRotated _ _).symm
    obtain ⟨mid, hmid⟩ := rotateAt_head rootIn
    have hl : (T.rotateD D₅ (M.vertex qD) lr).legs (M.vertex qD) =
        (T.rotateD D₅ (M.vertex qD) lr).root qD :: lr.tail := by
      simp only [rotateD, Function.update_self]
      rw [hlr, hmid]; rfl
    obtain ⟨Si, stemi⟩ := StepFacts.insertRoot T Sr qDB lr.tail hl
    have rootQ : D₅.root qD = legName (M.name qD) := by
      have := W₅d.ends qD qDB
      rw [hq] at this; exact this
    refine ⟨StepFacts.mono T Si (Nat.le_succ 7), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [insertRootD, rotateD, Function.update_of_ne pq]; exact stemP₅
    · rw [stemi]
      simp only [rotateD, tag3ClearW, tag3ClearE₃, ← hD₅, ← hqD, hq, ↓reduceIte, rootQ]
    · simp only [insertRootD, rotateD, Function.update_of_ne (Ne.symm qpS)]
      rw [other₅ pS pSpD]; exact bareP₄
    · simp only [insertRootD, rotateD, Function.update_of_ne (Ne.symm qqS)]
      rw [other₅ qS qSpD]; exact bareQ₄
    · show D₅.fringe pD = []
      rw [fringe₅, fr₄]; exact fP₂
    · show D₅.fringe qD = []
      rw [fringe₅, fr₄]; exact fr₂
    · obtain ⟨v, hv, hu⟩ := junc₅
      exact ⟨v, List.mem_append_left _ hv, hu⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      simp [unbundleNode, tag3ClearW, ← hD₅, ← hqD, hq]
  · have hQ : tag3BundleEventsQ D₅ qD b = bundleEventsD D₅.m (revLinks (D₅.root qD) (D₅.stem qD)) b 7 :=
      ite_eq_right hq
    rw [hD, hE, hQ]
    simp only [hq, ↓reduceIte]
    obtain ⟨Sb, stemb⟩ := StepFacts.bundleCorner T (StepFacts.mono T S₅ (Nat.le_succ 6)) qDB hq
    refine ⟨Sb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [bundleCornerD, bundledStem, pq, ↓reduceIte]; exact stemP₅
    · rw [stemb]
      simp only [tag3ClearW, tag3ClearE₃, ← hD₅, ← hqD, hq, ↓reduceIte]
    · simp only [bundleCornerD, bundledStem, Ne.symm qpS, ↓reduceIte]
      rw [other₅ pS pSpD]; exact bareP₄
    · simp only [bundleCornerD, bundledStem, Ne.symm qqS, ↓reduceIte]
      rw [other₅ qS qSpD]; exact bareQ₄
    · show D₅.fringe pD = []
      rw [fringe₅, fr₄]; exact fP₂
    · show D₅.fringe qD = []
      rw [fringe₅, fr₄]; exact fr₂
    · obtain ⟨v, hv, hu⟩ := junc₅
      exact ⟨v, List.mem_append_left _ hv, hu⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      simp [unbundleNode, tag3ClearW, ← hD₅, ← hqD, hq]

end ReplayTable

end SymPlGH.Record.Direct

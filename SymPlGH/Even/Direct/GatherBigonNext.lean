module

public import SymPlGH.Even.Direct.GatherBigonTwo
public import SymPlGH.Even.Direct.GatherState
public import SymPlGH.Even.Direct.Tag3.Tag3ClearShape
public import SymPlGH.Even.Direct.Tag3.Tag3ClearNatural
public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesB
public import SymPlGH.Even.Direct.Bigon.BigonOldNodes

@[expose] public section

attribute [local simp] Function.swap

/-!
# The gather of a white bigon on a shape

Theorem 14.10 and Lemma 14.23. The clearing and the gather
of a white bigon are functions of the data of the state: the darts at the vertex of a surviving corner after it are the
iterates of two rotations (`LiveMap.vertexAfter`, the list `CopyRot.order` gives, `LiveMap.eq_vertexAfter`); the
interior of the chord after the clearing is read off the drawing, the nodes that are not physical joined to the inner
sides (`tag3Interior`, a permutation of the interior of the old nodes, `bigonInterior_perm`, `ChordAt.perm`); the gather
is `chordGatherPre` on it and the bundling of the stem of `Q` (`tag3Gathered`, `tag3GatherEvents`, `tag3GatherState`);
the events of the gather of the interior continue every born wire through the strip of its exit (`tag3InteriorEvents`),
and every wire born in it continues onto itself and starts a new strand (`tag3Born`). At a white bigon of a route-typed
shape the clearing is read for the gather (`ReplayTable.Shape.tag3Clear_gather`): the cleared data read the bigon as one
chord, their old nodes are nodes the fusion takes, and the interior lies among them. The state after the gather has the
value of the state up to the product of the scales of the fusions, a unit (`tag3GatherScale`); it is a shape of the
same live map written by the data after the gather; the bigon is read as one chord whose interior is attached to its
inner sides; the value of the interior is a natural map from the word of `w` to the word of `u`; and the state is
route-typed (`ReplayTable.Shape.tag3Gather_next`). The node clauses of the shape (a vacuum reads one wire unflagged, a
cup factor of an owner reads old letters) carry to the cleared state, whose other old nodes are grouping junctions
(`clearOld_nodeClauses`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The node clauses carry to the cleared state** (Section 14): its old nodes are those of the state, with the
program extended, and grouping junctions, owners of identity factors. -/
theorem clearOld_nodeClauses {ws : WordProgram} {D₀ D : ClearData} {e₀ b k₁ k₂ : ℕ} {E : List WiringEvent}
    (R : T.StepsRecord ws e₀ b k₁ k₂ D₀ D E) (wf₀ : D₀.m.WellFormed) (old₀ : ∀ v ∈ D₀.old, v ∈ D₀.m.2.2)
    (vacPorts : ∀ v ∈ D₀.old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ D₀.old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (D₀.m.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (D₀.m.1.word w)) :
    (∀ v ∈ D.old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)])) ∧
      ∀ v ∈ D.old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
        (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (D.m.1.word w)) ∧
          ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (D.m.1.word w) := by
  obtain ⟨J, hJ, junc⟩ := R.olds
  obtain ⟨more, hm, -⟩ := R.prog
  have cls : ∀ v ∈ D.old, v ∈ D₀.old ∨ v ∈ J := fun v hv => by rw [hJ] at hv; exact List.mem_append.mp hv
  refine ⟨fun v hv hvac => ?_, fun v hv vb va J₀ hr => ?_⟩
  · rcases cls v hv with h | h
    · exact vacPorts v h hvac
    · obtain ⟨⟨w', hrec, -, -⟩, -⟩ := junc v h
      obtain ⟨s, l, -, hl⟩ := hvac
      rw [hrec] at hl
      cases hl
  · rcases cls v hv with h | h
    · have within := wf₀.recipes v (old₀ v h) _ hr
      obtain ⟨⟨wb, wa⟩, -⟩ := within
      obtain ⟨cb, ca⟩ := cupsOld v h vb va J₀ hr
      refine ⟨fun w e => ?_, fun w e => ?_⟩
      · subst e
        rw [hm, WordProgram.word_append _ _ wb]
        exact cb w rfl
      · subst e
        rw [hm, WordProgram.word_append _ _ wa]
        exact ca w rfl
    · obtain ⟨⟨w', hrec, -, -⟩, -⟩ := junc v h
      rw [hrec] at hr
      simp only [junctionRecipe, Sum.inr.injEq, Expr.comp.injEq, Expr.tensor.injEq] at hr
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hr
      exact ⟨fun w e => (by cases e), fun w e => (by cases e)⟩

end ReplayTable

/-- A list after `i` in which every element is followed by its image under `f` reads the iterates of `f` at `i`. -/
theorem getElem_of_adjacent {f : ℕ → ℕ} {i : ℕ} {ds : List ℕ}
    (adj : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), i :: ds = pre ++ a :: c :: post → f a = c) :
    ∀ (j : ℕ) (h : j < ds.length), ds[j] = f^[j + 1] i := by
  intro j
  induction j with
  | zero =>
    intro h
    have e : i :: ds = [] ++ i :: ds[0] :: ds.drop (0 + 1) := by
      rw [List.nil_append, ← List.drop_eq_getElem_cons h, List.drop_zero]
    exact (adj [] i ds[0] (ds.drop (0 + 1)) e).symm
  | succ j ih =>
    intro h
    have hj : j < ds.length := by omega
    have e : i :: ds = (i :: ds.take j) ++ ds[j] :: ds[j + 1] :: ds.drop (j + 1 + 1) := by
      rw [← List.drop_eq_getElem_cons h, ← List.drop_eq_getElem_cons hj, List.cons_append, List.take_append_drop]
    rw [← adj _ _ _ _ e, ih hj]
    exact (Function.iterate_succ_apply' f (j + 1) i).symm

/-- **The black darts at the vertex of `i` after `i`**, in the order of two rotations (Section 14, the clause
`copy_rot`). -/
def LiveMap.vertexAfter (M : LiveMap) (i : ℕ) : List ℕ :=
  (List.range ((M.blackDarts.filter fun k => M.vertex k = M.vertex i).length - 1)).map
    fun j => (fun k => M.rot (M.rot k))^[j + 1] i

/-- **The darts at a vertex after one of them are the iterates of two rotations** (Section 14): a list after `i` of the
darts at its vertex, every dart followed by its image under two rotations, is `M.vertexAfter i`. -/
theorem LiveMap.eq_vertexAfter {M : LiveMap} {i : ℕ} {ds : List ℕ}
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i))
    (adj : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), i :: ds = pre ++ a :: c :: post → M.rot (M.rot a) = c) :
    ds = M.vertexAfter i := by
  have len : ds.length = (M.blackDarts.filter fun k => M.vertex k = M.vertex i).length - 1 := by
    have := hds.length_eq
    simp only [List.length_cons] at this
    omega
  refine List.ext_getElem (by simp [LiveMap.vertexAfter, len]) fun j h₁ _ => ?_
  rw [getElem_of_adjacent (f := fun k => M.rot (M.rot k)) adj j h₁]
  simp [LiveMap.vertexAfter]

/-- Names joined through nodes depend on the nodes only. -/
theorem namesLinked_congr {O O' : List MacroVertex} (h : ∀ v, v ∈ O ↔ v ∈ O') : NamesLinked O = NamesLinked O' := by
  unfold NamesLinked
  congr 1
  funext n n'
  exact propext ⟨fun ⟨v, hv, h₁, h₂⟩ => ⟨v, (h v).mp hv, h₁, h₂⟩, fun ⟨v, hv, h₁, h₂⟩ => ⟨v, (h v).mpr hv, h₁, h₂⟩⟩

/-- **The interior of a chord in a permutation of the old nodes is a permutation of the interior.** -/
theorem bigonInterior_perm {old old' : List MacroVertex} (h : old.Perm old') (u w : ℕ) :
    (bigonInterior old u w).Perm (bigonInterior old' u w) := by
  have hc := namesLinked_congr fun v => h.mem_iff (a := v)
  have e : bigonInterior old u w =
      old.filter fun v => decide (∃ q ∈ v.2, NamesLinked old' q.1 u ∨ NamesLinked old' q.1 w) := by
    unfold bigonInterior
    refine List.filter_congr fun v _ => decide_eq_decide.mpr ?_
    rw [hc]
  rw [e]
  exact h.filter _

/-- The internal ribbons of a permutation of the interior are a permutation of its internal ribbons. -/
theorem bigonIO_perm {O O' : List MacroVertex} (h : O.Perm O') (u w : ℕ) :
    (bigonIO O u w).Perm (bigonIO O' u w) := by
  unfold bigonIO portList
  exact ((h.flatMap_right _).filter _).dedup

/-- **A chord is read through any permutation of its interior and of its internal ribbons.** -/
theorem ChordAt.perm {M : LiveMap} {old : List MacroVertex} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {d e₁ u w e₃ : ℕ} {IO IO' : List ℕ} {Oold Oold' : List MacroVertex}
    (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) (hO : Oold'.Perm Oold) (hIO : IO'.Perm IO) :
    ChordAt M old stem fringe d e₁ u w e₃ IO' Oold' :=
  ⟨C.stemP, C.stemQ, C.bareP, C.bareQ, C.fringeP, C.fringeQ, hO.subperm.trans C.interior,
    ((by unfold portList; exact hO.flatMap_right _ : (portList Oold').Perm (portList Oold)).trans C.ports).trans
      (hIO.symm.append (hIO.symm.append_right _))⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The data after the clearing of a white bigon** (Theorem 14.10): the eight steps from the data `D₀`, the darts at
the vertices of the surviving corners read after them in the order of two rotations. -/
def tag3ClearedD (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) : ClearData :=
  T.tag3ClearD M D₀ d b e₀ (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d)))

/-- The inner side `w` of the strip of the deleted `Q` after the clearing. -/
def tag3ClearedW (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) : ℕ :=
  T.tag3ClearW M D₀ d b e₀ (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d)))

/-- **The interior of the chord after the clearing, read off the drawing**: the nodes that are not physical joined to
the inner sides through such nodes. -/
def tag3Interior (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) : List MacroVertex :=
  bigonInterior (T.nonPhys (T.tag3ClearedD M D₀ d b e₀).m.2.2) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)

/-- **The gather of a white bigon before the bundling** (Section 14): the gather of the
interior read off the cleared drawing, beside the other old nodes `rest`. -/
def tag3GatherPre (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (rest : List MacroVertex) :
    ClearData × ℕ × List MacroVertex :=
  X.chordGatherPre M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)
    (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))

/-- **The scale of the gather of a white bigon** (Section 14): the scale of the gather of the interior read
off the cleared drawing, beside the other old nodes `rest`. -/
def tag3GatherScale (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (rest : List MacroVertex) :
    K :=
  X.chordGatherScale M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)
    (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))

/-- **The data after the clearing and the gather of a white bigon** (Theorem 14.10 and Lemma 14.23):
the bundling of the stem of
`Q` from the corner after the gather. -/
def tag3Gathered (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (rest : List MacroVertex) :
    ClearData :=
  T.bundleCornerD M (T.tag3GatherPre X M D₀ d b e₀ rest).1 (M.bigonQ d) b (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 e₀

/-- The events of the gather of the interior of the chord (Section 14), read off the cleared drawing: the
continuations of the exits. -/
def tag3InteriorEvents (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) : List WiringEvent :=
  X.chordEvents M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)
    (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))

/-- The events of the clearing and the gather (for Lemma 14.13): those of the clearing, of the
gather of the interior, then
those of the bundling. -/
def tag3GatherEvents (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) : List WiringEvent :=
  T.tag3ClearEvents M D₀ d b e₀ (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d))) ++
    T.tag3InteriorEvents X M D₀ d b e₀ rest ++
    bundleEventsD (T.tag3GatherPre X M D₀ d b e₀ rest).1.m
      (revLinks ((T.tag3GatherPre X M D₀ d b e₀ rest).1.root (M.bigonQ d))
        ((T.tag3GatherPre X M D₀ d b e₀ rest).1.stem (M.bigonQ d))) b (T.tag3GatherPre X M D₀ d b e₀ rest).2.1

/-- The inner ribbons of the stem of `Q` before its bundling, the internal ribbons of the chord after the gather. -/
def tag3GatherIO (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (rest : List MacroVertex) :
    List ℕ :=
  ((T.tag3GatherPre X M D₀ d b e₀ rest).1.stem (M.bigonQ d)).map (·.1)

/-- The interior of the chord after the gather: the gathered owners and the unbundling junction. -/
def tag3GatherInterior (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) : List MacroVertex :=
  (T.tag3GatherPre X M D₀ d b e₀ rest).2.2 ++
    [gatherJunction M (T.tag3GatherPre X M D₀ d b e₀ rest).1 d b (T.tag3GatherPre X M D₀ d b e₀ rest).2.1 e₀]

/-- **The wires born in the gather of a white bigon** (for Lemma 14.13): one for every vacuum that leaves, carrying its
current. -/
def tag3Born (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ) (rest : List MacroVertex) :
    List (ℕ × Word) :=
  X.chordBorn M (T.tag3ClearedD M D₀ d b e₀) d b (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀)
    (T.tag3Interior M D₀ d b e₀) rest
    (bigonIO (T.tag3Interior M D₀ d b e₀) (sweepName b 5 4) (T.tag3ClearedW M D₀ d b e₀))

/-- The wires born in the gather of a white bigon are named by its sweep, at the steps `8` to `11`, on the slots `0`
and `1`. -/
theorem tag3Born_names (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) : ∀ p ∈ T.tag3Born X M D₀ d b e₀ rest, ∃ k ≤ 11, ∃ j ≤ 1, p.1 = sweepName b k j :=
  X.chordBorn_names M _ d b _ _ _ rest _

/-- The wires born in the gather of a white bigon have distinct names. -/
theorem tag3Born_nodup (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) : ((T.tag3Born X M D₀ d b e₀ rest).map Prod.fst).Nodup :=
  X.chordBorn_nodup M _ d b _ _ _ rest _

/-- The gather of a white bigon bears at most two wires, each carrying a word of one letter. -/
theorem tag3Born_size (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d b e₀ : ℕ)
    (rest : List MacroVertex) :
    (T.tag3Born X M D₀ d b e₀ rest).length ≤ 2 ∧ ∀ p ∈ T.tag3Born X M D₀ d b e₀ rest, p.2.length = 1 :=
  X.chordBorn_size M _ d b _ _ _ rest _

/-- **The state after the clearing and the gather of a white bigon** (for Lemma 14.13): the drawing and
the events of the gather, and a continuation onto itself and a strand start for every wire born in it. -/
def tag3GatherState (X : T.FoldedExtraction) (M : LiveMap) (D₀ : ClearData) (d : ℕ) (rest : List MacroVertex)
    (s : MacroState) : MacroState :=
  s.afterBorn (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).m
    (T.tag3GatherEvents X M D₀ d s.freshBase s.1.1.length rest) (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest)

/-- **The clearing of a white bigon of a route-typed shape, read for the gather** (Section 14): the
data after the clearing come from the data of the shape by the steps of the clearing, read the bigon as one chord
whose interior, read off the cleared drawing, is attached to its inner sides and lies among their old nodes beside a
list `rest`; their old nodes are nodes the fusion takes and keep the node clauses of a shape, and the cleared drawing
is planar. The typing data take the physical coupons, the vacua are not of list `1` and are typed at their current
only, and the node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3Clear_gather (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    let D₀ := clearData₀ s hostIn legs old root stem fringe rf
    let D := T.tag3ClearedD M D₀ d s.freshBase s.1.1.length
    let u := sweepName s.freshBase 5 4
    let w := T.tag3ClearedW M D₀ d s.freshBase s.1.1.length
    let O := T.tag3Interior M D₀ d s.freshBase s.1.1.length
    ∃ rest : List MacroVertex,
      T.StepFacts s.1.1 M D₀ D s.freshBase 8 s.1.1.length
        (T.tag3ClearEvents M D₀ d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
          (M.vertexAfter (M.face (M.bigonP d)))) ∧
      D₀.m.WellFormed ∧ SlotsBelow s.freshBase 0 D₀.m ∧
      ChordAt M D.old D.stem D.fringe d (sweepName s.freshBase 5 3) u w
        (T.tag3ClearE₃ M D₀ d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
          (M.vertexAfter (M.face (M.bigonP d)))) (bigonIO O u w) O ∧
      (∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) ∧ (∀ v ∈ D.old, T.RecordNode D.m v) ∧
      OldOpposite T.oldLetters D.m ∧ T.OldBased D.m ∧
      (∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters) ∧
      (∀ v ∈ O, ∃ q ∈ v.2, NamesLinked O u q.1 ∨ NamesLinked O w q.1) ∧ D.m.toMap.IsPlanar ∧
      D.old.Perm (O ++ rest) := by
  intro D₀ D u w O
  obtain ⟨⟨-, -, qSB, pSB⟩, -, -, -⟩ := bg.byShore col sh
  obtain ⟨bsx, dsx, hx, rx, hdsx, adjx, lastx⟩ := LiveMap.CopyRot.order (legs := legs) (root := root) W.copy_rot col pSB
  obtain ⟨bsy, dsy, hy, ry, hdsy, adjy, lasty⟩ := LiveMap.CopyRot.order (legs := legs) (root := root) W.copy_rot col qSB
  obtain rfl := LiveMap.eq_vertexAfter hdsx adjx
  obtain rfl := LiveMap.eq_vertexAfter hdsy adjy
  -- the clearing
  obtain ⟨W₀, F₀, slots₀, empty₀, helen₀, pre₀⟩ := T.clearData₀_start (s := s) (rf := rf) W F
  obtain ⟨facts, C, -⟩ := T.tag3ClearD_chord M D₀ W₀ F₀ bg s.freshBase s.1.1.length slots₀ empty₀ helen₀
    s.1.1 pre₀ _ bsx hx rx hdsx adjx lastx _ bsy hy ry hdsy adjy lasty
  obtain ⟨-, shape₁, -, -, -, -, typed₁⟩ := T.tag3ClearState_shape entrance M s hostIn legs physical old root stem
    fringe rf shape W F bg _ bsx hx rx hdsx adjx lastx _ bsy hy ry hdsy adjy lasty
  have W₀' : WrittenData T M D₀.m D₀.hostIn D₀.legs (T.stemPhysical M D₀.root D₀.stem D₀.fringe) D₀.old D₀.root
      D₀.stem D₀.fringe := W₀
  -- the node clauses at the cleared state, and the nodes the fusion takes
  have cupsOld₀ : ∀ v ∈ D₀.old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (D₀.m.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (D₀.m.1.word w) := by
    intro v hv vb va J₀ hr
    have vs : v ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ hv)
    obtain ⟨⟨wb, wa⟩, -⟩ := shape.wellFormed.recipes v vs _ hr
    obtain ⟨cb, ca⟩ := cupsOld v hv vb va J₀ hr
    refine ⟨fun w e => ?_, fun w e => ?_⟩
    · subst e
      show MagicBlocks.OnWord T.oldLetters ((s.1.1 ++ [WordNode.empty]).word w)
      rw [WordProgram.word_append _ _ wb]
      exact cb w rfl
    · subst e
      show MagicBlocks.OnWord T.oldLetters ((s.1.1 ++ [WordNode.empty]).word w)
      rw [WordProgram.word_append _ _ wa]
      exact ca w rfl
  obtain ⟨vacPorts₁, cupsOld₁⟩ := T.clearOld_nodeClauses facts.record W₀'.wf
    (fun v hv => W₀'.nodes.symm.subset (List.mem_append_right _ hv)) vacPorts cupsOld₀
  have kinds := X.fuseNode_of_shape vacOne vacTypes shape₁ (typed₁ R P typed) vacPorts₁ cupsOld₁
  -- the interior read off the cleared drawing
  have Wc : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root
      D.stem D.fringe := facts.written
  have np : (T.nonPhys D.m.2.2).Perm D.old :=
    T.nonPhys_written Wc fun v hv => T.physNode_of_recordNode (shape₁.oldNodes v hv)
  have intPerm := bigonInterior_perm np u w
  have C' := C.perm intPerm (bigonIO_perm intPerm _ _)
  obtain ⟨rest, hold⟩ : ∃ rest, D.old.Perm (O ++ rest) := by
    obtain ⟨l, hl, hsub⟩ := C'.interior
    obtain ⟨rest, hrest⟩ := hsub.exists_perm_append
    exact ⟨rest, hrest.trans (hl.append_right rest)⟩
  exact ⟨rest, facts, W₀'.wf, slots₀, C', kinds, shape₁.oldNodes, shape₁.opposite, shape₁.oldBased,
    shape₁.oldPorts, bigonInterior_attached (T.nonPhys D.m.2.2) u w, shape₁.plane.planar, hold⟩

/-- **The gather of a white bigon on a route-typed shape reads the bigon as one chord with a natural interior**
(for Lemma 14.13): from the written data of the shape, for some list `rest` of the other old
nodes, the state after the clearing and the gather has the value of the state up to the scale of the gather, a unit,
is a shape of the same
live map written by the data after the gather with their face assignment, reads the bigon as one chord whose interior
is attached to its inner sides and has a value natural from the word of `w` to the word of `u`, and is route-typed;
the data after the clearing write the live map, their old nodes being the interior read off the drawing and `rest`;
and the anchor clauses of the old nodes of the shape give those of the old nodes after the gather.
The typing data take the physical coupons and the fusion, the vacua are not of list `1` and are typed at their current
only, and the node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3Gather_next [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping}
    (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    ∃ (rest : List MacroVertex),
      macroDenote T.alphabet s.1 =
        T.tag3GatherScale X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest *
        macroDenote T.alphabet (T.tag3GatherState X M (clearData₀ s hostIn legs old root stem fringe rf) d rest s).1 ∧
      T.tag3GatherScale X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest ≠ 0 ∧
      Shape T entrance M (T.tag3GatherState X M (clearData₀ s hostIn legs old root stem fringe rf) d rest s)
        (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).hostIn
        (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).legs []
        (T.stemPhysical M
          (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).root
          (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).stem
          (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
            rest).fringe)
        (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).old ∧
      (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).Written
        T M ∧
      (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).Faces
        T M ∧
      ChordAt M (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
          rest).old
        (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).stem
        (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).fringe
        d (sweepName s.freshBase 5 3) (sweepName s.freshBase 5 4)
        (sweepName s.freshBase
          (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
            rest).2.1 3)
        (sweepName s.freshBase
          (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
            rest).2.1 4)
        (T.tag3GatherIO X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest)
        (T.tag3GatherInterior X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
          rest) ∧
      (∀ v ∈ T.tag3GatherInterior X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
          rest, ∃ q ∈ v.2,
        NamesLinked (T.tag3GatherInterior X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
          s.1.1.length rest) (sweepName s.freshBase 5 4) q.1 ∨
        NamesLinked (T.tag3GatherInterior X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
          s.1.1.length rest)
          (sweepName s.freshBase
            (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
              rest).2.1 3) q.1) ∧
      (∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false)
        (macroWord (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
          rest).m
          (sweepName s.freshBase
            (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
              rest).2.1 3))
        (macroWord (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
          rest).m (sweepName s.freshBase 5 4))
        (fun n' w' => regionValue T.alphabet
          (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
            rest).m.1
          (macroWord (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
            s.1.1.length rest).m)
          (T.tag3GatherIO X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest)
          (T.tag3GatherInterior X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
            rest)
          (Function.update (Function.update c (sweepName s.freshBase 5 4) n')
            (sweepName s.freshBase
              (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
                rest).2.1 3) w'))) ∧
      (T.tag3GatherState X M (clearData₀ s hostIn legs old root stem fringe rf) d rest s).RouteTyped T R ∧
      (T.tag3ClearedD M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length).Written T M ∧
      (T.tag3ClearedD M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length).old.Perm
        (T.tag3Interior M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length ++ rest) ∧
      (T.OldAnchor s.1.1 old →
        T.OldAnchor (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
          rest).m.1 (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
          rest).old) := by
  obtain ⟨rest, facts, wf₀, slots₀, C', kinds, recNodes, opp, based, oldP, attached, planar, hold⟩ :=
    Shape.tag3Clear_gather T X entrance M s hostIn legs physical old shape col sh bg P typed vacOne vacTypes
      vacPorts cupsOld W F
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  -- the gather on one disk or on two
  have done : X.GatherDone s.1.1 M D₀ s.freshBase s.1.1.length
      (T.tag3ClearEvents M D₀ d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
        (M.vertexAfter (M.face (M.bigonP d))) ++ T.tag3InteriorEvents X M D₀ d s.freshBase s.1.1.length rest)
      d (sweepName s.freshBase 5 3) (sweepName s.freshBase 5 4) (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest)
      (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest)
      (T.tag3GatherScale X M D₀ d s.freshBase s.1.1.length rest) := by
    rcases chordAt_disks_ports T facts.written bg C' attached planar with ⟨link, disk⟩ |
      ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
    · exact FoldedExtraction.chordGather_one (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP link disk
        hold
    · exact FoldedExtraction.chordGather_two (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP hl split
        ioSplit portsU portsW du dw hold
  obtain ⟨G, CA, att, nat⟩ := FoldedExtraction.GatherDone.finishChord done bg
  obtain ⟨val, shape₂, typed₂⟩ := Shape.afterGather T X entrance M s hostIn legs physical old root stem fringe rf
    shape G (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest) (fun p hp => by
      obtain ⟨k, -, j, -, e⟩ := T.tag3Born_names X M D₀ d s.freshBase s.1.1.length rest p hp
      rw [e]
      exact Nat.le_add_right _ _) (T.tag3Born_nodup X M D₀ d s.freshBase s.1.1.length rest) fun _ _ => rfl
  have W₂ : WrittenData T M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).m
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).hostIn
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).legs
      (T.stemPhysical M (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
        (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).stem
        (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe)
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).old
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).root
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).stem
      (T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest).fringe := G.written
  exact ⟨rest, val, G.unit, shape₂, G.written, G.faces, CA, att,
    chordAt_natural T W₂ bg CA att shape₂.plane.planar shape₂.opposite shape₂.oldPorts nat, typed₂ R P FR typed,
    facts.written, hold, fun h => G.anchor (h.extend [WordNode.empty])⟩

end ReplayTable

end SymPlGH.Record.Direct

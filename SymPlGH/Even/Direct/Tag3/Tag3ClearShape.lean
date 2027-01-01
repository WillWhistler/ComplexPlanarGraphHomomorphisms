module

public import SymPlGH.Even.Direct.GatherShape

/-!
# The state after the clearing of a white bigon writes the live map

Theorem 14.10 and Lemmas 14.20 and 14.23. The clearing keeps the live map:
the state after it (`tag3ClearState`) writes the same live map with the data after the eight steps
(`tag3ClearState_shape`): the run of the clearing is a run of the gather without born wires
(`GatherRecord.ofSteps`), so the state after it is a shape written by the data after it (`Shape.after_run`); the old
nodes are those of the state, with the words at their ports, and the grouping junctions of the steps. The bigon is read
as one chord.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after the clearing of a white bigon writes the live map** (Section 14): it has
the value of the state, it is a shape with the data after the clearing, these data write it with their face assignment,
and the bigon is read as one chord whose interior is attached to its inner sides; the clearing keeps the typing of the
route. The inputs at `x` and `y` are the orders of the COPY legs read from the surviving roots
(`LiveMap.CopyRot.order`). -/
theorem tag3ClearState_shape (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (rf : ℕ → ℕ) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    {d : ℕ} (bg : M.WhiteBigonAt d) (dsx bsx : List ℕ)
    (hx : legs (M.vertex (M.face (M.bigonQ d))) = bsx.map root)
    (rx : bsx.IsRotated (M.face (M.bigonQ d) :: dsx))
    (hdsx : (M.face (M.bigonQ d) :: dsx).Perm
      (M.blackDarts.filter fun k => M.vertex k = M.vertex (M.face (M.bigonQ d))))
    (adjx : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), M.face (M.bigonQ d) :: dsx = pre ++ a :: c :: post →
      M.rot (M.rot a) = c)
    (lastx : ∀ z, dsx.getLast? = some z → M.rot (M.rot z) = M.face (M.bigonQ d))
    (dsy bsy : List ℕ) (hy : legs (M.vertex (M.face (M.bigonP d))) = bsy.map root)
    (ry : bsy.IsRotated (M.face (M.bigonP d) :: dsy))
    (hdsy : (M.face (M.bigonP d) :: dsy).Perm
      (M.blackDarts.filter fun k => M.vertex k = M.vertex (M.face (M.bigonP d))))
    (adjy : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), M.face (M.bigonP d) :: dsy = pre ++ a :: c :: post →
      M.rot (M.rot a) = c)
    (lasty : ∀ z, dsy.getLast? = some z → M.rot (M.rot z) = M.face (M.bigonP d)) :
    let D₀ := clearData₀ s hostIn legs old root stem fringe rf
    let D := T.tag3ClearD M D₀ d s.freshBase s.1.1.length dsx dsy
    let s₁ := T.tag3ClearState M D₀ d dsx dsy s
    let u := sweepName s.freshBase 5 4
    let w := T.tag3ClearW M D₀ d s.freshBase s.1.1.length dsx dsy
    let Oold := bigonInterior D.old u w
    macroDenote T.alphabet s.1 = macroDenote T.alphabet s₁.1 ∧
      Shape T entrance M s₁ D.hostIn D.legs [] (T.stemPhysical M D.root D.stem D.fringe) D.old ∧
      D.Written T M ∧ D.Faces T M ∧
      ChordAt M D.old D.stem D.fringe d (sweepName s.freshBase 5 3) u w
        (T.tag3ClearE₃ M D₀ d s.freshBase s.1.1.length dsx dsy) (bigonIO Oold u w) Oold ∧
      (∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1) ∧
      ∀ R : RouteTyping, T.PhysicalOne R → s.RouteTyped T R → s₁.RouteTyped T R := by
  intro D₀ D s₁ u w Oold
  obtain ⟨W₀, F₀, slots₀, empty₀, helen₀, pre₀⟩ := T.clearData₀_start (s := s) (rf := rf) W F
  obtain ⟨facts, chord, attached⟩ := T.tag3ClearD_chord M D₀ W₀ F₀ bg s.freshBase s.1.1.length slots₀ empty₀ helen₀
    s.1.1 pre₀ dsx bsx hx rx hdsx adjx lastx dsy bsy hy ry hdsy adjy lasty
  exact ⟨(macroDenote_extendWords T.alphabet s.1 W.wf [WordNode.empty]).symm.trans facts.value,
    Shape.after_run T entrance M s hostIn legs physical old root stem fringe rf shape D _ _ (fun _ => [])
      facts.written facts.faces facts.planar
      (GatherRecord.ofSteps facts.record (Nat.zero_le _) facts.empty slots₀ facts.slots fun k j _ _ => by
        simp [entranceLabel]),
    facts.written, facts.faces, chord, attached, fun R P h => routeTyped_of_typedStep T R s s₁ h W.wf
      ((typedStep_extendWords T R s.1 W.wf [WordNode.empty]).trans T (facts.typed R P))⟩

end ReplayTable

end SymPlGH.Record.Direct

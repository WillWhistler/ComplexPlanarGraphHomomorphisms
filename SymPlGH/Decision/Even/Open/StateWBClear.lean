module

public import SymPlGH.Decision.Even.Open.StateWBNorm
public import SymPlGH.Decision.Even.Open.StateRootBareNF

/-!
# Clearing the two root trees of a white bigon

The clearing step of the unshaded bigon (proof of Theorem 14.10), on the open state. Each step keeps the invariant,
the value and the marks:

* `OpenInv.bigonRoot`: the root tree of a vertex becomes one COPY vertex over leafless grafts, the chain of strips
  above the first leaf, and the other chains;
* `OpenInv.graftOutAt`: the leafless grafts move to the fringes of the edge after the root;
* `OpenInv.passAt`: a black corner passes the fringes of the edge after it, which leave that edge.

At a white bigon `[d, φ d]` (`WBAt.clear`) the records are rooted at `d` and `φ d`, both root trees are cleared, their
grafts transferred, and the two deleted corners `left⁻² d` and `left⁻¹ (right d)` passed: each root tree is one COPY
vertex whose first child is the chain of strips above the deleted corner, the two edges of the disk carry no fringes,
and the disk is listed `[φ d, d]`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- A chain of strips above a leaf is a stack of strips on the leaf. -/
theorem CTree.IsChain.eq_stackOn {k : ℕ} {t : CTree} (h : t.IsChain k) :
    ∃ ps : StripStack, t = stackOn ps (.leaf k) := by
  induction h with
  | leaf => exact ⟨[], rfl⟩
  | strip W a b c _ ih =>
      obtain ⟨ps, rfl⟩ := ih
      exact ⟨(W, a, b) :: ps, rfl⟩

/-- A stack on a leaf with that leaf replaced. -/
theorem stackOn_substAt (k : ℕ) (s : CTree) : ∀ ps : StripStack, (stackOn ps (.leaf k)).substAt k s = stackOn ps s
  | [] => by simp [stackOn, CTree.substAt]
  | x :: ps => by simp only [stackOn, CTree.substAt, stackOn_substAt k s ps]

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The rest of a vertex record after one record is removed from the middle. -/
theorem mem_of_mem_split {α : Type} {pre post : List α} {x y : α} (hy : y ∈ pre ++ x :: post) (hne : y ≠ x) :
    y ∈ pre ++ post := by
  rcases List.mem_append.mp hy with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h hne
    · exact List.mem_append_right _ h

/-- A member of `pre ++ post` lies in `pre ++ x :: post`. -/
theorem mem_split_of_mem {α : Type} {pre post : List α} {x y : α} (hy : y ∈ pre ++ post) : y ∈ pre ++ x :: post := by
  rcases List.mem_append.mp hy with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

section Stages

/-- **The chains of a root tree made bare at its root, split**: leafless grafts, the chain of strips above the leaf
`k`, and the other chains (`CTree.BigonRoot`). -/
def bigonRootParts (chains : List CTree) (k : ℕ) : List CTree × CTree × List CTree :=
  @Classical.epsilon _ ⟨([], .leaf k, [])⟩ fun x =>
    CTree.copy (CForest.ofList chains) = .copy (CForest.ofList (x.1 ++ x.2.1 :: x.2.2)) ∧
      (∀ g ∈ x.1, g.leaves = []) ∧ x.2.1.IsChain k

/-- **The strips of a chain**, outermost first. -/
def CTree.chainStack : CTree → StripStack
  | .strip W a b c => (W, a, b) :: c.chainStack
  | _ => []

/-- A chain of strips above a leaf is the stack of its strips on the leaf. -/
theorem CTree.IsChain.eq_chainStack {k : ℕ} {t : CTree} (h : t.IsChain k) : t = stackOn t.chainStack (.leaf k) := by
  induction h with
  | leaf => rfl
  | strip W a b c _ ih =>
      show CTree.strip W a b c = CTree.strip W a b (stackOn c.chainStack (.leaf k))
      rw [← ih]

namespace OState

/-- **The state with the root tree of the vertex `⟨r, ds, T⟩` made bare**, with the names `blk` at the gaps
(`OState.rootBareNext`, the other records split around the vertex by `listSplit`). -/
def bigonRootNext (st : OState D) (r : D) (ds : List D) (T : CTree)
    (blk : StripStack → List ℕ → List (List ℕ × List ℕ)) : OState D :=
  st.rootBareNext (listSplit st.verts ⟨r, ds, T⟩).1 (listSplit st.verts ⟨r, ds, T⟩).2 r ds T blk

/-- **The state with the grafts `gs` of the root of the vertex `⟨r, ds, …⟩` moved into the host**
(`OState.graftOut`). -/
def graftOutNext (st : OState D) (r : D) (ds : List D) (gs rest : List CTree) : OState D :=
  st.graftOut (listSplit st.verts ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩).1
    (listSplit st.verts ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩).2 r ds gs rest

/-- **The state with the black corner `k` of the vertex `⟨r₀, ds, T⟩` passed** across the fringes of the edge after
it, with the names `yf`, `ys` (`OState.passNext` from the normal form for the pass). -/
def passAtNext (Kt : OpenKit) (st : OState D) (r₀ : D) (ds : List D) (T : CTree) (k : D) (yf ys : List ℕ) :
    OState D :=
  (st.passNorm k).passNext Kt (listSplit st.verts ⟨r₀, ds, T⟩).1 (listSplit st.verts ⟨r₀, ds, T⟩).2 r₀ ds T k yf ys

end OState

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}

/-- **The root tree made bare, as a definition** (Theorem 14.10): with fresh names `blk` at the gaps, the state
`st.bigonRootNext r (w :: b :: ds) T blk` has the invariant and the value; its root tree is one COPY vertex over the
parts `bigonRootParts` of its chains (leafless grafts, the chain above the leaf of `b`, the others); the map, the
black faces, the white faces, the names of the corners and the other records are kept. -/
theorem OpenInv.bigonRootNext_spec (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) {r w b : D}
    {ds : List D} {T : CTree} (hv : (⟨r, w :: b :: ds, T⟩ : VRec D) ∈ st.verts)
    (hw : ∀ x ∈ st.seg w, ∃ n, x = Sum.inl n) {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
    (hb : BlockFresh st.ltr st.rootBareAvoid blk) :
    ∃ (st' : OState D) (gs : List CTree) (ch : CTree) (rest : List CTree),
      st' = st.bigonRootNext r (w :: b :: ds) T blk ∧
      (gs, ch, rest) = bigonRootParts (T.pushNF blk [] []).1 (st.cname b) ∧
      OpenInv Kt letters decs PM st' ∧ (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧ st'.base = st.base ∧
      st'.blacks = st.blacks ∧ st'.whites.map (·.ds) = st.whites.map (·.ds) ∧ st'.cname = st.cname ∧
      (⟨r, w :: b :: ds, .copy (CForest.ofList (gs ++ ch :: rest))⟩ : VRec D) ∈ st'.verts ∧
      (∀ g ∈ gs, g.leaves = []) ∧ ch.IsChain (st.cname b) ∧ ∀ v ∈ st.verts, v.root ≠ r → v ∈ st'.verts := by
  have hpp := listSplit_spec hv
  obtain ⟨inv', hval, hm', hr'⟩ := hst.inv.rootBareNext_marks laws hb hpp hst.marks hst.roots
  obtain ⟨hp, -⟩ := hst.inv.rootBareNext_data (Kt := Kt) (letters := letters) (decs := decs) hb hpp
  obtain ⟨ks, hks⟩ := hst.inv.leaves_first hv rfl hw
  obtain ⟨gs₀, ch₀, rest₀, e₀, hg₀, hch₀⟩ := hp.bigonRoot hks
  obtain ⟨e, hg, hch⟩ := Classical.epsilon_spec (p := fun x : List CTree × CTree × List CTree =>
    CTree.copy (CForest.ofList (T.pushNF blk [] []).1) = .copy (CForest.ofList (x.1 ++ x.2.1 :: x.2.2)) ∧
      (∀ g ∈ x.1, g.leaves = []) ∧ x.2.1.IsChain (st.cname b)) ⟨(gs₀, ch₀, rest₀), e₀, hg₀, hch₀⟩
  refine ⟨_, _, _, _, rfl, rfl, ⟨inv', hm', hr', hst.supply⟩, hval, rfl, rfl, ?_, rfl, ?_, hg, hch, ?_⟩
  · simp only [OState.bigonRootNext, OState.rootBareNext, OState.vertCups, List.map_map]
    rfl
  · have heq := congrArg (fun t : CTree => (⟨r, w :: b :: ds, t⟩ : VRec D)) e
    have hm : (⟨r, w :: b :: ds, .copy (CForest.ofList (T.pushNF blk [] []).1)⟩ : VRec D) ∈
        (st.bigonRootNext r (w :: b :: ds) T blk).verts := List.mem_append_right _ List.mem_cons_self
    exact (congrArg (· ∈ (st.bigonRootNext r (w :: b :: ds) T blk).verts) heq).mp hm
  · intro v hv' hne
    rw [hpp] at hv'
    exact mem_split_of_mem (mem_of_mem_split hv' fun h => hne (by rw [h]))

/-- **The root tree of a vertex made bare at its root**: when the white corner after the root
holds only legs, the root tree becomes one COPY vertex over leafless grafts, the chain of strips above the leaf of the
black corner after that white corner, and other children; the invariant, the value and the marks are kept, and so are
the other records. -/
theorem OpenInv.bigonRoot (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) {r w b : D}
    {ds : List D} {T : CTree} (hv : (⟨r, w :: b :: ds, T⟩ : VRec D) ∈ st.verts)
    (hw : ∀ x ∈ st.seg w, ∃ n, x = Sum.inl n) :
    ∃ (st' : OState D) (gs : List CTree) (ch : CTree) (rest : List CTree),
      OpenInv Kt letters decs PM st' ∧ (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧ st'.base = st.base ∧
      st'.blacks = st.blacks ∧ st'.whites.map (·.ds) = st.whites.map (·.ds) ∧ st'.cname = st.cname ∧
      (⟨r, w :: b :: ds, .copy (CForest.ofList (gs ++ ch :: rest))⟩ : VRec D) ∈ st'.verts ∧
      (∀ g ∈ gs, g.leaves = []) ∧ ch.IsChain (st.cname b) ∧ ∀ v ∈ st.verts, v.root ≠ r → v ∈ st'.verts :=
  let ⟨st', gs, ch, rest, _, _, h⟩ := hst.bigonRootNext_spec laws hv hw (freshBlock_spec hst.supply _)
  ⟨st', gs, ch, rest, h⟩

/-- **The grafts moved into the host, as a definition** (Theorem 14.10): `st.graftOutNext r ds gs rest` has the
invariant and the value, the record keeps `rest`, and the map, the faces, the names of the corners and the other
records are kept. -/
theorem OpenInv.graftOutNext_spec (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) {r : D}
    {ds : List D} {gs rest : List CTree} (hv : (⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D) ∈ st.verts)
    (hg : ∀ g ∈ gs, g.leaves = []) :
    ∃ st' : OState D, st' = st.graftOutNext r ds gs rest ∧ OpenInv Kt letters decs PM st' ∧
      (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧
      st'.base = st.base ∧ st'.blacks = st.blacks ∧ st'.whites = st.whites ∧ st'.cname = st.cname ∧
      (⟨r, ds, .copy (CForest.ofList rest)⟩ : VRec D) ∈ st'.verts ∧ ∀ v ∈ st.verts, v.root ≠ r → v ∈ st'.verts := by
  have hpp := listSplit_spec hv
  have dat : GraftData st (listSplit st.verts ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩).1
      (listSplit st.verts ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩).2 r ds gs rest := ⟨hpp, hg⟩
  refine ⟨_, rfl, ⟨hst.inv.graftOut dat, OState.MarksOnce.graftOut hst.inv dat hst.marks,
    hst.roots.graftOut _ _ r ds gs rest, hst.supply⟩, OState.value_graftOut hst.inv dat laws, rfl, rfl, rfl, rfl,
    List.mem_append_right _ List.mem_cons_self, ?_⟩
  intro v hv' hne
  rw [hpp] at hv'
  exact mem_split_of_mem (mem_of_mem_split hv' fun h => hne (by rw [h]))

/-- **The grafts of a root moved into the host**: the leafless first children of the root COPY
vertex become fringes of the edge after the root; the invariant, the value and the marks are kept, and so are the
other records. -/
theorem OpenInv.graftOutAt (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) {r : D}
    {ds : List D} {gs rest : List CTree} (hv : (⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ : VRec D) ∈ st.verts)
    (hg : ∀ g ∈ gs, g.leaves = []) :
    ∃ st' : OState D, OpenInv Kt letters decs PM st' ∧ (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧
      st'.base = st.base ∧ st'.blacks = st.blacks ∧ st'.whites = st.whites ∧ st'.cname = st.cname ∧
      (⟨r, ds, .copy (CForest.ofList rest)⟩ : VRec D) ∈ st'.verts ∧ ∀ v ∈ st.verts, v.root ≠ r → v ∈ st'.verts :=
  let ⟨st', _, h⟩ := hst.graftOutNext_spec laws hv hg
  ⟨st', h⟩

/-- **The pass of a black corner, as a definition** (Theorem 14.10): with names `yf`, `ys` meeting `PassNames` in
the normal form for the pass at `k`, `st.passAtNext Kt r₀ ds T k yf ys` (with `T` the root COPY vertex over the stack
on the leaf of `k`) has the invariant and the value; the stack gains the strip `(dual of the interval word, the
interval legs, ys reversed)`; the fringes leave the edge after `k`; the white faces are listed from the dart opposite
`k`. -/
theorem OpenInv.passAtNext_spec (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) {r₀ k : D}
    {ds : List D} {ps : StripStack} {rest : List CTree}
    (hv : (⟨r₀, ds, .copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))⟩ : VRec D) ∈ st.verts)
    (hk : k ∈ ds) (hb : st.black k = true) (hne : st.S.right k ≠ st.S.left k)
    (hloop : st.S.left (st.S.left k) ≠ st.S.right (st.S.left k)) {yf ys : List ℕ}
    (hn : PassNames Kt (st.passNorm k) k yf ys) :
    ∃ (st' : OState D) (s : Word × List ℕ × List ℕ),
      st' = st.passAtNext Kt r₀ ds (.copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))) k yf ys ∧
      s = (WordNode.dualWord (intervalWord Kt (st.fringes (st.S.left k))), intervalLegs (st.fringes (st.S.left k)),
        ys.reverse) ∧
      OpenInv Kt letters decs PM st' ∧
      (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧ st'.base = st.base ∧
      st'.blacks.length = st.blacks.length ∧
      st'.whites.map (·.ds) = st.whites.map (fun w => w.ds.drop (turnTo (st.S.right (st.S.left k)) w.ds) ++
        w.ds.take (turnTo (st.S.right (st.S.left k)) w.ds)) ∧ st'.cname = st.cname ∧
      (⟨r₀, ds, .copy (CForest.ofList (stackOn (ps ++ [s]) (.leaf (st.cname k)) :: rest))⟩ : VRec D) ∈ st'.verts ∧
      (∀ v ∈ st.verts, v.root ≠ r₀ → v ∈ st'.verts) ∧ st'.fringes (st.S.left k) = [] ∧
      ∀ x, x ≠ st.S.left k → x ≠ st.S.right k → st'.fringes x = st.fringes x := by
  have hpp := listSplit_spec hv
  set pre := (listSplit st.verts ⟨r₀, ds, .copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))⟩).1
  set post := (listSplit st.verts ⟨r₀, ds, .copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))⟩).2
  obtain ⟨dat, inv', hval⟩ := hst.inv.passNext_of_names laws hpp hk hb hne hloop hn
  have hm' := OState.MarksOnce.passNext (hst.inv.passNorm k) dat (OState.MarksOnce.passNorm hst.inv hst.marks k)
  have hr' := OState.RootsFirst.passNext (Kt := Kt) (OState.RootsFirst.passNorm hst.roots k) pre post r₀ ds
    (.copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))) k yf ys
  refine ⟨(st.passNorm k).passNext Kt pre post r₀ ds
      (.copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))) k yf ys,
    (WordNode.dualWord (intervalWord Kt (st.fringes (st.S.left k))), intervalLegs (st.fringes (st.S.left k)),
      ys.reverse), rfl, rfl, ⟨inv', hm', hr', hst.supply⟩, hval, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · show (st.blacks.map fun L => L.rotate (turnTo (st.S.right k) L)).length = _
    rw [List.length_map]
  · show (((st.whites.map fun w => w.rotate st.deco (turnTo (st.S.right (st.S.left k)) w.ds)).map fun w =>
      (⟨w.ds, _⟩ : WRec D)).map (·.ds)) = _
    simp only [List.map_map]
    rfl
  · have hnd : (stackOn ps (.leaf (st.cname k)) :: rest).flatMap CTree.leaves |>.Nodup := by
      have h := hst.inv.leaves_nodup
      obtain ⟨A, B, e⟩ := List.append_of_mem hv
      rw [e, List.flatMap_append, List.flatMap_cons] at h
      have h' := (List.nodup_append.mp (List.nodup_append.mp h).2.1).1
      have hl : (CTree.copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))).leaves =
          (stackOn ps (.leaf (st.cname k)) :: rest).flatMap CTree.leaves := by
        simp only [CTree.leaves]
        exact CForest.leaves_ofList _
      rw [← hl]
      exact h'
    have hk' : st.cname k ∉ (CForest.ofList rest).leaves := by
      rw [CForest.leaves_ofList]
      rw [List.flatMap_cons, leaves_stackOn] at hnd
      exact (List.nodup_cons.mp hnd).1
    show _ ∈ pre ++ (⟨r₀, ds, OState.passTree Kt (st.passNorm k)
      (.copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))) k ys⟩ : VRec D) :: post
    have et : OState.passTree Kt (st.passNorm k)
        (.copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))) k ys =
        .copy (CForest.ofList (stackOn (ps ++ [(WordNode.dualWord (intervalWord Kt (st.fringes (st.S.left k))),
          intervalLegs (st.fringes (st.S.left k)), ys.reverse)]) (.leaf (st.cname k)) :: rest)) := by
      show CTree.copy ((CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest)).substAt (st.cname k) _) = _
      simp only [CForest.ofList, CForest.substAt, stackOn_substAt, CForest.substAt_of_not_mem _ _ _ hk',
        stackOn_append, cornerPassStrip, stackOn]
      rfl
    rw [et]
    exact List.mem_append_right _ List.mem_cons_self
  · intro v hv' hne'
    rw [hpp] at hv'
    exact mem_split_of_mem (mem_of_mem_split hv' fun h => hne' (by rw [h]))
  · show OState.passFringes (st.passNorm k) k yf (st.S.left k) = []
    unfold OState.passFringes
    exact Function.update_self _ _ _
  · intro x h₁ h₂
    show OState.passFringes (st.passNorm k) k yf x = st.fringes x
    unfold OState.passFringes
    change Function.update (Function.update st.fringes (st.S.right k) _) (st.S.left k) [] x = st.fringes x
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂]

/-- **A black corner passed across the fringes of the edge after it**: when its leaf carries a
stack under the root COPY vertex, the stack gains the strip of the pass, the fringes leave the edge after the corner,
the white faces are listed from the dart opposite the corner; the invariant, the value and the marks are kept, and so
are the other records. -/
theorem OpenInv.passAt (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) {r₀ k : D}
    {ds : List D} {ps : StripStack} {rest : List CTree}
    (hv : (⟨r₀, ds, .copy (CForest.ofList (stackOn ps (.leaf (st.cname k)) :: rest))⟩ : VRec D) ∈ st.verts)
    (hk : k ∈ ds) (hb : st.black k = true) (hne : st.S.right k ≠ st.S.left k)
    (hloop : st.S.left (st.S.left k) ≠ st.S.right (st.S.left k)) :
    ∃ (st' : OState D) (s : Word × List ℕ × List ℕ), OpenInv Kt letters decs PM st' ∧
      (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧ st'.base = st.base ∧
      st'.blacks.length = st.blacks.length ∧
      st'.whites.map (·.ds) = st.whites.map (fun w => w.ds.drop (turnTo (st.S.right (st.S.left k)) w.ds) ++
        w.ds.take (turnTo (st.S.right (st.S.left k)) w.ds)) ∧ st'.cname = st.cname ∧
      (⟨r₀, ds, .copy (CForest.ofList (stackOn (ps ++ [s]) (.leaf (st.cname k)) :: rest))⟩ : VRec D) ∈ st'.verts ∧
      (∀ v ∈ st.verts, v.root ≠ r₀ → v ∈ st'.verts) ∧ st'.fringes (st.S.left k) = [] ∧
      ∀ x, x ≠ st.S.left k → x ≠ st.S.right k → st'.fringes x = st.fringes x :=
  let ⟨st', s, _, _, h⟩ := hst.passAtNext_spec laws hv hk hb hne hloop
    (hst.inv.passNames_spec laws hst.supply (listSplit_spec hv) hk hb hne hloop)
  ⟨st', s, h⟩

end Stages

/-! ### Clearing at a white bigon -/

/-! ### The cleared state of a white bigon, as a definition -/

namespace OState

/-- **The record of `d`** after re-rooting at the white bigon `[d, φ d]`: its darts after the first two, and its
tree. -/
def wbRecX (st : OState D) (d : D) : List D × CTree :=
  @Classical.epsilon _ ⟨([], .leaf 0)⟩ fun p =>
    (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: p.1, p.2⟩ : VRec D) ∈ (st.wbRooted d).verts

/-- **The record of `φ d`** after re-rooting at the white bigon `[d, φ d]`: its darts after the first two, and its
tree. -/
def wbRecY (st : OState D) (d : D) : List D × CTree :=
  @Classical.epsilon _ ⟨([], .leaf 0)⟩ fun p =>
    (⟨facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: p.1, p.2⟩ : VRec D) ∈ (st.wbRooted d).verts

/-- The darts of the record of `d` at the white bigon. -/
def wbDsX (st : OState D) (d : D) : List D := st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: (st.wbRecX d).1

/-- The darts of the record of `φ d` at the white bigon. -/
def wbDsY (st : OState D) (d : D) : List D := st.S.right d :: st.S.left⁻¹ (st.S.right d) :: (st.wbRecY d).1

/-- **The root tree of `d` made bare** (with the fresh names `freshBlock` at its gaps). -/
def wbStage₂ (st : OState D) (d : D) : OState D :=
  (st.wbRooted d).bigonRootNext d (st.wbDsX d) (st.wbRecX d).2
    (freshBlock (st.wbRooted d).ltr (st.wbRooted d).rootBareAvoid)

/-- The parts of the bare root tree of `d`: grafts, the chain above the deleted corner, the others. -/
def wbPartsX (st : OState D) (d : D) : List CTree × CTree × List CTree :=
  bigonRootParts ((st.wbRecX d).2.pushNF (freshBlock (st.wbRooted d).ltr (st.wbRooted d).rootBareAvoid) [] []).1
    (st.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))

/-- **The root tree of `φ d` made bare** (with the fresh names `freshBlock` at its gaps). -/
def wbStage₃ (st : OState D) (d : D) : OState D :=
  (st.wbStage₂ d).bigonRootNext (facePerm st.S d) (st.wbDsY d) (st.wbRecY d).2
    (freshBlock (st.wbStage₂ d).ltr (st.wbStage₂ d).rootBareAvoid)

/-- The parts of the bare root tree of `φ d`. -/
def wbPartsY (st : OState D) (d : D) : List CTree × CTree × List CTree :=
  bigonRootParts ((st.wbRecY d).2.pushNF (freshBlock (st.wbStage₂ d).ltr (st.wbStage₂ d).rootBareAvoid) [] []).1
    (st.cname (st.S.left⁻¹ (st.S.right d)))

/-- **The grafts of both root trees moved into the host.** -/
def wbStage₅ (st : OState D) (d : D) : OState D :=
  ((st.wbStage₃ d).graftOutNext d (st.wbDsX d) (st.wbPartsX d).1 ((st.wbPartsX d).2.1 :: (st.wbPartsX d).2.2)).graftOutNext
    (facePerm st.S d) (st.wbDsY d) (st.wbPartsY d).1 ((st.wbPartsY d).2.1 :: (st.wbPartsY d).2.2)

/-- The root tree of `φ d` before the pass of its deleted corner. -/
def wbTreeY (st : OState D) (d : D) : CTree :=
  .copy (CForest.ofList (stackOn (st.wbPartsY d).2.1.chainStack (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) ::
    (st.wbPartsY d).2.2))

/-- The root tree of `d` before the pass of its deleted corner. -/
def wbTreeX (st : OState D) (d : D) : CTree :=
  .copy (CForest.ofList (stackOn (st.wbPartsX d).2.1.chainStack (.leaf (st.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) ::
    (st.wbPartsX d).2.2))

/-- **The deleted corner at `φ d` passed** (with the names `passNames`). -/
def wbStage₆ (Kt : OpenKit) (st : OState D) (d : D) : OState D :=
  (st.wbStage₅ d).passAtNext Kt (facePerm st.S d) (st.wbDsY d) (st.wbTreeY d) (st.S.left⁻¹ (st.S.right d))
    ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).1
    ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).2

/-- **The cleared state of the white bigon `[d, φ d]`** (Theorem 14.10): re-rooted at `d` and `φ d`, both root trees
made bare, their grafts moved into the host, and the two deleted corners passed. -/
def wbClear (Kt : OpenKit) (st : OState D) (d : D) : OState D :=
  (st.wbStage₆ Kt d).passAtNext Kt d (st.wbDsX d) (st.wbTreeX d) (st.S.left⁻¹ (st.S.left⁻¹ d))
    ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).1
    ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).2

/-- The stack on the leaf of the deleted corner at `d` in the cleared state. -/
def wbPsX (Kt : OpenKit) (st : OState D) (d : D) : StripStack :=
  (st.wbPartsX d).2.1.chainStack ++
    [(WordNode.dualWord (intervalWord Kt ((st.wbStage₆ Kt d).fringes (st.S.left (st.S.left⁻¹ (st.S.left⁻¹ d))))),
      intervalLegs ((st.wbStage₆ Kt d).fringes (st.S.left (st.S.left⁻¹ (st.S.left⁻¹ d)))),
      ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).2.reverse)]

/-- The stack on the leaf of the deleted corner at `φ d` in the cleared state. -/
def wbPsY (Kt : OpenKit) (st : OState D) (d : D) : StripStack :=
  (st.wbPartsY d).2.1.chainStack ++
    [(WordNode.dualWord (intervalWord Kt ((st.wbStage₅ d).fringes (st.S.left (st.S.left⁻¹ (st.S.right d))))),
      intervalLegs ((st.wbStage₅ d).fringes (st.S.left (st.S.left⁻¹ (st.S.right d)))),
      ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).2.reverse)]

/-- The map of the disk `[φ d, d]` in the cleared state. -/
def wbClearR (Kt : OpenKit) (st : OState D) (d : D) : List ℕ → ℂ :=
  @Classical.epsilon _ ⟨fun _ => 0⟩ fun R => (⟨[facePerm st.S d, d], R⟩ : WRec D) ∈ (st.wbClear Kt d).whites

end OState

section Clear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D} {d : D}

/-- The disk of a white bigon is an inner white face. -/
theorem WBAt.disk_mem (inv : StateInv Kt letters decs PM st) (h : WBAt st d) : ∃ w ∈ st.whites, d ∈ w.ds := by
  have cover := inv.records.face_cover d
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (hb | hw) | ho
  · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp hb
    have := (inv.records.blackCycle L hL).2 d hdL
    rw [h.white] at this
    exact absurd this (by decide)
  · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp hw
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    exact ⟨w, hw, hdL⟩
  · obtain ⟨L, hL, hdL⟩ := List.mem_flatten.mp ho
    exact absurd ⟨L, hL, hdL⟩ h.move.2.1

/-- **A white bigon stays one** on a state with the same map and colouring holding the disk among its inner faces. -/
theorem WBAt.of_base {st' : OState D} (h : WBAt st d) (hb : st'.base = st.base)
    (inv' : StateInv Kt letters decs PM st') (hd : ∃ w ∈ st'.whites, d ∈ w.ds) : WBAt st' d := by
  obtain ⟨w, hw, hdw⟩ := hd
  have hout := inv'.not_outer_of_white hw hdw
  rw [← OState.rebase_eq hb]
  exact ⟨⟨h.move.1, hout, h.move.2.2⟩, h.white, h.shoreL⟩

omit [Fintype D] [DecidableEq D] in
/-- An inner white face is kept by white faces listed alike. -/
theorem mem_whites_of_map {ws ws' : List (WRec D)} {f : List D → List D} (hw : ws'.map (·.ds) = ws.map fun w => f w.ds)
    {w : WRec D} (hm : w ∈ ws) : ∃ w' ∈ ws', w'.ds = f w.ds := by
  have h : f w.ds ∈ ws'.map (·.ds) := by
    rw [hw]
    exact List.mem_map_of_mem (f := fun w : WRec D => f w.ds) hm
  obtain ⟨w', hw', e⟩ := List.mem_map.mp h
  exact ⟨w', hw', e⟩

omit [Fintype D] [DecidableEq D] in
/-- A rotated list has the same members. -/
theorem mem_drop_append_take {x : D} {l : List D} (k : ℕ) : x ∈ l.drop k ++ l.take k ↔ x ∈ l := by
  rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]

/-- **The cleared state of a white bigon, as a definition** (Theorem 14.10): `st.wbClear Kt d` has the invariant and
the value; each root tree is one COPY vertex whose first child is the stack (`wbPsX`, `wbPsY`) on the leaf of its
deleted corner; the two edges of the disk carry no fringes; the disk is listed `[φ d, d]` with the map `wbClearR`;
the map, the names of the corners and the number of black faces are kept. -/
theorem WBAt.wbClear_spec (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) (h : WBAt st d) :
    OpenInv Kt letters decs PM (st.wbClear Kt d) ∧ (∀ m₁ m₂, (st.wbClear Kt d).value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧
      (st.wbClear Kt d).base = st.base ∧ (st.wbClear Kt d).blacks.length = st.blacks.length ∧
      (st.wbClear Kt d).cname = st.cname ∧
      (⟨[facePerm st.S d, d], st.wbClearR Kt d⟩ : WRec D) ∈ (st.wbClear Kt d).whites ∧
      (⟨d, st.wbDsX d, .copy (CForest.ofList
        (stackOn (st.wbPsX Kt d) (.leaf (st.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: (st.wbPartsX d).2.2))⟩ : VRec D) ∈
        (st.wbClear Kt d).verts ∧
      (⟨facePerm st.S d, st.wbDsY d, .copy (CForest.ofList
        (stackOn (st.wbPsY Kt d) (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) :: (st.wbPartsY d).2.2))⟩ : VRec D) ∈
        (st.wbClear Kt d).verts ∧
      (st.wbClear Kt d).fringes (st.S.right d) = [] ∧ (st.wbClear Kt d).fringes (st.S.left⁻¹ d) = [] := by
  have inv := hst.inv
  have hne₁ : facePerm st.S d ≠ d := h.phi_ne
  -- re-rooted at `d` and `φ d`
  have hst₁ := hst.wbRooted h
  have h₁ : WBAt (st.wbRooted d) d := ⟨h.move, h.white, h.shoreL⟩
  have hx₁ : (⟨d, st.wbDsX d, (st.wbRecX d).2⟩ : VRec D) ∈ (st.wbRooted d).verts := by
    obtain ⟨dsx, Tx, hm⟩ := h.rooted_x inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: p.1, p.2⟩ : VRec D) ∈ (st.wbRooted d).verts)
      ⟨(dsx, Tx), hm⟩
  have hy₁ : (⟨facePerm st.S d, st.wbDsY d, (st.wbRecY d).2⟩ : VRec D) ∈ (st.wbRooted d).verts := by
    obtain ⟨dsy, Ty, hm⟩ := h.rooted_y inv
    exact Classical.epsilon_spec (p := fun p : List D × CTree =>
      (⟨facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: p.1, p.2⟩ : VRec D) ∈
        (st.wbRooted d).verts) ⟨(dsy, Ty), hm⟩
  obtain ⟨w₀, hw₀, hdw₀⟩ := h.disk_mem inv
  have hlegs₁ := h₁.disk_legs hst₁.inv (w := w₀) hw₀ hdw₀
  -- the root tree of `x`
  obtain ⟨st₂, gsx, chx, restx, est₂, hpx, hst₂, val₂, base₂, blacks₂, whites₂, cname₂, hx₂, hgx, hchx, oth₂⟩ :=
    hst₁.bigonRootNext_spec laws hx₁ hlegs₁.1 (freshBlock_spec hst₁.supply _)
  have base₂' : st₂.base = st.base := base₂
  have hS₂ : st₂.S = st.S := OState.S_of_base base₂'
  have hy₂ := oth₂ _ hy₁ hne₁
  obtain ⟨w₂, hw₂, ew₂⟩ := mem_whites_of_map (f := id) whites₂ hw₀
  have hdw₂ : d ∈ w₂.ds := by rw [ew₂]; exact hdw₀
  have h₂ := h.of_base base₂' hst₂.inv ⟨w₂, hw₂, hdw₂⟩
  have hlegs₂ := h₂.disk_legs hst₂.inv hw₂ hdw₂
  rw [hS₂] at hlegs₂
  -- the root tree of `y`
  obtain ⟨st₃, gsy, chy, resty, est₃, hpy, hst₃, val₃, base₃, blacks₃, whites₃, cname₃, hy₃, hgy, hchy, oth₃⟩ :=
    hst₂.bigonRootNext_spec laws hy₂ hlegs₂.2 (freshBlock_spec hst₂.supply _)
  have hx₃ := oth₃ _ hx₂ hne₁.symm
  obtain ⟨w₃, hw₃, ew₃⟩ := mem_whites_of_map (f := id) whites₃ hw₂
  -- the grafts
  obtain ⟨st₄, est₄, hst₄, val₄, base₄, blacks₄, whites₄, cname₄, hx₄, oth₄⟩ := hst₃.graftOutNext_spec laws hx₃ hgx
  have hy₄ := oth₄ _ hy₃ hne₁
  obtain ⟨st₅, est₅, hst₅, val₅, base₅, blacks₅, whites₅, cname₅, hy₅, oth₅⟩ := hst₄.graftOutNext_spec laws hy₄ hgy
  have hx₅ := oth₅ _ hx₄ hne₁.symm
  have hw₅ : w₃ ∈ st₅.whites := by rw [whites₅, whites₄]; exact hw₃
  have base₅' : st₅.base = st.base := base₅.trans (base₄.trans (base₃.trans base₂'))
  have hS₅ : st₅.S = st.S := OState.S_of_base base₅'
  have hc₅ : st₅.cname = st.cname := cname₅.trans (cname₄.trans (cname₃.trans cname₂))
  -- the stages are the definitions
  have e₂ : st₂ = st.wbStage₂ d := est₂
  have epx : (gsx, chx, restx) = st.wbPartsX d := hpx
  have e₃ : st₃ = st.wbStage₃ d := by rw [est₃, e₂]; rfl
  have epy : (gsy, chy, resty) = st.wbPartsY d := by rw [hpy, e₂]; rfl
  have e₅ : st₅ = st.wbStage₅ d := by
    rw [est₅, est₄, e₃]
    show _ = ((st.wbStage₃ d).graftOutNext d (st.wbDsX d) (st.wbPartsX d).1
      ((st.wbPartsX d).2.1 :: (st.wbPartsX d).2.2)).graftOutNext (facePerm st.S d) (st.wbDsY d) (st.wbPartsY d).1
        ((st.wbPartsY d).2.1 :: (st.wbPartsY d).2.2)
    rw [← epx, ← epy]
    rfl
  -- the chains as stacks
  have hc₂ : st₂.cname = st.cname := cname₂
  have hc₁ : (st.wbRooted d).cname = st.cname := rfl
  have echx := hchx.eq_chainStack
  have echy := hchy.eq_chainStack
  rw [hc₁] at echx
  rw [hc₂] at echy
  have hy₅' : (⟨facePerm st.S d, st.wbDsY d, .copy (CForest.ofList
      (stackOn chy.chainStack (.leaf (st₅.cname (st.S.left⁻¹ (st.S.right d)))) :: resty))⟩ : VRec D) ∈ st₅.verts := by
    rw [hc₅, ← echy]
    exact hy₅
  -- the pass of the deleted `Q`
  have hkb : st.S.left⁻¹ (st.S.right d) ∈ st.wbDsY d := by simp [OState.wbDsY]
  have hbkb : st₅.black (st.S.left⁻¹ (st.S.right d)) = true := by
    rw [OState.black_of_base base₅']; exact h.black_kb
  have hnekb : st₅.S.right (st.S.left⁻¹ (st.S.right d)) ≠ st₅.S.left (st.S.left⁻¹ (st.S.right d)) :=
    WBAt.right_ne_left st₅ _
  have hlkb : st₅.S.left (st₅.S.left (st.S.left⁻¹ (st.S.right d))) ≠
      st₅.S.right (st₅.S.left (st.S.left⁻¹ (st.S.right d))) := by
    rw [hS₅]; exact h.loop_kb
  obtain ⟨st₆, sy, est₆, esy, hst₆, val₆, base₆, blacks₆, whites₆, cname₆, hy₆, oth₆, fr₆, fr₆'⟩ :=
    hst₅.passAtNext_spec laws hy₅' hkb hbkb hnekb hlkb
      (hst₅.inv.passNames_spec laws hst₅.supply (listSplit_spec hy₅') hkb hbkb hnekb hlkb)
  have hx₆ := oth₆ _ hx₅ hne₁.symm
  have base₆' : st₆.base = st.base := base₆.trans base₅'
  have hS₆ : st₆.S = st.S := OState.S_of_base base₆'
  have hc₆ : st₆.cname = st.cname := cname₆.trans hc₅
  rw [hS₅, left_left_inv] at fr₆
  -- the pass of the deleted `P`
  have hx₆' : (⟨d, st.wbDsX d, .copy (CForest.ofList
      (stackOn chx.chainStack (.leaf (st₆.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ st₆.verts := by
    rw [hc₆, ← echx]
    exact hx₆
  have hkz : st.S.left⁻¹ (st.S.left⁻¹ d) ∈ st.wbDsX d := by simp [OState.wbDsX]
  have hbkz : st₆.black (st.S.left⁻¹ (st.S.left⁻¹ d)) = true := by
    rw [OState.black_of_base base₆']; exact h.black_kz
  have hnekz : st₆.S.right (st.S.left⁻¹ (st.S.left⁻¹ d)) ≠ st₆.S.left (st.S.left⁻¹ (st.S.left⁻¹ d)) :=
    WBAt.right_ne_left st₆ _
  have hlkz : st₆.S.left (st₆.S.left (st.S.left⁻¹ (st.S.left⁻¹ d))) ≠
      st₆.S.right (st₆.S.left (st.S.left⁻¹ (st.S.left⁻¹ d))) := by
    rw [hS₆]; exact h.loop_kz
  obtain ⟨st₇, sx, est₇, esx, hst₇, val₇, base₇, blacks₇, whites₇, cname₇, hx₇, oth₇, fr₇, fr₇'⟩ :=
    hst₆.passAtNext_spec laws hx₆' hkz hbkz hnekz hlkz
      (hst₆.inv.passNames_spec laws hst₆.supply (listSplit_spec hx₆') hkz hbkz hnekz hlkz)
  have hy₇ := oth₇ _ hy₆ hne₁
  have base₇' : st₇.base = st.base := base₇.trans base₆'
  have hc₇ : st₇.cname = st.cname := cname₇.trans hc₆
  rw [hS₆, left_left_inv] at fr₇
  -- the last stages are the definitions
  have e₆ : st₆ = st.wbStage₆ Kt d := by
    rw [est₆, e₅]
    show _ = (st.wbStage₅ d).passAtNext Kt (facePerm st.S d) (st.wbDsY d) (.copy (CForest.ofList
      (stackOn (st.wbPartsY d).2.1.chainStack (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) ::
        (st.wbPartsY d).2.2))) (st.S.left⁻¹ (st.S.right d))
      ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).1
      ((st.wbStage₅ d).passNames Kt (st.S.left⁻¹ (st.S.right d))).2
    rw [← epy]
    rfl
  have e₇ : st₇ = st.wbClear Kt d := by
    rw [est₇, e₆]
    show _ = (st.wbStage₆ Kt d).passAtNext Kt d (st.wbDsX d) (.copy (CForest.ofList
      (stackOn (st.wbPartsX d).2.1.chainStack (.leaf (st.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) ::
        (st.wbPartsX d).2.2))) (st.S.left⁻¹ (st.S.left⁻¹ d))
      ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).1
      ((st.wbStage₆ Kt d).passNames Kt (st.S.left⁻¹ (st.S.left⁻¹ d))).2
    rw [← epx]
    rfl
  -- the fringes of the first edge of the disk stay empty
  have fr₇₁ : st₇.fringes (st.S.right d) = [] := by
    rw [fr₇' _ ?_ ?_, fr₆]
    · rw [hS₆, left_left_inv]
      intro e
      have := congrArg st.C.shore e
      rw [h.shore_b, shore_left_inv, h.shoreL] at this
      exact absurd this (by decide)
    · rw [hS₆]
      intro e
      have e' := congrArg st.S.right e
      rw [st.C.pairInvolutive, st.C.pairInvolutive] at e'
      have h3 : st.S.left (st.S.left d) = d := by
        conv_lhs => rw [e']
        simp only [left_left_inv]
      exact h.left_left_ne h3
  -- the disk, listed `[φ d, d]`
  obtain ⟨w₆, hw₆, ew₆⟩ := mem_whites_of_map (f := fun L => L.drop (turnTo (st₅.S.right (st₅.S.left
    (st.S.left⁻¹ (st.S.right d)))) L) ++ L.take (turnTo (st₅.S.right (st₅.S.left (st.S.left⁻¹ (st.S.right d)))) L))
    whites₆ hw₅
  have hdw₆ : d ∈ w₆.ds := by rw [ew₆, mem_drop_append_take, ew₃, ew₂]; exact hdw₀
  have h₆ := h.of_base base₆' hst₆.inv ⟨w₆, hw₆, hdw₆⟩
  have hds₆ := h₆.disk_ds hst₆.inv hw₆ hdw₆
  rw [hS₆] at hds₆
  obtain ⟨w₇, hw₇, ew₇⟩ := mem_whites_of_map (f := fun L => L.drop (turnTo (st₆.S.right (st₆.S.left
    (st.S.left⁻¹ (st.S.left⁻¹ d)))) L) ++ L.take (turnTo (st₆.S.right (st₆.S.left (st.S.left⁻¹ (st.S.left⁻¹ d)))) L))
    whites₇ hw₆
  have hds₇ : w₇.ds = [facePerm st.S d, d] := by
    rw [ew₇, hS₆, ← h.right_phi, left_left_inv, st.C.pairInvolutive]
    rcases hds₆ with e | e <;> rw [e]
    · have ht : turnTo (facePerm st.S d) [d, facePerm st.S d] = 1 := by
        unfold turnTo
        rw [ite_eq_left (by simp), List.idxOf_cons_ne _ hne₁.symm, List.idxOf_cons_self]
      rw [ht]
      rfl
    · have ht : turnTo (facePerm st.S d) [facePerm st.S d, d] = 0 := by
        unfold turnTo
        rw [ite_eq_left (by simp)]
        simp
      rw [ht]
      rfl
  have hw₇' : (⟨[facePerm st.S d, d], w₇.R⟩ : WRec D) ∈ st₇.whites := by
    rw [← hds₇]
    exact hw₇
  -- the stacks are the definitions
  have epsx : chx.chainStack ++ [sx] = st.wbPsX Kt d := by
    rw [esx, e₆]
    show _ = (st.wbPartsX d).2.1.chainStack ++ _
    rw [← epx]
    rfl
  have epsy : chy.chainStack ++ [sy] = st.wbPsY Kt d := by
    rw [esy, e₅]
    show _ = (st.wbPartsY d).2.1.chainStack ++ _
    rw [← epy]
    rfl
  have erx : restx = (st.wbPartsX d).2.2 := by rw [← epx]
  have ery : resty = (st.wbPartsY d).2.2 := by rw [← epy]
  subst e₇
  refine ⟨hst₇, fun m₁ m₂ => ?_, base₇', ?_, hc₇, ?_, ?_, ?_, fr₇₁, fr₇⟩
  · rw [val₇, val₆, val₅, val₄, val₃, val₂, OState.value_wbRooted inv h laws]
  · rw [blacks₇, blacks₆, blacks₅, blacks₄, blacks₃, blacks₂]
    rfl
  · exact Classical.epsilon_spec (p := fun R => (⟨[facePerm st.S d, d], R⟩ : WRec D) ∈ (st.wbClear Kt d).whites)
      ⟨_, hw₇'⟩
  · rw [← epsx, ← erx, ← hc₆]
    exact hx₇
  · rw [← epsy, ← ery, ← hc₅]
    exact hy₇

/-- **The two root trees of a white bigon cleared**: after re-rooting at `d` and `φ d`, making both root
trees bare, transferring their grafts and passing the two deleted corners, each root tree is one COPY vertex whose
first child is the stack on the leaf of its deleted corner, the two edges of the disk carry no fringes, and the disk is
listed `[φ d, d]`; the invariant, the value, the marks, the map, the names of the corners and the number of black faces
are kept. -/
theorem WBAt.clear (laws : KitLaws Kt letters decs) (hst : OpenInv Kt letters decs PM st) (h : WBAt st d) :
    ∃ (st' : OState D) (dsx dsy : List D) (psx psy : StripStack) (restx resty : List CTree) (R : List ℕ → ℂ),
      OpenInv Kt letters decs PM st' ∧ (∀ m₁ m₂, st'.value Kt m₁ m₂ = st.value Kt m₁ m₂) ∧ st'.base = st.base ∧
      st'.blacks.length = st.blacks.length ∧ st'.cname = st.cname ∧
      (⟨[facePerm st.S d, d], R⟩ : WRec D) ∈ st'.whites ∧
      (⟨d, st.S.left⁻¹ d :: st.S.left⁻¹ (st.S.left⁻¹ d) :: dsx, .copy (CForest.ofList
        (stackOn psx (.leaf (st.cname (st.S.left⁻¹ (st.S.left⁻¹ d)))) :: restx))⟩ : VRec D) ∈ st'.verts ∧
      (⟨facePerm st.S d, st.S.right d :: st.S.left⁻¹ (st.S.right d) :: dsy, .copy (CForest.ofList
        (stackOn psy (.leaf (st.cname (st.S.left⁻¹ (st.S.right d)))) :: resty))⟩ : VRec D) ∈ st'.verts ∧
      st'.fringes (st.S.right d) = [] ∧ st'.fringes (st.S.left⁻¹ d) = [] :=
  ⟨_, _, _, _, _, _, _, _, h.wbClear_spec laws hst⟩

end Clear

end SymPlGH.Decision.Even.Open

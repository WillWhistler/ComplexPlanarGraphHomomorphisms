module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadTree

/-!
# The cleaning after the contraction with a leg that ends nowhere (Lemma 14.8 with Lemma 14.23)

When the tree of `x` is a leg that ends nowhere, the merged tree after the contraction is the strip of the moved
interval over an empty COPY vertex, or over a COPY vertex of three empty COPY vertices, beside the tree of `x'`. The
cleaning first removes the empty COPY vertices below the strip, which have no legs and keep the face data
(`OState.facesKept_dropGhost₁_nil`, `OState.drop_head_iter`), then the strip, a ghost whose legs are the strip legs
reversed and the old legs of the interval (`OState.drop_head_last`); after it the ghosts are legless, and the rest of
the cleaning keeps the face data (`M2Run.dead_clean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked

/-- A forest of `k` empty COPY vertices. -/
def nilsF : ℕ → CForest
  | 0 => .nil
  | k + 1 => .cons (.copy .nil) (nilsF k)

/-- **The merged tree of a contraction**: the strip of the moved interval over `X`, beside `X'`. -/
def m2HeadTree (W : Word) (a b : List ℕ) (X X' : CTree) : CTree := .copy (.cons (.strip W a b X) (.cons X' .nil))

variable {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit)

namespace OState

/-- **Removing a ghost without legs keeps the face data.** -/
theorem facesKept_dropGhost₁_nil {st : OState D} (hgl : st.ghostLegs = []) : FacesKept st (st.dropGhost₁ Kt) := by
  have hseg : (st.dropGhost₁ Kt).seg = st.seg := by
    show (fun d => (st.seg d).filter (ghostKeep st.ghostLegs)) = st.seg
    rw [hgl]
    funext d
    exact filter_ghostKeep_nil _
  refine ⟨hseg, fun _ => rfl, ?_, ?_, fun ℓ => ?_⟩
  · show (st.whites.map fun w => (⟨w.ds, ghostCap Kt.dim st.ghostY st.ghostLegs
      (itemLegs (st.deco.reading w.ds)) w.R⟩ : WRec D)) = st.whites
    rw [hgl]
    simp only [ghostCap_nil]
    exact List.map_id' _
  · exact Frame.outerReading_congr_pieces rfl
      fun P _ => Deco.pieceReading_congr_fringeLegs st.deco (st.dropGhost₁ Kt).deco rfl hseg (fun _ => rfl) P
  · show st.ghostOuterAt Kt st.ghostLegs st.ghostY _ = _
    rw [hgl]
    exact ghostOuterAt_nil Kt st _ ℓ

variable {st : OState D} {y : D} {ds : List D} {tl : List (VRec D)} {W : Word} {a b : List ℕ} {X' : CTree}

/-- **One empty COPY vertex below the strip removed.** -/
theorem drop_head_step {k : ℕ} (hv : st.verts = ⟨y, ds, m2HeadTree W a b (.copy (nilsF (k + 1))) X'⟩ :: tl) :
    st.dropGhost Kt = st.dropGhost₁ Kt ∧
      (st.dropGhost₁ Kt).verts = ⟨y, ds, m2HeadTree W a b (.copy (nilsF k)) X'⟩ :: tl ∧ st.ghostLegs = [] := by
  have hg : (m2HeadTree W a b (.copy (nilsF (k + 1))) X').hasGhost = true := by
    simp [m2HeadTree, nilsF, CTree.hasGhost, CForest.hasGhost, CTree.isGhost]
  refine ⟨?_, ?_, ?_⟩
  · unfold OState.dropGhost
    rw [if_pos (by rw [hv]; simp [hg])]
  · show ghostVerts st.verts = _
    rw [hv]
    simp only [ghostVerts, hg, ↓reduceIte]
    simp [m2HeadTree, CTree.dropGhost, CForest.dropGhost, CTree.isGhost, CTree.hasGhost,
      CForest.hasGhost, nilsF]
  · unfold OState.ghostLegs
    rw [hv]
    simp only [ghostOf, hg, ↓reduceIte]
    simp [m2HeadTree, CTree.theGhost, CForest.theGhost, CTree.isGhost, CTree.hasGhost,
      CForest.hasGhost, nilsF, CTree.legs, CForest.legs]

/-- **The strip removed**: a ghost with the legs of its two sides and the dual word of the strip. -/
theorem drop_head_last (hv : st.verts = ⟨y, ds, m2HeadTree W a b (.copy .nil) X'⟩ :: tl) :
    st.dropGhost Kt = st.dropGhost₁ Kt ∧ (st.dropGhost₁ Kt).verts = ⟨y, ds, .copy (.cons X' .nil)⟩ :: tl ∧
      st.ghostLegs = a ++ b ∧ st.ghostY = WordNode.dualWord W ∧ ghostOf st.verts = .strip W a b (.copy .nil) := by
  have hg : (m2HeadTree W a b (.copy .nil) X').hasGhost = true := by
    simp [m2HeadTree, CTree.hasGhost, CForest.hasGhost, CTree.isGhost]
  have hgo : ghostOf st.verts = .strip W a b (.copy .nil) := by
    rw [hv]
    simp only [ghostOf, hg, ↓reduceIte]
    simp [m2HeadTree, CTree.theGhost, CForest.theGhost, CTree.isGhost]
  refine ⟨?_, ?_, ?_, ?_, hgo⟩
  · unfold OState.dropGhost
    rw [if_pos (by rw [hv]; simp [hg])]
  · show ghostVerts st.verts = _
    rw [hv]
    simp only [ghostVerts, hg, ↓reduceIte]
    simp [m2HeadTree, CTree.dropGhost, CForest.dropGhost, CTree.isGhost]
  · unfold OState.ghostLegs; rw [hgo]; simp [CTree.legs, CForest.legs]
  · unfold OState.ghostY; rw [hgo]; simp [CTree.ghostWord]

/-- **The empty COPY vertices below the strip removed**, keeping the face data. -/
theorem drop_head_iter : ∀ (k : ℕ) {st : OState D},
    st.verts = ⟨y, ds, m2HeadTree W a b (.copy (nilsF k)) X'⟩ :: tl →
    FacesKept st ((OState.dropGhost Kt)^[k] st) ∧
      ((OState.dropGhost Kt)^[k] st).verts = ⟨y, ds, m2HeadTree W a b (.copy .nil) X'⟩ :: tl ∧
      ((OState.dropGhost Kt)^[k] st).S = st.S ∧ ((OState.dropGhost Kt)^[k] st).pieces = st.pieces ∧
      ((OState.dropGhost Kt)^[k] st).blacks = st.blacks ∧ ((OState.dropGhost Kt)^[k] st).fringes = st.fringes ∧
      ((OState.dropGhost Kt)^[k] st).ltr = st.ltr
  | 0, st, hv => ⟨FacesKept.refl st, hv, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, st, hv => by
    obtain ⟨e₁, e₂, e₃⟩ := drop_head_step Kt hv
    rw [Function.iterate_succ_apply, e₁]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := drop_head_iter k e₂
    exact ⟨(facesKept_dropGhost₁_nil Kt e₃).trans h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

theorem size_m2HeadTree (k : ℕ) : k + 1 ≤ (m2HeadTree W a b (.copy (nilsF k)) X').size := by
  have : ∀ k, (nilsF k).size = k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [CTree.size, nilsF, CForest.size] at ih ⊢
      omega
  simp only [m2HeadTree, CTree.size, CForest.size, this]
  omega

end OState

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The cleaning after the contraction at a leg that ends nowhere**: a state keeping the face data of the state
after the contraction, whose first ghost is the strip of the moved interval over an empty COPY vertex, and whose
removal is followed by a cleaning that keeps the face data. -/
theorem M2Run.dead_clean (hu : UInv Kt letters decs PM st) (hc : st.Clean) (R : M2Run Kt K letters decs PM r nm d st)
    (htx : r.m2Tx d = .equality .nil) :
    ∃ (k : ℕ) (s : OState (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart), s = (OState.dropGhost Kt)^[k] R.next ∧
      (∃ y ds tl, s.verts = ⟨y, ds, m2HeadTree (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) R.ys.reverse
        (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) (.copy .nil)
        ((st.liftAt R.c).m2X' R.x₀).tree.stripMarks⟩ :: tl) ∧ OState.FacesKept R.next s ∧
      s.S = R.next.S ∧ s.pieces = R.next.pieces ∧ s.ltr = R.next.ltr ∧
      s.ghostLegs = R.ys.reverse ++ intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) ∧
      s.ghostY = WordNode.dualWord (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) ∧
      ghostOf s.verts = .strip (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) R.ys.reverse
        (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) (.copy .nil) ∧
      OState.FacesKept (s.dropGhost₁ Kt) (R.next.clean₃ Kt) := by
  obtain ⟨y₀, ds₀, -, hhead⟩ := R.next_verts_head
  set N := (st.liftAt R.c).m2Norm R.x₀ with hN
  set W := intervalWord Kt (N.m2Fz R.x₀)
  set X := ((st.liftAt R.c).m2X R.x₀).tree.stripMarks with hX
  set X' := ((st.liftAt R.c).m2X' R.x₀).tree.stripMarks with hX'
  have hT : (N.m2Merged Kt R.x₀ R.ys).tree.stripMarks =
      m2HeadTree W R.ys.reverse (intervalLegs (N.m2Fz R.x₀)) X X' := rfl
  obtain ⟨k, hk⟩ : ∃ k, X = .copy (nilsF k) := by
    rcases R.dead_X hu hc htx with h | h
    · exact ⟨0, h⟩
    · exact ⟨3, h⟩
  rw [hT, hk] at hhead
  obtain ⟨hK₁, hv₁, hS₁, hp₁, hb₁, hf₁, hl₁⟩ := OState.drop_head_iter Kt k hhead
  set s := (OState.dropGhost Kt)^[k] R.next with hs
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := OState.drop_head_last Kt hv₁
  obtain ⟨hrest, hX'l, hfr⟩ := R.next_legless_rest hu hc
  have hleg : (s.dropGhost₁ Kt).LeglessGhosts := by
    refine ⟨fun v hv => ?_, fun y hy f hf => ?_⟩
    · rw [e₂] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨hX'l, trivial⟩
      · refine hrest v ?_
        rw [hhead]; exact hv
    · have hy' : y ∈ R.next.blacks.flatten := by
        have : (s.dropGhost₁ Kt).blacks = s.blacks := rfl
        rw [this, hb₁] at hy; exact hy
      have hf' : f ∈ R.next.fringes y := by
        have : (s.dropGhost₁ Kt).fringes = s.fringes := rfl
        rw [this, hf₁] at hf; exact hf
      exact hfr y hy' f hf'
  have hsize : k + 1 ≤ ghostSize R.next := by
    have h1 := OState.size_m2HeadTree (W := W) (a := R.ys.reverse) (b := intervalLegs (N.m2Fz R.x₀)) (X' := X') k
    unfold ghostSize vertsSize
    rw [hhead]
    simp only [List.map_cons, List.sum_cons]
    omega
  refine ⟨k, s, rfl, ⟨_, _, _, hv₁⟩, hK₁, hS₁, hp₁, hl₁, e₃, e₄, e₅, ?_⟩
  have hit : OState.dropGhosts Kt R.next =
      (OState.dropGhost Kt)^[ghostSize R.next - (k + 1)] (s.dropGhost₁ Kt) := by
    unfold OState.dropGhosts
    rw [show ghostSize R.next = (ghostSize R.next - (k + 1)) + 1 + k by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply, ← hs, e₁]
    congr 1
    omega
  obtain ⟨a₁, b₁⟩ := OState.dropGhosts_iter_legless Kt (ghostSize R.next - (k + 1)) hleg
  rw [← hit] at a₁ b₁
  obtain ⟨c₁, -⟩ := OState.dropGhosts_legless Kt (OState.leglessGhosts_wrapRoot b₁)
  exact (a₁.trans (OState.facesKept_wrapRoot _)).trans c₁

end SymPlGH.Paper.Section14Record

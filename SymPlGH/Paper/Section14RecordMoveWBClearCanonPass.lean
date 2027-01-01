module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanon
public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreeStages
public import SymPlGH.Decision.Even.Open.StateWBClear

/-!
# The canonical cleaned state across the pass of a corner: the records (proof of Theorem 14.10, `Clearing`)

The pass of the black corner `k` (`OState.passNext` from the normal form for the pass, `OState.passNorm`) of a marked
state whose fringes along the black faces hold no ghost: the ghosts of the state are ghosts of its trees, untouched
by the pass (the strip of the pass is a clean graft at the leaf of `k`, `pass_ghostList`), the names of the pass and
the old legs of the interval are no ghost legs; so the canonical cleaned state after the pass has the records, the
fringes and the white corners of the pass taken on the canonical cleaned state before it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The strip of the pass at a leaf other than the marks is a clean graft. -/
theorem cornerPassStrip_clean (Y : Word) (y ys : List ℕ) {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) :
    CleanGraft (cornerPassStrip Y y ys k) :=
  ⟨rfl, rfl, rfl, by simp [cornerPassStrip, CTree.leaves, Ne.symm h₁],
    by simp [cornerPassStrip, CTree.leaves, Ne.symm h₂]⟩

/-- The darts of the black faces in the normal form for the pass are the darts of the black faces. -/
theorem passNorm_mem_blacks (s : OState D) (k e : D) :
    e ∈ (s.passNorm k).blacks.flatten ↔ e ∈ s.blacks.flatten := by
  show e ∈ (s.blacks.map fun L => L.rotate (turnTo (s.S.right k) L)).flatten ↔ _
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, he⟩; exact ⟨L, hL, List.mem_rotate.mp he⟩
  · rintro ⟨L, hL, he⟩; exact ⟨_, ⟨L, hL, rfl⟩, List.mem_rotate.mpr he⟩

theorem any_fringeHasGhost_append {A B : List (Bool × CTree)} (hA : A.any fringeHasGhost = false)
    (hB : B.any fringeHasGhost = false) : (A ++ B).any fringeHasGhost = false := by
  rw [List.any_append, hA, hB]; rfl

section Pass

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {s : OState D} (inv : StateInv Kt letters decs PM s) {pre post : List (VRec D)} {r₀ : D} {ds : List D}
  {T : CTree} {k : D} {yf ys : List ℕ}
  (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
  (hfr : ∀ e ∈ s.blacks.flatten, (s.fringes e).any fringeHasGhost = false)

include dat hfr in
/-- **The fringes after the pass hold no ghost** along the black faces. -/
theorem pass_fringes_noGhost : ∀ e ∈ ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).blacks.flatten,
    (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).fringes e).any fringeHasGhost = false := by
  intro e he
  have he' : e ∈ s.blacks.flatten := (passNorm_mem_blacks s k e).mp he
  have ha : s.S.right k ∈ s.blacks.flatten := (passNorm_mem_blacks s k _).mp dat.a_mem
  have hb : s.S.left k ∈ s.blacks.flatten := (passNorm_mem_blacks s k _).mp dat.b_mem
  show (Function.update (Function.update s.fringes (s.S.right k)
    (s.fringes (s.S.right k) ++ m2Renamed (s.fringes (s.S.left k)) yf)) (s.S.left k) [] e).any fringeHasGhost = false
  by_cases h₁ : e = s.S.left k
  · subst h₁; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h₁]
    by_cases h₂ : e = s.S.right k
    · subst h₂
      rw [Function.update_self]
      exact any_fringeHasGhost_append (hfr _ ha) (m2Renamed_noGhost (hfr _ hb) yf)
    · rw [Function.update_of_ne h₂]; exact hfr e he'

include hfr in
/-- The fringes of the canonical state before the pass are those of the state. -/
theorem canon_fringes_pass : (s.canon Kt).fringes = s.fringes := canon_fringes_of_noGhost hfr

include dat hfr in
/-- **The fringes of the canonical state after the pass.** -/
theorem canon_pass_fringes :
    (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).fringes =
      Function.update (Function.update (s.canon Kt).fringes (s.S.right k)
        ((s.canon Kt).fringes (s.S.right k) ++ m2Renamed ((s.canon Kt).fringes (s.S.left k)) yf)) (s.S.left k) [] := by
  rw [canon_fringes_of_noGhost (pass_fringes_noGhost dat hfr), canon_fringes_of_noGhost hfr]
  rfl

include inv dat hfr in
/-- **The ghosts are unchanged by the pass**: ghosts of the trees only, and the strip of the pass is a clean graft. -/
theorem pass_ghostList : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.ghostList = s.strip.ghostList := by
  have hk := inv.cname_mark k dat.black
  unfold OState.ghostList
  have f₁ : (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.blacks.flatten.flatMap fun e =>
      fringeGhosts (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.fringes e)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (pass_fringes_noGhost dat hfr e he)).2
  have f₂ : (s.strip.blacks.flatten.flatMap fun e => fringeGhosts (s.strip.fringes e)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (fringeClean_of_none (hfr e he)).2
  rw [f₁, f₂]
  congr 1
  have hv : s.verts = pre ++ ⟨r₀, ds, T⟩ :: post := dat.verts
  show ((pre ++ ⟨r₀, ds, (s.passNorm k).passTree Kt T k ys⟩ :: post).map
      (fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D))).flatMap (fun v => v.tree.ghosts) =
    (s.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).flatMap (fun v => v.tree.ghosts)
  have ht : ((s.passNorm k).passTree Kt T k ys).stripMarks.ghosts = T.stripMarks.ghosts :=
    CTree.canon_ghosts_substAt _ _ hk.1 hk.2 (cornerPassStrip_clean _ _ _ hk.1 hk.2)
  rw [hv]
  simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, ht]

include inv dat hfr in
theorem pass_ghostLegsAll :
    ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.ghostLegsAll = s.strip.ghostLegsAll := by
  unfold OState.ghostLegsAll; rw [pass_ghostList inv dat hfr]

include inv dat hfr in
/-- **The names of the pass are no ghost legs.** -/
theorem pass_names_not_ghostLegs {n : ℕ} (hn : n ∈ yf ∨ n ∈ ys) : n ∉ s.strip.ghostLegsAll := by
  intro hg
  have hl : n ∈ (s.passNorm k).legs := ghostLegs_legs inv hfr hg
  rcases hn with hn | hn
  · exact (dat.fresh n hl).1 hn
  · exact (dat.fresh n hl).2 hn

include inv dat hfr in
/-- **The old legs of the interval are no ghost legs.** -/
theorem pass_interval_not_ghostLegs {n : ℕ} (hn : n ∈ intervalLegs (s.fringes (s.S.left k))) :
    n ∉ s.strip.ghostLegsAll := by
  intro hg
  obtain ⟨v, hv, hnv, -⟩ := ghostLegs_tree hfr hg
  have hb : s.S.left k ∈ s.blacks.flatten := (passNorm_mem_blacks s k _).mp dat.b_mem
  exact inv.tree_leg_not_fringe hv hnv hb hn

include inv dat hfr in
/-- **The white corners of the canonical state after the pass.** -/
theorem canon_pass_seg :
    (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).seg =
      Function.update (Function.update (s.canon Kt).seg (s.S.left k)
        ((s.canon Kt).seg (s.S.left k) ++ (intervalLegs ((s.canon Kt).fringes (s.S.left k))).map Sum.inl))
        (s.S.left⁻¹ k) (ys.reverse.map Sum.inl ++ (s.canon Kt).seg (s.S.left⁻¹ k)) := by
  have hG := pass_ghostLegsAll inv dat hfr
  have hseg : ∀ u, (s.canon Kt).seg u = keepFilter s.strip.ghostLegsAll (s.seg u) := fun _ => rfl
  have hOL : keepFilter s.strip.ghostLegsAll ((intervalLegs (s.fringes (s.S.left k))).map Sum.inl) =
      (intervalLegs (s.fringes (s.S.left k))).map Sum.inl :=
    keepFilter_inl fun n hn => pass_interval_not_ghostLegs inv dat hfr hn
  have hys : keepFilter s.strip.ghostLegsAll (ys.reverse.map Sum.inl) = ys.reverse.map Sum.inl :=
    keepFilter_inl fun n hn => pass_names_not_ghostLegs inv dat hfr (.inr (List.mem_reverse.mp hn))
  rw [canon_fringes_pass hfr]
  funext u
  show keepFilter ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).strip.ghostLegsAll
    (Function.update (Function.update s.seg (s.S.left k)
      (s.seg (s.S.left k) ++ (intervalLegs (s.fringes (s.S.left k))).map Sum.inl))
      (s.S.left⁻¹ k) (ys.reverse.map Sum.inl ++ s.seg (s.S.left⁻¹ k)) u) = _
  rw [hG]
  by_cases h₁ : u = s.S.left⁻¹ k
  · subst h₁
    rw [Function.update_self, Function.update_self, keepFilter_append, hys, hseg]
  · rw [Function.update_of_ne h₁, Function.update_of_ne h₁]
    by_cases h₂ : u = s.S.left k
    · subst h₂
      rw [Function.update_self, Function.update_self, keepFilter_append, hOL, hseg]
    · rw [Function.update_of_ne h₂, Function.update_of_ne h₂, hseg]

include inv dat in
/-- **The records of the canonical state after the pass.** -/
theorem canon_pass_verts :
    (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt).verts =
      pre.map VRec.canonTree ++ ⟨r₀, ds, T.stripMarks.gclean.substAt (s.cname k)
        (cornerPassStrip (intervalWord Kt (s.fringes (s.S.left k))) (intervalLegs (s.fringes (s.S.left k))) ys
          (s.cname k))⟩ :: post.map VRec.canonTree := by
  have hk := inv.cname_mark k dat.black
  have hmid : (T.substAt ((s.passNorm k).cname k)
      (cornerPassStrip (intervalWord Kt ((s.passNorm k).fringes ((s.passNorm k).S.left k)))
        (intervalLegs ((s.passNorm k).fringes ((s.passNorm k).S.left k))) ys ((s.passNorm k).cname k))).stripMarks.gclean =
      T.stripMarks.gclean.substAt (s.cname k) (cornerPassStrip (intervalWord Kt (s.fringes (s.S.left k)))
        (intervalLegs (s.fringes (s.S.left k))) ys (s.cname k)) :=
    CTree.canon_substAt T (cornerPassStrip (intervalWord Kt (s.fringes (s.S.left k)))
      (intervalLegs (s.fringes (s.S.left k))) ys (s.cname k)) hk.1 hk.2 (cornerPassStrip_clean _ _ _ hk.1 hk.2)
  show ((pre ++ ⟨r₀, ds, (s.passNorm k).passTree Kt T k ys⟩ :: post).map
      (fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D))).map
      (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)) = _
  simp only [List.map_map, List.map_append, List.map_cons, Function.comp_def]
  unfold OState.passTree
  rw [hmid]
  rfl

include dat in
/-- **The records of the canonical state before the pass.** -/
theorem canon_verts_pass :
    (s.canon Kt).verts = pre.map VRec.canonTree ++ ⟨r₀, ds, T.stripMarks.gclean⟩ :: post.map VRec.canonTree := by
  have hv : s.verts = pre ++ ⟨r₀, ds, T⟩ :: post := dat.verts
  show (s.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map
    (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)) = _
  rw [hv]
  simp only [List.map_map, List.map_append, List.map_cons, Function.comp_def]
  rfl

end Pass

end SymPlGH.Decision.Even.Open

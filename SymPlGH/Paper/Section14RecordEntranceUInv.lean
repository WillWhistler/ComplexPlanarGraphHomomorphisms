module

public import SymPlGH.Paper.Section14RecordSeedValue
public import SymPlGH.Paper.Section14OpenUnmarked
public import SymPlGH.Decision.Even.Open.SeedInv

/-!
# The invariant of the unmarked seed state (Lemma 14.21)

The diagram `D₀` of Lemma 14.21 has no protected vertex. On a seed map whose records are those of a state and whose
inner white faces and outer face are listed from a dart of `L` (`SeedMap.UGood`), the unmarked seed state
(`SeedMap.ustate`) has the invariant of the unmarked open state (`SeedMap.uinv`): its records are those of the seed map;
the corner of the dart `(v, i)` is black for even `i` (`SeedMap.ustate_black`), so the contour of the root tree of a
vertex reads, from its root, the contents of its white corners and the leaves of its black corners in turn
(`SeedMap.uitems_state`); the trees are well formed with the words of their legs; the leaves are the names of the black
corners after the roots, each once; the white corners hold legs only; every inner region map is plane, and so is the
outer map on the outer reading, the reading of the outer face rotated by one item (`SeedMap.uouter_plane`). The outer
face is the listed one, white and one cycle of the face walk; with no protected vertex the selector data are those of a
connected plane map (`SeedMap.usel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open scoped BigOperators

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
  (vcp : V → VCoupon) (cn : SM.D → ℕ)

/-! ### The corners of the unmarked seed state -/

/-- **The corner of the dart `(v, i)` is black for even `i`.** -/
theorem ustate_black (hG : SM.UGood) (d : SM.D) :
    (SM.ustate EK vcp cn).black d = decide (d.2.val % 2 = 0) := by
  show SM.colour (SM.S.left d) = _
  rw [SM.colour_left, SM.ucolour_eq hG]
  rcases Nat.mod_two_eq_zero_or_one d.2.val with h | h <;> simp [h]

theorem ucornerItems_odd (hG : SM.UGood) {d : SM.D} (hd : d.2.val % 2 = 1) :
    (SM.ustate EK vcp cn).cornerItems d = SM.usegOf EK vcp d := by
  unfold OState.cornerItems
  rw [SM.ustate_black EK vcp cn hG]
  simp only [show ¬ d.2.val % 2 = 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem ucornerItems_even (hG : SM.UGood) {d : SM.D} (hd : d.2.val % 2 = 0) :
    (SM.ustate EK vcp cn).cornerItems d = [Sum.inr (cn d)] := by
  unfold OState.cornerItems
  rw [SM.ustate_black EK vcp cn hG]
  simp only [hd, decide_true, ↓reduceIte]
  rfl

theorem usegOf_white (v : V) {i : ℕ} (hi : i + 1 < SM.half v) :
    SM.usegOf EK vcp (SM.dartMod v (2 * i + 1)) =
      (if i = 0 then [] else (SM.stripB EK vcp v i).map Sum.inl) ++ (SM.stripA EK vcp v (i + 1)).map Sum.inl := by
  rw [SM.dartMod_white v (by omega)]
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : SM.cornerIdx (⟨v, ⟨2 * i + 1, by omega⟩⟩ : SM.D) = i + 1 := by simp only [cornerIdx]; omega
  simp only [usegOf, legsOf, h1, ↓reduceIte, h2, cornerLegs, show i + 1 ≠ SM.half v by omega, Nat.add_sub_cancel,
    List.map_append]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [h0]

theorem usegOf_top (v : V) :
    SM.usegOf EK vcp (SM.dartMod v (2 * (SM.half v - 1) + 1)) =
      (if SM.half v - 1 = 0 then [] else (SM.stripB EK vcp v (SM.half v - 1)).map Sum.inl) ++
        (SM.decLegs Kt vcp v).map Sum.inl := by
  have hm := SM.half_pos v
  rw [SM.dartMod_white v (by omega)]
  have h1 : (2 * (SM.half v - 1) + 1) % 2 = 1 := by omega
  have h2 : SM.cornerIdx (⟨v, ⟨2 * (SM.half v - 1) + 1, by omega⟩⟩ : SM.D) = SM.half v := by
    simp only [cornerIdx]; omega
  simp only [usegOf, legsOf, h1, ↓reduceIte, h2, cornerLegs, List.map_append]
  by_cases h0 : SM.half v = 1
  · simp [h0]
  · simp [h0, show SM.half v - 1 ≠ 0 by omega]

theorem utree_items (v : V) : (SM.utree EK vcp cn v).items =
    ((List.range (SM.half v - 1)).flatMap fun i => (SM.stripA EK vcp v (i + 1)).map Sum.inl ++
      ([Sum.inr (cn (SM.stripDart v (i + 1)))] ++ (SM.stripB EK vcp v (i + 1)).map Sum.inl)) ++
    (SM.decLegs Kt vcp v).map Sum.inl := by
  simp only [utree, CTree.items, CForest.items_ofList, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-- **The contour of a root tree without marks reads its corners in turn**: from its root, the contents of the white
corners and the leaves of the black corners. -/
theorem uitems_state (hG : SM.UGood) (v : V) :
    (SM.utree EK vcp cn v).items = ((SM.rest v).map (SM.ustate EK vcp cn).cornerItems).flatten := by
  obtain ⟨n, hn⟩ : ∃ n, SM.half v = n + 1 := ⟨SM.half v - 1, by have := SM.half_pos v; omega⟩
  rw [SM.rest_eq v, List.map_map, show 2 * SM.half v - 1 = 2 * n + 1 by omega, flatten_range_pairs]
  have e₁ : ∀ i ∈ List.range n, ((SM.ustate EK vcp cn).cornerItems ∘ fun j => SM.dartMod v (j + 1)) (2 * i) ++
      ((SM.ustate EK vcp cn).cornerItems ∘ fun j => SM.dartMod v (j + 1)) (2 * i + 1) =
      ((if i = 0 then [] else (SM.stripB EK vcp v i).map Sum.inl) ++ (SM.stripA EK vcp v (i + 1)).map Sum.inl) ++
        [Sum.inr (cn (SM.stripDart v (i + 1)))] := by
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [Function.comp_apply]
    rw [SM.ucornerItems_odd EK vcp cn hG
        (by rw [SM.dartMod_white v (by omega)]; show (2 * i + 1) % 2 = 1; omega),
      SM.usegOf_white EK vcp v (by omega), SM.ucornerItems_even EK vcp cn hG
        (by rw [SM.dartMod_black]; exact SM.stripDart_even v _), SM.dartMod_black]
  have e₂ : ((SM.ustate EK vcp cn).cornerItems ∘ fun j => SM.dartMod v (j + 1)) (2 * n) =
      (if n = 0 then [] else (SM.stripB EK vcp v n).map Sum.inl) ++ (SM.decLegs Kt vcp v).map Sum.inl := by
    simp only [Function.comp_apply]
    have hseg := SM.usegOf_top EK vcp v
    rw [hn, Nat.add_sub_cancel] at hseg
    rw [SM.ucornerItems_odd EK vcp cn hG
        (by rw [SM.dartMod_white v (by omega)]; show (2 * n + 1) % 2 = 1; omega), hseg]
  rw [List.flatMap_congr e₁, e₂]
  have hr := blocks_regroup (fun i => (SM.stripA EK vcp v i).map Sum.inl)
    (fun i => (SM.stripB EK vcp v i).map Sum.inl) (fun i => (Sum.inr (cn (SM.stripDart v i)) : Item)) n
    ((SM.decLegs Kt vcp v).map Sum.inl)
  beta_reduce at hr
  rw [hr, SM.utree_items EK vcp cn v, hn, Nat.add_sub_cancel]

/-! ### The root trees without marks -/

theorem utree_leaves (v : V) : (SM.utree EK vcp cn v).leaves =
    (List.range (SM.half v - 1)).map fun i => cn (SM.stripDart v (i + 1)) := by
  simp only [utree, CTree.leaves, CForest.leaves_ofList, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [flatMap_singleton_eq_map]

theorem utree_wf {letters : List ℕ} (laws : EK.Laws letters) (v : V)
    (hg : ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) :
    (SM.utree EK vcp cn v).WF (Kt.strand (SM.shore v)) letters := by
  simp only [utree, CTree.WF]
  rw [CForest.WF_ofList]
  intro t ht
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
  rcases ht with ⟨i, hi, rfl⟩ | rfl
  · obtain ⟨h₁, h₂⟩ := hg.range (i + 1) (by omega) (by omega)
    refine ⟨by rw [SM.length_stripA EK vcp v, dualWord_length], by rw [SM.length_stripB EK vcp v, dualWord_length],
      onWord_dualWord fun x hx => laws.letters _ _ h₁ h₂ x hx, trivial⟩
  · simp [CTree.WF, decLegs, OpenKit.strand]

theorem utree_word (v : V) :
    (SM.utree EK vcp cn v).word (Kt.strand (SM.shore v)) = (SM.utree EK vcp cn v).legs.map (SM.ltr EK vcp) := by
  simp only [utree, CTree.word, CTree.legs, CForest.word_ofList, CForest.legs_ofList, List.map_flatMap]
  refine List.flatMap_congr fun t ht => ?_
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
  rcases ht with ⟨i, hi, rfl⟩ | rfl
  · simp only [CTree.word, CTree.legs, List.nil_append, List.map_append, dualWord_involutive]
    rw [SM.ltr_stripA EK vcp v (by omega) (by omega), SM.ltr_stripB EK vcp v (by omega) (by omega)]
  · simp only [CTree.word, CTree.legs, OpenKit.strand]
    rw [SM.ltr_decLegs EK vcp v]

theorem utree_decsIn {decs : Bool → List ℕ} (hdec : ∀ v, (vcp v).dec ∈ decs (SM.shore v)) (v : V) :
    (SM.utree EK vcp cn v).DecsIn (decs (SM.shore v)) := by
  simp only [utree, CTree.DecsIn]
  rw [CForest.DecsIn_ofList]
  intro t ht
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
  rcases ht with ⟨i, hi, rfl⟩ | rfl
  · simp [CTree.DecsIn]
  · exact hdec v

/-- **The leaves of the root trees without marks are distinct**: the names of the black corners after the roots. -/
theorem uleaves_nodup (hcn : Function.Injective cn) :
    ((Finset.univ.toList : List V).flatMap fun v => (SM.utree EK vcp cn v).leaves).Nodup := by
  simp only [SM.utree_leaves EK vcp cn]
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => List.nodup_range.map_on fun i hi i' hi' h => ?_,
    (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hne => ?_⟩
  · have hi := List.mem_range.mp hi
    have hi' := List.mem_range.mp hi'
    have := SM.stripDart_injective v (by omega) (by omega) (hcn h)
    omega
  · rw [Function.onFun, List.disjoint_left]
    intro n hn hn'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
    obtain ⟨i', -, e⟩ := List.mem_map.mp hn'
    exact hne (congrArg Sigma.fst (hcn e)).symm

/-! ### The regions of the unmarked seed state -/

/-- **The inner region maps without marks are plane.** -/
theorem uregion_mem (hG : SM.UGood) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
      WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
    (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++ Kt.decWord (SM.shore v) (vcp v).dec)
      (vcp v).B)
    (hE : PM.mem (EK.str true 1 ++ EK.str false 1) EK.edge)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) :
    ∀ w ∈ (SM.ustate EK vcp cn).whites,
      PM.mem ((SM.ustate EK vcp cn).legWord (itemLegs ((SM.ustate EK vcp cn).deco.reading w.ds))) w.R := by
  intro w hw
  obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hw
  show PM.mem ((itemLegs ((SM.ustate EK vcp cn).deco.reading ds)).map (SM.ltr EK vcp))
    (SM.regionOf EK vcp (SM.readCorners ds))
  rw [SM.ureading_eq EK vcp cn ds, SM.itemLegs_uflatMap]
  have hc := SM.readCorners_cycle (hG.records.whiteCycle ds hds).1
  refine SM.regionOf_mem EK vcp PM hJ hB hE hg _
    (hc.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi) fun pr hpr => ?_
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    SM.uallPairs_shape hG pr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨ds, hds, hpr⟩))
  exact ⟨h1, h2, h3, h4⟩

/-- A plane map on a word, read on the word rotated by one letter with its legs rotated back, is plane. -/
theorem PlaneMaps.mem_rotate_one (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {W : Word} {t : List ℕ → ℂ}
    (h : PM.mem W t) : PM.mem (W.rotate 1) fun l => t (l.rotate (l.length - 1)) := by
  rcases W with _ | ⟨a, W⟩
  · refine PM.ext h fun l hl => ?_
    have hl0 : l = [] := List.length_eq_zero_iff.mp (by simpa using hl.length_eq.symm)
    subst hl0
    rfl
  · have hr := PM.rot (u := [a]) (v := W) (t := t) h
    have e : W ++ [a] = (a :: W).rotate 1 := by simp
    rw [e] at hr
    refine PM.ext hr fun l hl => ?_
    have hlen : l.length = W.length + 1 := by
      have := hl.length_eq
      simp only [List.length_rotate, List.length_cons] at this
      omega
    congr 1
    rw [List.rotate_eq_drop_append_take (by omega), hlen, Nat.add_sub_cancel]

/-- **The outer map without marks is plane on the outer reading**: the outer reading is the reading of the outer face
rotated by one item, and the outer map reads its legs rotated back. -/
theorem uouter_plane (hG : SM.UGood) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
      WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
    (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++ Kt.decWord (SM.shore v) (vcp v).dec)
      (vcp v).B)
    (hE : PM.mem (EK.str true 1 ++ EK.str false 1) EK.edge)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) :
    PM.mem ((SM.ustate EK vcp cn).legWord (itemLegs (SM.ustate EK vcp cn).frame.outerReading))
      (SM.ustate EK vcp cn).outerMap := by
  have hc := SM.readCorners_cycle (hG.records.outerCycle SM.outer (List.mem_singleton_self _)).1
  have hm := SM.regionOf_mem EK vcp PM hJ hB hE hg (SM.readCorners SM.outer)
    (hc.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi) fun pr hpr => by
      obtain ⟨h1, h2, h3, h4, -⟩ := SM.uallPairs_shape hG pr (List.mem_append_right _ hpr)
      exact ⟨h1, h2, h3, h4⟩
  have e : (SM.ustate EK vcp cn).legWord (itemLegs (SM.ustate EK vcp cn).frame.outerReading) =
      (((SM.readCorners SM.outer).flatMap (SM.legsOf EK vcp)).map (SM.ltr EK vcp)).rotate 1 := by
    rw [SM.uouterReading_eq EK vcp cn, SM.uflatMap_eq EK vcp, ← List.map_rotate, itemLegs_map_inl,
      ← List.map_rotate]
    rfl
  rw [e]
  exact PlaneMaps.mem_rotate_one PM hm

/-! ### The selector data without a protected vertex -/

theorem uouterP_state (d : SM.D) : (SM.ustate EK vcp cn).OuterP d ↔ d ∈ SM.outer := by
  simp [OState.OuterP, OuterListed, SeedMap.ustate, facePieces]

/-- **The selector data of the unmarked seed state**: with no protected vertex, the outer face is the listed one, white
and one cycle of the face walk, and the map is connected and plane. -/
theorem usel (hG : SM.UGood) (hplane : SM.S.planarEulerMeasure = 0) (hconn : ∀ d e, SM.S.Connected d e) :
    OpenSelectorData (SM.ustate EK vcp cn).S (SM.ustate EK vcp cn).C (SM.ustate EK vcp cn).OuterP
      (fun _ => False) := by
  have hout := hG.records.outerCycle SM.outer (List.mem_singleton_self _)
  have houter := fun d => SM.uouterP_state EK vcp cn d
  refine ⟨fun d => ?_, fun d hd => ?_, fun d => ?_, fun d e hd he _ => ?_, fun _ => Iff.rfl, fun _ h => h.elim,
    fun _ _ _ h => h.elim, hplane⟩
  · rw [houter, houter]
    change facePerm SM.S d ∈ SM.outer ↔ d ∈ SM.outer
    constructor
    · intro h
      have := hout.1.inv_apply_mem h
      rwa [show (facePerm SM.S)⁻¹ (facePerm SM.S d) = d from (facePerm SM.S).symm_apply_apply d] at this
    · exact fun h => hout.1.apply_mem h
  · rw [houter] at hd
    exact hout.2 d hd
  · obtain ⟨w, hw⟩ : ∃ w, w ∈ SM.outer := ⟨_, List.getElem_mem (hout.1.length_pos)⟩
    exact ⟨w, hconn d w, (houter w).mpr hw⟩
  · rw [houter] at hd he
    exact hout.1.sameCycle_of_mem hd he

/-! ### The invariant -/

theorem urecords_state (hG : SM.UGood) : RecInv (SM.ustate EK vcp cn).S (SM.ustate EK vcp cn).C
    ((SM.ustate EK vcp cn).verts.map fun v => (v.root, v.ds)) (SM.ustate EK vcp cn).blacks
    ((SM.ustate EK vcp cn).whites.map (·.ds)) (facePieces (SM.ustate EK vcp cn).pieces) := by
  have e₁ : ((SM.ustate EK vcp cn).verts.map fun v => (v.root, v.ds)) =
      (Finset.univ.toList : List V).map fun v => (SM.root v, SM.rest v) := by
    show (((Finset.univ.toList : List V).map fun v =>
      (⟨SM.root v, SM.rest v, SM.utree EK vcp cn v⟩ : VRec SM.D)).map fun v => (v.root, v.ds)) = _
    rw [List.map_map]
    rfl
  have e₂ : ((SM.ustate EK vcp cn).whites.map (·.ds)) = SM.whites := by
    show ((SM.whites.map fun ds => (⟨ds, SM.regionOf EK vcp (SM.readCorners ds)⟩ : WRec SM.D)).map (·.ds)) = _
    rw [List.map_map]
    exact List.map_id _
  rw [e₁, e₂]
  exact hG.records

theorem uobjLegs_state : (SM.ustate EK vcp cn).objLegs = (SM.ustate EK vcp cn).legs := by
  simp [OState.objLegs, ustate, Deco.fringeLegs, OState.deco, treePieces, List.flatMap_map]

/-- **The unmarked seed state has the invariant of the unmarked open state** (Lemma 14.21): its records are those of
the seed map, its root trees read their corners in turn and are well formed with the words of their legs and listed
decoders, its leaves and legs are distinct, its white corners hold legs only, every region map is plane, and with no
protected vertex its selector data are those of a connected plane map. -/
theorem uinv (hG : SM.UGood) (hcn : SM.CornerNaming cn) {letters : List ℕ} (laws : EK.Laws letters)
    {decs : Bool → List ℕ} (hdec : ∀ v, (vcp v).dec ∈ decs (SM.shore v))
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
      WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
    (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++ Kt.decWord (SM.shore v) (vcp v).dec)
      (vcp v).B)
    (hE : PM.mem (EK.str true 1 ++ EK.str false 1) EK.edge)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (hplane : SM.S.planarEulerMeasure = 0) (hconn : ∀ d e, SM.S.Connected d e) :
    UInv Kt letters decs PM (SM.ustate EK vcp cn) where
  records := SM.urecords_state EK vcp cn hG
  cname_inj := fun _ _ _ _ h => hcn.inj h
  cname_mark := fun d _ => ⟨hcn.ne_markOne d, hcn.ne_markTwo d⟩
  corners := List.Perm.refl _
  items := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact SM.uitems_state EK vcp cn hG w
  seg_legs := by
    intro d _ x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨n, rfl⟩
  tree_ok := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact ⟨SM.utree_wf EK vcp cn laws w (hg w), SM.utree_word EK vcp cn w, SM.utree_decsIn EK vcp cn hdec w⟩
  leaves_nodup := by
    show (((Finset.univ.toList : List V).map fun v =>
      (⟨SM.root v, SM.rest v, SM.utree EK vcp cn v⟩ : VRec SM.D)).flatMap fun v => v.tree.leaves).Nodup
    rw [List.flatMap_map]
    exact SM.uleaves_nodup EK vcp cn hcn.inj
  fringe_ok := fun _ f hf => absurd hf List.not_mem_nil
  legs_nodup := by
    rw [SM.ustate_legs EK vcp cn]
    exact SM.treeLegs_nodup EK vcp
  legs_obj := by rw [SM.uobjLegs_state EK vcp cn]
  region_mem := SM.uregion_mem EK vcp cn hG PM hJ hB hE hg
  pieces_face := Or.inl ⟨SM.outer, rfl⟩
  outer_plane := fun _ => SM.uouter_plane EK vcp cn hG PM hJ hB hE hg
  sel := SM.usel EK vcp cn hG hplane hconn
  supply := SM.supply_ltr EK vcp

end SeedMap

end SymPlGH.Decision.Even.Open

module

public import SymPlGH.Hardness.Ordinary.Coupon.Tree
public import SymPlGH.Geometry.PlaneRows
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import SymPlGH.Source.Map.MapNumberedPermutations
public import PlanarHom.OccurrenceDegreeRows
public import PlanarHom.RegularBipartiteMultiGraphMatching

/-!
# The first blob: the two terminals joined by the edge between the marks

See Lemma 38.3. The gadget graph `G` with an ordered-boundary drawing gets one
more edge `e*` between its two marks (`OrderedBoundaryDrawing.addAdjacentEdge`), drawn along the
boundary; the graph `G* = G + e*` is plane, so it has plane rotation rows
(`exists_planeRows`) and a planar combinatorial map (`starCode`). Contracting `e*` merges the
two terminal stars: placed side by side, with the terminal marks at the two darts of `e*`, the
two marks are adjacent and the free ends of the merged blob are the row of the contracted
vertex (`exists_initial`). From there the tree phase (`TreeInv.run`) closes every edge
(`exists_network`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH PlanarHom
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows
open scoped BigOperators List

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)

/-- The gadget graph with the edge `e*` between the two marks. -/
abbrev starGraph : PlanarHom.MultiGraph (Fin 2 ⊕ V) (E ⊕ Unit) := G.withEdge (Sum.inl 0) (Sum.inl 1)

/-- Adding the edge between the two marks to a graph with an ordered-boundary drawing keeps it
    planar. -/
theorem starGraph_planar (D : OrderedBoundaryDrawing G) : (starGraph G).Planar :=
  ⟨(D.addAdjacentEdge (0 : Fin 1)).drawing⟩

/-- The host of a dart is the first end of its dart pair. -/
theorem hostOf_eq (d : E × Bool) : hostOf G d = (G.dartPair d).1 := by
  rcases d with ⟨e, _ | _⟩ <;> rfl

/-- The host of an old dart in the star graph is its old host. -/
theorem starGraph_host_inl (e : E) (b : Bool) :
    ((starGraph G).dartPair (Sum.inl e, b)).1 = hostOf G (e, b) := by
  cases b <;> rfl

/-- The host of the new edge's dart is the corresponding terminal. -/
theorem starGraph_host_inr (u : Unit) (b : Bool) :
    ((starGraph G).dartPair (Sum.inr u, b)).1 = Sum.inl (if b then 0 else 1) := by
  cases b <;> rfl

/-- A duplicate-free list of the free ends at a vertex has the degree of the vertex as length. -/
theorem length_eq_degree {v : Fin 2 ⊕ V} {l : List (E × Bool)} (hnd : l.Nodup)
    (hmem : ∀ d, d ∈ l ↔ hostOf G d = v) : l.length = G.degree v := by
  classical
  have hfin : l.toFinset = Finset.univ.filter (fun a : Dart E => (G.dartPair a).1 = v) := by
    ext d
    simp [hmem, hostOf_eq]
  rw [← List.toFinset_card_of_nodup hnd, hfin, ← Fintype.card_subtype]
  have := G.host_card v
  rw [G.selectedDegree_univ_eq_degree] at this
  rw [← this]
  congr 1
  exact Subsingleton.elim _ _

/-- The numbering of the darts of `G*`. -/
abbrev dname : Dart (E ⊕ Unit) ≃ Fin (Fintype.card (Dart (E ⊕ Unit))) := Fintype.equivFin _

/-- The planar map of plane rotation rows of `G*`. -/
abbrev starCode (R : RotationRows (starGraph G)) : MapCode :=
  MapCode.ofNumberedPermutations (dname (E := E)) R.rotation (reversePerm (E ⊕ Unit))

/-- Reversing darts is an involution. -/
theorem reversePerm_involutive : Function.Involutive (reversePerm (E ⊕ Unit)) := fun d => by
  cases d; simp [reversePerm]

/-- Reversing a dart never fixes it. -/
theorem reversePerm_ne (d : Dart (E ⊕ Unit)) : reversePerm (E ⊕ Unit) d ≠ d := fun h => by
  rcases d with ⟨x, _ | _⟩ <;> simp [reversePerm] at h

/-- The star code of planar rotation rows is planar. -/
theorem starCode_isPlanar (R : RotationRows (starGraph G))
    (hR : (SymPlGH.Bridge.RotationContour.rotationSystem R).planarEulerMeasure = 0) :
    (starCode G R).IsPlanar := by
  apply MapCode.ofNumberedPermutations_isPlanar
  · exact reversePerm_involutive
  · exact reversePerm_ne
  · have hP := hR
    unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential at hP
    change 2 * ((eulerComponentSystem R.rotation (reversePerm (E ⊕ Unit))).componentCount : ℤ) -
      (Permutation.orbitCount R.rotation : ℤ) -
      Permutation.orbitCount (R.rotation * reversePerm (E ⊕ Unit)) +
      (Fintype.card (Dart (E ⊕ Unit)) / 2 : ℕ) = 0 at hP
    omega

/-- The rotation of the star code is the rotation of the rows. -/
theorem starCode_rotation (R : RotationRows (starGraph G)) (a : Dart (E ⊕ Unit)) :
    (starCode G R).rotation (dname a) = dname (R.rotation a) :=
  MapCode.ofNumberedPermutations_rotation _ _ _ a

/-- The pairing of the star code is dart reversal. -/
theorem starCode_pairing (R : RotationRows (starGraph G)) (a : Dart (E ⊕ Unit)) :
    (starCode G R).pairing (dname a) = dname (reversePerm (E ⊕ Unit) a) :=
  MapCode.ofNumberedPermutations_pairing _ _ _ a

/-- **The rows of the map of `G*`**, in any order of the vertices. -/
theorem starRows (R : RotationRows (starGraph G)) (vs : List (Fin 2 ⊕ V)) (hnd : vs.Nodup)
    (hall : ∀ v, v ∈ vs) :
    VertexRows (starCode G R).rotation (vs.map fun v => (R.row v).map dname) := by
  have hflat : (vs.map fun v => (R.row v).map dname).flatten = (vs.map R.row).flatten.map dname := by
    simp [List.map_flatten, List.map_map, Function.comp_def]
  have hnd' : (vs.map R.row).flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      exact R.nodup v
    · rw [List.pairwise_map]
      refine hnd.pairwise_of_forall_ne fun v _ w _ hvw => ?_
      exact List.disjoint_left.mpr fun {d} hv hw => hvw (((R.mem v d).mp hv).symm.trans ((R.mem w d).mp hw))
  refine ⟨?_, ?_, ?_⟩
  · rw [hflat]
    exact hnd'.map (dname (E := E)).injective
  · intro x
    rw [hflat]
    obtain ⟨a, rfl⟩ := (dname (E := E)).surjective x
    refine List.mem_map_of_mem ?_
    exact List.mem_flatten.mpr ⟨R.row ((starGraph G).dartPair a).1,
      List.mem_map_of_mem (hall _), (R.mem _ _).mpr rfl⟩
  · intro row hrow x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    rw [map_formPerm_apply _ (dname (E := E)).injective _ (R.nodup v) ha, starCode_rotation,
      RotationRows.rotation_apply, (R.mem v a).mp ha]


/-- The free end of `G` named by a dart of `G*` (a fixed end at the darts of `e*`). -/
def toE (e0 : E) (a : Dart (E ⊕ Unit)) : E × Bool := (Sum.elim id (fun _ => e0) a.1, a.2)

/-- Darts of old edges with the same image are equal. -/
theorem toE_inj {e0 : E} {a a' : Dart (E ⊕ Unit)} {e e' : E} (ha : a.1 = Sum.inl e)
    (ha' : a'.1 = Sum.inl e') (h : toE e0 a = toE e0 a') : a = a' := by
  rcases a with ⟨x, b⟩
  rcases a' with ⟨x', b'⟩
  simp only at ha ha'
  subst ha ha'
  simp only [toE, Sum.elim_inl, id_eq, Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- A dart hosted at an inner vertex belongs to an old edge. -/
theorem real_of_host_inr {a : Dart (E ⊕ Unit)} {w : V}
    (h : ((starGraph G).dartPair a).1 = Sum.inr w) : ∃ e, a.1 = Sum.inl e := by
  rcases a with ⟨_ | u, b⟩
  · exact ⟨_, rfl⟩
  · rw [starGraph_host_inr] at h
    exact absurd h (by simp)

/-- The free ends at a terminal, read along its row from the dart of `e*`. -/
theorem term_list (R : RotationRows (starGraph G)) (e0 : E) (b : Bool) (lst : List (Fin (Fintype.card (Dart (E ⊕ Unit)))))
    (h : (R.row (Sum.inl (if b then 0 else 1))).map dname ~r (dname (Sum.inr (), b) :: lst)) :
    (lst.map (toE e0 ∘ dname.symm)).Nodup ∧
      ∀ d, d ∈ lst.map (toE e0 ∘ dname.symm) ↔ hostOf G d = Sum.inl (if b then 0 else 1) := by
  have hnd : (dname (Sum.inr (), b) :: lst).Nodup := h.nodup_iff.mp ((R.nodup _).map (dname (E := E)).injective)
  have hmem : ∀ z ∈ lst, dname.symm z ∈ R.row (Sum.inl (if b then 0 else 1)) ∧
      dname.symm z ≠ (Sum.inr (), b) := fun z hz => by
    have hz' : z ∈ (R.row (Sum.inl (if b then 0 else 1))).map dname :=
      h.perm.mem_iff.mpr (List.mem_cons_of_mem _ hz)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz'
    refine ⟨by simpa using ha, fun h' => ?_⟩
    simp only [Equiv.symm_apply_apply] at h'
    subst h'
    exact (List.nodup_cons.mp hnd).1 hz
  have hreal : ∀ z ∈ lst, ∃ e, (dname.symm z).1 = Sum.inl e := fun z hz => by
    obtain ⟨h1, h2⟩ := hmem z hz
    rcases hd : dname.symm z with ⟨_ | u, b'⟩
    · exact ⟨_, rfl⟩
    · exfalso
      rw [hd] at h1 h2
      have := (R.mem _ _).mp h1
      rw [starGraph_host_inr] at this
      have hb : b' = b := by cases b <;> cases b' <;> simp_all
      exact h2 (by rw [hb])
  refine ⟨List.Nodup.map_on (fun x hx y hy hxy => ?_) (List.nodup_cons.mp hnd).2, fun d => ?_⟩
  · obtain ⟨e, he⟩ := hreal x hx
    obtain ⟨e', he'⟩ := hreal y hy
    exact (dname (E := E)).symm.injective (toE_inj he he' hxy)
  · constructor
    · intro hd
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
      obtain ⟨e, he⟩ := hreal z hz
      have := (R.mem _ _).mp (hmem z hz).1
      rcases hd' : dname.symm z with ⟨x, b'⟩
      rw [hd'] at he this
      simp only at he
      subst he
      rw [starGraph_host_inl] at this
      simpa [toE, hd'] using this
    · intro hd
      have ha : ((Sum.inl d.1, d.2) : Dart (E ⊕ Unit)) ∈ R.row (Sum.inl (if b then 0 else 1)) :=
        (R.mem _ _).mpr (by rw [starGraph_host_inl]; exact hd)
      have hz : dname ((Sum.inl d.1, d.2) : Dart (E ⊕ Unit)) ∈ dname (Sum.inr (), b) :: lst :=
        h.perm.mem_iff.mp (List.mem_map_of_mem ha)
      rcases List.mem_cons.mp hz with hz | hz
      · exact absurd ((dname (E := E)).injective hz) (by simp)
      · exact List.mem_map.mpr ⟨_, hz, by simp [toE]⟩


variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The legs at a vertex followed by its tag slot are star items of that vertex. -/
theorem star_items {v : Fin 2 ⊕ V} {l : List (E × Bool)} (hl : ∀ d ∈ l, hostOf G d = v) :
    ∀ s ∈ (l.map Slot.leg ++ [Slot.tag (fun ω => ω v)] : List (Slot V E C.h)), StarItem C G v s := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
    have hh := hl d hd
    rcases d with ⟨e', _ | _⟩
    · exact Or.inr (Or.inl ⟨e', rfl, by simpa [hostOf] using hh⟩)
    · exact Or.inl ⟨e', rfl, by simpa [hostOf] using hh⟩
  · rw [List.mem_singleton.mp hs]
    exact Or.inr (Or.inr rfl)

/-- The centre exponents of the star items sum to the number of legs. -/
theorem starItems_exp (l : List (E × Bool)) (v : Fin 2 ⊕ V) :
    ((l.map Slot.leg ++ [Slot.tag (fun ω => ω v)] : List (Slot V E C.h)).map (Slot.centerExp C)).sum =
      l.length := by
  rw [List.map_append, List.sum_append, centerExp_sum_legs]
  simp [Slot.centerExp]

/-- **The first blob**: both terminals, merged along `e*`, with the rows of the contracted map. -/
theorem exists_initial (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (R : RotationRows (starGraph G))
    (hR : (SymPlGH.Bridge.RotationContour.rotationSystem R).planarEulerMeasure = 0)
    (hper : ∀ i, G.degree (Sum.inl i) = L.period) (e0 : E) :
    ∃ orow : V → List (E × Bool), (∀ w d, d ∈ orow w ↔ hostOf G d = Sum.inr w) ∧
      (∀ w, (orow w).Nodup) ∧ (∀ w, (orow w).length = G.degree (Sum.inr w)) ∧
      ∃ (code : MapCode) (S : Finset (Fin 2 ⊕ V)) (I : Finset E) (body : List (Slot V E C.h)) (rem : List V),
        TreeInv C G orow code S I body rem := by
  -- the rows of the inner vertices
  set orow : V → List (E × Bool) := fun w => (R.row (Sum.inr w)).map (toE e0) with horowdef
  have horow : ∀ w d, d ∈ orow w ↔ hostOf G d = Sum.inr w := by
    intro w d
    constructor
    · intro hd
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
      have hh := (R.mem _ _).mp ha
      obtain ⟨e, he⟩ := real_of_host_inr G hh
      rcases a with ⟨x, b⟩
      simp only at he
      subst he
      rw [starGraph_host_inl] at hh
      simpa [toE] using hh
    · intro hd
      exact List.mem_map.mpr ⟨(Sum.inl d.1, d.2), (R.mem _ _).mpr (by rw [starGraph_host_inl]; exact hd),
        by simp [toE]⟩
  have hornd : ∀ w, (orow w).Nodup := fun w =>
    List.Nodup.map_on (fun x hx y hy hxy => by
      obtain ⟨e, he⟩ := real_of_host_inr G ((R.mem _ _).mp hx)
      obtain ⟨e', he'⟩ := real_of_host_inr G ((R.mem _ _).mp hy)
      exact toE_inj he he' hxy) (R.nodup _)
  have horlen : ∀ w, (orow w).length = G.degree (Sum.inr w) := fun w =>
    length_eq_degree G (hornd w) (horow w)
  refine ⟨orow, horow, hornd, horlen, ?_⟩
  -- the map of `G*` and its rows
  have plane := starCode_isPlanar G R hR
  set rem0 : List V := (Finset.univ : Finset V).toList with hrem0
  have hvs : (Sum.inl 0 :: Sum.inl 1 :: rem0.map Sum.inr : List (Fin 2 ⊕ V)).Nodup := by
    refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, ?_⟩⟩
    exact (Finset.nodup_toList _).map Sum.inr_injective
  have hall : ∀ v, v ∈ (Sum.inl 0 :: Sum.inl 1 :: rem0.map Sum.inr : List (Fin 2 ⊕ V)) := by
    rintro (i | w)
    · fin_cases i <;> simp
    · simp [hrem0]
  have hrows0 := starRows G R _ hvs hall
  simp only [List.map_cons, List.map_map] at hrows0
  set astar : Fin (starCode G R).dartCount := dname ((Sum.inr (), true) : Dart (E ⊕ Unit)) with hastar
  have hpstar : (starCode G R).pairing astar = dname ((Sum.inr (), false) : Dart (E ⊕ Unit)) := by
    rw [hastar, starCode_pairing]; rfl
  have ha0 : astar ∈ (R.row (Sum.inl 0)).map dname :=
    List.mem_map_of_mem ((R.mem _ _).mpr (by rw [starGraph_host_inr]; rfl))
  have ha1 : (starCode G R).pairing astar ∈ (R.row (Sum.inl 1)).map dname := by
    rw [hpstar]
    exact List.mem_map_of_mem ((R.mem _ _).mpr (by rw [starGraph_host_inr]; rfl))
  obtain ⟨left, hleft⟩ := VertexRows.rotate_to_first ha0
  obtain ⟨right, hright⟩ := VertexRows.rotate_to_first ha1
  have hrows2 := (hrows0.rotate_head hleft).rotate_second hright
  obtain ⟨rows', hmap, hvr⟩ := contractEdge_vertexRows (starCode G R) plane.1 astar hrows2
  have hdist : ¬((starCode G R).rotationPermutation plane.1).SameCycle astar ((starCode G R).pairing astar) := by
    intro hc
    have := mem_row_of_sameCycle plane.1 hrows0 List.mem_cons_self ha0 hc
    rw [hpstar] at this
    obtain ⟨a, ha, hae⟩ := List.mem_map.mp this
    have := (R.mem _ _).mp ha
    rw [(dname (E := E)).injective hae, starGraph_host_inr] at this
    exact absurd this (by simp)
  set embed := (starCode G R).contractEdgeDart plane.1 astar with hembed
  set lbl0 : Fin ((starCode G R).contractEdge plane.1 astar).dartCount → E × Bool :=
    fun x => toE e0 (dname.symm (embed x)) with hlbl0
  have hreal : ∀ x, ∃ e, (dname.symm (embed x)).1 = Sum.inl e := by
    intro x
    have hr := ((starCode G R).mem_range_contractEdgeDart plane.1 astar (embed x)).mp ⟨x, rfl⟩
    rcases hd : dname.symm (embed x) with ⟨_ | u, b⟩
    · exact ⟨_, rfl⟩
    · exfalso
      have hx : embed x = dname ((Sum.inr u, b) : Dart (E ⊕ Unit)) := by rw [← hd]; simp
      cases b
      · exact hr.2 (by rw [hx, hpstar])
      · exact hr.1 (by rw [hx, hastar])
  -- the terminal stars
  obtain ⟨hL0nd, hL0⟩ := term_list G R e0 true left hleft
  obtain ⟨hL1nd, hL1⟩ := term_list G R e0 false right (by rw [← hpstar]; exact hright)
  simp only [Bool.false_eq_true, ↓reduceIte] at hL0 hL1
  set L0 := left.map (toE e0 ∘ dname.symm) with hL0def
  set L1 := right.map (toE e0 ∘ dname.symm) with hL1def
  have hT0 := terminal_realized C G hO 0 (L0.map Slot.leg ++ [Slot.tag (fun ω => ω (Sum.inl 0))])
    (star_items G C fun d hd => (hL0 d).mp hd)
    (by rw [starItems_exp]; exact length_eq_degree G hL0nd hL0) (hper 0)
  have hT1 := terminal_realized C G hO 1 (L1.map Slot.leg ++ [Slot.tag (fun ω => ω (Sum.inl 1))])
    (star_items G C fun d hd => (hL1 d).mp hd)
    (by rw [starItems_exp]; exact length_eq_degree G hL1nd hL1) (hper 1)
  set items0 : List (Slot V E C.h) := L0.map Slot.leg ++ [Slot.tag (fun ω => ω (Sum.inl 0))] with hi0
  set items1 : List (Slot V E C.h) := L1.map Slot.leg ++ [Slot.tag (fun ω => ω (Sum.inl 1))] with hi1
  have hA := Realized.rotate C G hT0 1
  rw [List.rotate_cons_succ, List.rotate_zero] at hA
  have hJ := Realized.juxt C G hA hT1 (by simp)
  have hB := Realized.rotate C G hJ items0.length
  rw [List.append_assoc, List.rotate_append_length_eq] at hB
  have hlay : [Slot.term 0] ++ Slot.term 1 :: items1 ++ items0 =
      (Slot.term 0 :: Slot.term 1 :: (items1 ++ items0) : List (Slot V E C.h)) := by simp
  rw [hlay] at hB
  rcases rows' with _ | ⟨brow', rest'⟩
  · simp at hmap
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hb', hr'⟩ := hmap
  refine ⟨(starCode G R).contractEdge plane.1 astar, _, _, items1 ++ items0, rem0,
    ((starCode G R).contractEdge_isPlanar_iff plane.1 astar hdist).mpr plane,
    Finset.nodup_toList _, fun w => by simp [hrem0], fun i => by fin_cases i <;> simp, hB, ?_, ?_,
    lbl0, ?_, ?_, ?_, fun x => by simp, brow', rest', hvr, ?_, ?_⟩
  · intro ω ω' hω v hv
    simp only [Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hω (fun ω => ω (Sum.inl 0)) (by simp [hi0])
    · exact hω (fun ω => ω (Sum.inl 1)) (by simp [hi1])
  · intro i hi
    simp [hi0, hi1] at hi
  · intro x y hxy
    obtain ⟨e, he⟩ := hreal x
    obtain ⟨e', he'⟩ := hreal y
    exact embed.injective ((dname (E := E)).symm.injective (toE_inj he he' hxy))
  · intro x
    simp only [hlbl0]
    rw [(starCode G R).contractEdge_pairing plane.1 astar x]
    obtain ⟨z, hz⟩ := (dname (E := E)).surjective (embed x)
    rw [← hz, starCode_pairing, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp [toE, reversePerm, mateEnd]
  · intro d
    right
    have hr := ((starCode G R).mem_range_contractEdgeDart plane.1 astar
      (dname ((Sum.inl d.1, d.2) : Dart (E ⊕ Unit)))).mpr
      ⟨fun h' => by have := (dname (E := E)).injective h'; simp at this,
       fun h' => by rw [hpstar] at h'; have := (dname (E := E)).injective h'; simp at this⟩
    obtain ⟨x, hx⟩ := hr
    exact ⟨x, by simp only [hlbl0]; rw [hx]; simp [toE]⟩
  · have e1 : brow'.map lbl0 = L0 ++ L1 := by
      have : brow'.map lbl0 = (brow'.map embed).map (toE e0 ∘ dname.symm) := by
        simp [List.map_map, hlbl0, Function.comp_def]
      rw [this, hb', List.map_append]
    have e2 : legs (items1 ++ items0) = L1 ++ L0 := by
      have t0 : legs ([Slot.tag (fun ω => ω (Sum.inl 0))] : List (Slot V E C.h)) = [] := rfl
      have t1 : legs ([Slot.tag (fun ω => ω (Sum.inl 1))] : List (Slot V E C.h)) = [] := rfl
      simp only [hi0, hi1, legs_append, legs_map_leg, t0, t1, List.append_nil]
    rw [e1, e2]
    exact List.isRotated_append
  · have : rest'.map (List.map lbl0) =
        (rest'.map (List.map embed)).map (List.map (toE e0 ∘ dname.symm)) := by
      simp [List.map_map, hlbl0, Function.comp_def]
    rw [this, hr']
    simp [List.map_map, Function.comp_def, horowdef]


/-- **The network of the gadget graph** (C7(a)): a plane gadget graph with an ordered-boundary
drawing, connected, with marks of degree the period, is realized as a blob of all its vertices
and edges whose layout is the two terminals followed by readers that determine all outer
labels. -/
theorem exists_network (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    (D : OrderedBoundaryDrawing G) (hconn : SymPlGH.FiniteType.GraphConnected G)
    (hper : ∀ i, G.degree (Sum.inl i) = L.period) :
    ∃ φs : List ((Fin 2 ⊕ V → Fin C.h) → Fin C.h),
      Realized C G Finset.univ Finset.univ (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) ∧
      TagSep (E := E) (Slot.term 0 :: Slot.term 1 :: φs.map Slot.tag) Finset.univ := by
  classical
  obtain ⟨R, hR⟩ := exists_planeRows (starGraph G) (starGraph_planar G D)
  have hne : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have h0 : G.degree (Sum.inl 0) = 0 := by simp [PlanarHom.MultiGraph.degree, Finset.univ_eq_empty]
    have := L.toPeriodicLift.period_pos
    rw [hper 0] at h0
    omega
  obtain ⟨orow, horow, hornd, horlen, code, S, I, body, rem, h⟩ :=
    exists_initial G C hO R hR hper (Classical.choice hne)
  exact TreeInv.run C G hdiag hO hconn horow hornd horlen _ code S I body rem rfl h


end SymPlGH.Hardness.Ordinary.Coupon

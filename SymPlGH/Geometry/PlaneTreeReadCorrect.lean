module

public import SymPlGH.Geometry.PlaneTreeRead
public import SymPlGH.Geometry.ContourCorrectness
public import SymPlGH.Problem.ComputedRotationComponents
public import PlanarHom.FisherRotationOrdering
public import PlanarHom.FisherIncidenceOrdering

/-!
# The read plane tree code is correct

Lemmas 15.7 and 17.22 and Section 13.

`planeTreeCorrectOn_readBack`: for a mixed code with at least one edge whose computed map has
one component, a correct contour code of the computed map is read (`readBack`) into a correct
plane tree code, for every injective naming of the vertices, far-end function and leg table
that match the ends of the edge occurrences, and every list of vertices covered by the hosts of
the darts and as long as the number of vertices of the map.

The walk of the component is the contour walk; its dart-by-dart reading replays
(`TreeWalk.walkRunOn_steps`) because the tree word reduces to the empty stack (tree cap order);
every vertex is entered once because the first visits are half of the tree darts and the tree
edges number the vertices less one (`ContourCorrect.tree_acyclic`); the legs are the ends of
the off-tree edges; the cap order of the off-tree word removes adjacent legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Source PlanarHom.Complexity SymPlGH.Medial TreeWalk PlanarHom.RadialPotts.Assembly

/-- The cap orders of `ContourProgram` are the abstract cap orders for the pairing. -/
theorem isCapOrder_iff_capOrd (M : MapCode) :
    ∀ (caps w : List (Fin M.dartCount)), IsCapOrder M w caps ↔ CapOrd M.pairing w caps
  | [], _ => Iff.rfl
  | _ :: rest, _ => and_congr Iff.rfl (isCapOrder_iff_capOrd M rest _)

/-- The steps read from numbers are the steps read from darts. -/
theorem stepsAux_map {D : Type} [DecidableEq D] (g : D → ℕ) (hg : Function.Injective g)
    (p : D → D) (t : D → Bool) (ed : D → ℕ) (pN : ℕ → ℕ) (tN : ℕ → Bool) (edN : ℕ → ℕ)
    (hpN : ∀ x, pN (g x) = g (p x)) (htN : ∀ x, tN (g x) = t x) (hedN : ∀ x, edN (g x) = ed x) :
    ∀ (acc w : List D), stepsAux pN tN edN (acc.map g) (w.map g) = stepsAux p t ed acc w
  | _, [] => rfl
  | acc, x :: w => by
    simp only [List.map_cons, stepsAux]
    rw [← List.map_cons, stepsAux_map g hg p t ed pN tN edN hpN htN hedN (x :: acc) w]
    congr 1
    simp only [stepOf, htN, hpN, hedN, List.mem_map, hg.eq_iff, exists_eq_right]

/-- The range up to `2 m` lists pairs `2 e, 2 e + 1`. -/
theorem range_two_mul (m : ℕ) :
    List.range (2 * m) = (List.range m).flatMap fun e => [2 * e, 2 * e + 1] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ, ih,
      List.range_succ, List.flatMap_append]
    simp [List.append_assoc]

/-- **The read plane tree code is correct.** -/
theorem planeTreeCorrectOn_readBack (code : MixedCode) {bt ut : ℕ} (hv : code.Valid bt ut)
    (hpos : 0 < code.edges.length)
    (hcomp : (computedRotationMap code hv).componentCount = 1)
    (vc : ℕ → VertexCode) (far : ℕ → VertexCode → Option VertexCode)
    (hfar : ∀ d < 2 * code.edges.length,
      far (d / 2) (vc (hostN code.edges d)) = some (vc (hostN code.edges (mateN d))))
    (legsOf : ℕ → List (ℕ × VertexCode))
    (hlegs : ∀ e < code.edges.length, (legsOf e).Perm
      [(e, vc (hostN code.edges (2 * e + 1))), (e, vc (hostN code.edges (2 * e)))])
    (verts : List VertexCode) (hverts : verts.Nodup)
    (hcover : ∀ v ∈ verts, ∃ d < 2 * code.edges.length, vc (hostN code.edges d) = v)
    (hcount : (computedRotationMap code hv).vertexCount = verts.length)
    (cc : ContourCode) (hc : ContourCorrect (computedRotationMap code hv) cc)
    (walk : List ℕ) (hwalk : ∀ c, cc.2 = [c] → ∀ (h : c.1 < 2 * code.edges.length),
      walk = (contourWalk (computedRotationMap code hv)
        (fun d => cc.1[d.val]?.getD false) ⟨c.1, h⟩ c.2.1).map Fin.val) :
    PlaneTreeCorrectOn far verts code.edges.length legsOf (readBack vc code.edges cc walk) := by
  set M := computedRotationMap code hv with hM
  have hwf := computedRotationMap_wellFormed code hv
  have hinv : ∀ x, M.pairing (M.pairing x) = x := hwf.2.1
  have hfree : ∀ x, M.pairing x ≠ x := hwf.2.2
  set f : Fin M.dartCount → Bool := fun d => cc.1[d.val]?.getD false with hf
  -- the single component
  obtain ⟨c, hcc⟩ : ∃ c, cc.2 = [c] := by
    have := hc.one_walk
    rw [hcomp] at this
    match h : cc.2, this with
    | [c], _ => exact ⟨c, rfl⟩
  have hhead : cc.2.headD (0, 0, [], []) = c := by rw [hcc]; rfl
  have hcmem : c ∈ cc.2 := by rw [hcc]; exact List.mem_singleton_self c
  have hr : c.1 < M.dartCount := hc.roots_valid c hcmem
  set r : Fin M.dartCount := ⟨c.1, hr⟩ with hrdef
  set Wd := contourWalk M f r c.2.1 with hWd
  have hwalk' : walk = Wd.map Fin.val := hwalk c hcc hr
  -- the walk covers every dart once
  have hcov : Wd.Perm (List.finRange M.dartCount) := by
    have := hc.covers
    rw [flatMap_attach_eq cc.2 (fun x => x.1 < M.dartCount) (hc.roots_valid)
      (fun x h => contourWalk M f ⟨x.1, h⟩ x.2.1)
      (fun x => if h : x.1 < M.dartCount then contourWalk M f ⟨x.1, h⟩ x.2.1 else [])
      (fun x h => by simp [h])] at this
    rw [hcc] at this
    simpa [hr] using this
  have hWnd : Wd.Nodup := hcov.nodup_iff.mpr (List.nodup_finRange _)
  have hWmem : ∀ x, x ∈ Wd := fun x => hcov.mem_iff.mpr (List.mem_finRange x)
  have hdc : M.dartCount = 2 * code.edges.length := rfl
  have hlen : 0 < c.2.1 := by
    rcases Nat.eq_zero_or_pos c.2.1 with h | h
    · exfalso
      have := hWmem ⟨0, by omega⟩
      rw [hWd, h] at this
      simp [contourWalk] at this
    · exact h
  -- the tree word reduces to the empty stack
  have hred : red M.pairing [] (Wd.filter f) = [] := by
    have htc := hc.tree_caps c hcmem hr (hc.treeCaps_valid c hcmem)
    rw [isCapOrder_iff_capOrd] at htc
    exact red_nil_of_capOrd hinv _ _ (hWnd.filter _) htc
  have ht : ∀ x, f (M.pairing x) = f x := fun x => (hc.tree_pairing x).symm
  -- hosts and edges
  let hst : Fin M.dartCount → VertexCode := fun x => vc (hostN code.edges x.val)
  let ed : Fin M.dartCount → ℕ := fun x => x.val / 2
  set r0 := vc (hostN code.edges c.1) with hr0
  have hroot : ∀ x, Wd.head? = some x → hst x = r0 := by
    intro x hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlen
    rw [hWd, show c.2.1 = k + 1 by omega, contourWalk] at hx
    simp only [List.head?_cons, Option.some.injEq] at hx
    rw [← hx]
  have hchain : ∀ u x y v, Wd = u ++ x :: y :: v →
      hst y = if f x then hst (M.pairing x) else hst x := by
    have key : ∀ (k : ℕ) (a : Fin M.dartCount) u x y v, contourWalk M f a k = u ++ x :: y :: v →
        y = contourStep M f x := by
      intro k
      induction k with
      | zero => intro a u x y v h; simp [contourWalk] at h
      | succ k ih =>
        intro a u x y v h
        rw [contourWalk] at h
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          cases k with
          | zero => simp [contourWalk] at h
          | succ k =>
            rw [contourWalk] at h
            simp only [List.cons.injEq] at h
            exact h.1.symm
        | cons b u =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ih _ u x y v h.2
    intro u x y v h
    rw [key _ _ u x y v h, contourStep]
    split_ifs
    · exact congrArg vc (computed_host_rotation code hv _)
    · exact congrArg vc (computed_host_rotation code hv _)
  have hfar' : ∀ x ∈ Wd, far (ed x) (hst x) = some (hst (M.pairing x)) := by
    intro x _
    simp only [ed, hst]
    rw [computed_pairing_val code hv x]
    exact hfar x.val x.isLt
  -- the replay
  have hrun := walkRunOn_steps hinv ht hWnd hred hroot hchain far hfar'
  have hsteps : (readBack vc code.edges cc walk).2.1 = stepsAux M.pairing f ed [] Wd := by
    simp only [readBack, hwalk']
    have := stepsAux_map Fin.val Fin.val_injective M.pairing f ed mateN (flagN cc.1) (· / 2)
      (fun x => (computed_pairing_val code hv x).symm)
      (fun x => by simp [flagN, f, List.getD_eq_getElem?_getD]) (fun _ => rfl) [] Wd
    simpa using this
  have hroot' : (readBack vc code.edges cc walk).1 = r0 := by
    simp only [readBack, hcc, List.headD_cons, hr0]
  have hcaps' : (readBack vc code.edges cc walk).2.2 = c.2.2.1.map (· / 2) := by
    simp only [readBack, hcc, List.headD_cons]
  rw [show readBack vc code.edges cc walk = (r0, stepsAux M.pairing f ed [] Wd, c.2.2.1.map (· / 2))
    from Prod.ext hroot' (Prod.ext hsteps hcaps')]
  have hall : ∀ st, walkRunOn far (WalkState.init r0) (stepsAux M.pairing f ed [] Wd) = some st →
      st = stateOf M.pairing f hst ed r0 Wd := by
    intro st h
    rw [hrun] at h
    exact (Option.some.inj h).symm
  -- facts on the first visits
  have hfreshND := fresh_nodup (p := M.pairing) (t := f) hWnd
  have hcl : ∀ x ∈ Wd, M.pairing x ∈ Wd := fun x _ => hWmem _
  have hlt2 : ∀ e < code.edges.length, 2 * e + 1 < M.dartCount := fun e he => by
    rw [hdc]; omega
  have hlt1 : ∀ e < code.edges.length, 2 * e < M.dartCount := fun e he => by
    have := hlt2 e he; omega
  have hdowns : ∀ e (he : e < code.edges.length),
      e ∈ (fresh M.pairing f Wd).map ed ↔ f ⟨2 * e, hlt1 e he⟩ = true := by
    intro e he
    have hpe : M.pairing ⟨2 * e, hlt1 e he⟩ = ⟨2 * e + 1, hlt2 e he⟩ := by
      apply Fin.ext
      rw [computed_pairing_val]
      simp [mateN]
    constructor
    · intro h
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
      have hfx := ((mem_fresh_iff hfree hWnd x).mp hx).2.1
      rcases eq_or_eq_mateN_of_div (x := 2 * e) (y := x.val) (by simp [ed] at hxe; omega) with h1 | h1
      · rw [show x = ⟨2 * e, hlt1 e he⟩ from Fin.ext h1] at hfx; exact hfx
      · have : x = ⟨2 * e + 1, hlt2 e he⟩ := Fin.ext (by rw [h1]; simp [mateN])
        rw [this, ← hpe, ht] at hfx
        exact hfx
    · intro h
      rcases fresh_or_mate hinv hfree ht hWnd hcl _ (hWmem _) h with h1 | h1
      · exact List.mem_map.mpr ⟨_, h1, by simp [ed]⟩
      · refine List.mem_map.mpr ⟨_, h1, ?_⟩
        rw [hpe]; simp [ed]; omega
  -- vertex count
  have htreeLen : (Wd.filter f).length = treeDartCount M f := by
    rw [(hcov.filter _).length_eq, treeDartCount]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext x
    simp
  have hfreshLen : 2 * (fresh M.pairing f Wd).length = (Wd.filter f).length :=
    two_mul_length_fresh hinv ht hWnd hred
  have hacyc : M.vertexCount = treeDartCount M f / 2 + 1 := by
    have := hc.tree_acyclic; rw [hcomp] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]; rfl
  · intro st h
    rw [hall st h]
    exact stack_stateOf_final hred
  · intro st h
    rw [hall st h]
    have hsub : verts ⊆ (stateOf M.pairing f hst ed r0 Wd).entered := by
      intro v hv'
      obtain ⟨d, hd, rfl⟩ := hcover v hv'
      obtain ⟨u, w, hs⟩ := List.append_of_mem (hWmem ⟨d, hd⟩)
      have hl := (linked_at hroot hchain u ⟨d, hd⟩ w hs).1
      change vc (hostN code.edges d) = _ at hl
      rw [hl]
      simp only [stateOf, hostOf]
      have hpre : fresh M.pairing f u ⊆ fresh M.pairing f Wd := by
        intro z hz
        rw [hs, fresh, freshAux_append]
        exact List.mem_append_left _ hz
      cases hR : red M.pairing [] (u.filter f) with
      | nil => simp
      | cons s R =>
        have hs' := red_subset_fresh hinv ht hWnd hred u (⟨d, hd⟩ :: w) hs s (by rw [hR]; simp)
        simp only [List.head?_cons, Option.map_some, Option.getD_some, Function.comp_apply]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hpre hs', rfl⟩)
    have hlenE : (stateOf M.pairing f hst ed r0 Wd).entered.length = verts.length := by
      have : (stateOf M.pairing f hst ed r0 Wd).entered.length =
          (fresh M.pairing f Wd).length + 1 := by simp [stateOf]
      omega
    exact ((List.subperm_of_subset hverts hsub).perm_of_length_le (by omega)).symm
  · intro st h
    rw [hall st h]
    simp only [stateOf]
    refine hfreshND.map_on ?_
    intro x hx y hy hxy
    rcases eq_or_eq_mateN_of_div (x := x.val) (y := y.val) hxy with h1 | h1
    · exact (Fin.ext h1).symm
    · exfalso
      have : y = M.pairing x := Fin.ext (by rw [h1, computed_pairing_val])
      exact fresh_exclusive hinv hfree hWnd x hx (this ▸ hy)
  · intro st h
    rw [hall st h]
    simp only [stateOf]
    have hfl : ∀ x : Fin M.dartCount, f x = flagN cc.1 x.val := fun x => by
      simp [flagN, f, List.getD_eq_getElem?_getD]
    have hflag2 : ∀ e < code.edges.length, flagN cc.1 (2 * e + 1) = flagN cc.1 (2 * e) := by
      intro e he
      have := ht ⟨2 * e, hlt1 e he⟩
      have hpe : M.pairing ⟨2 * e, hlt1 e he⟩ = ⟨2 * e + 1, hlt2 e he⟩ := by
        apply Fin.ext; rw [computed_pairing_val]; simp [mateN]
      rw [hpe, hfl, hfl] at this
      exact this
    let φN : ℕ → ℕ × VertexCode := fun d => (d / 2, vc (hostN code.edges d))
    have hL : ((Wd.filter fun x => !f x).map fun x => (ed x, hst x)) =
        ((Wd.map Fin.val).filter fun d => !flagN cc.1 d).map φN := by
      rw [List.filter_map, List.map_map]
      congr 1
    have hfin : (List.finRange M.dartCount).map Fin.val = List.range (2 * code.edges.length) := by
      apply List.ext_getElem (by simp [hdc])
      intro i h1 h2; simp
    have hWr : (Wd.map Fin.val).Perm (List.range (2 * code.edges.length)) := hfin ▸ hcov.map _
    rw [hL]
    refine ((hWr.filter _).map _).trans ?_
    rw [range_two_mul, List.filter_flatMap, List.map_flatMap]
    have hfilt : ∀ (l : List ℕ) (b : ℕ → Bool) (g : ℕ → List (ℕ × VertexCode)),
        (l.filter b).flatMap g = l.flatMap fun e => if b e then g e else [] := by
      intro l b g
      induction l with
      | nil => rfl
      | cons a l ih => cases ha : b a <;> simp [ha, ih]
    rw [hfilt]
    apply perm_flatMap_of_perm
    intro e he
    have he' : e < code.edges.length := List.mem_range.mp he
    have hd := hdowns e he'
    rw [hfl] at hd
    by_cases hfe : flagN cc.1 (2 * e) = true
    · have : e ∈ (fresh M.pairing f Wd).map ed := hd.mpr hfe
      simp [this, hfe, hflag2 e he']
    · have : e ∉ (fresh M.pairing f Wd).map ed := fun h => hfe (hd.mp h)
      simp only [this, not_false_eq_true, decide_true, ↓reduceIte]
      have hfe' : flagN cc.1 (2 * e) = false := by simpa using hfe
      simp only [List.filter_cons, List.filter_nil, hfe', hflag2 e he', Bool.not_false,
        ↓reduceIte, List.map_cons, List.map_nil]
      refine List.Perm.trans ?_ (hlegs e he').symm
      have h1 : (2 * e + 1) / 2 = e := by omega
      have h2 : 2 * e / 2 = e := by omega
      simp only [φN, h1, h2]
      exact List.Perm.swap _ _ _
  · intro st h
    rw [hall st h]
    simp only [stateOf]
    have hco := hc.caps c hcmem hr (hc.caps_valid c hcmem)
    rw [isCapOrder_iff_capOrd] at hco
    have := capRun_map (ed := ed) (hst := hst) hinv
      (fun x => by simp only [ed]; rw [computed_pairing_val, div_two_mateN])
      (fun x y hxy => by
        rcases eq_or_eq_mateN_of_div (x := x.val) (y := y.val) hxy with h1 | h1
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext (by rw [h1, computed_pairing_val])))
      _ _ (hWnd.filter _) hco
    convert this using 2
    simp [ed]

/-- The vertices hosting a dart number the vertices of the computed map. -/
theorem computed_vertexCount_of_incident (code : MixedCode) {bt ut : ℕ} (hv : code.Valid bt ut)
    (hinc : ∀ v < code.vertices, ∃ d < 2 * code.edges.length, hostN code.edges d = v) :
    (computedRotationMap code hv).vertexCount = code.vertices := by
  have h := computedRotationMap_vertexCount_add_isolated code hv
  have hz : Fintype.card {v : Fin code.vertices //
      (code.toMultiGraph hv).selectedDegree Finset.univ v = 0} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨v, hv0⟩ => ?_⟩
    obtain ⟨d, hd, hdv⟩ := hinc v.val v.isLt
    rw [PlanarHom.MultiGraph.selectedDegree, Finset.sum_eq_zero_iff] at hv0
    have he : d / 2 < code.edges.length := by omega
    have h0 := hv0 ⟨d / 2, he⟩ (Finset.mem_univ _)
    simp only [hostN, List.getD_eq_getElem _ _ he] at hdv
    simp only [MixedCode.toMultiGraph, List.get_eq_getElem, Fin.ext_iff] at h0
    split_ifs at hdv <;> simp_all
  omega

/-- **The read plane tree code is correct** for a mixed code whose computed map is connected and
every vertex of which hosts a dart; the vertices are listed by their names. -/
theorem planeTreeCorrectOn_readBack_of_connected (code : MixedCode) {bt ut : ℕ}
    (hv : code.Valid bt ut) (hpos : 0 < code.edges.length)
    (hconn : (computedRotationMap code hv).Connected)
    (hinc : ∀ v < code.vertices, ∃ d < 2 * code.edges.length, hostN code.edges d = v)
    (vc : ℕ → VertexCode) (hvc : Function.Injective vc)
    (far : ℕ → VertexCode → Option VertexCode)
    (hfar : ∀ d < 2 * code.edges.length,
      far (d / 2) (vc (hostN code.edges d)) = some (vc (hostN code.edges (mateN d))))
    (legsOf : ℕ → List (ℕ × VertexCode))
    (hlegs : ∀ e < code.edges.length, (legsOf e).Perm
      [(e, vc (hostN code.edges (2 * e + 1))), (e, vc (hostN code.edges (2 * e)))])
    (cc : ContourCode) (hc : ContourCorrect (computedRotationMap code hv) cc)
    (walk : List ℕ) (hwalk : ∀ c, cc.2 = [c] → ∀ (h : c.1 < 2 * code.edges.length),
      walk = (contourWalk (computedRotationMap code hv)
        (fun d => cc.1[d.val]?.getD false) ⟨c.1, h⟩ c.2.1).map Fin.val) :
    PlaneTreeCorrectOn far ((List.range code.vertices).map vc) code.edges.length legsOf
      (readBack vc code.edges cc walk) := by
  refine planeTreeCorrectOn_readBack code hv hpos
    ((computedRotationMap code hv).componentCount_eq_one_of_connected hconn
      (by change 0 < 2 * code.edges.length; omega))
    vc far hfar legsOf hlegs _ ((List.nodup_range).map hvc) ?_ ?_ cc hc walk hwalk
  · intro v hv'
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨d, hd, hdn⟩ := hinc n (List.mem_range.mp hn)
    exact ⟨d, hd, by rw [hdn]⟩
  · rw [List.length_map, List.length_range]
    exact computed_vertexCount_of_incident code hv hinc

end SymPlGH.Geometry

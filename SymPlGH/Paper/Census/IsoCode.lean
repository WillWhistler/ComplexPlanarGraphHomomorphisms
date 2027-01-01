module

public import SymPlGH.Paper.Census.IsoGraph
public import SymPlGH.Paper.Census.IsoCheck
public import SymPlGH.Paper.Census.Refine

/-!
# Isomorphic codes

Section 50.4. Isomorphism of valid codes is symmetric and transitive; isomorphic codes have the
same number of edge occurrences and are plane, connected and cores together; and an operation on
one of two isomorphic codes is matched, at the image vertex or edge occurrence, by an operation on
the other with isomorphic results.

An isomorphism of codes is read off maps of the vertex and edge indices (`NatIso`): injective
maps between index ranges of the same size under which every edge occurrence goes to one with
the image ends, in some order.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement
open SymPlGH.Paper.Census.GraphCode

theorem isoCodeEquivalence : IsoCodeEquivalenceStatement :=
  ⟨fun _ _ ⟨hg, hh, hi⟩ => ⟨hh, hg, hi.symm⟩,
    fun _ _ _ ⟨hg, _, h₁⟩ ⟨_, hk, h₂⟩ => ⟨hg, hk, h₁.trans h₂⟩⟩

/-! ### Isomorphisms by index maps -/

/-- The ends `q` are the images of the ends `p` under `fv`, in some order. -/
def EndsMatch (fv : ℕ → ℕ) (p q : ℕ × ℕ) : Prop := q = (fv p.1, fv p.2) ∨ q = (fv p.2, fv p.1)

/-- Maps of the vertex and edge indices of `g` to those of `h` that give an isomorphism. -/
def NatIso (g h : GraphCode) (fv fe : ℕ → ℕ) : Prop :=
  g.vertices = h.vertices ∧ g.edges.length = h.edges.length ∧
    (∀ x < g.vertices, fv x < h.vertices) ∧
    (∀ x < g.vertices, ∀ y < g.vertices, fv x = fv y → x = y) ∧
    (∀ i < g.edges.length, fe i < h.edges.length) ∧
    (∀ i < g.edges.length, ∀ j < g.edges.length, fe i = fe j → i = j) ∧
    ∀ i < g.edges.length, EndsMatch fv (g.edges.getD i (0, 0)) (h.edges.getD (fe i) (0, 0))

theorem iso_of_natIso {g h : GraphCode} (hg : g.Valid) (hh : h.Valid) {fv fe : ℕ → ℕ}
    (hn : NatIso g h fv fe) : MultiGraph.Iso (g.toGraph hg) (h.toGraph hh) := by
  obtain ⟨hV, hE, hfv, hfvi, hfe, hfei, hends⟩ := hn
  let f : Fin g.vertices → Fin h.vertices := fun x => ⟨fv x, hfv x x.2⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y hxy => Fin.ext (hfvi x x.2 y y.2 (congrArg Fin.val hxy)), by simp [hV]⟩
  let fE : Fin g.edges.length → Fin h.edges.length := fun i => ⟨fe i, hfe i i.2⟩
  have hfE : Function.Bijective fE := (Fintype.bijective_iff_injective_and_card fE).mpr
    ⟨fun i j hij => Fin.ext (hfei i i.2 j j.2 (congrArg Fin.val hij)), by simp [hE]⟩
  refine ⟨Equiv.ofBijective f hf, Equiv.ofBijective fE hfE, fun i => ?_⟩
  have hm := hends i i.2
  rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ (hfe i i.2)] at hm
  simp only [GraphCode.toGraph, Equiv.ofBijective_apply, f, fE, Fin.ext_iff, List.get_eq_getElem]
  rcases hm with hm | hm
  · left; simp [hm]
  · right; simp [hm]

theorem natIso_of_iso {g h : GraphCode} {hg : g.Valid} {hh : h.Valid}
    (hi : MultiGraph.Iso (g.toGraph hg) (h.toGraph hh)) : ∃ fv fe, NatIso g h fv fe := by
  obtain ⟨v, e, he⟩ := hi
  have hends := iso_ends v e he
  refine ⟨fun x => if hx : x < g.vertices then v ⟨x, hx⟩ else 0,
    fun i => if hk : i < g.edges.length then e ⟨i, hk⟩ else 0,
    by simpa using Fintype.card_congr v, by simpa using Fintype.card_congr e,
    fun x hx => by simp [hx], fun x hx y hy hxy => ?_, fun i hk => by simp [hk],
    fun i hk j hj hij => ?_, fun i hk => ?_⟩
  · simp only [hx, hy, dite_true] at hxy
    exact congrArg Fin.val (v.injective (Fin.ext hxy))
  · simp only [hk, hj, dite_true] at hij
    exact congrArg Fin.val (e.injective (Fin.ext hij))
  · have hgi : g.edges.getD i (0, 0) = g.edges[i] := List.getD_eq_getElem _ _ hk
    have hsrc := (hg ⟨i, hk⟩).1
    have hdst := (hg ⟨i, hk⟩).2
    simp only [List.get_eq_getElem] at hsrc hdst
    have h1 := hends ⟨i, hk⟩
    simp only [EndsMatch, hgi, hsrc, hdst, hk, dite_true]
    rw [List.getD_eq_getElem _ _ (e ⟨i, hk⟩).2]
    exact h1

/-! ### Invariants -/

theorem isoCode_plane {g h : GraphCode} (hc : IsoCode g h) : PlaneCode g → PlaneCode h := by
  obtain ⟨_, hh, hi⟩ := hc
  rintro ⟨_, hp⟩
  exact ⟨hh, hi.is_plane hp⟩

theorem isoCode_connected {g h : GraphCode} (hc : IsoCode g h) : Connected g → Connected h := by
  obtain ⟨_, hh, hi⟩ := hc
  rintro ⟨_, hp⟩
  exact ⟨hh, hi.connected hp⟩

/-- The degree of `u` in a list of edge occurrences, as a sum over the occurrences. -/
theorem degree_eq_sum (l : List (ℕ × ℕ)) (u : ℕ) :
    (l.filter fun p => p.1 = u).length + (l.filter fun p => p.2 = u).length =
      ∑ i : Fin l.length, ((if (l[(i : ℕ)]).1 = u then 1 else 0) +
        (if (l[(i : ℕ)]).2 = u then 1 else 0)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show _ = ∑ i : Fin (l.length + 1), ((if ((a :: l)[(i : ℕ)]).1 = u then 1 else 0) +
        (if ((a :: l)[(i : ℕ)]).2 = u then 1 else 0))
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ← ih,
      List.filter_cons]
    by_cases h1 : a.1 = u <;> by_cases h2 : a.2 = u <;> simp [h1, h2] <;> omega

/-- Normalised ends along an injective map of vertices. -/
theorem normal_of_map {n m : ℕ} (w : Fin n → Fin m) (hw : Function.Injective w) (a b a' b' : Fin n)
    (q q' : ℕ × ℕ) (hq : q = ((w a : ℕ), (w b : ℕ)) ∨ q = ((w b : ℕ), (w a : ℕ)))
    (hq' : q' = ((w a' : ℕ), (w b' : ℕ)) ∨ q' = ((w b' : ℕ), (w a' : ℕ)))
    (h : (min q.1 q.2, max q.1 q.2) = (min q'.1 q'.2, max q'.1 q'.2)) :
    (min (a : ℕ) b, max (a : ℕ) b) = (min (a' : ℕ) b', max (a' : ℕ) b') := by
  have e1 : (min q.1 q.2, max q.1 q.2) = (min (w a : ℕ) (w b), max (w a : ℕ) (w b)) := by
    rcases hq with rfl | rfl
    · rfl
    · simp [min_comm, max_comm]
  have e2 : (min q'.1 q'.2, max q'.1 q'.2) = (min (w a' : ℕ) (w b'), max (w a' : ℕ) (w b')) := by
    rcases hq' with rfl | rfl
    · rfl
    · simp [min_comm, max_comm]
  rw [e1, e2] at h
  rcases normal_pair_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hw (Fin.ext h1), hw (Fin.ext h2)]
  · rw [hw (Fin.ext h1), hw (Fin.ext h2)]
    simp [min_comm, max_comm]

theorem isoCode_core {g h : GraphCode} (hc : IsoCode g h) : IsCore g → IsCore h := by
  obtain ⟨hg, hh, v, e, he⟩ := hc
  have hends := iso_ends v e he
  rintro ⟨hloop, hnd, hdeg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    let i := e.symm ⟨j, hj⟩
    have hx : h.edges[(e i : ℕ)] = h.edges[j] := by simp [i]
    rw [← hx]
    have hl := hloop _ (List.getElem_mem i.2)
    intro hq
    apply hl
    rcases hends i with h1 | h1 <;> rw [h1] at hq <;> simp only at hq
    · exact congrArg Fin.val (v.injective (Fin.ext hq))
    · exact (congrArg Fin.val (v.injective (Fin.ext hq))).symm
  · rw [List.nodup_iff_injective_getElem] at hnd ⊢
    intro j j' hjj
    simp only [List.getElem_map] at hjj
    have hj : (j : ℕ) < h.edges.length := by simpa using j.2
    have hj' : (j' : ℕ) < h.edges.length := by simpa using j'.2
    let i := e.symm ⟨j, hj⟩
    let i' := e.symm ⟨j', hj'⟩
    have hx : h.edges[(e i : ℕ)] = h.edges[(j : ℕ)] := by simp [i]
    have hx' : h.edges[(e i' : ℕ)] = h.edges[(j' : ℕ)] := by simp [i']
    rw [← hx, ← hx'] at hjj
    have key := normal_of_map v v.injective _ _ _ _ _ _ (hends i) (hends i') hjj
    have hii := @hnd ⟨i, by simp⟩ ⟨i', by simp⟩ (by simpa using key)
    have hii' : i = i' := Fin.ext (by simpa using congrArg Fin.val hii)
    have : (⟨j, hj⟩ : Fin h.edges.length) = ⟨j', hj'⟩ := by
      have := congrArg e hii'
      simpa [i, i'] using this
    exact Fin.ext (by simpa using this)
  · intro u hu
    let u' := v.symm ⟨u, hu⟩
    have hdu := hdeg u' u'.2
    rw [degree_eq_sum] at hdu ⊢
    have hu' : u = (v u' : ℕ) := by simp [u']
    rw [hu', ← Equiv.sum_comp e]
    refine hdu.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    have hv : ∀ x : Fin g.vertices, ((v x : ℕ) = (v u' : ℕ)) ↔ ((x : ℕ) = (u' : ℕ)) := by
      intro x
      rw [Fin.val_inj, Fin.val_inj, v.injective.eq_iff]
    rcases hends i with h1 | h1 <;> rw [h1] <;> simp only [hv]
    exact add_comm _ _

theorem isoInvariants : IsoInvariantsStatement := by
  intro g h hc
  have hc' := isoCodeEquivalence.1 g h hc
  obtain ⟨_, _, _, e, _⟩ := id hc
  exact ⟨by simpa using Fintype.card_congr e, ⟨isoCode_plane hc, isoCode_plane hc'⟩,
    ⟨isoCode_connected hc, isoCode_connected hc'⟩, ⟨isoCode_core hc, isoCode_core hc'⟩⟩

/-! ### Operations along an isomorphism -/

/-- A map of indices below `L`, with `L` sent to `L'`. -/
def extendMap (f : ℕ → ℕ) (L L' : ℕ) : ℕ → ℕ := fun i => if i < L then f i else L'

theorem extendMap_of_lt {f : ℕ → ℕ} {L L' i : ℕ} (hi : i < L) : extendMap f L L' i = f i := by
  simp [extendMap, hi]

theorem extendMap_self (f : ℕ → ℕ) (L L' : ℕ) : extendMap f L L' L = L' := by
  simp [extendMap]

theorem extendMap_lt {f : ℕ → ℕ} {L L' : ℕ} (hf : ∀ i < L, f i < L') :
    ∀ i < L + 1, extendMap f L L' i < L' + 1 := by
  intro i hi
  unfold extendMap
  split_ifs with h
  · have := hf i h; omega
  · omega

theorem extendMap_inj {f : ℕ → ℕ} {L L' : ℕ} (hf : ∀ i < L, f i < L')
    (hfi : ∀ i < L, ∀ j < L, f i = f j → i = j) :
    ∀ i < L + 1, ∀ j < L + 1, extendMap f L L' i = extendMap f L L' j → i = j := by
  intro i hi j hj hij
  unfold extendMap at hij
  split_ifs at hij with h1 h2 h2
  · exact hfi i h1 j h2 hij
  · have := hf i h1; omega
  · have := hf j h2; omega
  · omega

theorem endsMatch_extend {fv : ℕ → ℕ} {n m : ℕ} {p q : ℕ × ℕ} (hp : p.1 < n ∧ p.2 < n)
    (h : EndsMatch fv p q) : EndsMatch (extendMap fv n m) p q := by
  unfold EndsMatch at h ⊢
  rw [extendMap_of_lt hp.1, extendMap_of_lt hp.2]
  exact h

theorem getD_app_lt {l : List (ℕ × ℕ)} {x : ℕ × ℕ} {j : ℕ} (hj : j < l.length) :
    (l ++ [x]).getD j (0, 0) = l.getD j (0, 0) := List.getD_append _ _ _ _ hj

theorem getD_app_len (l : List (ℕ × ℕ)) (x : ℕ × ℕ) : (l ++ [x]).getD l.length (0, 0) = x := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

theorem getD_set_ne' {l : List (ℕ × ℕ)} {i j : ℕ} (y : ℕ × ℕ) (h : i ≠ j) :
    (l.set i y).getD j (0, 0) = l.getD j (0, 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_self' {l : List (ℕ × ℕ)} {i : ℕ} (y : ℕ × ℕ) (h : i < l.length) :
    (l.set i y).getD i (0, 0) = y := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem bounds_getD {g : GraphCode} (hg : g.Valid) {i : ℕ} (hi : i < g.edges.length) :
    (g.edges.getD i (0, 0)).1 < g.vertices ∧ (g.edges.getD i (0, 0)).2 < g.vertices :=
  (valid_iff_mem g).mp hg _ (getD_mem g hi)

/-- **Operations along an isomorphism.** -/
theorem isoTransport : IsoTransportStatement := by
  intro g h o hc ho
  obtain ⟨hg, hh, hi⟩ := hc
  obtain ⟨fv, fe, hV, hE, hfv, hfvi, hfe, hfei, hends⟩ := natIso_of_iso hi
  cases o with
  | loop v0 =>
    have ho' : v0 < g.vertices := ho
    refine ⟨.loop (fv v0), hfv v0 ho', apply_valid hg ho, apply_valid hh (hfv v0 ho'),
      iso_of_natIso _ _ (fv := fv) (fe := extendMap fe g.edges.length h.edges.length)
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp only [apply, addLoop_vertices, addLoop_edges, List.length_append,
      List.length_cons, List.length_nil, zero_add]
    · exact hV
    · omega
    · exact hfv
    · exact hfvi
    · exact extendMap_lt hfe
    · exact extendMap_inj hfe hfei
    · intro i hi
      by_cases h1 : i < g.edges.length
      · rw [extendMap_of_lt h1, getD_app_lt h1, getD_app_lt (hfe i h1)]
        exact hends i h1
      · obtain rfl : i = g.edges.length := by omega
        rw [extendMap_self, getD_app_len, getD_app_len]
        left; rfl
  | parallel i0 =>
    have ho' : i0 < g.edges.length := ho
    refine ⟨.parallel (fe i0), hfe i0 ho', apply_valid hg ho, apply_valid hh (hfe i0 ho'),
      iso_of_natIso _ _ (fv := fv) (fe := extendMap fe g.edges.length h.edges.length)
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp only [apply, addParallel_vertices, addParallel_edges, List.length_append,
      List.length_cons, List.length_nil, zero_add]
    · exact hV
    · omega
    · exact hfv
    · exact hfvi
    · exact extendMap_lt hfe
    · exact extendMap_inj hfe hfei
    · intro i hi
      by_cases h1 : i < g.edges.length
      · rw [extendMap_of_lt h1, getD_app_lt h1, getD_app_lt (hfe i h1)]
        exact hends i h1
      · obtain rfl : i = g.edges.length := by omega
        rw [extendMap_self, getD_app_len, getD_app_len]
        exact hends i0 ho'
  | pendant v0 =>
    have ho' : v0 < g.vertices := ho
    refine ⟨.pendant (fv v0), hfv v0 ho', apply_valid hg ho, apply_valid hh (hfv v0 ho'),
      iso_of_natIso _ _ (fv := extendMap fv g.vertices h.vertices)
        (fe := extendMap fe g.edges.length h.edges.length) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp only [apply, addPendant_vertices, addPendant_edges, List.length_append,
      List.length_cons, List.length_nil, zero_add]
    · omega
    · omega
    · exact extendMap_lt hfv
    · exact extendMap_inj hfv hfvi
    · exact extendMap_lt hfe
    · exact extendMap_inj hfe hfei
    · intro i hi
      by_cases h1 : i < g.edges.length
      · rw [extendMap_of_lt h1, getD_app_lt h1, getD_app_lt (hfe i h1)]
        exact endsMatch_extend (bounds_getD hg h1) (hends i h1)
      · obtain rfl : i = g.edges.length := by omega
        rw [extendMap_self, getD_app_len, getD_app_len]
        left
        simp only [extendMap_of_lt ho', extendMap_self]
  | subdivide i0 =>
    have ho' : i0 < g.edges.length := ho
    have hab := hends i0 ho'
    have hb0 := bounds_getD hg ho'
    have hbound : ∀ j < g.edges.length, j ≠ i0 →
        EndsMatch (extendMap fv g.vertices h.vertices)
          ((g.edges.set i0 ((g.edges.getD i0 (0, 0)).1, g.vertices) ++
            [(g.vertices, (g.edges.getD i0 (0, 0)).2)]).getD j (0, 0))
          ((h.edges.set (fe i0) ((h.edges.getD (fe i0) (0, 0)).1, h.vertices) ++
            [(h.vertices, (h.edges.getD (fe i0) (0, 0)).2)]).getD (fe j) (0, 0)) := by
      intro j hj hji
      have hne : fe i0 ≠ fe j := fun hh' => hji (hfei j hj i0 ho' hh'.symm)
      rw [getD_app_lt (by simpa using hj), getD_app_lt (by simpa using hfe j hj),
        getD_set_ne' _ (Ne.symm hji), getD_set_ne' _ hne]
      exact endsMatch_extend (bounds_getD hg hj) (hends j hj)
    rcases hab with hS | hW
    · refine ⟨.subdivide (fe i0), hfe i0 ho', apply_valid hg ho, apply_valid hh (hfe i0 ho'),
        iso_of_natIso _ _ (fv := extendMap fv g.vertices h.vertices)
          (fe := extendMap fe g.edges.length h.edges.length) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals simp only [apply, subdivide_vertices, subdivide_edges, List.length_append,
        List.length_set, List.length_cons, List.length_nil, zero_add]
      · omega
      · omega
      · exact extendMap_lt hfv
      · exact extendMap_inj hfv hfvi
      · exact extendMap_lt hfe
      · exact extendMap_inj hfe hfei
      · intro j hj
        by_cases h1 : j < g.edges.length
        · rw [extendMap_of_lt h1]
          by_cases hji : j = i0
          · subst hji
            rw [getD_app_lt (by simpa using h1), getD_app_lt (by simpa using hfe j h1),
              getD_set_self' _ h1, getD_set_self' _ (hfe j h1), hS]
            left
            simp only [extendMap_of_lt hb0.1, extendMap_self]
          · exact hbound j h1 hji
        · obtain rfl : j = g.edges.length := by omega
          rw [extendMap_self]
          have e1 := getD_app_len (g.edges.set i0 ((g.edges.getD i0 (0, 0)).1, g.vertices))
            (g.vertices, (g.edges.getD i0 (0, 0)).2)
          have e2 := getD_app_len (h.edges.set (fe i0) ((h.edges.getD (fe i0) (0, 0)).1,
            h.vertices)) (h.vertices, (h.edges.getD (fe i0) (0, 0)).2)
          simp only [List.length_set] at e1 e2
          rw [e1, e2, hS]
          left
          simp only [extendMap_of_lt hb0.2, extendMap_self]
    · let fe' : ℕ → ℕ := fun j =>
        if j < g.edges.length then (if j = i0 then h.edges.length else fe j) else fe i0
      refine ⟨.subdivide (fe i0), hfe i0 ho', apply_valid hg ho, apply_valid hh (hfe i0 ho'),
        iso_of_natIso _ _ (fv := extendMap fv g.vertices h.vertices) (fe := fe')
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals simp only [apply, subdivide_vertices, subdivide_edges, List.length_append,
        List.length_set, List.length_cons, List.length_nil, zero_add]
      · omega
      · omega
      · exact extendMap_lt hfv
      · exact extendMap_inj hfv hfvi
      · intro j hj
        simp only [fe']
        split_ifs
        · omega
        · have := hfe j ‹_›; omega
        · have := hfe i0 ho'; omega
      · intro j hj k hk hjk
        simp only [fe'] at hjk
        have hb := hfe i0 ho'
        by_cases cj : j < g.edges.length <;> by_cases ck : k < g.edges.length <;>
          by_cases dj : j = i0 <;> by_cases dk : k = i0 <;>
          simp only [cj, ck, dj, dk, ho', ite_true, ite_false] at hjk
        all_goals first
          | omega
          | (have := hfei j cj k ck hjk; omega)
          | (have := hfe j cj; omega)
          | (have := hfe k ck; omega)
          | (have := hfei j cj i0 ho' hjk; omega)
          | (have := hfei i0 ho' k ck hjk; omega)
      · intro j hj
        by_cases h1 : j < g.edges.length
        · by_cases hji : j = i0
          · subst hji
            simp only [fe', h1, ite_true]
            have e2 := getD_app_len (h.edges.set (fe j) ((h.edges.getD (fe j) (0, 0)).1,
              h.vertices)) (h.vertices, (h.edges.getD (fe j) (0, 0)).2)
            simp only [List.length_set] at e2
            rw [getD_app_lt (by simpa using h1), getD_set_self' _ h1, e2, hW]
            right
            simp only [extendMap_of_lt hb0.1, extendMap_self]
          · have := hbound j h1 hji
            simp only [fe', h1, hji, ite_true, ite_false]
            exact this
        · obtain rfl : j = g.edges.length := by omega
          simp only [fe', lt_irrefl, ite_false]
          have e1 := getD_app_len (g.edges.set i0 ((g.edges.getD i0 (0, 0)).1, g.vertices))
            (g.vertices, (g.edges.getD i0 (0, 0)).2)
          simp only [List.length_set] at e1
          rw [e1, getD_app_lt (by simpa using hfe i0 ho'), getD_set_self' _ (hfe i0 ho'), hW]
          right
          simp only [extendMap_of_lt hb0.2, extendMap_self]

end SymPlGH.Paper.Census

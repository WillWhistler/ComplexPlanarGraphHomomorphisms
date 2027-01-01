module

public import SymPlGH.Algorithm.Bands.Intervals

/-!
# The doubled system of a partial matching given by pieces

Section 14 (with the interval permutation of the doubled ends: states
`(e, u)`, an end and the kind of partner to follow next, sent to `(P_u(e), 1 − u)`, `P_u(e) = e` at a missing partner).
The ends are numbered `0, …, N − 1` with `N = 2n`, an end `(x, b)` of the letter `x` getting `x` or `n + x`; the partner
of the other kind is the other end of the letter (`swapHalf`); the partners through the joins are given by **pieces**,
intervals of ends sent to intervals of ends in order or reversed (`pieceMap`); the other ends have no partner.

* `gapsFrom`, `gapsOf`: the complement of disjoint intervals inside `[0, N)`, as intervals (`gapsFrom_spec`).
* `doubled n pieces`: the band system of the states `(e, u)`, numbered `e` and `N + e`: the pieces and the gaps send
  `e` to `N + P(e)` or `N + e` (the gaps marked), the two letter bands send `N + e` to the other end of its letter.
* `doubled_spec`: under the laws of the pieces (disjoint domains and images inside `[0, N)`, one set of ends), the
  doubled system is well formed, of size `2N`, and sends every state to its successor, marked exactly at the missing
  partners.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Gaps -/

/-- **The complement of sorted disjoint intervals inside `[cur, N)`**, as intervals `(start, length)`. -/
def gapsFrom (N : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | cur, [] => if cur < N then [(cur, N - cur)] else []
  | cur, p :: rest => (if cur < p.1 then [(cur, p.1 - cur)] else []) ++ gapsFrom N (p.1 + p.2) rest

/-- Membership of a coordinate in an interval `(start, length)`. -/
abbrev InIv (y : ℕ) (p : ℕ × ℕ) : Prop := p.1 ≤ y ∧ y < p.1 + p.2

/-- **The gaps of sorted disjoint intervals inside `[cur, N)`**: positive, inside `[cur, N)`, sorted and disjoint, and
a coordinate of `[cur, N)` lies in a gap exactly when it lies in no interval. -/
theorem gapsFrom_spec (N : ℕ) : ∀ (cur : ℕ) (iv : List (ℕ × ℕ)),
    iv.Pairwise (fun p q => p.1 + p.2 ≤ q.1) → (∀ p ∈ iv, cur ≤ p.1 ∧ p.1 + p.2 ≤ N) →
    (∀ g ∈ gapsFrom N cur iv, 0 < g.2 ∧ cur ≤ g.1 ∧ g.1 + g.2 ≤ N) ∧
      (gapsFrom N cur iv).Pairwise (fun p q => p.1 + p.2 ≤ q.1) ∧
      (∀ y, cur ≤ y → y < N → ((∃ g ∈ gapsFrom N cur iv, InIv y g) ↔ ¬ ∃ p ∈ iv, InIv y p))
  | cur, [], _, _ => by
      simp only [gapsFrom]
      split_ifs with h
      · refine ⟨fun g hg => ?_, List.pairwise_singleton _ _, fun y h1 h2 => ?_⟩
        · rw [List.mem_singleton.mp hg]
          exact ⟨by simp only; omega, le_rfl, by simp only; omega⟩
        · simp only [List.mem_singleton, exists_eq_left, InIv, List.not_mem_nil, false_and, exists_false,
            not_false_eq_true, iff_true]
          omega
      · refine ⟨fun g hg => absurd hg List.not_mem_nil, List.Pairwise.nil, fun y h1 h2 => ?_⟩
        omega
  | cur, p :: rest, hsort, hge => by
      have hsort' := List.pairwise_cons.mp hsort
      obtain ⟨hp1, hp2⟩ := hge p List.mem_cons_self
      have hge' : ∀ q ∈ rest, p.1 + p.2 ≤ q.1 ∧ q.1 + q.2 ≤ N :=
        fun q hq => ⟨hsort'.1 q hq, (hge q (List.mem_cons_of_mem _ hq)).2⟩
      obtain ⟨h1, h2, h3⟩ := gapsFrom_spec N (p.1 + p.2) rest hsort'.2 hge'
      simp only [gapsFrom]
      have hG0 : ∀ g ∈ (if cur < p.1 then [(cur, p.1 - cur)] else []), g = (cur, p.1 - cur) ∧ cur < p.1 := by
        intro g hg
        split_ifs at hg with hc
        · exact ⟨List.mem_singleton.mp hg, hc⟩
        · exact absurd hg List.not_mem_nil
      refine ⟨fun g hg => ?_, ?_, fun y hy1 hy2 => ?_⟩
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨rfl, hc⟩ := hG0 g hg
          exact ⟨by simp only; omega, le_rfl, by simp only; omega⟩
        · obtain ⟨a, b, c⟩ := h1 g hg
          exact ⟨a, by omega, c⟩
      · refine List.pairwise_append.mpr ⟨?_, h2, fun g hg g' hg' => ?_⟩
        · split_ifs
          · exact List.pairwise_singleton _ _
          · exact List.Pairwise.nil
        · obtain ⟨rfl, hc⟩ := hG0 g hg
          have := (h1 g' hg').2.1
          simp only
          omega
      · constructor
        · rintro ⟨g, hg, hyg⟩ ⟨q, hq, hyq⟩
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨rfl, hc⟩ := hG0 g hg
            simp only [InIv] at hyg
            rcases List.mem_cons.mp hq with rfl | hq'
            · simp only [InIv] at hyq
              omega
            · have := (hge' q hq').1
              simp only [InIv] at hyq
              omega
          · have hgs := (h1 g hg).2.1
            simp only [InIv] at hyg
            rcases List.mem_cons.mp hq with rfl | hq'
            · simp only [InIv] at hyq
              omega
            · exact (h3 y (by omega) hy2).mp ⟨g, hg, hyg⟩ ⟨q, hq', hyq⟩
        · intro hno
          by_cases hlt : y < p.1
          · exact ⟨(cur, p.1 - cur),
              List.mem_append_left _ (by rw [ite_eq_left (by omega)]; exact List.mem_singleton_self _),
              by simp only [InIv]; omega⟩
          · have hyp : p.1 + p.2 ≤ y := by
              by_contra h
              exact hno ⟨p, List.mem_cons_self, by simp only [InIv]; omega⟩
            obtain ⟨g, hg, hyg⟩ := (h3 y hyp hy2).mpr (fun ⟨q, hq, hyq⟩ => hno ⟨q, List.mem_cons_of_mem _ hq, hyq⟩)
            exact ⟨g, List.mem_append_right _ hg, hyg⟩

/-! ## Pieces -/

/-- **A piece of a partial matching**: domain start, image start, length, and whether it reverses the order. -/
abbrev Piece := ℕ × ℕ × ℕ × Bool

/-- The image of a coordinate under a piece containing it. -/
def pieceAt (x : ℕ) (p : Piece) : Option ℕ :=
  if p.1 ≤ x ∧ x < p.1 + p.2.2.1 then some (p.2.1 + if p.2.2.2 then p.2.2.1 - 1 - (x - p.1) else x - p.1) else none

/-- **The partner of a coordinate** through the first piece containing it. -/
def pieceMap (ps : List Piece) (x : ℕ) : Option ℕ := ps.findSome? (pieceAt x)

/-- The other end of the letter of an end: `x ↔ n + x`. -/
def swapHalf (n x : ℕ) : ℕ := if x < n then x + n else x - n

/-- The gaps of the domains of the pieces inside `[0, N)`. -/
def gapsOf (N : ℕ) (ps : List Piece) : List (ℕ × ℕ) :=
  gapsFrom N 0 (sortKey Prod.fst (ps.map fun p => (p.1, p.2.2.1)))

/-- **The bands of the doubled system**: the pieces and the gaps (marked) on the states `e` of the first kind, sent to
`2n + P(e)` and `2n + e`; the two letter bands on the states `2n + e`, sent to the other end of the letter. -/
def doubledBands (n : ℕ) (ps : List Piece) : List (IBand Bool) :=
  (ps.map fun p => (p.1, 2 * n + p.2.1, p.2.2.1, p.2.2.2, false)) ++
    ((gapsOf (2 * n) ps).map fun g => (g.1, 2 * n + g.1, g.2, false, true)) ++
    (if 0 < n then [(2 * n, n, n, false, false), (2 * n + n, 0, n, false, false)] else [])

/-- **The doubled system of the pieces.** -/
def doubled (n : ℕ) (ps : List Piece) : System Bool := System.ofIntervals (doubledBands n ps)

/-- **The laws of the pieces** of a partial matching of `2n` ends: positive lengths, disjoint domains and disjoint
images inside `[0, 2n)`, the images covering the domains exactly. -/
structure PieceLaws (n : ℕ) (ps : List Piece) : Prop where
  pos : ∀ p ∈ ps, 0 < p.2.2.1
  dom_in : ∀ p ∈ ps, p.1 + p.2.2.1 ≤ 2 * n
  img_in : ∀ p ∈ ps, p.2.1 + p.2.2.1 ≤ 2 * n
  dom_disj : ps.Pairwise fun p q => ∀ y, ¬ (InIv y (p.1, p.2.2.1) ∧ InIv y (q.1, q.2.2.1))
  img_disj : ps.Pairwise fun p q => ∀ y, ¬ (InIv y (p.2.1, p.2.2.1) ∧ InIv y (q.2.1, q.2.2.1))
  same : ∀ y, (∃ p ∈ ps, InIv y (p.2.1, p.2.2.1)) ↔ (∃ p ∈ ps, InIv y (p.1, p.2.2.1))

/-! ## The partner through the pieces -/

/-- A piece maps `x` to `y` exactly when `x` lies in its interval and `y` is the corresponding
    position of its image interval, read backwards when the piece is reversed. -/
theorem pieceAt_eq_some_iff {x : ℕ} {p : Piece} {y : ℕ} :
    pieceAt x p = some y ↔
      InIv x (p.1, p.2.2.1) ∧ y = p.2.1 + if p.2.2.2 then p.2.2.1 - 1 - (x - p.1) else x - p.1 := by
  unfold pieceAt InIv
  by_cases h : p.1 ≤ x ∧ x < p.1 + p.2.2.1
  · rw [ite_eq_left h, Option.some.injEq]
    exact ⟨fun e => ⟨h, e.symm⟩, fun e => e.2.symm⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => absurd e (by simp), fun e => absurd e.1 h⟩

/-- A position reads no piece data exactly when it lies outside the piece's interval. -/
theorem pieceAt_eq_none_iff {x : ℕ} {p : Piece} : pieceAt x p = none ↔ ¬ InIv x (p.1, p.2.2.1) := by
  unfold pieceAt InIv
  by_cases h : p.1 ≤ x ∧ x < p.1 + p.2.2.1
  · rw [ite_eq_left h]
    exact ⟨fun e => absurd e (by simp), fun e => absurd h e⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- **The partner through the pieces is that of the piece containing the coordinate.** -/
theorem pieceMap_eq : ∀ {ps : List Piece}, (ps.Pairwise fun p q => ∀ y, ¬ (InIv y (p.1, p.2.2.1) ∧
    InIv y (q.1, q.2.2.1))) → ∀ {k : ℕ} (hk : k < ps.length) {x : ℕ}, InIv x (ps[k].1, ps[k].2.2.1) →
    pieceMap ps x = pieceAt x ps[k]
  | [], _, k, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | p :: rest, hd, k, hk, x, hx => by
      have hd' := List.pairwise_cons.mp hd
      unfold pieceMap
      rw [List.findSome?_cons]
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hx ⊢
          cases hp : pieceAt x p with
          | none => exact absurd hx (pieceAt_eq_none_iff.mp hp)
          | some y => rfl
      | succ k =>
          have hk' : k < rest.length := by simpa using hk
          have hx' : InIv x (rest[k].1, rest[k].2.2.1) := hx
          cases hp : pieceAt x p with
          | none =>
              have := pieceMap_eq hd'.2 hk' hx'
              unfold pieceMap at this
              rw [this]
              rfl
          | some y =>
              exact absurd ⟨(pieceAt_eq_some_iff.mp hp).1, hx'⟩ (hd'.1 _ (List.getElem_mem hk') x)

/-- A position covered by no piece of the list reads no data. -/
theorem pieceMap_eq_none {ps : List Piece} {x : ℕ} (h : ¬ ∃ p ∈ ps, InIv x (p.1, p.2.2.1)) : pieceMap ps x = none := by
  unfold pieceMap
  rw [List.findSome?_eq_none_iff]
  intro p hp
  exact pieceAt_eq_none_iff.mpr (fun hx => h ⟨p, hp, hx⟩)

/-! ## The gaps of the pieces -/

/-- **The gaps of the domains of lawful pieces.** -/
theorem gapsOf_spec {n : ℕ} {ps : List Piece} (h : PieceLaws n ps) :
    (∀ g ∈ gapsOf (2 * n) ps, 0 < g.2 ∧ g.1 + g.2 ≤ 2 * n) ∧
      (gapsOf (2 * n) ps).Pairwise (fun p q => p.1 + p.2 ≤ q.1) ∧
      (∀ y < 2 * n, (∃ g ∈ gapsOf (2 * n) ps, InIv y g) ↔ ¬ ∃ p ∈ ps, InIv y (p.1, p.2.2.1)) := by
  set ds := ps.map fun p => (p.1, p.2.2.1) with hds
  set iv := sortKey Prod.fst ds with hiv
  have hperm : iv.Perm ds := sortKey_perm _ _
  have hmem : ∀ q, q ∈ iv ↔ ∃ p ∈ ps, (p.1, p.2.2.1) = q := by
    intro q
    rw [hperm.mem_iff, hds, List.mem_map]
  have hposI : ∀ q ∈ iv, 0 < q.2 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := (hmem q).mp hq
    exact h.pos p hp
  have hdisjD : ds.Pairwise fun p q => ∀ y, ¬ (InIv y p ∧ InIv y q) := by
    rw [hds, List.pairwise_map]
    exact h.dom_disj
  have hdisjI : iv.Pairwise fun p q => ∀ y, ¬ (InIv y p ∧ InIv y q) :=
    (hperm.pairwise_iff (fun {a b} hab y hy => hab y ⟨hy.2, hy.1⟩)).mpr hdisjD
  have hsortI : iv.Pairwise fun p q => p.1 ≤ q.1 := sortKey_sorted _ _
  have hsep : iv.Pairwise fun p q => p.1 + p.2 ≤ q.1 := by
    refine List.Pairwise.imp_of_mem ?_ (hsortI.and hdisjI)
    intro a b ha hb ⟨h1, h2⟩
    by_contra hlt
    exact h2 b.1 ⟨⟨h1, by omega⟩, ⟨le_rfl, by have := hposI b hb; omega⟩⟩
  obtain ⟨g1, g2, g3⟩ := gapsFrom_spec (2 * n) 0 iv hsep (fun q hq => by
    obtain ⟨p, hp, rfl⟩ := (hmem q).mp hq
    exact ⟨Nat.zero_le _, h.dom_in p hp⟩)
  refine ⟨fun g hg => ⟨(g1 g hg).1, (g1 g hg).2.2⟩, g2, fun y hy => ?_⟩
  rw [show gapsOf (2 * n) ps = gapsFrom (2 * n) 0 iv from rfl, g3 y (Nat.zero_le _) hy]
  constructor
  · intro hno ⟨p, hp, hyp⟩
    exact hno ⟨(p.1, p.2.2.1), (hmem _).mpr ⟨p, hp, rfl⟩, hyp⟩
  · intro hno ⟨q, hq, hyq⟩
    obtain ⟨p, hp, rfl⟩ := (hmem q).mp hq
    exact hno ⟨p, hp, hyq⟩

/-- Pairwise disjoint intervals are disjoint as a family. -/
theorem disj_of_pairwise' {iv : List (ℕ × ℕ)} (h : iv.Pairwise fun p q => ∀ y, ¬ (InIv y p ∧ InIv y q)) :
    ∀ i (hi : i < iv.length) j (hj : j < iv.length), i ≠ j → ∀ y, ¬ (InIv y iv[i] ∧ InIv y iv[j]) := by
  intro i hi j hj hij y hy
  rcases Nat.lt_or_gt_of_ne hij with h1 | h1
  · exact List.pairwise_iff_getElem.mp h i j hi hj h1 y hy
  · exact List.pairwise_iff_getElem.mp h j i hj hi h1 y ⟨hy.2, hy.1⟩

/-- **Disjoint intervals partitioning `[0, N)` have total length `N`.** -/
theorem sum_len_of_partition (N : ℕ) (iv : List (ℕ × ℕ)) (hdisj : iv.Pairwise fun p q => ∀ y, ¬ (InIv y p ∧ InIv y q))
    (hin : ∀ p ∈ iv, p.1 + p.2 ≤ N) (hcov : ∀ y < N, ∃ p ∈ iv, InIv y p) : (iv.map Prod.snd).sum = N := by
  classical
  set U := (Finset.range iv.length).biUnion fun k => Finset.Ico (iv[k]?.getD (0, 0)).1
    ((iv[k]?.getD (0, 0)).1 + (iv[k]?.getD (0, 0)).2) with hU
  have hget : ∀ k (hk : k < iv.length), iv[k]?.getD (0, 0) = iv[k] := fun k hk => by
    rw [List.getElem?_eq_getElem hk]; rfl
  have hcard : U.card = (iv.map Prod.snd).sum := by
    rw [hU, Finset.card_biUnion]
    · simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
      rw [← sum_map_range]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [hget k (by simpa using h1)]
    · intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy1 hy2
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      rw [hget i hi', Finset.mem_Ico] at hy1
      rw [hget j hj', Finset.mem_Ico] at hy2
      exact disj_of_pairwise' hdisj i hi' j hj' hij y ⟨hy1, hy2⟩
  have hsub : U ⊆ Finset.range N := by
    intro y hy
    rw [hU, Finset.mem_biUnion] at hy
    obtain ⟨k, hk, hyk⟩ := hy
    have hk' := Finset.mem_range.mp hk
    rw [hget k hk', Finset.mem_Ico] at hyk
    have := hin _ (List.getElem_mem hk')
    exact Finset.mem_range.mpr (by omega)
  have hsup : Finset.range N ⊆ U := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := hcov y (Finset.mem_range.mp hy)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [hU, Finset.mem_biUnion]
    exact ⟨k, Finset.mem_range.mpr hk, by rw [hget k hk, Finset.mem_Ico]; exact hyp⟩
  rw [← hcard, Finset.Subset.antisymm hsub hsup, Finset.card_range]

/-! ## The doubled system -/

/-- The value of a band system of interval bands at a coordinate of a band. -/
theorem ofIntervals_at {B : Type} {L : List (IBand B)} (hwf : (System.ofIntervals L).WF)
    (hst : ∀ i (hi : i < L.length), (System.ofIntervals L).srcStart i = L[i].1 ∧
      (System.ofIntervals L).imgStart i = L[i].2.1 ∧ (System.ofIntervals L).lenOf i = L[i].2.2.1 ∧
      (System.ofIntervals L).revOf i = L[i].2.2.2.1 ∧ (System.ofIntervals L).fnOf i = some L[i].2.2.2.2)
    {i : ℕ} (hi : i < L.length) {t : ℕ} (ht : t < L[i].2.2.1) :
    (System.ofIntervals L).perm (L[i].1 + t) = L[i].2.1 + (if L[i].2.2.2.1 then L[i].2.2.1 - 1 - t else t) ∧
      (System.ofIntervals L).bandAt (L[i].1 + t) = some i := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hst i hi
  have hsrc : i ∈ (System.ofIntervals L).src :=
    (System.sortedBy_perm _ _).mem_iff.mpr (List.mem_range.mpr hi)
  have ht' : t < (System.ofIntervals L).lenOf i := by rw [h3]; exact ht
  refine ⟨?_, ?_⟩
  · rw [← h1, System.perm_srcStart_add hwf hsrc ht', h2]
    unfold System.offsetImg
    rw [h3, h4]
  · rw [← h1]
    exact System.bandAt_srcStart_add hwf hsrc ht'

/-- **The doubled system of lawful pieces**: well formed, of size `4n`, sending a state `e` of the first kind to the
state `2n + P(e)` (or `2n + e` at a missing partner, marked exactly there), and a state `2n + e` to the other end of the
letter of `e`. -/
theorem doubled_spec {n : ℕ} {ps : List Piece} (h : PieceLaws n ps) :
    (doubled n ps).WF ∧ (doubled n ps).size = 4 * n ∧
      (∀ x < 2 * n, (doubled n ps).perm x = 2 * n + (pieceMap ps x).getD x ∧
        ((doubled n ps).markAt x = true ↔ pieceMap ps x = none)) ∧
      (∀ x < 2 * n, (doubled n ps).perm (2 * n + x) = swapHalf n x ∧ (doubled n ps).markAt (2 * n + x) = false) := by
  obtain ⟨g1, g2, g3⟩ := gapsOf_spec h
  set gs := gapsOf (2 * n) ps with hgs
  set A : List (IBand Bool) := ps.map fun p => (p.1, 2 * n + p.2.1, p.2.2.1, p.2.2.2, false) with hA
  set G : List (IBand Bool) := gs.map fun g => (g.1, 2 * n + g.1, g.2, false, true) with hG
  set T : List (IBand Bool) := if 0 < n then [(2 * n, n, n, false, false), (2 * n + n, 0, n, false, false)] else []
    with hT
  have hL : doubledBands n ps = A ++ G ++ T := rfl
  -- the domains and the gaps partition `[0, 2n)`
  have hdisjDG : (ps.map (fun p => (p.1, p.2.2.1)) ++ gs).Pairwise fun p q => ∀ y, ¬ (InIv y p ∧ InIv y q) := by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]; exact h.dom_disj
    · exact g2.imp fun {a b} hab y hy => by simp only [InIv] at hy; omega
    · intro p hp g hg y ⟨hy1, hy2⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hy : y < 2 * n := by have := g1 g hg; simp only [InIv] at hy2; omega
      exact (g3 y hy).mp ⟨g, hg, hy2⟩ ⟨q, hq, hy1⟩
  have hsumDG : ((ps.map (fun p => (p.1, p.2.2.1)) ++ gs).map Prod.snd).sum = 2 * n := by
    refine sum_len_of_partition (2 * n) _ hdisjDG (fun q hq => ?_) (fun y hy => ?_)
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact h.dom_in p hp
      · exact (g1 q hq).2
    · by_cases hin : ∃ p ∈ ps, InIv y (p.1, p.2.2.1)
      · obtain ⟨p, hp, hyp⟩ := hin
        exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), hyp⟩
      · obtain ⟨g, hg, hyg⟩ := (g3 y hy).mpr hin
        exact ⟨g, List.mem_append_right _ hg, hyg⟩
  have hn0 : n = 0 → ps = [] ∧ gs = [] := by
    intro hn
    subst hn
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_, List.eq_nil_iff_forall_not_mem.mpr fun g hg => ?_⟩
    · have := h.pos p hp; have := h.dom_in p hp; omega
    · have := g1 g hg; omega
  have hlenA : (A.map fun b => b.2.2.1).sum = (ps.map fun p => p.2.2.1).sum := by
    rw [hA, List.map_map]; rfl
  have hlenG : (G.map fun b => b.2.2.1).sum = (gs.map Prod.snd).sum := by
    rw [hG, List.map_map]; rfl
  have htotal : System.iTotal (doubledBands n ps) = 4 * n := by
    unfold System.iTotal
    rw [hL, List.map_append, List.map_append, List.sum_append, List.sum_append, hlenA, hlenG]
    have e1 : (ps.map fun p => p.2.2.1).sum + (gs.map Prod.snd).sum = 2 * n := by
      rw [← hsumDG, List.map_append, List.sum_append, List.map_map]
      rfl
    by_cases hn : 0 < n
    · rw [hT, ite_eq_left hn]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · rw [hT, ite_eq_right hn]
      simp only [List.map_nil, List.sum_nil]
      omega
  -- the intervals of the bands
  have hmemA : ∀ b ∈ A, ∃ p ∈ ps, b = (p.1, 2 * n + p.2.1, p.2.2.1, p.2.2.2, false) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact ⟨p, hp, rfl⟩
  have hmemG : ∀ b ∈ G, ∃ g ∈ gs, b = (g.1, 2 * n + g.1, g.2, false, true) := by
    intro b hb
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
    exact ⟨g, hg, rfl⟩
  have hmemT : ∀ b ∈ T, 0 < n ∧ (b = (2 * n, n, n, false, false) ∨ b = (2 * n + n, 0, n, false, false)) := by
    intro b hb
    rw [hT] at hb
    split_ifs at hb with hn
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hn, Or.inl rfl⟩
      · exact ⟨hn, Or.inr (List.mem_singleton.mp hb)⟩
    · exact absurd hb List.not_mem_nil
  have hpos : ∀ b ∈ doubledBands n ps, 0 < b.2.2.1 := by
    intro b hb
    rw [hL] at hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨p, hp, rfl⟩ := hmemA b hb
        exact h.pos p hp
      · obtain ⟨g, hg, rfl⟩ := hmemG b hb
        exact (g1 g hg).1
    · obtain ⟨hn, rfl | rfl⟩ := hmemT b hb <;> exact hn
  have hinS : ∀ b ∈ doubledBands n ps, b.1 + b.2.2.1 ≤ System.iTotal (doubledBands n ps) := by
    intro b hb
    rw [htotal]
    rw [hL] at hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨p, hp, rfl⟩ := hmemA b hb
        have := h.dom_in p hp
        simp only
        omega
      · obtain ⟨g, hg, rfl⟩ := hmemG b hb
        have := (g1 g hg).2
        simp only
        omega
    · obtain ⟨hn, rfl | rfl⟩ := hmemT b hb <;> simp only <;> omega
  have hin : ∀ b ∈ doubledBands n ps, b.2.1 + b.2.2.1 ≤ System.iTotal (doubledBands n ps) := by
    intro b hb
    rw [htotal]
    rw [hL] at hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨p, hp, rfl⟩ := hmemA b hb
        have := h.img_in p hp
        simp only
        omega
      · obtain ⟨g, hg, rfl⟩ := hmemG b hb
        have := (g1 g hg).2
        simp only
        omega
    · obtain ⟨hn, rfl | rfl⟩ := hmemT b hb <;> simp only <;> omega
  have hdisjS : (doubledBands n ps).Pairwise System.SrcDisj := by
    rw [hL]
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hA, List.pairwise_map]
      exact h.dom_disj.imp fun hab y hy => by simp only at hy; exact hab y ⟨⟨hy.1, hy.2.1⟩, ⟨hy.2.2.1, hy.2.2.2⟩⟩
    · rw [hG, List.pairwise_map]
      exact g2.imp fun {a b} hab y hy => by simp only at hy; omega
    · intro a ha b hb y hy
      obtain ⟨p, hp, rfl⟩ := hmemA a ha
      obtain ⟨g, hg, rfl⟩ := hmemG b hb
      have hyn : y < 2 * n := by have := (g1 g hg).2; simp only at hy; omega
      exact (g3 y hyn).mp ⟨g, hg, ⟨hy.2.2.1, hy.2.2.2⟩⟩ ⟨p, hp, ⟨hy.1, hy.2.1⟩⟩
    · rw [hT]
      split_ifs
      · refine List.pairwise_pair.mpr fun y hy => ?_
        simp only at hy
        omega
      · exact List.Pairwise.nil
    · intro a ha b hb y hy
      obtain ⟨hn, hb'⟩ := hmemT b hb
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨p, hp, rfl⟩ := hmemA a ha
        have := h.dom_in p hp
        rcases hb' with rfl | rfl <;> simp only at hy <;> omega
      · obtain ⟨g, hg, rfl⟩ := hmemG a ha
        have := (g1 g hg).2
        rcases hb' with rfl | rfl <;> simp only at hy <;> omega
  have hdisjI : (doubledBands n ps).Pairwise System.ImgDisj := by
    rw [hL]
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hA, List.pairwise_map]
      exact h.img_disj.imp fun hab y hy => by
        simp only at hy
        exact hab (y - 2 * n) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rw [hG, List.pairwise_map]
      exact g2.imp fun {a b} hab y hy => by simp only at hy; omega
    · intro a ha b hb y hy
      obtain ⟨p, hp, rfl⟩ := hmemA a ha
      obtain ⟨g, hg, rfl⟩ := hmemG b hb
      simp only at hy
      have hz : y - 2 * n < 2 * n := by have := (g1 g hg).2; omega
      obtain ⟨q, hq, hzq⟩ := (h.same (y - 2 * n)).mp ⟨p, hp, ⟨by omega, by omega⟩⟩
      exact (g3 (y - 2 * n) hz).mp ⟨g, hg, ⟨by omega, by omega⟩⟩ ⟨q, hq, hzq⟩
    · rw [hT]
      split_ifs
      · refine List.pairwise_pair.mpr fun y hy => ?_
        simp only at hy
        omega
      · exact List.Pairwise.nil
    · intro a ha b hb y hy
      obtain ⟨hn, hb'⟩ := hmemT b hb
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨p, hp, rfl⟩ := hmemA a ha
        rcases hb' with rfl | rfl <;> simp only at hy <;> omega
      · obtain ⟨g, hg, rfl⟩ := hmemG a ha
        rcases hb' with rfl | rfl <;> simp only at hy <;> omega
  obtain ⟨hwf, hsize, hst⟩ := System.ofIntervals_spec' hpos hdisjS hinS hdisjI hin
  have hat := fun {i : ℕ} (hi : i < (doubledBands n ps).length) {t : ℕ} (ht : t < (doubledBands n ps)[i].2.2.1) =>
    ofIntervals_at hwf hst hi ht
  have hD : doubled n ps = System.ofIntervals (doubledBands n ps) := rfl
  have hmark : ∀ {i} (hi : i < (doubledBands n ps).length) {t} (ht : t < (doubledBands n ps)[i].2.2.1),
      (doubled n ps).markAt ((doubledBands n ps)[i].1 + t) = (doubledBands n ps)[i].2.2.2.2 := by
    intro i hi t ht
    rw [hD]
    unfold System.markAt
    rw [(hat hi ht).2]
    simp only [(hst i hi).2.2.2.2, Option.getD_some]
  have hperm_at : ∀ {i} (hi : i < (doubledBands n ps).length) {t} (ht : t < (doubledBands n ps)[i].2.2.1) {x : ℕ},
      x = (doubledBands n ps)[i].1 + t → (doubled n ps).perm x = (doubledBands n ps)[i].2.1 +
        (if (doubledBands n ps)[i].2.2.2.1 then (doubledBands n ps)[i].2.2.1 - 1 - t else t) := by
    intro i hi t ht x hx
    rw [hD, hx]
    exact (hat hi ht).1
  have hmark_at : ∀ {i} (hi : i < (doubledBands n ps).length) {t} (ht : t < (doubledBands n ps)[i].2.2.1) {x : ℕ},
      x = (doubledBands n ps)[i].1 + t → (doubled n ps).markAt x = (doubledBands n ps)[i].2.2.2.2 := by
    intro i hi t ht x hx
    rw [hx]
    exact hmark hi ht
  refine ⟨hwf, by rw [hD, hsize, htotal], ?_, ?_⟩
  · intro x hx
    by_cases hd : ∃ p ∈ ps, InIv x (p.1, p.2.2.1)
    · obtain ⟨p, hp, hxp⟩ := hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hkL : k < (doubledBands n ps).length := by rw [hL]; simp [hA]; omega
      have hLk : (doubledBands n ps)[k] = (ps[k].1, 2 * n + ps[k].2.1, ps[k].2.2.1, ps[k].2.2.2, false) := by
        simp only [hL, hA]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_map]
      simp only [InIv] at hxp
      have ht : x - ps[k].1 < (doubledBands n ps)[k].2.2.1 := by rw [hLk]; simp only; omega
      have hxe : x = (doubledBands n ps)[k].1 + (x - ps[k].1) := by rw [hLk]; simp only; omega
      have hpm : pieceMap ps x = pieceAt x ps[k] := pieceMap_eq h.dom_disj hk hxp
      obtain ⟨y, hy⟩ : ∃ y, pieceAt x ps[k] = some y := by
        cases hpa : pieceAt x ps[k] with
        | none => exact absurd hxp (pieceAt_eq_none_iff.mp hpa)
        | some y => exact ⟨y, rfl⟩
      have hyv := (pieceAt_eq_some_iff.mp hy).2
      refine ⟨?_, ?_⟩
      · rw [hperm_at hkL ht hxe, hpm, hy, Option.getD_some, hyv, hLk]
        simp only
        omega
      · rw [hmark_at hkL ht hxe, hpm, hy, hLk]
        simp
    · obtain ⟨g, hg, hxg⟩ := (g3 x hx).mpr hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
      have hkL : A.length + k < (doubledBands n ps).length := by rw [hL]; simp [hG]; omega
      have hLk : (doubledBands n ps)[A.length + k] = (gs[k].1, 2 * n + gs[k].1, gs[k].2, false, true) := by
        simp only [hL]
        rw [List.getElem_append_left (by simp [hG]; omega), List.getElem_append_right (by omega)]
        simp only [hG, Nat.add_sub_cancel_left, List.getElem_map]
      simp only [InIv] at hxg
      have ht : x - gs[k].1 < (doubledBands n ps)[A.length + k].2.2.1 := by rw [hLk]; simp only; omega
      have hxe : x = (doubledBands n ps)[A.length + k].1 + (x - gs[k].1) := by rw [hLk]; simp only; omega
      have hpm : pieceMap ps x = none := pieceMap_eq_none hd
      refine ⟨?_, ?_⟩
      · rw [hperm_at hkL ht hxe, hpm, Option.getD_none, hLk]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [hmark_at hkL ht hxe, hpm, hLk]
        simp
  · intro x hx
    have hn : 0 < n := by omega
    have hTl : T = [(2 * n, n, n, false, false), (2 * n + n, 0, n, false, false)] := by rw [hT, ite_eq_left hn]
    by_cases hxn : x < n
    · have hkL : A.length + G.length < (doubledBands n ps).length := by
        rw [hL, hTl]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hLk : (doubledBands n ps)[A.length + G.length] = (2 * n, n, n, false, false) := by
        simp only [hL, hTl]
        rw [List.getElem_append_right (by simp)]
        simp
      have ht : x < (doubledBands n ps)[A.length + G.length].2.2.1 := by rw [hLk]; exact hxn
      have hxe : 2 * n + x = (doubledBands n ps)[A.length + G.length].1 + x := by rw [hLk]
      refine ⟨?_, ?_⟩
      · rw [hperm_at hkL ht hxe, hLk]
        simp only [Bool.false_eq_true, ↓reduceIte, swapHalf, hxn]
        omega
      · rw [hmark_at hkL ht hxe, hLk]
    · have hkL : A.length + G.length + 1 < (doubledBands n ps).length := by
        rw [hL, hTl]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hLk : (doubledBands n ps)[A.length + G.length + 1] = (2 * n + n, 0, n, false, false) := by
        simp only [hL, hTl]
        rw [List.getElem_append_right (by simp)]
        simp
      have ht : x - n < (doubledBands n ps)[A.length + G.length + 1].2.2.1 := by rw [hLk]; simp only; omega
      have hxe : 2 * n + x = (doubledBands n ps)[A.length + G.length + 1].1 + (x - n) := by
        rw [hLk]; simp only; omega
      refine ⟨?_, ?_⟩
      · rw [hperm_at hkL ht hxe, hLk]
        simp only [Bool.false_eq_true, ↓reduceIte, swapHalf, hxn, Nat.zero_add]
      · rw [hmark_at hkL ht hxe, hLk]

end SymPlGH.Algorithm.Bands

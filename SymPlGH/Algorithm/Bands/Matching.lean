module

public import SymPlGH.Algorithm.Bands.Doubled

/-!
# Partial matchings given by pieces

Section 14, the partial matchings of the doubled ends: pieces of a partial
involution are read off the leaves, tables and joins of a recipe, possibly overlapping, and lists of exposed ends are
paired in order.

* `normalize`: the pieces sorted by start, each trimmed to begin after the earlier ones (`sweep`). When every value of
  a piece is a value of a partial involution `Q` of `[0, N)` and the domains of the pieces cover that of `Q`
  (`Consistent`), the normalized pieces are lawful and give `Q` (`normalize_spec`).
* `clipPiece`: the part of a piece with domain below a bound and values in a window (`pieceAt_clipPiece`).
* `pairRuns`: pieces sending the coordinates of one list of runs to those of another, in order, as far as both reach
  (`pairRuns_agree`, `pairRuns_cover`); each step exhausts a run, so there are at most as many pieces as runs.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Values of a piece -/

/-- A piece is defined at every position of its interval. -/
theorem pieceAt_isSome {x : ℕ} {p : Piece} (h : InIv x (p.1, p.2.2.1)) : ∃ y, pieceAt x p = some y := by
  cases hp : pieceAt x p with
  | none => exact absurd h (pieceAt_eq_none_iff.mp hp)
  | some y => exact ⟨y, rfl⟩

/-- Every point of the image interval of a piece is a value. -/
theorem exists_pieceAt_eq {p : Piece} {y : ℕ} (hy : InIv y (p.2.1, p.2.2.1)) : ∃ x, pieceAt x p = some y := by
  obtain ⟨a, b, L, rv⟩ := p
  simp only [InIv] at hy
  cases rv
  · exact ⟨a + (y - b), pieceAt_eq_some_iff.mpr ⟨by simp only [InIv]; omega,
      by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩⟩
  · exact ⟨a + (L - 1 - (y - b)), pieceAt_eq_some_iff.mpr ⟨by simp only [InIv]; omega,
      by simp only [↓reduceIte]; omega⟩⟩

/-- The values of a piece lie in its image interval. -/
theorem mem_img_of_pieceAt {x y : ℕ} {p : Piece} (h : pieceAt x p = some y) : InIv y (p.2.1, p.2.2.1) := by
  obtain ⟨hx, rfl⟩ := pieceAt_eq_some_iff.mp h
  obtain ⟨a, b, L, rv⟩ := p
  simp only [InIv] at hx ⊢
  cases rv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    omega

/-! ## Trimming and sweeping -/

/-- **The part of a piece from `cur` on.** -/
def trimFrom (cur : ℕ) (p : Piece) : Piece :=
  if p.1 < cur then (cur, if p.2.2.2 then p.2.1 else p.2.1 + (cur - p.1), p.1 + p.2.2.1 - cur, p.2.2.2) else p

/-- The trimmed piece has the values of the piece from `cur` on. -/
theorem pieceAt_trimFrom {cur x : ℕ} {p : Piece} {y : ℕ} :
    pieceAt x (trimFrom cur p) = some y ↔ cur ≤ x ∧ pieceAt x p = some y := by
  obtain ⟨a, b, L, rv⟩ := p
  rw [pieceAt_eq_some_iff, pieceAt_eq_some_iff]
  unfold trimFrom InIv
  by_cases h : a < cur
  · rw [ite_eq_left h]
    cases rv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      omega
  · rw [ite_eq_right h]
    omega

/-- Trimming a piece from `cur` gives a piece starting at or after `cur` inside the original piece. -/
theorem trimFrom_bounds {cur : ℕ} {p : Piece} (h : cur < p.1 + p.2.2.1) :
    cur ≤ (trimFrom cur p).1 ∧ p.1 ≤ (trimFrom cur p).1 ∧
      (trimFrom cur p).1 + (trimFrom cur p).2.2.1 = p.1 + p.2.2.1 ∧
        ((trimFrom cur p).1 = cur ∨ (trimFrom cur p).1 = p.1) := by
  unfold trimFrom
  by_cases h' : p.1 < cur
  · rw [ite_eq_left h']
    exact ⟨le_rfl, Nat.le_of_lt h', show cur + (p.1 + p.2.2.1 - cur) = p.1 + p.2.2.1 by omega, Or.inl rfl⟩
  · rw [ite_eq_right h']
    omega

/-- **The sweep of pieces sorted by start**: each piece trimmed to begin after the earlier ones, empty parts
dropped. -/
def sweep : ℕ → List Piece → List Piece
  | _, [] => []
  | cur, p :: rest =>
      if cur < p.1 + p.2.2.1 ∧ 0 < p.2.2.1 then trimFrom cur p :: sweep (p.1 + p.2.2.1) rest else sweep cur rest

/-- **The normalized pieces**: sorted by start and swept. -/
def normalize (ps : List Piece) : List Piece := sweep 0 (sortKey Prod.fst ps)

/-- A piece of the sweep is positive, starts after `cur`, and has values of a piece of the list. -/
theorem mem_sweep : ∀ (cur : ℕ) (l : List Piece) (q : Piece), q ∈ sweep cur l →
    0 < q.2.2.1 ∧ cur ≤ q.1 ∧ ∃ p ∈ l, ∀ x y, pieceAt x q = some y → pieceAt x p = some y
  | _, [], q, hq => absurd hq List.not_mem_nil
  | cur, p :: rest, q, hq => by
      unfold sweep at hq
      by_cases h : cur < p.1 + p.2.2.1 ∧ 0 < p.2.2.1
      · rw [ite_eq_left h] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · obtain ⟨b1, -, b3, b4⟩ := trimFrom_bounds h.1
          exact ⟨by omega, b1, p, List.mem_cons_self, fun x y hxy => (pieceAt_trimFrom.mp hxy).2⟩
        · obtain ⟨h1, h2, p', hp', h3⟩ := mem_sweep _ rest q hq
          exact ⟨h1, by omega, p', List.mem_cons_of_mem _ hp', h3⟩
      · rw [ite_eq_right h] at hq
        obtain ⟨h1, h2, p', hp', h3⟩ := mem_sweep _ rest q hq
        exact ⟨h1, h2, p', List.mem_cons_of_mem _ hp', h3⟩

/-- The pieces of a sweep follow each other. -/
theorem sweep_pairwise : ∀ (cur : ℕ) (l : List Piece), (sweep cur l).Pairwise fun q q' => q.1 + q.2.2.1 ≤ q'.1
  | _, [] => List.Pairwise.nil
  | cur, p :: rest => by
      unfold sweep
      by_cases h : cur < p.1 + p.2.2.1 ∧ 0 < p.2.2.1
      · rw [ite_eq_left h]
        refine List.Pairwise.cons (fun q hq => ?_) (sweep_pairwise _ rest)
        obtain ⟨-, h2, -⟩ := mem_sweep _ rest q hq
        obtain ⟨-, -, b3, -⟩ := trimFrom_bounds h.1
        omega
      · rw [ite_eq_right h]
        exact sweep_pairwise cur rest

/-- The sweep of pieces sorted by start covers their domains from `cur` on. -/
theorem sweep_cover : ∀ (cur : ℕ) (l : List Piece), l.Pairwise (fun p q => p.1 ≤ q.1) →
    ∀ x, cur ≤ x → (∃ p ∈ l, InIv x (p.1, p.2.2.1)) → ∃ q ∈ sweep cur l, InIv x (q.1, q.2.2.1)
  | _, [], _, _, _, ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
  | cur, p :: rest, hs, x, hx, ⟨p', hp', hxp'⟩ => by
      have hs' := List.pairwise_cons.mp hs
      have hpx : p.1 ≤ x := by
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact hxp'.1
        · exact Nat.le_trans (hs'.1 p' hp') hxp'.1
      unfold sweep
      by_cases h : cur < p.1 + p.2.2.1 ∧ 0 < p.2.2.1
      · rw [ite_eq_left h]
        obtain ⟨b1, b2, b3, b4⟩ := trimFrom_bounds h.1
        by_cases hx' : x < p.1 + p.2.2.1
        · refine ⟨trimFrom cur p, List.mem_cons_self, ?_⟩
          simp only [InIv]
          omega
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · exact absurd hxp'.2 hx'
          · obtain ⟨q, hq, hxq⟩ := sweep_cover (p.1 + p.2.2.1) rest hs'.2 x (by omega) ⟨p', hp'', hxp'⟩
            exact ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
      · rw [ite_eq_right h]
        rcases List.mem_cons.mp hp' with rfl | hp''
        · simp only [InIv] at hxp'
          omega
        · exact sweep_cover cur rest hs'.2 x hx ⟨p', hp'', hxp'⟩

/-! ## Lawful pieces of a partial involution -/

/-- **A partial involution of `[0, N)`.** -/
def PartialInvol (N : ℕ) (Q : ℕ → Option ℕ) : Prop := ∀ x < N, ∀ y, Q x = some y → y < N ∧ Q y = some x

/-- **Pieces consistent with a partial map of `[0, N)`**: every value of a piece is a value of the map, at a point of
`[0, N)`, and every point of `[0, N)` with a value lies in the domain of a piece. -/
structure Consistent (N : ℕ) (Q : ℕ → Option ℕ) (ps : List Piece) : Prop where
  agree : ∀ p ∈ ps, ∀ x y, pieceAt x p = some y → x < N ∧ Q x = some y
  cover : ∀ x < N, Q x ≠ none → ∃ p ∈ ps, InIv x (p.1, p.2.2.1)

/-- **The normalized pieces of a partial involution are lawful and give it.** -/
theorem normalize_spec {n : ℕ} {Q : ℕ → Option ℕ} {ps : List Piece} (h : Consistent (2 * n) Q ps)
    (hQ : PartialInvol (2 * n) Q) :
    PieceLaws n (normalize ps) ∧ ∀ x < 2 * n, pieceMap (normalize ps) x = Q x := by
  set l := sortKey Prod.fst ps with hl
  have hperm : l.Perm ps := sortKey_perm _ _
  have hsort : l.Pairwise fun p q => p.1 ≤ q.1 := sortKey_sorted _ _
  have hN : normalize ps = sweep 0 l := rfl
  have hagree : ∀ q ∈ normalize ps, ∀ x y, pieceAt x q = some y → x < 2 * n ∧ Q x = some y := by
    intro q hq x y hxy
    rw [hN] at hq
    obtain ⟨-, -, p, hp, hpq⟩ := mem_sweep 0 l q hq
    exact h.agree p (hperm.mem_iff.mp hp) x y (hpq x y hxy)
  have hpos : ∀ q ∈ normalize ps, 0 < q.2.2.1 := fun q hq => (mem_sweep 0 l q (hN ▸ hq)).1
  have hcov : ∀ x < 2 * n, Q x ≠ none → ∃ q ∈ normalize ps, InIv x (q.1, q.2.2.1) := by
    intro x hx hQx
    obtain ⟨p, hp, hxp⟩ := h.cover x hx hQx
    rw [hN]
    exact sweep_cover 0 l hsort x (Nat.zero_le _) ⟨p, hperm.mem_iff.mpr hp, hxp⟩
  have hdisj : (normalize ps).Pairwise fun p q => ∀ y, ¬ (InIv y (p.1, p.2.2.1) ∧ InIv y (q.1, q.2.2.1)) := by
    rw [hN]
    exact (sweep_pairwise 0 l).imp fun hpq y hy => by simp only [InIv] at hy; omega
  have hval : ∀ q ∈ normalize ps, ∀ x, InIv x (q.1, q.2.2.1) →
      x < 2 * n ∧ ∃ y, Q x = some y ∧ pieceAt x q = some y := by
    intro q hq x hx
    obtain ⟨y, hy⟩ := pieceAt_isSome hx
    exact ⟨(hagree q hq x y hy).1, y, (hagree q hq x y hy).2, hy⟩
  have hmap : ∀ x < 2 * n, pieceMap (normalize ps) x = Q x := by
    intro x hx
    by_cases hc : ∃ q ∈ normalize ps, InIv x (q.1, q.2.2.1)
    · obtain ⟨q, hq, hxq⟩ := hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [pieceMap_eq hdisj hk hxq]
      obtain ⟨-, y, hy1, hy2⟩ := hval _ hq x hxq
      rw [hy1, hy2]
    · rw [pieceMap_eq_none hc]
      by_contra hne
      exact hc (hcov x hx (Ne.symm hne))
  refine ⟨⟨hpos, ?_, ?_, hdisj, ?_, ?_⟩, hmap⟩
  · intro q hq
    have hp := hpos q hq
    have hlast : InIv (q.1 + q.2.2.1 - 1) (q.1, q.2.2.1) := by simp only [InIv]; omega
    have := (hval q hq _ hlast).1
    omega
  · intro q hq
    have hp := hpos q hq
    obtain ⟨x, hx⟩ := exists_pieceAt_eq (p := q) (y := q.2.1 + q.2.2.1 - 1) (by simp only [InIv]; omega)
    have hx2 := hagree q hq x _ hx
    have := (hQ x hx2.1 _ hx2.2).1
    omega
  · refine List.Pairwise.imp_of_mem ?_ hdisj
    intro p q hp hq hpq y hy
    obtain ⟨x, hx⟩ := exists_pieceAt_eq hy.1
    obtain ⟨x', hx'⟩ := exists_pieceAt_eq hy.2
    obtain ⟨hxN, hQx⟩ := hagree p hp x y hx
    obtain ⟨hxN', hQx'⟩ := hagree q hq x' y hx'
    have hxx : x = x' := Option.some.inj ((hQ x hxN y hQx).2.symm.trans (hQ x' hxN' y hQx').2)
    subst hxx
    exact hpq x ⟨(pieceAt_eq_some_iff.mp hx).1, (pieceAt_eq_some_iff.mp hx').1⟩
  · intro y
    constructor
    · rintro ⟨p, hp, hyp⟩
      obtain ⟨x, hx⟩ := exists_pieceAt_eq hyp
      obtain ⟨hxN, hQx⟩ := hagree p hp x y hx
      obtain ⟨hyN, hQy⟩ := hQ x hxN y hQx
      exact hcov y hyN (by rw [hQy]; exact Option.some_ne_none _)
    · rintro ⟨q, hq, hyq⟩
      obtain ⟨hyN, z, hQy, -⟩ := hval q hq y hyq
      obtain ⟨hzN, hQz⟩ := hQ y hyN z hQy
      obtain ⟨q', hq', hzq'⟩ := hcov z hzN (by rw [hQz]; exact Option.some_ne_none _)
      obtain ⟨-, w, hQz', hw⟩ := hval q' hq' z hzq'
      rw [hQz] at hQz'
      have hwy : w = y := (Option.some.inj hQz').symm
      subst hwy
      exact ⟨q', hq', mem_img_of_pieceAt hw⟩

/-! ## Clipping -/

/-- **The part of a piece with domain below `m` and values in `[lo, hi)`.** -/
def clipPiece (m lo hi : ℕ) (p : Piece) : Piece :=
  if p.2.2.2 then
    (p.1 + (p.2.1 + p.2.2.1 - hi),
      p.2.1 + p.2.2.1 - (min (min (p.1 + p.2.2.1) m) (p.1 + (p.2.1 + p.2.2.1 - lo)) - p.1),
      min (min (p.1 + p.2.2.1) m) (p.1 + (p.2.1 + p.2.2.1 - lo)) - (p.1 + (p.2.1 + p.2.2.1 - hi)), true)
  else
    (p.1 + (lo - p.2.1), p.2.1 + (lo - p.2.1),
      min (min (p.1 + p.2.2.1) m) (p.1 + (hi - p.2.1)) - (p.1 + (lo - p.2.1)), false)

/-- **The clipped piece has exactly the values of the piece at points below `m` inside the window.** -/
theorem pieceAt_clipPiece {m lo hi : ℕ} {p : Piece} {x y : ℕ} :
    pieceAt x (clipPiece m lo hi p) = some y ↔ pieceAt x p = some y ∧ x < m ∧ lo ≤ y ∧ y < hi := by
  obtain ⟨a, b, L, rv⟩ := p
  rw [pieceAt_eq_some_iff, pieceAt_eq_some_iff]
  unfold clipPiece InIv
  cases rv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    omega

/-- **A clipped piece of positive length** lies below `m`, has its values in the window, and agrees with the piece. -/
theorem clip_facts {m lo hi : ℕ} {p q : Piece} (hq : q = clipPiece m lo hi p) (hL : 0 < q.2.2.1) :
    q.1 + q.2.2.1 ≤ m ∧ lo ≤ q.2.1 ∧ q.2.1 + q.2.2.1 ≤ hi ∧
      ∀ d < q.2.2.1, pieceAt (q.1 + d) p = some (q.2.1 + if q.2.2.2 then q.2.2.1 - 1 - d else d) := by
  have key : ∀ x y, pieceAt x q = some y ↔ pieceAt x p = some y ∧ x < m ∧ lo ≤ y ∧ y < hi := fun x y => by
    rw [hq]
    exact pieceAt_clipPiece
  have hat : ∀ d < q.2.2.1, pieceAt (q.1 + d) q = some (q.2.1 + if q.2.2.2 then q.2.2.1 - 1 - d else d) := by
    intro d hd
    exact pieceAt_eq_some_iff.mpr ⟨by simp only [InIv]; omega, by rw [Nat.add_sub_cancel_left]⟩
  have hp := fun d (hd : d < q.2.2.1) => (key _ _).mp (hat d hd)
  refine ⟨?_, ?_, ?_, fun d hd => (hp d hd).1⟩
  · have := (hp (q.2.2.1 - 1) (by omega)).2.1
    omega
  · cases hrv : q.2.2.2
    · have := (hp 0 hL).2.2.1
      simp only [hrv, Bool.false_eq_true, ↓reduceIte] at this
      omega
    · have := (hp (q.2.2.1 - 1) (by omega)).2.2.1
      simp only [hrv, ↓reduceIte] at this
      omega
  · cases hrv : q.2.2.2
    · have := (hp (q.2.2.1 - 1) (by omega)).2.2.2
      simp only [hrv, Bool.false_eq_true, ↓reduceIte] at this
      omega
    · have := (hp 0 hL).2.2.2
      simp only [hrv, ↓reduceIte] at this
      omega

/-! ## Runs and their pairing -/

/-- **A run of coordinates**: start, length, and whether it is read downwards. -/
abbrev Run := ℕ × ℕ × Bool

/-- The coordinate at an index of a run. -/
def runAt (r : Run) (k : ℕ) : ℕ := if r.2.2 then r.1 + r.2.1 - 1 - k else r.1 + k

/-- **The coordinates of a list of runs**, in order. -/
def runsList (rs : List Run) : List ℕ := rs.flatMap fun r => (List.range r.2.1).map (runAt r)

/-- The piece sending the first `l` coordinates of a run to the first `l` of another. -/
def headPiece (a b : Run) (l : ℕ) : Piece :=
  match a.2.2, b.2.2 with
  | false, false => (a.1, b.1, l, false)
  | false, true => (a.1, b.1 + b.2.1 - l, l, true)
  | true, false => (a.1 + a.2.1 - l, b.1, l, true)
  | true, true => (a.1 + a.2.1 - l, b.1 + b.2.1 - l, l, false)

/-- The run after its first `l` coordinates. -/
def dropRun (a : Run) (l : ℕ) : Run := if a.2.2 then (a.1, a.2.1 - l, true) else (a.1 + l, a.2.1 - l, false)

/-- The runs after the first `l` coordinates of a first run, when some remain. -/
def consRest (a : Run) (l : ℕ) (rs : List Run) : List Run := if l < a.2.1 then dropRun a l :: rs else rs

/-- **Pieces matching the coordinates of two lists of runs in order**, in at most `fuel` steps. -/
def pairRunsAux : ℕ → List Run → List Run → List Piece
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _ :: _, [] => []
  | fuel + 1, a :: as, b :: bs =>
      headPiece a b (min a.2.1 b.2.1) ::
        pairRunsAux fuel (consRest a (min a.2.1 b.2.1) as) (consRest b (min a.2.1 b.2.1) bs)

/-- **Pieces matching the coordinates of two lists of runs in order.** -/
def pairRuns (as bs : List Run) : List Piece := pairRunsAux (as.length + bs.length) as bs

/-- The head piece of length `l` starts at `a.1 + a.2.1 - l` when the run `a` is reversed and at
    `a.1` otherwise. -/
theorem headPiece_fst (a b : Run) (l : ℕ) : (headPiece a b l).1 = if a.2.2 then a.1 + a.2.1 - l else a.1 := by
  obtain ⟨sa, la, ra⟩ := a
  obtain ⟨sb, lb, rb⟩ := b
  cases ra <;> cases rb <;> rfl

/-- The head piece of length `l` has length `l`. -/
theorem headPiece_len (a b : Run) (l : ℕ) : (headPiece a b l).2.2.1 = l := by
  obtain ⟨sa, la, ra⟩ := a
  obtain ⟨sb, lb, rb⟩ := b
  cases ra <;> cases rb <;> rfl

/-- The head piece sends the `k`-th coordinate of the first run to the `k`-th of the second. -/
theorem pieceAt_headPiece {a b : Run} {l : ℕ} (ha : l ≤ a.2.1) (hb : l ≤ b.2.1) {k : ℕ} (hk : k < l) :
    pieceAt (runAt a k) (headPiece a b l) = some (runAt b k) := by
  obtain ⟨sa, la, ra⟩ := a
  obtain ⟨sb, lb, rb⟩ := b
  simp only at ha hb
  refine pieceAt_eq_some_iff.mpr ⟨?_, ?_⟩ <;> cases ra <;> cases rb <;>
    simp only [headPiece, runAt, InIv, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The domain of the head piece is the first `l` coordinates of the first run. -/
theorem exists_of_headPiece {a b : Run} {l : ℕ} (ha : l ≤ a.2.1) {x y : ℕ}
    (h : pieceAt x (headPiece a b l) = some y) : ∃ k < l, runAt a k = x := by
  have hx := (pieceAt_eq_some_iff.mp h).1
  rw [headPiece_fst, headPiece_len] at hx
  obtain ⟨sa, la, ra⟩ := a
  simp only at ha hx
  cases ra
  · simp only [Bool.false_eq_true, ↓reduceIte, InIv] at hx
    exact ⟨x - sa, by omega, by simp only [runAt, Bool.false_eq_true, ↓reduceIte]; omega⟩
  · simp only [↓reduceIte, InIv] at hx
    exact ⟨sa + la - 1 - x, by omega, by simp only [runAt, ↓reduceIte]; omega⟩

/-- After dropping the first `l` positions of a run, position `i` is position `l + i` of the
    original run. -/
theorem runAt_dropRun (a : Run) {l : ℕ} (hl : l ≤ a.2.1) (i : ℕ) : runAt (dropRun a l) i = runAt a (l + i) := by
  obtain ⟨s, len, rv⟩ := a
  simp only at hl
  cases rv
  · simp only [dropRun, runAt, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [dropRun, runAt, ↓reduceIte]
    omega

/-- Dropping `l` positions from a run shortens it by `l`. -/
theorem dropRun_len (a : Run) (l : ℕ) : (dropRun a l).2.1 = a.2.1 - l := by
  obtain ⟨s, len, rv⟩ := a
  cases rv <;> rfl

/-- The position list of `a :: rs` is the positions of the run `a` followed by the position list of
    `rs`. -/
theorem runsList_cons (a : Run) (rs : List Run) :
    runsList (a :: rs) = (List.range a.2.1).map (runAt a) ++ runsList rs := List.flatMap_cons

/-- The positions of a run split into its first `l` positions and the rest. -/
theorem range_map_runAt_split (a : Run) {l : ℕ} (hl : l ≤ a.2.1) :
    (List.range a.2.1).map (runAt a) =
      (List.range l).map (runAt a) ++ (List.range (dropRun a l).2.1).map (runAt (dropRun a l)) := by
  rw [dropRun_len]
  conv_lhs => rw [show a.2.1 = l + (a.2.1 - l) by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  exact (runAt_dropRun a hl i).symm

/-- For `l` at most the length of the run `a`, the position list of `consRest a l rs` is the
    positions of `a` with its first `l` dropped, followed by the position list of `rs`. -/
theorem runsList_consRest (a : Run) {l : ℕ} (hl : l ≤ a.2.1) (rs : List Run) :
    runsList (consRest a l rs) = (List.range (dropRun a l).2.1).map (runAt (dropRun a l)) ++ runsList rs := by
  unfold consRest
  by_cases h : l < a.2.1
  · rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h, dropRun_len, show a.2.1 - l = 0 by omega]
    rfl

/-- For `l` at most the length of the run `a`, the position list of `a :: rs` is the first `l`
    positions of `a` followed by the position list of `consRest a l rs`. -/
theorem length_runsList_split (a : Run) {l : ℕ} (hl : l ≤ a.2.1) (rs : List Run) :
    runsList (a :: rs) = (List.range l).map (runAt a) ++ runsList (consRest a l rs) := by
  rw [runsList_cons, range_map_runAt_split a hl, runsList_consRest a hl, List.append_assoc]

/-- Replacing a run by its remainder adds at most one run, and none if the run is used up. -/
theorem length_consRest (a : Run) (l : ℕ) (rs : List Run) :
    (consRest a l rs).length ≤ rs.length + 1 ∧ (a.2.1 ≤ l → (consRest a l rs).length = rs.length) := by
  unfold consRest
  by_cases h : l < a.2.1
  · rw [ite_eq_left h]
    exact ⟨le_rfl, fun h' => absurd h (by omega)⟩
  · rw [ite_eq_right h]
    exact ⟨Nat.le_succ _, fun _ => rfl⟩

/-- **The pairing of runs**: every value of a piece pairs coordinates at one index of the two lists, and every index
reached by both lists is paired. -/
theorem pairRunsAux_spec : ∀ (fuel : ℕ) (as bs : List Run), as.length + bs.length ≤ fuel →
    (∀ p ∈ pairRunsAux fuel as bs, ∀ x y, pieceAt x p = some y →
      ∃ k, k < (runsList as).length ∧ k < (runsList bs).length ∧ (runsList as)[k]? = some x ∧
        (runsList bs)[k]? = some y) ∧
    (∀ k (h1 : k < (runsList as).length) (h2 : k < (runsList bs).length),
      ∃ p ∈ pairRunsAux fuel as bs, pieceAt (runsList as)[k] p = some (runsList bs)[k])
  | 0, as, bs, hlen => by
      have ha : as = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ha hb
      exact ⟨fun p hp => absurd hp List.not_mem_nil, fun k h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | fuel + 1, [], bs, _ => ⟨fun p hp => absurd hp List.not_mem_nil, fun k h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | fuel + 1, a :: as, [], _ =>
      ⟨fun p hp => absurd hp List.not_mem_nil, fun k _ h2 => absurd h2 (Nat.not_lt_zero _)⟩
  | fuel + 1, a :: as, b :: bs, hlen => by
      have hla : min a.2.1 b.2.1 ≤ a.2.1 := Nat.min_le_left _ _
      have hlb : min a.2.1 b.2.1 ≤ b.2.1 := Nat.min_le_right _ _
      have hlen' : (consRest a (min a.2.1 b.2.1) as).length + (consRest b (min a.2.1 b.2.1) bs).length ≤ fuel := by
        obtain ⟨c1, c2⟩ := length_consRest a (min a.2.1 b.2.1) as
        obtain ⟨d1, d2⟩ := length_consRest b (min a.2.1 b.2.1) bs
        simp only [List.length_cons] at hlen
        by_cases hab : a.2.1 ≤ b.2.1
        · have := c2 (by omega)
          omega
        · have := d2 (by omega)
          omega
      obtain ⟨ihA, ihC⟩ := pairRunsAux_spec fuel _ _ hlen'
      have hpr : pairRunsAux (fuel + 1) (a :: as) (b :: bs) = headPiece a b (min a.2.1 b.2.1) ::
          pairRunsAux fuel (consRest a (min a.2.1 b.2.1) as) (consRest b (min a.2.1 b.2.1) bs) := rfl
      rw [hpr, length_runsList_split a hla, length_runsList_split b hlb]
      refine ⟨?_, ?_⟩
      · intro p hp x y hxy
        rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨k, hk, rfl⟩ := exists_of_headPiece hla hxy
          rw [pieceAt_headPiece hla hlb hk, Option.some.injEq] at hxy
          refine ⟨k, by simp only [List.length_append, List.length_map, List.length_range]; omega,
            by simp only [List.length_append, List.length_map, List.length_range]; omega, ?_, ?_⟩
          · rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega),
              List.getElem?_map, List.getElem?_range hk]
            rfl
          · rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega),
              List.getElem?_map, List.getElem?_range hk, ← hxy]
            rfl
        · obtain ⟨k, hk1, hk2, hx, hy⟩ := ihA p hp x y hxy
          refine ⟨min a.2.1 b.2.1 + k, by simp only [List.length_append, List.length_map, List.length_range]; omega,
            by simp only [List.length_append, List.length_map, List.length_range]; omega, ?_, ?_⟩
          · rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
            simpa only [List.length_map, List.length_range, Nat.add_sub_cancel_left] using hx
          · rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
            simpa only [List.length_map, List.length_range, Nat.add_sub_cancel_left] using hy
      · intro k h1 h2
        by_cases hk : k < min a.2.1 b.2.1
        · refine ⟨headPiece a b (min a.2.1 b.2.1), List.mem_cons_self, ?_⟩
          rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; omega),
            List.getElem_append_left (by simp only [List.length_map, List.length_range]; omega)]
          simp only [List.getElem_map, List.getElem_range]
          exact pieceAt_headPiece hla hlb hk
        · simp only [List.length_append, List.length_map, List.length_range] at h1 h2
          obtain ⟨p, hp, hpk⟩ := ihC (k - min a.2.1 b.2.1) (by omega) (by omega)
          refine ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
          rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega),
            List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
          simpa only [List.length_map, List.length_range] using hpk

/-- Every value of a piece of the pairing pairs coordinates at one index of the two lists of runs. -/
theorem pairRuns_agree {as bs : List Run} {p : Piece} (hp : p ∈ pairRuns as bs) {x y : ℕ}
    (h : pieceAt x p = some y) : ∃ k, k < (runsList as).length ∧ k < (runsList bs).length ∧
      (runsList as)[k]? = some x ∧ (runsList bs)[k]? = some y :=
  (pairRunsAux_spec _ as bs le_rfl).1 p hp x y h

/-- Every index reached by both lists of runs is paired by a piece. -/
theorem pairRuns_cover {as bs : List Run} {k : ℕ} (h1 : k < (runsList as).length) (h2 : k < (runsList bs).length) :
    ∃ p ∈ pairRuns as bs, pieceAt (runsList as)[k] p = some (runsList bs)[k] :=
  (pairRunsAux_spec _ as bs le_rfl).2 k h1 h2

/-- There are at most as many pieces in the pairing as runs. -/
theorem length_pairRunsAux_le : ∀ (fuel : ℕ) (as bs : List Run), (pairRunsAux fuel as bs).length ≤ fuel
  | 0, _, _ => le_rfl
  | _ + 1, [], _ => Nat.zero_le _
  | _ + 1, _ :: _, [] => Nat.zero_le _
  | fuel + 1, a :: as, b :: bs => by
      have := length_pairRunsAux_le fuel (consRest a (min a.2.1 b.2.1) as) (consRest b (min a.2.1 b.2.1) bs)
      change (pairRunsAux fuel _ _).length + 1 ≤ fuel + 1
      omega

/-- Pairing two run lists gives at most as many pairs as their total length. -/
theorem length_pairRuns_le (as bs : List Run) : (pairRuns as bs).length ≤ as.length + bs.length :=
  length_pairRunsAux_le _ as bs

end SymPlGH.Algorithm.Bands

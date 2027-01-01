module

public import SymPlGH.Evaluation.Odd.Record.InsertSpinor
public import SymPlGH.Evaluation.Odd.Record.DensityKron

/-!
# A state fixed by rank-one projections on the hulls of a noncrossing family is a product of blocks

See Section 15.

The position lists of the vertices of a tree state without grows, and of the cups of the adjoint of a cap system, are
built by insertions of consecutive groups in gaps (`Built`): a new group of `m` positions put in the gap `l` moves the
later positions by `m` (`gapMove`). The hull of a group is the interval from its first to its last position.

The coordinates of a spinor of a word are read as a function of the list of its basis indices. The plain projection
onto a vector `φ` of the letters of an interval, the identity elsewhere, is `winProj` (on an interval the graded
placement of an even rank-one projection is the plain one). `HullFix U F lo len` says that `F` is an eigenvector,
with a nonzero eigenvalue, of such a projection onto a homogeneous vector on the window `[lo, lo + len)`.

This file holds the tools of the product theorem (`exists_blockForm`, in `HullProductMain`): if the coordinates `F`
of a spinor of a word of length `n` are fixed in this sense on the hull of every nonempty group of a built family,
then `F` is a multiple of a product of homogeneous block coordinates on the groups, with the Koszul sign of the groups
in their order (`blkProd`). The proof removes the last group: its
hull is the group itself; the projection splits `F` as the vector of the group times a spinor `χ` of the word without
the group (`emb`, `cmp`); the projection of every other group, compressed by the vector of the last one, is again a
rank-one projection on the hull of that group in the shorter word, with the same eigenvalue up to a nonzero factor;
and `blkProd_insert` puts the last group back, the Koszul sign of the group past the later positions being absorbed in
the blocks of the earlier groups (`twistBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The basis tuples of a word are determined by their indices.** -/
theorem wordIdxNats_injective {p : ℕ} {spin : Fin p → ℕ} :
    ∀ {U : List (Fin p)} {s s' : WordIdx spin U}, wordIdxNats s = wordIdxNats s' → s = s'
  | [], _, _, _ => rfl
  | _ :: _, s, s', h => by
    simp only [wordIdxNats, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (wordIdxNats_injective h.2)

namespace HullProduct

open SymPlGH.Evaluation.Odd.Overlap (sgn)
open scoped BigOperators

/-! ## Built families of position lists -/

/-- **The position lists of a noncrossing insertion sequence**: starting from the empty word, a new group of `m`
consecutive positions is put in the gap `l` of a word of length `n`, the later positions moving by `m`. -/
inductive Built : ℕ → List (List ℕ) → Prop
  | nil : Built 0 []
  | ins {n : ℕ} {ps : List (List ℕ)} (l m : ℕ) : l ≤ n → Built n ps →
      Built (n + m) (ps.map (List.map (gapMove l m)) ++ [List.range' l m])

/-- The move of the positions at a gap is strictly monotone. -/
theorem gapMove_lt_gapMove {l m a b : ℕ} (h : a < b) : gapMove l m a < gapMove l m b :=
  (gapMove_lt_iff l m a b).2 h

/-- The moved positions of a word of length `n` together with the new group `[l, l + m)` are a permutation of the
positions of the longer word. -/
theorem map_gapMove_range (l m n : ℕ) (hl : l ≤ n) :
    ((List.range n).map (gapMove l m) ++ List.range' l m).Perm (List.range (n + m)) := by
  have h1 : List.range n = List.range' 0 l ++ List.range' l (n - l) := by
    have e := List.range'_append_1 (s := 0) (m := l) (n := n - l)
    rw [Nat.zero_add] at e
    rw [e, List.range_eq_range']
    congr 1
    omega
  have h2 : (List.range' 0 l).map (gapMove l m) = List.range' 0 l := by
    refine (List.map_congr_left fun q hq => ?_).trans (List.map_id _)
    have := (List.mem_range'_1.mp hq).2
    simp [gapMove, show ¬ l ≤ q by omega]
  have h3 : (List.range' l (n - l)).map (gapMove l m) = List.range' (l + m) (n - l) := by
    rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp [gapMove]
    omega
  rw [h1, List.map_append, h2, h3, List.append_assoc]
  have h4 : List.range (n + m) = List.range' 0 l ++ (List.range' l m ++ List.range' (l + m) (n - l)) := by
    rw [List.range'_append_1 (s := l) (m := m) (n := n - l)]
    have e := List.range'_append_1 (s := 0) (m := l) (n := m + (n - l))
    rw [Nat.zero_add] at e
    rw [e, List.range_eq_range']
    congr 1
    omega
  rw [h4]
  exact List.Perm.append_left _ List.perm_append_comm

/-- Mapping every list of a family and flattening is flattening and mapping. -/
theorem flatMap_id_map (g : ℕ → ℕ) (ps : List (List ℕ)) :
    (ps.map (List.map g)).flatMap id = (ps.flatMap id).map g := by
  induction ps with
  | nil => rfl
  | cons q ps ih => simp [List.flatMap_cons, ih]

/-- **The positions of a built family are a permutation of the positions of the word.** -/
theorem Built.perm : ∀ {n : ℕ} {ps : List (List ℕ)}, Built n ps → (ps.flatMap id).Perm (List.range n)
  | _, _, .nil => by simp
  | _, _, .ins (n := n) (ps := ps) l m hl hB => by
    have ih := Built.perm hB
    have e : (ps.map (List.map (gapMove l m)) ++ [List.range' l m]).flatMap id =
        (ps.flatMap id).map (gapMove l m) ++ List.range' l m := by
      rw [List.flatMap_append, flatMap_id_map]
      simp
    rw [e]
    exact ((ih.map _).append_right _).trans (map_gapMove_range l m n hl)

/-- The positions of a built family lie in the word. -/
theorem Built.lt {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps) : ∀ q ∈ ps, ∀ x ∈ q, x < n := by
  intro q hq x hx
  have : x ∈ ps.flatMap id := List.mem_flatMap.mpr ⟨q, hq, hx⟩
  exact List.mem_range.mp (hB.perm.subset this)

/-- **The groups of a built family are increasing.** -/
theorem Built.sorted : ∀ {n : ℕ} {ps : List (List ℕ)}, Built n ps → ∀ q ∈ ps, q.Pairwise (· < ·)
  | _, _, .nil => by simp
  | _, _, .ins l m _ hB => by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      exact (List.pairwise_map.mpr ((Built.sorted hB q₀ hq₀).imp fun h => gapMove_lt_gapMove h))
    · rw [List.mem_singleton] at hq
      subst hq
      exact List.pairwise_lt_range'

/-! ## The hull of a group -/

/-- The first position of a group. -/
def lo (q : List ℕ) : ℕ := q.headD 0

/-- The length of the hull of a group: from its first to its last position. -/
def len (q : List ℕ) : ℕ := q.getLastD 0 + 1 - q.headD 0

/-- The first entry of a mapped nonempty list is the image of its first entry. -/
theorem headD_map (f : ℕ → ℕ) : ∀ (q : List ℕ), q ≠ [] → (q.map f).headD 0 = f (q.headD 0)
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

/-- The last entry of `x :: y :: q` is the last entry of `y :: q`. -/
theorem getLastD_cons_cons (x y : ℕ) (q : List ℕ) : (x :: y :: q).getLastD 0 = (y :: q).getLastD 0 := by
  simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]

/-- The last entry of a mapped nonempty list is the image of its last entry. -/
theorem getLastD_map (f : ℕ → ℕ) : ∀ (q : List ℕ), q ≠ [] → (q.map f).getLastD 0 = f (q.getLastD 0)
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: q, _ => by
    rw [List.map_cons, List.map_cons, getLastD_cons_cons, getLastD_cons_cons, ← List.map_cons]
    exact getLastD_map f (y :: q) (List.cons_ne_nil _ _)

/-- The first entry of a sorted list is at most its last entry. -/
theorem headD_le_getLastD : ∀ (q : List ℕ), q.Pairwise (· < ·) → q.headD 0 ≤ q.getLastD 0
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | x :: y :: q, h => by
    rw [getLastD_cons_cons]
    have h1 := headD_le_getLastD (y :: q) (List.pairwise_cons.mp h).2
    have h2 : x < y := (List.pairwise_cons.mp h).1 y (by simp)
    simp only [List.headD_cons] at h1 ⊢
    omega

/-- The last entry of a nonempty list lies in the list. -/
theorem getLastD_mem : ∀ (q : List ℕ), q ≠ [] → q.getLastD 0 ∈ q
  | [], h => absurd rfl h
  | [_], _ => by simp
  | x :: y :: q, _ => by
    rw [getLastD_cons_cons]
    exact List.mem_cons_of_mem _ (getLastD_mem (y :: q) (List.cons_ne_nil _ _))

/-- The first entry of a nonempty list lies in the list. -/
theorem headD_mem : ∀ (q : List ℕ), q ≠ [] → q.headD 0 ∈ q
  | [], h => absurd rfl h
  | _ :: _, _ => by simp

/-- The first position of the group `[l, l + m)`, for `m > 0`, is `l`. -/
theorem lo_range' (l m : ℕ) (hm : 0 < m) : lo (List.range' l m) = l := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

/-- The last entry of `range' l (k + 1)` is `l + k`. -/
theorem getLastD_range' : ∀ (l k : ℕ), (List.range' l (k + 1)).getLastD 0 = l + k
  | l, 0 => rfl
  | l, k + 1 => by
    rw [List.range'_succ, List.range'_succ, getLastD_cons_cons, ← List.range'_succ, getLastD_range' (l + 1) k]
    omega

/-- The hull of the group `[l, l + m)`, for `m > 0`, has length `m`. -/
theorem len_range' (l m : ℕ) (hm : 0 < m) : len (List.range' l m) = m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold len
  rw [getLastD_range']
  change l + k + 1 - l = k + 1
  omega

/-! ## Lists of indices -/

/-- The indices of a window `[lo, lo + len)` of a list. -/
def winL (L : List ℕ) (lo len : ℕ) : List ℕ := (L.drop lo).take len

/-- The window `[lo, lo + len)` of a list replaced by `W`. -/
def repL (L : List ℕ) (lo len : ℕ) (W : List ℕ) : List ℕ := L.take lo ++ W ++ L.drop (lo + len)

/-- The window `[l, l + m)` of a list removed. -/
def colL (L : List ℕ) (l m : ℕ) : List ℕ := L.take l ++ L.drop (l + m)

/-- `W` inserted in the gap `l` of a list. -/
def insL (L : List ℕ) (l : ℕ) (W : List ℕ) : List ℕ := L.take l ++ W ++ L.drop l

local syntax "list_ext" : tactic
local macro_rules
  | `(tactic| list_ext) => `(tactic| (
      apply List.ext_getElem?
      intro i
      simp only [winL, insL, repL, colL, List.getElem?_take, List.getElem?_drop, List.getElem?_append,
        List.length_take, List.length_append, List.length_drop]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega) |
        (apply List.getElem?_eq_none; omega) | (symm; apply List.getElem?_eq_none; omega)))

/-- Inserting at a gap after a window does not change the window. -/
theorem winL_insL_left {L w : List ℕ} {lo len l : ℕ} (h1 : lo + len ≤ l) (h2 : l ≤ L.length) :
    winL (insL L l w) lo len = winL L lo len := by list_ext

/-- After inserting `w` at a gap after a window and replacing the window, the inserted part is still `w`. -/
theorem winL_repL_insL_left {L w T : List ℕ} {lo len l m : ℕ} (h1 : lo + len ≤ l) (h2 : l ≤ L.length)
    (hw : w.length = m) (hT : T.length = len) : winL (repL (insL L l w) lo len T) l m = w := by list_ext

/-- After inserting `w` at a gap after a window and replacing the window, removing the inserted part gives the list
with the window replaced. -/
theorem colL_repL_insL_left {L w T : List ℕ} {lo len l m : ℕ} (h1 : lo + len ≤ l) (h2 : l ≤ L.length)
    (hw : w.length = m) (hT : T.length = len) : colL (repL (insL L l w) lo len T) l m = repL L lo len T := by
  list_ext

/-- Inserting `w` at a gap before a window moves the window by the length of `w`. -/
theorem winL_insL_right {L w : List ℕ} {lo len l m : ℕ} (h1 : l ≤ lo) (h2 : lo + len ≤ L.length)
    (hw : w.length = m) : winL (insL L l w) (lo + m) len = winL L lo len := by list_ext

/-- After inserting `w` at a gap before a window and replacing the moved window, the inserted part is still `w`. -/
theorem winL_repL_insL_right {L w T : List ℕ} {lo len l m : ℕ} (h1 : l ≤ lo) (h2 : lo + len ≤ L.length)
    (hw : w.length = m) (hT : T.length = len) : winL (repL (insL L l w) (lo + m) len T) l m = w := by list_ext

/-- After inserting `w` at a gap before a window and replacing the moved window, removing the inserted part gives the
list with the window replaced. -/
theorem colL_repL_insL_right {L w T : List ℕ} {lo len l m : ℕ} (h1 : l ≤ lo) (h2 : lo + len ≤ L.length)
    (hw : w.length = m) (hT : T.length = len) :
    colL (repL (insL L l w) (lo + m) len T) l m = repL L lo len T := by list_ext

/-- Inserting `w` at a gap inside a window inserts `w` into the window at the relative gap. -/
theorem winL_insL_mid {L w : List ℕ} {lo len l m : ℕ} (h1 : lo < l) (h1' : l < lo + len) (h2 : lo + len ≤ L.length)
    (hw : w.length = m) : winL (insL L l w) lo (len + m) = insL (winL L lo len) (l - lo) w := by list_ext

/-- After inserting `w` inside a window and replacing the enlarged window by `T`, the inserted part is the part of `T`
at the relative gap. -/
theorem winL_repL_insL_mid {L w T : List ℕ} {lo len l m : ℕ} (h1 : lo < l) (h1' : l < lo + len)
    (h2 : lo + len ≤ L.length) (hw : w.length = m) (hT : T.length = len + m) :
    winL (repL (insL L l w) lo (len + m) T) l m = winL T (l - lo) m := by list_ext

/-- After inserting `w` inside a window and replacing the enlarged window by `T`, removing the inserted part gives the
list with the window replaced by `T` without that part. -/
theorem colL_repL_insL_mid {L w T : List ℕ} {lo len l m : ℕ} (h1 : lo < l) (h1' : l < lo + len)
    (h2 : lo + len ≤ L.length) (hw : w.length = m) (hT : T.length = len + m) :
    colL (repL (insL L l w) lo (len + m) T) l m = repL L lo len (colL T (l - lo) m) := by list_ext

/-- Removing an inserted list gives the list. -/
theorem colL_insL {L w : List ℕ} {l m : ℕ} (h : l ≤ L.length) (hw : w.length = m) : colL (insL L l w) l m = L := by
  list_ext

/-- Removing a window keeps the entries before it. -/
theorem take_colL {L : List ℕ} {l m : ℕ} (h : l ≤ L.length) : (colL L l m).take l = L.take l := by list_ext

/-- Removing a window keeps the entries after it. -/
theorem drop_colL {L : List ℕ} {l m : ℕ} (h : l ≤ L.length) : (colL L l m).drop l = L.drop (l + m) := by list_ext

/-- Inserting at the gap after `t₁` in `t₁ ++ t₃` gives `t₁ ++ w ++ t₃`. -/
theorem insL_split {t₁ t₃ w : List ℕ} {k : ℕ} (h : t₁.length = k) :
    insL (t₁ ++ t₃) k w = t₁ ++ w ++ t₃ := by list_ext

/-- The window after `t₁` of the length of `w` in `t₁ ++ w ++ t₃` is `w`. -/
theorem winL_split {t₁ t₃ w : List ℕ} {k m : ℕ} (h : t₁.length = k) (hw : w.length = m) :
    winL (t₁ ++ w ++ t₃) k m = w := by list_ext

/-- Removing the window after `t₁` of the length of `w` from `t₁ ++ w ++ t₃` gives `t₁ ++ t₃`. -/
theorem colL_split {t₁ t₃ w : List ℕ} {k m : ℕ} (h : t₁.length = k) (hw : w.length = m) :
    colL (t₁ ++ w ++ t₃) k m = t₁ ++ t₃ := by list_ext

/-- A list is its part before a window, the window and its part after the window. -/
theorem repL_split {L : List ℕ} {lo len : ℕ} (h : lo + len ≤ L.length) :
    L.take lo ++ winL L lo len ++ L.drop (lo + len) = L := by list_ext

/-! ## Basis tuples and their index lists -/

variable {p : ℕ} (spin : Fin p → ℕ) (parity : Fin p → ℕ → ZMod 2)

/-- **The index lists of the basis tuples of a word** are the lists of indices below the spin dimensions. -/
theorem exists_wordIdx_iff : ∀ (U : List (Fin p)) (L : List ℕ),
    (∃ s : WordIdx spin U, wordIdxNats s = L) ↔ List.Forall₂ (fun i a => i < spin a) L U
  | [], L => by
    rw [List.forall₂_nil_right_iff]
    constructor
    · rintro ⟨s, rfl⟩
      rfl
    · rintro rfl
      exact ⟨(), rfl⟩
  | a :: U, [] => by
    rw [List.forall₂_nil_left_iff]
    constructor
    · rintro ⟨s, hs⟩
      exact absurd hs (List.cons_ne_nil _ _)
    · intro h
      exact absurd h (List.cons_ne_nil _ _)
  | a :: U, i :: L => by
    rw [List.forall₂_cons, ← exists_wordIdx_iff U L]
    constructor
    · rintro ⟨s, hs⟩
      have hs' : s.1.val :: wordIdxNats s.2 = i :: L := hs
      rw [List.cons.injEq] at hs'
      exact ⟨hs'.1 ▸ s.1.isLt, s.2, hs'.2⟩
    · rintro ⟨hi, s, hs⟩
      exact ⟨(⟨i, hi⟩, s), show i :: wordIdxNats s = i :: L by rw [hs]⟩

/-- An index list of a word. -/
abbrev Valid (U : List (Fin p)) (L : List ℕ) : Prop := List.Forall₂ (fun i a => i < spin a) L U

/-- The natural numbers of an index of a word form a valid index list. -/
theorem valid_nats {U : List (Fin p)} (s : WordIdx spin U) : Valid spin U (wordIdxNats s) :=
  (exists_wordIdx_iff spin U _).1 ⟨s, rfl⟩

/-- A valid index list has the length of the word. -/
theorem Valid.length {U : List (Fin p)} {L : List ℕ} (h : Valid spin U L) : L.length = U.length :=
  List.Forall₂.length_eq h

/-- The natural numbers of an index of a word are one per letter. -/
theorem length_nats {U : List (Fin p)} (s : WordIdx spin U) : (wordIdxNats s).length = U.length :=
  (valid_nats spin s).length spin

/-- Valid index lists of two words join to a valid index list of the concatenation. -/
theorem Valid.append {U U' : List (Fin p)} {L L' : List ℕ} (h : Valid spin U L) (h' : Valid spin U' L') :
    Valid spin (U ++ U') (L ++ L') :=
  List.rel_append h h'

/-- The first `k` entries of a valid index list are valid for the first `k` letters. -/
theorem Valid.take {U : List (Fin p)} {L : List ℕ} (h : Valid spin U L) (k : ℕ) :
    Valid spin (U.take k) (L.take k) :=
  List.forall₂_take k h

/-- The entries after the first `k` of a valid index list are valid for the letters after the first `k`. -/
theorem Valid.drop {U : List (Fin p)} {L : List ℕ} (h : Valid spin U L) (k : ℕ) :
    Valid spin (U.drop k) (L.drop k) :=
  List.forall₂_drop k h

/-- The window word `[lo, lo + len)` of a word. -/
def wword (U : List (Fin p)) (lo len : ℕ) : List (Fin p) := (U.drop lo).take len

/-- A window of a valid index list is valid for the window word. -/
theorem Valid.winL {U : List (Fin p)} {L : List ℕ} (h : Valid spin U L) (lo len : ℕ) :
    Valid spin (wword U lo len) (winL L lo len) :=
  (h.drop spin lo).take spin len

/-- Replacing a window of a valid index list by a valid index list of the window word gives a valid index list. -/
theorem Valid.repL {U : List (Fin p)} {L W : List ℕ} (h : Valid spin U L) {lo len : ℕ}
    (hW : Valid spin (wword U lo len) W) (hlen : lo + len ≤ U.length) : Valid spin U (repL L lo len W) := by
  have e : U = U.take lo ++ wword U lo len ++ U.drop (lo + len) := by
    unfold wword
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_take,
      List.length_append, List.length_drop]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  rw [e]
  exact ((h.take spin lo).append spin hW).append spin (h.drop spin (lo + len))

/-- The sum over the basis tuples of a concatenation. -/
theorem sum_append_nats (f : List ℕ → ℂ) (A B : List (Fin p)) :
    ∑ s : WordIdx spin (A ++ B), f (wordIdxNats s) =
      ∑ a : WordIdx spin A, ∑ b : WordIdx spin B, f (wordIdxNats a ++ wordIdxNats b) := by
  rw [← Fintype.sum_prod_type (fun x : WordIdx spin A × WordIdx spin B => f (wordIdxNats x.1 ++ wordIdxNats x.2))]
  exact Fintype.sum_equiv (appendEquiv spin A B) _ _ fun s => by rw [wordIdxNats_append A B s]

/-- The sum over the basis tuples of a word equal to another. -/
theorem sum_congr_word (f : List ℕ → ℂ) {A B : List (Fin p)} (h : A = B) :
    ∑ s : WordIdx spin A, f (wordIdxNats s) = ∑ s : WordIdx spin B, f (wordIdxNats s) := by
  subst h
  rfl

/-- A window word inside the word has the length of the window. -/
theorem length_wword {U : List (Fin p)} {lo len : ℕ} (h : lo + len ≤ U.length) : (wword U lo len).length = len := by
  unfold wword
  simp only [List.length_take, List.length_drop]
  omega

/-- The profile of a window word is the profile of the word at the shifted positions. -/
theorem wordProfile_wword (U : List (Fin p)) (lo len : ℕ) (i : ℕ) (hi : i < len) (x : ℕ) :
    wordProfile parity (wword U lo len) i x = wordProfile parity U (lo + i) x := by
  unfold wordProfile wword
  split_ifs with h₁ h₂ h₂
  · simp [List.getElem_take, List.getElem_drop]
  · exfalso
    simp only [List.length_take, List.length_drop] at h₁
    omega
  · exfalso
    simp only [List.length_take, List.length_drop] at h₁
    omega
  · rfl

/-- **The parity of a basis tuple is the sum of the profile of the word at its indices.** -/
theorem spinParity_eq_profile : ∀ {U : List (Fin p)} (s : WordIdx spin U),
    Spinor.Homogeneous.spinParity parity s =
      ((List.range U.length).map fun i => wordProfile parity U i ((wordIdxNats s).getD i 0)).sum
  | [], _ => rfl
  | a :: U, s => by
    change parity a s.1.val + Spinor.Homogeneous.spinParity parity s.2 = _
    rw [spinParity_eq_profile s.2, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp [wordProfile, wordIdxNats, hi', Nat.succ_le_of_lt hi']

/-! ## The plain projections on the windows -/

/-- **The plain projection onto `φ` on the window `[lo, lo + len)`**, the identity on the other letters, applied to
the coordinates `F` of a spinor, the window word being `W`. -/
def winProj (W : List (Fin p)) (lo len : ℕ) (φ F : List ℕ → ℂ) (L : List ℕ) : ℂ :=
  φ (winL L lo len) * ∑ w : WordIdx spin W, star (φ (wordIdxNats w)) * F (repL L lo len (wordIdxNats w))

/-- **The coordinates `F` of a spinor of `U` are fixed by a rank-one projection on the window `[lo, lo + len)`**: an
eigenvector, with a nonzero eigenvalue, of the plain projection onto a homogeneous vector of the window word. -/
def HullFix (U : List (Fin p)) (F : List ℕ → ℂ) (lo len : ℕ) : Prop :=
  ∃ φ : List ℕ → ℂ, Spinor.Homogeneous parity (fun w : WordIdx spin (wword U lo len) => φ (wordIdxNats w)) ∧
    ∃ μ : ℂ, μ ≠ 0 ∧
      ∀ s : WordIdx spin U, winProj spin (wword U lo len) lo len φ F (wordIdxNats s) = μ * F (wordIdxNats s)

/-- **A block coordinate homogeneous on its positions**: its nonzero values at the basis tuples of `U` have one parity
of the indices at the positions. -/
def HomogAt (U : List (Fin p)) (pos : List ℕ) (g : List ℕ → ℂ) : Prop :=
  ∃ e : ZMod 2, ∀ s : WordIdx spin U, g (pos.map fun q => (wordIdxNats s).getD q 0) ≠ 0 →
    (pos.map fun q => wordProfile parity U q ((wordIdxNats s).getD q 0)).sum = e

/-- The vector `φ` on the window `[l, l + m)` times a spinor `G` of the other letters. -/
def emb (l m : ℕ) (φ G : List ℕ → ℂ) (L : List ℕ) : ℂ := φ (winL L l m) * G (colL L l m)

/-- The contraction with `φ` of the letters of a word `b` inserted in the gap `l`. -/
def cmp (b : List (Fin p)) (l : ℕ) (φ H : List ℕ → ℂ) (L : List ℕ) : ℂ :=
  ∑ w : WordIdx spin b, star (φ (wordIdxNats w)) * H (insL L l (wordIdxNats w))

/-- The squared norm of a vector of a word. -/
def nsq (b : List (Fin p)) (φ : List ℕ → ℂ) : ℂ :=
  ∑ w : WordIdx spin b, star (φ (wordIdxNats w)) * φ (wordIdxNats w)

/-- The contraction of a vector `φ` of a window containing the word `b` at `k` with a vector `φx` of `b`. -/
def cvec (b : List (Fin p)) (k : ℕ) (φx φ : List ℕ → ℂ) (t : List ℕ) : ℂ :=
  ∑ w : WordIdx spin b, star (φx (wordIdxNats w)) * φ (insL t k (wordIdxNats w))

/-- **The projection on the window of a group is the vector of the group times its contraction.** -/
theorem winProj_eq_emb_cmp (b : List (Fin p)) (l m : ℕ) (φ F : List ℕ → ℂ) {L : List ℕ} (h : l ≤ L.length) :
    winProj spin b l m φ F L = emb l m φ (cmp spin b l φ F) L := by
  unfold winProj emb cmp
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold insL repL
  rw [take_colL h, drop_colL h]

/-- **A projection on a window before the gap, compressed by the vector of the inserted group.** -/
theorem cmp_winProj_left {b W : List (Fin p)} {lo len l m : ℕ} (hb : b.length = m) (hW : W.length = len)
    (φx φ G : List ℕ → ℂ) {L : List ℕ} (h1 : lo + len ≤ l) (h2 : l ≤ L.length) :
    cmp spin b l φx (winProj spin W lo len φ (emb l m φx G)) L = nsq spin b φx * winProj spin W lo len φ G L := by
  unfold cmp winProj nsq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : (wordIdxNats w).length = m := (length_nats spin w).trans hb
  rw [winL_insL_left h1 h2]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hT : (wordIdxNats T).length = len := (length_nats spin T).trans hW
  unfold emb
  rw [winL_repL_insL_left h1 h2 hw hT, colL_repL_insL_left h1 h2 hw hT]
  ring

/-- **A projection on a window after the gap, compressed by the vector of the inserted group.** -/
theorem cmp_winProj_right {b W : List (Fin p)} {lo len l m : ℕ} (hb : b.length = m) (hW : W.length = len)
    (φx φ G : List ℕ → ℂ) {L : List ℕ} (h1 : l ≤ lo) (h2 : lo + len ≤ L.length) :
    cmp spin b l φx (winProj spin W (lo + m) len φ (emb l m φx G)) L =
      nsq spin b φx * winProj spin W lo len φ G L := by
  unfold cmp winProj nsq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : (wordIdxNats w).length = m := (length_nats spin w).trans hb
  rw [winL_insL_right h1 h2 hw]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hT : (wordIdxNats T).length = len := (length_nats spin T).trans hW
  unfold emb
  rw [winL_repL_insL_right h1 h2 hw hT, colL_repL_insL_right h1 h2 hw hT]
  ring

/-- **A projection on a window containing the gap, compressed by the vector of the inserted group, is the projection
on the window without the group onto the contracted vector.** -/
theorem cmp_winProj_mid {b W' : List (Fin p)} {lo len l m : ℕ} (hb : b.length = m) (hW' : W'.length = len)
    (φx φ G : List ℕ → ℂ) {L : List ℕ} (h1 : lo < l) (h1' : l < lo + len) (h2 : lo + len ≤ L.length) :
    cmp spin b l φx (winProj spin (W'.take (l - lo) ++ b ++ W'.drop (l - lo)) lo (len + m) φ (emb l m φx G)) L =
      winProj spin W' lo len (cvec spin b (l - lo) φx φ) G L := by
  have hk : (W'.take (l - lo)).length = l - lo := by
    simp only [List.length_take]
    omega
  have hS : ∑ T : WordIdx spin (W'.take (l - lo) ++ b ++ W'.drop (l - lo)),
      star (φ (wordIdxNats T)) * (φx (winL (wordIdxNats T) (l - lo) m) *
        G (repL L lo len (colL (wordIdxNats T) (l - lo) m))) =
      ∑ t : WordIdx spin W', star (cvec spin b (l - lo) φx φ (wordIdxNats t)) * G (repL L lo len (wordIdxNats t)) := by
    have e1 := sum_append_nats spin (fun x => star (φ x) * (φx (winL x (l - lo) m) *
      G (repL L lo len (colL x (l - lo) m)))) (W'.take (l - lo) ++ b) (W'.drop (l - lo))
    have e2 := sum_append_nats spin (fun y => ∑ t₃ : WordIdx spin (W'.drop (l - lo)),
      star (φ (y ++ wordIdxNats t₃)) * (φx (winL (y ++ wordIdxNats t₃) (l - lo) m) *
        G (repL L lo len (colL (y ++ wordIdxNats t₃) (l - lo) m)))) (W'.take (l - lo)) b
    have e3 := sum_congr_word spin (fun x => star (cvec spin b (l - lo) φx φ x) * G (repL L lo len x))
      (List.take_append_drop (l - lo) W').symm
    have e4 := sum_append_nats spin (fun x => star (cvec spin b (l - lo) φx φ x) * G (repL L lo len x))
      (W'.take (l - lo)) (W'.drop (l - lo))
    rw [e1, e2, e3, e4]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    have ht₁ : (wordIdxNats t₁).length = l - lo := (length_nats spin t₁).trans hk
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₃ _ => ?_
    unfold cvec
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : (wordIdxNats w).length = m := (length_nats spin w).trans hb
    rw [winL_split ht₁ hw, colL_split ht₁ hw, insL_split ht₁, star_mul', star_star]
    ring
  unfold cmp winProj
  have hsplit : ∀ w : WordIdx spin b, (wordIdxNats w).length = m := fun w => (length_nats spin w).trans hb
  calc ∑ w : WordIdx spin b, star (φx (wordIdxNats w)) *
        (φ (winL (insL L l (wordIdxNats w)) lo (len + m)) *
          ∑ T : WordIdx spin (W'.take (l - lo) ++ b ++ W'.drop (l - lo)),
            star (φ (wordIdxNats T)) * emb l m φx G (repL (insL L l (wordIdxNats w)) lo (len + m) (wordIdxNats T)))
      = ∑ w : WordIdx spin b, star (φx (wordIdxNats w)) *
          (φ (insL (winL L lo len) (l - lo) (wordIdxNats w)) *
            ∑ T : WordIdx spin (W'.take (l - lo) ++ b ++ W'.drop (l - lo)),
              star (φ (wordIdxNats T)) * (φx (winL (wordIdxNats T) (l - lo) m) *
                G (repL L lo len (colL (wordIdxNats T) (l - lo) m)))) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [winL_insL_mid h1 h1' h2 (hsplit w)]
        congr 2
        refine Finset.sum_congr rfl fun T _ => ?_
        have hT : (wordIdxNats T).length = len + m := by
          rw [length_nats spin T]
          simp only [List.length_append, List.length_take, List.length_drop, hb]
          omega
        unfold emb
        rw [winL_repL_insL_mid h1 h1' h2 (hsplit w) hT, colL_repL_insL_mid h1 h1' h2 (hsplit w) hT]
    _ = cvec spin b (l - lo) φx φ (winL L lo len) *
          ∑ t : WordIdx spin W', star (cvec spin b (l - lo) φx φ (wordIdxNats t)) *
            G (repL L lo len (wordIdxNats t)) := by
        rw [← hS]
        unfold cvec
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring

/-! ## The words of an insertion step -/

/-- The word without the window `[l, l + m)`. -/
def colW (U : List (Fin p)) (l m : ℕ) : List (Fin p) := U.take l ++ U.drop (l + m)

local syntax "word_ext" : tactic
local macro_rules
  | `(tactic| word_ext) => `(tactic| (
      apply List.ext_getElem?
      intro i
      simp only [wword, colW, List.getElem?_take, List.getElem?_drop, List.getElem?_append,
        List.length_take, List.length_append, List.length_drop]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega) |
        (apply List.getElem?_eq_none; omega) | (symm; apply List.getElem?_eq_none; omega)))

/-- A word without a window inside it is shorter by the length of the window. -/
theorem length_colW {U : List (Fin p)} {l m : ℕ} (h : l + m ≤ U.length) : (colW U l m).length = U.length - m := by
  unfold colW
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- A word is its part before a window, the window word and its part after. -/
theorem colW_split {U : List (Fin p)} {l m : ℕ} (h : l + m ≤ U.length) :
    (colW U l m).take l ++ wword U l m ++ (colW U l m).drop l = U := by word_ext

/-- A window before the removed window is a window of the word without it. -/
theorem wword_left {U : List (Fin p)} {a len l m : ℕ} (h1 : a + len ≤ l) (h2 : l + m ≤ U.length) :
    wword U a len = wword (colW U l m) a len := by word_ext

/-- A window after the removed window is a window of the word without it, moved back by the removed length. -/
theorem wword_right {U : List (Fin p)} {a len l m : ℕ} (h1 : l ≤ a) (h2 : a + len + m ≤ U.length) :
    wword U (a + m) len = wword (colW U l m) a len := by word_ext

/-- A window containing the removed window is the window of the word without it with the removed window put back at
the relative gap. -/
theorem wword_mid {U : List (Fin p)} {a len l m : ℕ} (h1 : a < l) (h1' : l < a + len) (h2 : a + len + m ≤ U.length) :
    wword U a (len + m) = (wword (colW U l m) a len).take (l - a) ++ wword U l m ++
      (wword (colW U l m) a len).drop (l - a) := by word_ext

/-- The letters before the removed window are the letters of the word without it. -/
theorem getElem?_colW_left {U : List (Fin p)} {l m q : ℕ} (h : l + m ≤ U.length) (hq : q < l) :
    U[q]? = (colW U l m)[q]? := by
  unfold colW
  rw [List.getElem?_append_left (by simp only [List.length_take]; omega), List.getElem?_take]
  simp [hq]

/-- The letters after the removed window are the letters of the word without it, moved back. -/
theorem getElem?_colW_right {U : List (Fin p)} {l m q : ℕ} (h : l + m ≤ U.length) (hq : l ≤ q) :
    U[q + m]? = (colW U l m)[q]? := by
  unfold colW
  rw [List.getElem?_append_right (by simp only [List.length_take]; omega), List.getElem?_drop, List.length_take]
  congr 1
  omega

/-- Inserting a valid index list of the window word into a valid index list of the word without the window gives a
valid index list of the word. -/
theorem valid_insL {U : List (Fin p)} {l m : ℕ} (h : l + m ≤ U.length) {L W : List ℕ}
    (hL : Valid spin (colW U l m) L) (hW : Valid spin (wword U l m) W) : Valid spin U (insL L l W) := by
  have e := colW_split h
  unfold insL
  rw [← e]
  exact ((hL.take spin l).append spin hW).append spin (hL.drop spin l)

/-- Removing a window from a valid index list gives a valid index list of the word without the window. -/
theorem valid_colL {U : List (Fin p)} {l m : ℕ} {L : List ℕ} (hL : Valid spin U L) :
    Valid spin (colW U l m) (colL L l m) :=
  (hL.take spin l).append spin (hL.drop spin (l + m))

/-! ## Parity profiles -/

/-- The word profile at a position is the parity of the letter at that position, or `0` outside the word. -/
theorem wordProfile_eq (U : List (Fin p)) (q i : ℕ) :
    wordProfile parity U q i = (U[q]?.map fun a => parity a i).getD 0 := by
  unfold wordProfile
  split_ifs with h
  · simp [List.getElem?_eq_getElem h]
  · simp [List.getElem?_eq_none (by omega : U.length ≤ q)]

/-- Before the removed window, the profile of the word is the profile of the word without it. -/
theorem wordProfile_colW_left {U : List (Fin p)} {l m q : ℕ} (h : l + m ≤ U.length) (hq : q < l) (i : ℕ) :
    wordProfile parity U q i = wordProfile parity (colW U l m) q i := by
  rw [wordProfile_eq, wordProfile_eq, getElem?_colW_left h hq]

/-- After the removed window, the profile of the word is the profile of the word without it, moved back. -/
theorem wordProfile_colW_right {U : List (Fin p)} {l m q : ℕ} (h : l + m ≤ U.length) (hq : l ≤ q) (i : ℕ) :
    wordProfile parity U (q + m) i = wordProfile parity (colW U l m) q i := by
  rw [wordProfile_eq, wordProfile_eq, getElem?_colW_right h hq]

/-- The parity of an index list of a word. -/
def parL (W : List (Fin p)) (L : List ℕ) : ZMod 2 := (List.zipWith (fun a i => parity a i) W L).sum

/-- The spin parity of an index is the parity of its index list. -/
theorem spinParity_eq_parL : ∀ {W : List (Fin p)} (s : WordIdx spin W),
    Spinor.Homogeneous.spinParity parity s = parL parity W (wordIdxNats s)
  | [], _ => rfl
  | a :: W, s => by
    change parity a s.1.val + Spinor.Homogeneous.spinParity parity s.2 =
      (List.zipWith (fun a i => parity a i) (a :: W) (s.1.val :: wordIdxNats s.2)).sum
    rw [List.zipWith_cons_cons, List.sum_cons, spinParity_eq_parL s.2]
    rfl

/-- The parity of joined index lists of two words is the sum of the parities. -/
theorem parL_append {A B : List (Fin p)} {L L' : List ℕ} (h : L.length = A.length) :
    parL parity (A ++ B) (L ++ L') = parL parity A L + parL parity B L' := by
  unfold parL
  rw [List.zipWith_append (by omega), List.sum_append]

/-- The parity of an index list is the sum of the parities of its first `k` entries and the rest. -/
theorem parL_take_drop (W : List (Fin p)) (L : List ℕ) (k : ℕ) (h : L.length = W.length) :
    parL parity W L = parL parity (W.take k) (L.take k) + parL parity (W.drop k) (L.drop k) := by
  conv_lhs => rw [← List.take_append_drop k W, ← List.take_append_drop k L]
  rw [parL_append]
  simp only [List.length_take]
  omega

/-- The parity of an index list is the sum of the profile. -/
theorem parL_eq_profile : ∀ (W : List (Fin p)) (L : List ℕ), L.length = W.length →
    parL parity W L = ((List.range W.length).map fun i => wordProfile parity W i (L.getD i 0)).sum
  | [], _, _ => rfl
  | a :: W, [], h => absurd h (by simp)
  | a :: W, x :: L, h => by
    have h' : L.length = W.length := by simpa using h
    change (List.zipWith (fun a i => parity a i) (a :: W) (x :: L)).sum = _
    rw [List.zipWith_cons_cons, List.sum_cons]
    change parity a x + parL parity W L = _
    rw [parL_eq_profile W L h', List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp [wordProfile, hi', Nat.succ_le_of_lt hi']

/-- Reading a list at the positions `[l, l + m)` gives its window. -/
theorem range'_map_getD {L : List ℕ} {l m : ℕ} (h : l + m ≤ L.length) :
    (List.range' l m).map (fun q => L.getD q 0) = winL L l m := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range', winL, List.length_take, List.length_drop]
    omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range'] at h1
    simp only [List.getElem_map, List.getElem_range', winL, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    simp

/-- **The parity at the window of a group is the parity of its index list.** -/
theorem sum_profile_window {U : List (Fin p)} {L : List ℕ} {l m : ℕ} (hU : l + m ≤ U.length)
    (hL : L.length = U.length) :
    ((List.range m).map fun i => wordProfile parity U (l + i) ((winL L l m).getD i 0)).sum =
      parL parity (wword U l m) (winL L l m) := by
  have hw : (winL L l m).length = (wword U l m).length := by
    unfold winL wword
    simp only [List.length_take, List.length_drop]
    omega
  rw [parL_eq_profile parity _ _ hw, length_wword hU]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  rw [wordProfile_wword parity U l m i (List.mem_range.mp hi)]

/-! ## Squared norms, congruence and homogeneity -/

/-- The squared norm of a vector with a nonzero entry is nonzero. -/
theorem nsq_ne_zero {b : List (Fin p)} (φ : List ℕ → ℂ) (w₀ : WordIdx spin b) (h : φ (wordIdxNats w₀) ≠ 0) :
    nsq spin b φ ≠ 0 := by
  unfold nsq
  have e : ∀ w : WordIdx spin b, star (φ (wordIdxNats w)) * φ (wordIdxNats w) =
      ((Complex.normSq (φ (wordIdxNats w)) : ℝ) : ℂ) := fun w => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  simp_rw [e]
  rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  exact (Finset.sum_pos' (fun w _ => Complex.normSq_nonneg (φ (wordIdxNats w)))
    ⟨w₀, Finset.mem_univ _, Complex.normSq_pos.mpr h⟩).ne'

/-- The projection on a window reads the coordinates only at basis tuples. -/
theorem winProj_congr_valid {U : List (Fin p)} {lo len : ℕ} (hlen : lo + len ≤ U.length) (φ G G' : List ℕ → ℂ)
    (hG : ∀ s : WordIdx spin U, G (wordIdxNats s) = G' (wordIdxNats s)) {L : List ℕ} (hL : Valid spin U L) :
    winProj spin (wword U lo len) lo len φ G L = winProj spin (wword U lo len) lo len φ G' L := by
  unfold winProj
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨s, hs⟩ := (exists_wordIdx_iff spin U _).2 (hL.repL spin (valid_nats spin w) hlen)
  rw [← hs, hG s]

/-- **The contracted vector of a window is homogeneous.** -/
theorem homogeneous_cvec {b W' : List (Fin p)} {k : ℕ} (φx φ : List ℕ → ℂ)
    (hx : Spinor.Homogeneous parity (fun w : WordIdx spin b => φx (wordIdxNats w)))
    (hy : Spinor.Homogeneous parity (fun T : WordIdx spin (W'.take k ++ b ++ W'.drop k) => φ (wordIdxNats T))) :
    Spinor.Homogeneous parity (fun t : WordIdx spin W' => cvec spin b k φx φ (wordIdxNats t)) := by
  obtain ⟨ex, hex⟩ := hx
  obtain ⟨ey, hey⟩ := hy
  refine ⟨ey - ex, fun t ht => ?_⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hφx : φx (wordIdxNats w) ≠ 0 := fun h0 => hw (by rw [h0, star_zero, zero_mul])
  have hφ : φ (insL (wordIdxNats t) k (wordIdxNats w)) ≠ 0 := fun h0 => hw (by rw [h0, mul_zero])
  have hvt := valid_nats spin t
  have hv : Valid spin (W'.take k ++ b ++ W'.drop k) (insL (wordIdxNats t) k (wordIdxNats w)) :=
    ((hvt.take spin k).append spin (valid_nats spin w)).append spin (hvt.drop spin k)
  obtain ⟨T, hT⟩ := (exists_wordIdx_iff spin _ _).2 hv
  have h1 := hey T (by show φ (wordIdxNats T) ≠ 0; rw [hT]; exact hφ)
  have h2 := hex w hφx
  rw [spinParity_eq_parL, hT] at h1
  rw [spinParity_eq_parL] at h2
  rw [spinParity_eq_parL, parL_take_drop parity W' _ k (length_nats spin t)]
  have hlt : ((wordIdxNats t).take k).length = (W'.take k).length := by
    simp only [List.length_take, length_nats spin t]
  have hlw : (wordIdxNats w).length = b.length := length_nats spin w
  unfold insL at h1
  rw [parL_append parity (by simp only [List.length_append, hlt, hlw]), parL_append parity hlt] at h1
  rw [← h1, ← h2]
  ring

/-! ## The Koszul sign of the inserted group, absorbed in the earlier blocks -/

/-- **A block coordinate twisted by the Koszul sign of a group of parity `e` put in the gap `l`**: the sign of `e`
times the parity of the indices of the block at its positions from `l` on. -/
def twistBlock (P : ℕ → ℕ → ZMod 2) (l : ℕ) (e : ZMod 2) (pos : List ℕ) (g : List ℕ → ℂ) : List ℕ → ℂ :=
  fun t => sgn ℂ (e * (List.zipWith (fun q i => if l ≤ q then P q i else 0) pos t).sum) * g t

/-- The twisted block coordinate is the sign of `e` times the parity of the entries at the positions from the gap on,
times the block coordinate. -/
theorem twistBlock_apply (P : ℕ → ℕ → ZMod 2) (l : ℕ) (e : ZMod 2) (pos : List ℕ) (g : List ℕ → ℂ)
    (idx : List ℕ) :
    twistBlock P l e pos g (pos.map fun q => idx.getD q 0) =
      sgn ℂ (e * (pos.map fun q => if l ≤ q then P q (idx.getD q 0) else 0).sum) *
        g (pos.map fun q => idx.getD q 0) := by
  unfold twistBlock
  rw [List.zipWith_map_right, List.zipWith_self]

/-- Every sign is nonzero. -/
theorem sgn_ne_zero (e : ZMod 2) : sgn ℂ e ≠ 0 := by
  unfold sgn
  split_ifs <;> norm_num

/-- A product of signs is the sign of the sum of the exponents. -/
theorem prod_map_sgn {X : Type} (e : ZMod 2) (f : X → ZMod 2) (xs : List X) :
    (xs.map fun x => sgn ℂ (e * f x)).prod = sgn ℂ (e * (xs.map f).sum) := by
  induction xs with
  | nil => simp [sgn]
  | cons x xs ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, mul_add, sgnC_add]

/-- Summing over the positions of all blocks is summing the sums over the positions of each block. -/
theorem sum_flatMap_snd (f : ℕ → ZMod 2) (bl : List ((List ℕ → ℂ) × List ℕ)) :
    ((bl.flatMap Prod.snd).map f).sum = (bl.map fun B => (B.2.map f).sum).sum := by
  induction bl with
  | nil => rfl
  | cons B bl ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Changing the functions of the blocks keeps their positions. -/
theorem flatMap_snd_map_fst (f : (List ℕ → ℂ) × List ℕ → (List ℕ → ℂ)) (bl : List ((List ℕ → ℂ) × List ℕ)) :
    (bl.map fun B => (f B, B.2)).flatMap Prod.snd = bl.flatMap Prod.snd := by
  induction bl with
  | nil => rfl
  | cons B bl ih => simp [List.flatMap_cons, ih]

/-- **The product of twisted blocks** is the product of the blocks times the sign of `e` times the parity of the
indices from `l` on. -/
theorem blkProd_twist (P : ℕ → ℕ → ZMod 2) (l n : ℕ) (e : ZMod 2) (bl : List ((List ℕ → ℂ) × List ℕ))
    (hperm : (bl.flatMap Prod.snd).Perm (List.range n)) (idx : List ℕ) :
    blkProd P (bl.map fun B => (twistBlock P l e B.2 B.1, B.2)) idx =
      sgn ℂ (e * ((List.range n).map fun q => if l ≤ q then P q (idx.getD q 0) else 0).sum) * blkProd P bl idx := by
  unfold blkProd
  rw [flatMap_snd_map_fst (fun B => twistBlock P l e B.2 B.1), List.map_map]
  simp only [Function.comp_def, twistBlock_apply]
  rw [List.prod_map_mul, prod_map_sgn]
  have hs : (bl.map fun B => (B.2.map fun q => if l ≤ q then P q (idx.getD q 0) else 0).sum).sum =
      ((List.range n).map fun q => if l ≤ q then P q (idx.getD q 0) else 0).sum := by
    rw [← sum_flatMap_snd, (hperm.map _).sum_eq]
  rw [hs]
  ring

/-- The sign of the twist at a word `a ++ c` is the parity of the indices of `c`. -/
theorem sum_range_twist (P : ℕ → ℕ → ZMod 2) (a c : List ℕ) :
    ((List.range (a.length + c.length)).map fun q => if a.length ≤ q then P q ((a ++ c).getD q 0) else 0).sum =
      ((List.range c.length).map fun i => P (a.length + i) (c.getD i 0)).sum := by
  rw [sum_perm_range_ge (List.range (a.length + c.length)) a.length c.length (List.Perm.refl _)
    (fun q => P q ((a ++ c).getD q 0))]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

end HullProduct

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.Bending
public import SymPlGH.Evaluation.Odd.Record.WordCoords

/-!
# Bending keeps the value

Lemma 15.23 (the strands of the spanning tree as perimeter arcs closed by
caps), Section 15 (the cups and caps of the letters and their snake identity).

The coordinates of the bent word are read gap by gap (`capsLetters`): the pairs of each gap are
evaluated by the caps, the letters are kept. The caps of the pairs followed by a cap system have
the entries of that system at the letters, times the caps of the pairs (`mapFn_pairCaps`). The
invariant of the bending (`bend_pairing`): pairing the bent tree state with the caps of its pairs
and a function of its letters is pairing the tree state with that function. A grown coupon is
the step where the snake identity is used. `bendValue`: `BendValue B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Bend

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators

variable {n : ℕ} {S S' : CouponSignature n} {dual : Fin n → Fin n} (B : BendSignature S S' dual)
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin n → ℕ}
  (mat' : ∀ k, Matrix (WordIdx dim (S'.output k)) (WordIdx dim (S'.input k)) 𝕜)

/-- The cap of `[a, a^v]` on two coordinates. -/
def capFn (a : Fin n) (xs : List (Coord dim)) : 𝕜 :=
  mapFn mat' (castExpr (B.capOf_input a) (B.capOf_output a) (Expr.coupon (B.capOf a)) :
    Expr S' [a, dual a] []) [] xs

/-- The caps of the pairs `ps` at the front of a coordinate list, and the rest of the list. -/
def gapCaps : List (Fin n) → List (Coord dim) → 𝕜 × List (Coord dim)
  | [], cs => (1, cs)
  | p :: ps, x :: y :: cs => (capFn B mat' p [x, y] * (gapCaps ps cs).1, (gapCaps ps cs).2)
  | _ :: _, _ => (0, [])

/-- **The caps of the pairs of a gapped word and its letters**, read from a coordinate list. -/
def capsLetters : List (List (Fin n) × Fin n) → List (Fin n) → List (Coord dim) →
    𝕜 × List (Coord dim)
  | [], fin, cs => ((gapCaps B mat' fin cs).1, [])
  | (ps, _) :: G, fin, cs =>
      match (gapCaps B mat' ps cs).2 with
      | y :: rest => ((gapCaps B mat' ps cs).1 * (capsLetters G fin rest).1,
          y :: (capsLetters G fin rest).2)
      | [] => (0, [])

/-- When `xs` has twice the length of `ps`, the gap caps of `xs ++ ys` are the first component of
    the gap caps of `xs`, paired with the remaining list `ys`. -/
theorem gapCaps_append : ∀ (ps : List (Fin n)) (xs ys : List (Coord dim)),
    xs.length = 2 * ps.length →
      gapCaps B mat' ps (xs ++ ys) = ((gapCaps B mat' ps xs).1, ys)
  | [], xs, ys, h => by
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; rfl
  | p :: ps, x :: y :: xs, ys, h => by
    simp only [List.cons_append, gapCaps]
    rw [gapCaps_append ps xs ys (by simp at h; omega)]
  | _ :: _, [], _, h => by simp at h
  | _ :: _, [_], _, h => by simp at h; omega

/-- The gap caps of concatenated pair letters and coordinate lists. -/
theorem gapCaps_pairs_append (ps qs : List (Fin n)) (xs ys : List (Coord dim))
    (hx : xs.length = 2 * ps.length) :
    (gapCaps B mat' (ps ++ qs) (xs ++ ys)).1 =
      (gapCaps B mat' ps xs).1 * (gapCaps B mat' qs ys).1 ∧
    (gapCaps B mat' (ps ++ qs) (xs ++ ys)).2 = (gapCaps B mat' qs ys).2 := by
  induction ps generalizing xs with
  | nil =>
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hx)
    subst this; simp [gapCaps]
  | cons p ps ih =>
    match xs, hx with
    | x :: y :: xs, hx =>
      simp only [List.cons_append, gapCaps]
      have := ih xs (by simp at hx; omega)
      exact ⟨by rw [this.1]; ring, this.2⟩

/-- The pair word of `ps` has twice the length of `ps`. -/
theorem length_pairsWord (ps : List (Fin n)) : (pairsWord dual ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [pairsWord] at ih ⊢; omega

/-- The gap word of a list headed by `(ps, x)` has `2 |ps| + 1` more letters than that of the tail. -/
theorem length_gapWord_cons (ps : List (Fin n)) (x : Fin n) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) :
    (gapWord dual ((ps, x) :: G) fin).length =
      2 * ps.length + 1 + (gapWord dual G fin).length := by
  rw [gapWord_cons]; simp [length_pairsWord]; omega

/-- **The caps and letters of a concatenation of gapped words.** -/
theorem capsLetters_append : ∀ (G₁ H : List (List (Fin n) × Fin n)) (fin : List (Fin n))
    (xs ys : List (Coord dim)), xs.length = (gapWord dual G₁ []).length →
      capsLetters B mat' (G₁ ++ H) fin (xs ++ ys) =
        ((capsLetters B mat' G₁ [] xs).1 * (capsLetters B mat' H fin ys).1,
          (capsLetters B mat' G₁ [] xs).2 ++ (capsLetters B mat' H fin ys).2)
  | [], H, fin, xs, ys, h => by
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa [gapWord, pairsWord] using h)
    subst this
    simp [capsLetters, gapCaps]
  | (ps, x) :: G₁, H, fin, xs, ys, h => by
    rw [length_gapWord_cons] at h
    have e : xs = xs.take (2 * ps.length) ++ xs.drop (2 * ps.length) := (List.take_append_drop _ _).symm
    obtain ⟨y, xs', hy⟩ : ∃ y xs', xs.drop (2 * ps.length) = y :: xs' := by
      cases hd : xs.drop (2 * ps.length) with
      | nil => have := congrArg List.length hd; simp at this; omega
      | cons y xs' => exact ⟨y, xs', rfl⟩
    have hl : (xs.take (2 * ps.length)).length = 2 * ps.length := by simp; omega
    have hl' : xs'.length = (gapWord dual G₁ []).length := by
      have := congrArg List.length hy; simp at this; omega
    rw [e, hy, List.cons_append, List.append_assoc, List.cons_append]
    simp only [capsLetters, gapCaps_append B mat' ps _ _ hl, List.cons_append]
    rw [capsLetters_append G₁ H fin xs' ys hl']
    simp only [Prod.mk.injEq, and_true]
    ring

variable {B mat'}

/-- The coordinate function of an expression is invariant under casting its input word. -/
theorem mapFn_castDom {u u' v : List (Fin n)} (h : u = u') (X : Expr S' u v)
    (out inp : List (Coord dim)) : mapFn mat' (castExpr h rfl X) out inp = mapFn mat' X out inp := by
  subst h; rfl

/-- **A map to the empty word inserted at a gap before a costate.** -/
theorem mapFn_step {l u r : List (Fin n)} (g : Expr S' u []) (rest : Expr S' (l ++ [] ++ r) [])
    (a : WordIdx dim l) (m : WordIdx dim u) (c : WordIdx dim r) :
    mapFn mat' (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l) g) (Expr.id r)) rest) []
        (coordList dim l a ++ coordList dim u m ++ coordList dim r c) =
      mapFn mat' g [] (coordList dim u m) *
        mapFn mat' rest [] (coordList dim l a ++ coordList dim r c) := by
  rw [← coordList_symm3, show ([] : List (Coord dim)) = coordList dim [] () from rfl,
    mapFn_coordList, mapFn_coordList]
  change (Expr.value dim mat' rest * Expr.value dim mat'
    (Expr.tensor (Expr.tensor (Expr.id l) g) (Expr.id r))) () _ = _
  rw [Matrix.mul_apply, ← (appendEquiv dim (l ++ []) r).symm.sum_comp, Fintype.sum_prod_type,
    ← (appendEquiv dim l []).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.apply_symm_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  rw [Fintype.sum_eq_single a (fun x hx => by simp [hx])]
  simp only [ite_true, Fintype.univ_punit, Finset.sum_singleton]
  rw [Fintype.sum_eq_single c (fun x hx => by simp [hx])]
  simp only [mul_comm]
  have e := coordList_symm3 (dim := dim) l [] r a () c
  simp only [coordList, List.append_nil] at e
  rw [← e, mapFn_coordList]
  rfl

/-- The coordinate list of an index is matched by an index of an equal word. -/
theorem coordList_cast_exists {u u' : List (Fin n)} (h : u = u') (y : WordIdx dim u') :
    ∃ y' : WordIdx dim u, coordList dim u y' = coordList dim u' y := by
  subst h; exact ⟨y, rfl⟩

/-- The coordinate list of an index of `u ++ v` is the concatenation of coordinate lists of indices of `u` and `v`. -/
theorem coordList_split (u v : List (Fin n)) (y : WordIdx dim (u ++ v)) :
    ∃ (a : WordIdx dim u) (b : WordIdx dim v),
      coordList dim (u ++ v) y = coordList dim u a ++ coordList dim v b :=
  ⟨_, _, coordList_append u v y⟩

/-- Coordinate lists of indices of `u` and `v` concatenate to that of an index of `u ++ v`. -/
theorem coordList_join (u v : List (Fin n)) (a : WordIdx dim u) (b : WordIdx dim v) :
    ∃ y : WordIdx dim (u ++ v), coordList dim (u ++ v) y = coordList dim u a ++ coordList dim v b :=
  ⟨(appendEquiv dim u v).symm (a, b), by rw [coordList_append, Equiv.apply_symm_apply]⟩

variable (B mat')

/-- The coordinate function of the cap of a letter is the cap value. -/
theorem capFn_eq (p : Fin n) (xs : List (Coord dim)) :
    mapFn mat' (B.capOf_output p ▸ Expr.coupon (B.capOf p) : Expr S' (S'.input (B.capOf p)) []) [] xs =
      capFn B mat' p xs := by
  unfold capFn
  exact (mapFn_castDom (B.capOf_input p) _ [] xs).symm

/-- **The caps of a gap followed by a costate.** -/
theorem mapFn_closeGap (pre : List (Fin n)) : ∀ (ps post : List (Fin n))
    (k : Expr S' (pre ++ post) []) (A : WordIdx dim pre) (P : WordIdx dim (pairsWord dual ps))
    (C : WordIdx dim post),
    mapFn mat' (closeGap B pre ps post k) []
        (coordList dim pre A ++ coordList dim _ P ++ coordList dim post C) =
      (gapCaps B mat' ps (coordList dim _ P)).1 *
        mapFn mat' k [] (coordList dim pre A ++ coordList dim post C)
  | [], post, k, A, P, C => by
    simp only [closeGap, mapFn_castDom]
    have : coordList dim (pairsWord dual ([] : List (Fin n))) P = [] := by
      have := length_coordList _ P; simpa [pairsWord] using this
    simp [this, gapCaps]
  | p :: ps, post, k, A, P, C => by
    simp only [closeGap, mapFn_castDom]
    obtain ⟨⟨x, y, P'⟩, hP⟩ : ∃ q : Fin (dim p) × Fin (dim (dual p)) ×
        WordIdx dim (pairsWord dual ps), coordList dim _ P =
          ⟨p, q.1⟩ :: ⟨dual p, q.2.1⟩ :: coordList dim _ q.2.2 :=
      ⟨(P.1, P.2.1, P.2.2), rfl⟩
    obtain ⟨m, hm⟩ := coordList_cast_exists (dim := dim) (B.capOf_input p) (x, y, ())
    obtain ⟨c, hc⟩ := coordList_join (dim := dim) (pairsWord dual ps) post P' C
    have e : coordList dim pre A ++ coordList dim _ P ++ coordList dim post C =
        coordList dim pre A ++ coordList dim _ m ++
          coordList dim (pairsWord dual ps ++ post) c := by
      rw [hP, hm, hc]; simp [coordList]
    rw [e, mapFn_step, capFn_eq, hm, hc, mapFn_castDom, ← List.append_assoc,
      mapFn_closeGap pre ps post k A P' C, hP]
    simp only [coordList, gapCaps]
    ring

/-- **The caps of the pairs followed by a costate**: the caps of the pairs times the costate at
the letters. -/
theorem mapFn_pairCaps : ∀ (pre : List (Fin n)) (G : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) (rest : Expr S' (pre ++ G.map Prod.snd) []) (A : WordIdx dim pre)
    (Z : WordIdx dim (gapWord dual G fin)),
    mapFn mat' (pairCaps B pre G fin rest) [] (coordList dim pre A ++ coordList dim _ Z) =
      (capsLetters B mat' G fin (coordList dim _ Z)).1 *
        mapFn mat' rest [] (coordList dim pre A ++ (capsLetters B mat' G fin (coordList dim _ Z)).2)
  | pre, [], fin, rest, A, Z => by
    simp only [pairCaps, mapFn_castDom]
    obtain ⟨P, hP⟩ := coordList_cast_exists (dim := dim)
      (show pairsWord dual fin = gapWord dual [] fin by simp [gapWord]) Z
    have e : coordList dim pre A ++ coordList dim _ Z =
        coordList dim pre A ++ coordList dim _ P ++ coordList dim ([] : List (Fin n)) () := by
      rw [hP]; simp [coordList]
    rw [e, mapFn_closeGap, mapFn_castDom, ← hP]
    simp [capsLetters, coordList]
  | pre, (ps, x) :: G, fin, rest, A, Z => by
    simp only [pairCaps, mapFn_castDom]
    obtain ⟨Z₁, hZ₁⟩ := coordList_cast_exists (dim := dim)
      (show pairsWord dual ps ++ ([x] ++ gapWord dual G fin) = gapWord dual ((ps, x) :: G) fin by
        rw [gapWord_cons]; simp) Z
    obtain ⟨P, C, hPC⟩ := coordList_split (dim := dim) _ _ Z₁
    obtain ⟨X, Z', hXZ⟩ := coordList_split (dim := dim) _ _ C
    have e : coordList dim pre A ++ coordList dim _ Z =
        coordList dim pre A ++ coordList dim _ P ++ coordList dim _ C := by
      rw [← hZ₁, hPC, List.append_assoc]
    rw [e, mapFn_closeGap, mapFn_castDom]
    obtain ⟨AX, hAX⟩ := coordList_join (dim := dim) pre [x] A X
    have e2 : coordList dim pre A ++ coordList dim _ C =
        coordList dim (pre ++ [x]) AX ++ coordList dim _ Z' := by
      rw [hXZ, hAX, List.append_assoc]
    rw [e2, mapFn_pairCaps (pre ++ [x]) G fin _ AX Z', mapFn_castDom, hAX]
    have e3 : coordList dim _ Z = coordList dim _ P ++ (coordList dim [x] X ++ coordList dim _ Z') := by
      rw [← hZ₁, hPC, hXZ]
    have hlen := length_coordList _ P
    rw [length_pairsWord] at hlen
    rw [e3]
    obtain ⟨xi, hxi⟩ : ∃ xi, coordList dim [x] X = [xi] := ⟨⟨x, X.1⟩, rfl⟩
    rw [hxi]
    simp only [capsLetters, gapCaps_append B mat' ps _ _ hlen, List.cons_append, List.nil_append]
    simp only [List.append_assoc, List.singleton_append]
    ring

/-! ## The caps and letters of the gapped words of the bending -/

/-- The caps of letters with empty gaps. -/
theorem capsLetters_nilGaps : ∀ (V : List (Fin n)) (H : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) (xs ys : List (Coord dim)), xs.length = V.length →
      capsLetters B mat' (V.map (fun x => (([] : List (Fin n)), x)) ++ H) fin (xs ++ ys) =
        ((capsLetters B mat' H fin ys).1, xs ++ (capsLetters B mat' H fin ys).2)
  | [], H, fin, xs, ys, h => by
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; rfl
  | v :: V, H, fin, x :: xs, ys, h => by
    simp only [List.map_cons, List.cons_append, capsLetters, gapCaps, one_mul]
    rw [capsLetters_nilGaps V H fin xs ys (by simpa using h)]
  | _ :: _, _, _, [], _, h => by simp at h

/-- The caps of letters after prefixing `qs` to the first gap: the first component is the caps of
    the gap at `Q` times the first component for the original gaps at `ys`, and the second
    component is unchanged. -/
theorem capsLetters_prefixGap (qs : List (Fin n)) (H : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) (Q ys : List (Coord dim)) (hQ : Q.length = 2 * qs.length) :
    capsLetters B mat' (prefixGap qs H fin).1 (prefixGap qs H fin).2 (Q ++ ys) =
      ((gapCaps B mat' qs Q).1 * (capsLetters B mat' H fin ys).1,
        (capsLetters B mat' H fin ys).2) := by
  cases H with
  | nil =>
    simp only [prefixGap, capsLetters]
    rw [(gapCaps_pairs_append B mat' qs fin Q ys hQ).1]
  | cons e H =>
    obtain ⟨q, x⟩ := e
    simp only [prefixGap, capsLetters]
    rw [(gapCaps_pairs_append B mat' qs q Q ys hQ).1, (gapCaps_pairs_append B mat' qs q Q ys hQ).2]
    split <;> simp [mul_assoc]

/-- The caps of letters after attaching letters to the gaps. -/
theorem capsLetters_attach (qs V : List (Fin n)) (H : List (List (Fin n) × Fin n))
    (fin : List (Fin n)) (Q D ys : List (Coord dim)) (hQ : Q.length = 2 * qs.length)
    (hD : D.length = V.length) :
    capsLetters B mat' (attachLetters qs V H fin).1 (attachLetters qs V H fin).2 (Q ++ D ++ ys) =
      ((gapCaps B mat' qs Q).1 * (capsLetters B mat' H fin ys).1,
        D ++ (capsLetters B mat' H fin ys).2) := by
  cases V with
  | nil =>
    have : D = [] := List.length_eq_zero_iff.mp (by simpa using hD)
    subst this
    simp only [attachLetters, List.append_nil, List.nil_append]
    exact capsLetters_prefixGap B mat' qs H fin Q ys hQ
  | cons v V =>
    obtain ⟨d, D', rfl⟩ : ∃ d D', D = d :: D' := by
      cases D with
      | nil => simp at hD
      | cons d D' => exact ⟨d, D', rfl⟩
    simp only [attachLetters, List.cons_append, capsLetters, gapCaps_append B mat' qs _ _ hQ,
      List.append_assoc, List.cons_append]
    rw [capsLetters_nilGaps B mat' V H fin D' ys (by simpa using hD)]

/-! ## Pairings -/

variable {B mat'}

/-- The pairing is linear in a scalar factor of the test function. -/
theorem pairing_mul_left {w : List (Fin n)} (t : Expr S' [] w) (κ : 𝕜) (Φ : List (Coord dim) → 𝕜) :
    pairing mat' t (fun cs => κ * Φ cs) = κ * pairing mat' t Φ := by
  simp only [pairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Expressions with the same value have the same pairing. -/
theorem pairing_value_congr {w : List (Fin n)} {t t' : Expr S' [] w}
    (h : Expr.value dim mat' t = Expr.value dim mat' t') (Φ : List (Coord dim) → 𝕜) :
    pairing mat' t Φ = pairing mat' t' Φ := by
  simp only [pairing, h]

/-- The pairing is invariant under casting the output word. -/
theorem pairing_castExpr_cod {w w' : List (Fin n)} (h : w = w') (t : Expr S' [] w)
    (Φ : List (Coord dim) → 𝕜) : pairing mat' (castExpr rfl h t) Φ = pairing mat' t Φ := by
  subst h; rfl

/-- The coordinate function is invariant under casting both words. -/
theorem mapFn_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (X : Expr S' u v)
    (out inp : List (Coord dim)) :
    mapFn mat' (castExpr hu hv X) out inp = mapFn mat' X out inp := by
  subst hu hv; rfl

/-! ## The snake identity and the rotations in coordinates -/

variable {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}

/-- A sum over the indices of `a :: w` is a double sum over the index of `a` and those of `w`. -/
theorem sum_wordIdx_cons {M : Type} [AddCommMonoid M] (a : Fin n) (w : List (Fin n))
    (f : WordIdx dim (a :: w) → M) :
    ∑ y : WordIdx dim (a :: w), f y = ∑ i : Fin (dim a), ∑ y : WordIdx dim w, f (i, y) :=
  Fintype.sum_prod_type f
/-- A sum over the indices of the empty word is the value at the unique index. -/
theorem sum_wordIdx_nil {M : Type} [AddCommMonoid M] (f : WordIdx dim [] → M) :
    ∑ y : WordIdx dim [], f y = f () :=
  Fintype.sum_unique f


/-! ## The invariant of the bending -/

variable (B mat') in
/-- The caps of the pairs of a gapped word times a function of its letters. -/
def capsPhi (G : List (List (Fin n) × Fin n)) (fin : List (Fin n)) (Φ : List (Coord dim) → 𝕜)
    (cs : List (Coord dim)) : 𝕜 :=
  (capsLetters B mat' G fin cs).1 * Φ (capsLetters B mat' G fin cs).2

/-- Embedding a state coupon gives the cast state coupon of the embedded signature. -/
theorem embedExpr_state (k : Fin S.coupons) {u : List (Fin n)} (h : S.input k = u) :
    embedExpr B (h ▸ Expr.coupon k : Expr S u (S.output k)) =
      castExpr ((B.emb_input k).trans h) (B.emb_output k) (Expr.coupon (B.emb k)) := by
  subst h; rfl

/-- The pairing of a cast expression does not depend on the equality proofs. -/
theorem pairing_castExpr_irrel {u v w w' : List (Fin n)} (X : Expr S' u v) (hu hu' : u = [])
    (hv : v = w) (hv' : v = w') (Φ : List (Coord dim) → 𝕜) :
    pairing mat' (castExpr hu hv X) Φ = pairing mat' (castExpr hu' hv' X) Φ := by
  subst hv hv'; rfl

/-- The invariant at a state. -/
theorem bendInv_state (k : Fin S.coupons) (h : S.input k = []) (Φ : List (Coord dim) → 𝕜) :
    pairing mat' (bentState B k h).tree
        (capsPhi B mat' (bentState B k h).gaps (bentState B k h).fin Φ) =
      pairing mat' (embedExpr B (h ▸ Expr.coupon k : Expr S [] (S.output k))) Φ := by
  rw [embedExpr_state]
  have : pairing mat' (bentState B k h).tree
      (capsPhi B mat' (bentState B k h).gaps (bentState B k h).fin Φ) =
      pairing mat' (bentState B k h).tree Φ := by
    refine pairing_congr mat' _ fun y => ?_
    have hl : (coordList dim _ y).length = (S.output k).length := by
      rw [length_coordList]; simp [bentState, gapWord_nil_gaps]
    have := capsLetters_nilGaps B mat' (S.output k) [] [] (coordList dim _ y) [] hl
    simp only [List.append_nil] at this
    simp only [capsPhi]
    erw [this]
    simp [capsLetters, gapCaps]
  rw [this]
  exact pairing_castExpr_irrel _ _ _ _ _ Φ

/-- The invariant at a reader. -/
theorem bendInv_read {l r : List (Fin n)} {a : Fin n} (b : BentTree S' dual (l ++ [a] ++ r))
    (s : Expr S [] (l ++ [a] ++ r))
    (ih : ∀ Φ, pairing mat' b.tree (capsPhi B mat' b.gaps b.fin Φ) = pairing mat' (embedExpr B s) Φ)
    (Φ : List (Coord dim) → 𝕜) :
    pairing mat' (bentRead b).tree (capsPhi B mat' (bentRead b).gaps (bentRead b).fin Φ) =
      pairing mat' (embedExpr B (Expr.comp s
        (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) Φ := by
  simp only [bentRead]
  rw [pairing_castExpr_cod, pairing_value_congr (value_read_insert mat' _), pairing_castExpr_cod,
    ih]
  exact pairing_value_congr (value_read_insert mat' _).symm Φ

/-- The caps of letters with a final word. -/
theorem capsLetters_fin (G : List (List (Fin n) × Fin n)) (fin : List (Fin n))
    (xs fs : List (Coord dim)) (hx : xs.length = (gapWord dual G []).length) :
    capsLetters B mat' G fin (xs ++ fs) =
      ((capsLetters B mat' G [] xs).1 * (gapCaps B mat' fin fs).1, (capsLetters B mat' G [] xs).2) := by
  have := capsLetters_append B mat' G [] fin xs fs hx
  simp only [List.append_nil] at this
  rw [this]
  simp [capsLetters]

/-- The invariant at a juxtaposition. -/
theorem bendInv_juxtapose {w w' : List (Fin n)} (b : BentTree S' dual w) (b' : BentTree S' dual w')
    (s : Expr S [] w) (s' : Expr S [] w')
    (ih : ∀ Φ, pairing mat' b.tree (capsPhi B mat' b.gaps b.fin Φ) = pairing mat' (embedExpr B s) Φ)
    (ih' : ∀ Φ, pairing mat' b'.tree (capsPhi B mat' b'.gaps b'.fin Φ) =
      pairing mat' (embedExpr B s') Φ)
    (Φ : List (Coord dim) → 𝕜) :
    pairing mat' (bentJuxtapose b b').tree
        (capsPhi B mat' (bentJuxtapose b b').gaps (bentJuxtapose b b').fin Φ) =
      pairing mat' (embedExpr B (Expr.tensor s s')) Φ := by
  simp only [bentJuxtapose]
  rw [pairing_castExpr_cod, pairing_tensor]
  change _ = pairing mat' (Expr.tensor (embedExpr B s) (embedExpr B s')) Φ
  rw [pairing_tensor, ← ih]
  refine pairing_congr mat' _ fun y => ?_
  obtain ⟨y₁, hy₁⟩ := coordList_cast_exists (dim := dim)
    (show gapWord dual b.gaps [] ++ pairsWord dual b.fin = gapWord dual b.gaps b.fin by
      simp [gapWord, pairsWord]) y
  obtain ⟨xs, fs, hxf⟩ := coordList_split (dim := dim) _ _ y₁
  have hx := length_coordList _ xs
  have hf := length_coordList _ fs
  rw [length_pairsWord] at hf
  rw [← hy₁, hxf]
  simp only [capsPhi]
  rw [capsLetters_fin b.gaps b.fin _ _ hx]
  simp only
  rw [← ih', ← pairing_mul_left]
  refine pairing_congr mat' _ fun y' => ?_
  rw [List.append_assoc, capsLetters_append B mat' _ _ _ _ _ hx,
    capsLetters_prefixGap B mat' _ _ _ _ _ hf]
  simp only [capsPhi]
  ring

variable (B mat') in
/-- The output of the caps of letters has one entry per gap. -/
theorem capsLetters_length : ∀ (G : List (List (Fin n) × Fin n)) (xs : List (Coord dim)),
    xs.length = (gapWord dual G []).length → (capsLetters B mat' G [] xs).2.length = G.length
  | [], xs, _ => rfl
  | (ps, x) :: G, xs, h => by
    rw [length_gapWord_cons] at h
    have e : xs = xs.take (2 * ps.length) ++ xs.drop (2 * ps.length) := (List.take_append_drop _ _).symm
    obtain ⟨y, xs', hy⟩ : ∃ y xs', xs.drop (2 * ps.length) = y :: xs' := by
      cases hd : xs.drop (2 * ps.length) with
      | nil => have := congrArg List.length hd; simp at this; omega
      | cons y xs' => exact ⟨y, xs', rfl⟩
    have hl : (xs.take (2 * ps.length)).length = 2 * ps.length := by simp; omega
    have hl' : xs'.length = (gapWord dual G []).length := by
      have := congrArg List.length hy; simp at this; omega
    rw [e, hy]
    simp only [capsLetters, gapCaps_append B mat' ps _ _ hl, List.length_cons]
    rw [capsLetters_length G xs' hl']

/-- The coordinate function is invariant under transport along the input word. -/
theorem mapFn_eqRec {u u' v : List (Fin n)} (h : u = u') (X : Expr S' u v)
    (out inp : List (Coord dim)) : mapFn mat' (h ▸ X : Expr S' u' v) out inp = mapFn mat' X out inp := by
  subst h; rfl

omit [CommRing 𝕜] in
/-- The snake identity in coordinates. -/
theorem snake_alg {R D V Xt : Type} [CommRing R] [Fintype D] [Fintype V] [Fintype Xt]
    [DecidableEq Xt] (C : D → Xt → R) (E : V → Xt → R) (P : D → R) (W : V → R) (i : Xt)
    (hs : ∀ x, ∑ d, P d * C d x = if x = i then 1 else 0) :
    ∑ d, ∑ v, (∑ x, C d x * E v x) * (P d * W v) = ∑ v, E v i * W v := by
  have : ∀ v, ∑ d, (∑ x, C d x * E v x) * (P d * W v) = E v i * W v := by
    intro v
    calc ∑ d, (∑ x, C d x * E v x) * (P d * W v)
        = ∑ x, (∑ d, P d * C d x) * (E v x * W v) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      _ = E v i * W v := by simp [hs]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => this v

variable (B mat') in
/-- The caps of letters split at a gap. -/
theorem capsLetters_split (G₁ : List (List (Fin n) × Fin n)) (ps : List (Fin n)) (x : Fin n)
    (rest : List (List (Fin n) × Fin n)) (fin : List (Fin n)) (xs q : List (Coord dim))
    (α : Coord dim) (ys : List (Coord dim)) (hx : xs.length = (gapWord dual G₁ []).length)
    (hq : q.length = 2 * ps.length) :
    capsLetters B mat' (G₁ ++ (ps, x) :: rest) fin (xs ++ q ++ [α] ++ ys) =
      ((capsLetters B mat' G₁ [] xs).1 *
          ((gapCaps B mat' ps q).1 * (capsLetters B mat' rest fin ys).1),
        (capsLetters B mat' G₁ [] xs).2 ++ α :: (capsLetters B mat' rest fin ys).2) := by
  rw [List.append_assoc, List.append_assoc, capsLetters_append B mat' _ _ _ _ _ hx]
  simp only [capsLetters, List.singleton_append, gapCaps_append B mat' _ _ _ hq]

/-- The invariant at a grown coupon: the snake identity. -/
theorem bendInv_grow (hM : BendMatrices B dim mat mat') {l r : List (Fin n)} {a : Fin n}
    (b : BentTree S' dual (l ++ [a] ++ r)) (s : Expr S [] (l ++ [a] ++ r)) (k : Fin S.coupons)
    (h : S.input k = [a])
    (ih : ∀ Φ, pairing mat' b.tree (capsPhi B mat' b.gaps b.fin Φ) = pairing mat' (embedExpr B s) Φ)
    (Φ : List (Coord dim) → 𝕜) :
    pairing mat' (bentGrow B b k h).tree
        (capsPhi B mat' (bentGrow B b k h).gaps (bentGrow B b k h).fin Φ) =
      pairing mat' (embedExpr B (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l)
        (h ▸ Expr.coupon k : Expr S [a] (S.output k))) (Expr.id r)))) Φ := by
  change _ = pairing mat' (Expr.comp (embedExpr B s) (Expr.tensor (Expr.tensor (Expr.id l)
    (embedExpr B (h ▸ Expr.coupon k : Expr S [a] (S.output k)))) (Expr.id r))) Φ
  rw [pairing_insert, ← ih]
  simp only [bentGrow]
  rw [pairing_castExpr_cod, pairing_value_congr (value_read_insert mat' _), pairing_castExpr_cod,
    pairing_value_congr (value_read_insert mat' _), pairing_castExpr_cod, pairing_insert,
    pairing_castExpr_cod]
  refine pairing_congr mat' _ fun y => ?_
  set sp := gapSplit b.gaps l.length (length_of_letters b.letters) with hsp
  have hs := gapSplit_letters b.letters sp
  set G₁ := b.gaps.take l.length with hG₁
  obtain ⟨y₁, hy₁⟩ := coordList_cast_exists (dim := dim)
    (show gapWord dual G₁ [] ++ (pairsWord dual sp.ps ++ ([a] ++ gapWord dual sp.rest b.fin)) =
        gapWord dual b.gaps b.fin by
      conv_rhs => rw [gapWord_take_drop _ _ l.length]
      rw [sp.eq, gapWord_cons, hs.2.1, hG₁]; simp) y
  obtain ⟨A₁, Y₂, h1⟩ := coordList_split (dim := dim) _ _ y₁
  obtain ⟨A₂, Y₃, h2⟩ := coordList_split (dim := dim) _ _ Y₂
  obtain ⟨X, Bc, h3⟩ := coordList_split (dim := dim) _ _ Y₃
  have hcs : coordList dim _ y = (coordList dim _ A₁ ++ coordList dim _ A₂ ++ [(⟨a, X.1⟩ : Coord dim)]) ++
      coordList dim _ Bc := by
    rw [← hy₁, h1, h2, h3]; simp [coordList]
  have hA₁ := length_coordList _ A₁
  have hA₂ := length_coordList _ A₂
  rw [length_pairsWord] at hA₂
  have hm : (gapWord dual G₁ [] ++ pairsWord dual sp.ps ++ [a]).length =
      (coordList dim _ A₁ ++ coordList dim _ A₂ ++ [(⟨a, X.1⟩ : Coord dim)]).length := by
    simp [hA₁, hA₂, length_pairsWord]
  rw [hcs, hm, List.length_nil, add_zero, List.take_left', List.drop_left', List.take_zero]
  rotate_left; rfl; rfl
  set α : Coord dim := ⟨a, X.1⟩ with hα
  set cA₁ := coordList dim _ A₁
  set cA₂ := coordList dim _ A₂
  set cBc := coordList dim _ Bc
  set A' := attachLetters (sp.ps ++ [a]) (S.output k) sp.rest b.fin with hA'
  -- the caps and letters of the unbent word
  have hGs : b.gaps = G₁ ++ (sp.ps, sp.x) :: sp.rest := by
    rw [hG₁, ← sp.eq, List.take_append_drop]
  have keyR : capsLetters B mat' b.gaps b.fin (cA₁ ++ cA₂ ++ [α] ++ cBc) =
      ((capsLetters B mat' G₁ [] cA₁).1 *
          ((gapCaps B mat' sp.ps cA₂).1 * (capsLetters B mat' sp.rest b.fin cBc).1),
        (capsLetters B mat' G₁ [] cA₁).2 ++ α :: (capsLetters B mat' sp.rest b.fin cBc).2) := by
    have := capsLetters_split B mat' G₁ sp.ps sp.x sp.rest b.fin cA₁ cA₂ α cBc hA₁ hA₂
    rw [← hGs] at this
    exact this
  have hL₁ : (capsLetters B mat' G₁ [] cA₁).2.length = l.length := by
    rw [capsLetters_length B mat' G₁ cA₁ hA₁, ← hs.1, List.length_map]
  -- the caps and letters of the bent word
  have keyL : ∀ (δ : Coord dim) (cv : List (Coord dim)), cv.length = (S.output k).length →
      capsLetters B mat' (G₁ ++ A'.1) A'.2 (cA₁ ++ cA₂ ++ [α] ++ (δ :: cv) ++ cBc) =
        ((capsLetters B mat' G₁ [] cA₁).1 * ((gapCaps B mat' sp.ps cA₂).1 * (capFn B mat' a [α, δ] * 1)
            * (capsLetters B mat' sp.rest b.fin cBc).1),
          (capsLetters B mat' G₁ [] cA₁).2 ++ (cv ++ (capsLetters B mat' sp.rest b.fin cBc).2)) := by
    intro δ cv hcv
    have e : cA₁ ++ cA₂ ++ [α] ++ (δ :: cv) ++ cBc = cA₁ ++ ((cA₂ ++ [α, δ]) ++ cv ++ cBc) := by
      simp
    rw [e, capsLetters_append B mat' _ _ _ _ _ hA₁, hA',
      capsLetters_attach B mat' _ _ _ _ _ _ _ (by simp [hA₂]; ring) hcv,
      (gapCaps_pairs_append B mat' sp.ps [a] cA₂ [α, δ] hA₂).1]
    simp [gapCaps]
  -- the right side
  have t1 : ((capsLetters B mat' G₁ [] cA₁).2 ++ α :: (capsLetters B mat' sp.rest b.fin cBc).2).drop
      l.length = α :: (capsLetters B mat' sp.rest b.fin cBc).2 := by
    exact List.drop_left' hL₁
  have t2 : ((capsLetters B mat' G₁ [] cA₁).2 ++ α :: (capsLetters B mat' sp.rest b.fin cBc).2).take
      l.length = (capsLetters B mat' G₁ [] cA₁).2 := by
    exact List.take_left' hL₁
  have t3 : ((capsLetters B mat' G₁ [] cA₁).2 ++ α :: (capsLetters B mat' sp.rest b.fin cBc).2).drop
      (l.length + 1) = (capsLetters B mat' sp.rest b.fin cBc).2 := by
    rw [show l.length + 1 = (capsLetters B mat' G₁ [] cA₁).2.length + 1 by rw [hL₁]]
    simp
  -- the left side
  have hsum : ∀ F : List (Coord dim) → 𝕜,
      (∑ d : WordIdx dim (S'.output (B.bent k a h)), F (coordList dim _ d)) =
        ∑ d₀ : Fin (dim (dual a)), ∑ v : WordIdx dim (S.output k),
          F (⟨dual a, d₀⟩ :: coordList dim _ v) := by
    intro F
    rw [sum_coordList_cast (B.bent_output k a h)]
    exact sum_wordIdx_cons (dual a) (S.output k) _
  rw [hsum (fun cs => mapFn mat' (B.bent_input k a h ▸ Expr.coupon (B.bent k a h) :
      Expr S' [] (S'.output (B.bent k a h))) cs [] *
    capsPhi B mat' (G₁ ++ A'.1) A'.2 Φ (cA₁ ++ cA₂ ++ [α] ++ cs ++ cBc))]
  simp only [capsPhi, keyR, List.length_singleton, t1, t2, t3, List.take_succ_cons, List.take_zero]
  have hk : ∀ (d₀ : Fin (dim (dual a))) (v : WordIdx dim (S.output k)),
      mapFn mat' (B.bent_input k a h ▸ Expr.coupon (B.bent k a h) :
          Expr S' [] (S'.output (B.bent k a h))) (⟨dual a, d₀⟩ :: coordList dim _ v) [] =
        ∑ x : Fin (dim a), Expr.value dim mat' (cupE B a) (d₀, x, ()) () *
          Expr.value dim mat' (embedExpr B (h ▸ Expr.coupon k : Expr S [a] (S.output k))) v (x, ()) := by
    intro d₀ v
    rw [mapFn_eqRec, ← mapFn_castExpr (B.bent_input k a h) (B.bent_output k a h)]
    have e1 := mapFn_coordList mat' (castExpr (B.bent_input k a h) (B.bent_output k a h)
      (Expr.coupon (B.bent k a h)) : Expr S' [] ([dual a] ++ S.output k))
      ((d₀, v) : WordIdx dim ([dual a] ++ S.output k)) ()
    exact e1.trans (hM.bent k a h d₀ v)
  have hcap : ∀ d₀ : Fin (dim (dual a)),
      capFn B mat' a [α, ⟨dual a, d₀⟩] = Expr.value dim mat' (capE B a) () (X.1, d₀, ()) :=
    fun d₀ => mapFn_coordList mat' (capE B a) () (X.1, d₀, ())
  have hE : ∀ v : WordIdx dim (S.output k),
      mapFn mat' (embedExpr B (h ▸ Expr.coupon k : Expr S [a] (S.output k))) (coordList dim _ v) [α] =
        Expr.value dim mat' (embedExpr B (h ▸ Expr.coupon k : Expr S [a] (S.output k))) v (X.1, ()) :=
    fun v => mapFn_coordList mat' (embedExpr B (h ▸ Expr.coupon k : Expr S [a] (S.output k))) v
      ((X.1, ()) : WordIdx dim [a])
  simp only [hk, keyL _ _ (length_coordList _ _), hcap, hE]
  have := snake_alg (fun d x => Expr.value dim mat' (cupE B a) (d, x, ()) ())
    (fun v x => Expr.value dim mat' (embedExpr B (h ▸ Expr.coupon k : Expr S [a] (S.output k))) v (x, ()))
    (fun d => Expr.value dim mat' (capE B a) () (X.1, d, ()))
    (fun v => (capsLetters B mat' G₁ [] cA₁).1 * (gapCaps B mat' sp.ps cA₂).1 *
      (capsLetters B mat' sp.rest b.fin cBc).1 *
        Φ ((capsLetters B mat' G₁ [] cA₁).2 ++ (coordList dim _ v ++ (capsLetters B mat' sp.rest b.fin cBc).2)))
    X.1 (hM.snake a X.1)
  calc _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ => by ring
    _ = _ := this
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show (capsLetters B mat' G₁ [] cA₁).2 ++ coordList dim _ v ++
          (capsLetters B mat' sp.rest b.fin cBc).2 = (capsLetters B mat' G₁ [] cA₁).2 ++
          (coordList dim _ v ++ (capsLetters B mat' sp.rest b.fin cBc).2) from List.append_assoc _ _ _]
      ring

/-- **The invariant of the bending**: pairing the bent tree state with the caps of its pairs and
a function of its letters is pairing the tree state with that function. -/
theorem bend_pairing (hM : BendMatrices B dim mat mat') : ∀ {w : List (Fin n)} (y : TreeSyn S w)
    (Φ : List (Coord dim) → 𝕜),
    pairing mat' (y.bend B).tree (capsPhi B mat' (y.bend B).gaps (y.bend B).fin Φ) =
      pairing mat' (embedExpr B y.toExpr) Φ
  | _, .state k h, Φ => bendInv_state k h Φ
  | _, .grow s k h, Φ => bendInv_grow hM (s.bend B) s.toExpr k h (bend_pairing hM s) Φ
  | _, .read s, Φ => bendInv_read (s.bend B) s.toExpr (bend_pairing hM s) Φ
  | _, .juxtapose s s', Φ =>
      bendInv_juxtapose (s.bend B) (s'.bend B) s.toExpr s'.toExpr (bend_pairing hM s)
        (bend_pairing hM s') Φ

/-- Embedding keeps values. -/
theorem value_embedExpr (hM : BendMatrices B dim mat mat') :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      Expr.value dim mat' (embedExpr B e) = Expr.value dim mat e
  | _, _, .coupon k => hM.emb k
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
    simp only [embedExpr, Expr.value, value_embedExpr hM f, value_embedExpr hM g]
  | _, _, .tensor f g => by
    simp only [embedExpr, Expr.value, value_embedExpr hM f, value_embedExpr hM g]

/-- **Bending keeps the value** (Section 15). -/
theorem bendValue : BendValue B dim mat mat' := by
  intro hM w y c
  ext ⟨⟩ ⟨⟩
  unfold bentRecord
  rw [value_comp_closed]
  have e : ∀ z : WordIdx dim (gapWord dual (y.bend B).gaps (y.bend B).fin),
      mapFn mat' (castExpr (by simp) rfl
        (pairCaps B [] (y.bend B).gaps (y.bend B).fin
          (castExpr (by simp [(y.bend B).letters]) rfl (embedExpr B c))) :
            Expr S' (gapWord dual (y.bend B).gaps (y.bend B).fin) []) [] (coordList dim _ z) =
        capsPhi B mat' (y.bend B).gaps (y.bend B).fin (mapFn mat' (embedExpr B c) [])
          (coordList dim _ z) := by
    intro z
    rw [mapFn_castDom]
    have := mapFn_pairCaps B mat' [] (y.bend B).gaps (y.bend B).fin
      (castExpr (by simp [(y.bend B).letters]) rfl (embedExpr B c)) () z
    simp only [coordList, List.nil_append, mapFn_castDom] at this
    exact this
  rw [pairing_congr mat' _ e, bend_pairing hM, ← value_comp_closed]
  change (Expr.value dim mat' (embedExpr B c) * Expr.value dim mat' (embedExpr B y.toExpr)) () () =
    (Expr.value dim mat c * Expr.value dim mat y.toExpr) () ()
  rw [value_embedExpr hM, value_embedExpr hM]

end SymPlGH.Evaluation.Odd.Record.Bend

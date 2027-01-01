module

public import SymPlGH.Evaluation.Odd.Record.Tokens
public import SymPlGH.Problem.BlackFace.BlackFaceIsolatedMarks

/-!
# The copying calculus of one side, and the trunk of a vertex

For the expansion of Lemma 15.7 at every instance (the reduction to admitted instances), the
expression of a component without an edge is the trunk of its vertex: the copying tensor of
its side with no edge leg, closed by the weights of its list. This file gives the finite set of
tensors of one side and the trunk as a closed plane expression over it.

The side signature has one letter, of the dimension `d` of the side, and the coupons
* `k < m`: the diagonal map multiplying by the `k`-th weight of the side (a weight closing one
  leg of a copying tensor);
* `m`: the all-ones state (the copying tensor with one leg);
* `m + 1`: the sum (the copying tensor with one leg, read as a map to the scalars).

The trunk of a list `ks` of weights is the all-ones state, then the weights one after the
other, then the sum; its value is `∑_x ∏_k f_k(x)`, the value of a vertex with that list and no
edge, and its token word is printed letter by letter from the list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators

section Casts

variable {n : ℕ} {S : CouponSignature n}

/-- Change the boundary words of an expression along equalities. -/
def Expr.castW {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    Expr S u' v' :=
  hu ▸ hv ▸ e

/-- Reindex the coordinates of a word along an equality of words. -/
def wordCast (dim : Fin n → ℕ) {w w' : List (Fin n)} (h : w = w') :
    WordIdx dim w' → WordIdx dim w :=
  fun i => cast (congrArg (WordIdx dim) h.symm) i

theorem Expr.value_castW {K : Type} [CommRing K] (dim : Fin n → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)
    {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v) :
    Expr.value dim mat (Expr.castW hu hv e) =
      Matrix.of fun i j => Expr.value dim mat e (wordCast dim hv i) (wordCast dim hu j) := by
  subst hu; subst hv; rfl

theorem Expr.tokens_castW {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : Expr S u v) : (Expr.castW hu hv e).tokens = e.tokens := by
  subst hu; subst hv; rfl

/-- The coordinates of a word, as a list of numbers. -/
def wordIdxCoords (dim : Fin n → ℕ) : ∀ {w : List (Fin n)}, WordIdx dim w → List ℕ
  | [], _ => []
  | _ :: _, i => i.1.val :: wordIdxCoords dim i.2

theorem wordIdxCoords_wordCast (dim : Fin n → ℕ) {w w' : List (Fin n)} (h : w = w')
    (i : WordIdx dim w') : wordIdxCoords dim (wordCast dim h i) = wordIdxCoords dim i := by
  subst h; rfl

end Casts

section Side

variable {K : Type} [CommRing K] {d : ℕ}

/-- The side signature with `m` weights: one letter; coupons `k < m` (multiply by a weight),
`m` (the all-ones state), `m + 1` (the sum). -/
def sideSignature (m : ℕ) : CouponSignature 1 where
  coupons := m + 2
  input k := if k.val < m then [0] else if k.val = m then [] else [0]
  output k := if k.val < m then [0] else if k.val = m then [0] else []

/-- The dimension of the one letter of a side. -/
abbrev sideDim (d : ℕ) : Fin 1 → ℕ := fun _ => d

/-- The entries of the coupons of a side, read on coordinate lists. -/
def sideEntry (fields : List (Fin d → K)) (k : ℕ) (out inp : List ℕ) : K :=
  if hk : k < fields.length then
    match out, inp with
    | [x], [y] => if hx : x < d then (if x = y then fields.get ⟨k, hk⟩ ⟨x, hx⟩ else 0) else 0
    | _, _ => 0
  else if k = fields.length then
    match out, inp with
    | [_], [] => 1
    | _, _ => 0
  else
    match out, inp with
    | [], [_] => 1
    | _, _ => 0

/-- The matrices of the coupons of a side with the weights `fields`. -/
def sideMat (fields : List (Fin d → K)) (k : Fin (sideSignature fields.length).coupons) :
    Matrix (WordIdx (sideDim d) ((sideSignature fields.length).output k))
      (WordIdx (sideDim d) ((sideSignature fields.length).input k)) K :=
  fun i j => sideEntry fields k.val (wordIdxCoords (sideDim d) i) (wordIdxCoords (sideDim d) j)

variable (fields : List (Fin d → K))

/-- Multiplication by the `k`-th weight. -/
def sideDiag (k : Fin fields.length) : Expr (sideSignature fields.length) [0] [0] :=
  Expr.castW (by simp [sideSignature, k.isLt]) (by simp [sideSignature, k.isLt])
    (Expr.coupon (S := sideSignature fields.length) ⟨k.val, by
      change k.val < fields.length + 2; omega⟩)

/-- The all-ones state. -/
def sideOne : Expr (sideSignature fields.length) [] [0] :=
  Expr.castW (by simp [sideSignature]) (by simp [sideSignature])
    (Expr.coupon (S := sideSignature fields.length) ⟨fields.length, by
      change fields.length < fields.length + 2; omega⟩)

/-- The sum. -/
def sideSum : Expr (sideSignature fields.length) [0] [] :=
  Expr.castW (by simp [sideSignature]) (by simp [sideSignature])
    (Expr.coupon (S := sideSignature fields.length) ⟨fields.length + 1, by
      change fields.length + 1 < fields.length + 2; omega⟩)

/-- The state after the weights of a list, starting from `acc`. -/
def sideState (acc : Expr (sideSignature fields.length) [] [0]) :
    List (Fin fields.length) → Expr (sideSignature fields.length) [] [0]
  | [] => acc
  | k :: ks => sideState (Expr.comp acc (sideDiag fields k)) ks

/-- **The trunk of a vertex** with the list of weights `ks` and no edge: the all-ones state,
the weights, and the sum. -/
def sideTrunk (ks : List (Fin fields.length)) : Expr (sideSignature fields.length) [] [] :=
  Expr.comp (sideState fields (sideOne fields) ks) (sideSum fields)

/-- The value of a closed expression of a side. -/
def sideValue (e : Expr (sideSignature fields.length) [] []) : K :=
  Expr.value (sideDim d) (sideMat fields) e () ()

theorem value_sideDiag (k : Fin fields.length) (x y : Fin d) :
    Expr.value (sideDim d) (sideMat fields) (sideDiag fields k) (x, ()) (y, ()) =
      if x = y then fields.get k x else 0 := by
  rw [sideDiag, Expr.value_castW]
  simp only [Matrix.of_apply, Expr.value, sideMat, wordIdxCoords_wordCast, wordIdxCoords]
  simp only [sideEntry, dif_pos k.isLt, dif_pos x.isLt, Fin.val_inj]

theorem value_sideOne (x : Fin d) :
    Expr.value (sideDim d) (sideMat fields) (sideOne fields) (x, ()) () = 1 := by
  rw [sideOne, Expr.value_castW]
  simp only [Matrix.of_apply, Expr.value, sideMat, wordIdxCoords_wordCast, wordIdxCoords]
  simp [sideEntry]

theorem value_sideSum (x : Fin d) :
    Expr.value (sideDim d) (sideMat fields) (sideSum fields) () (x, ()) = 1 := by
  rw [sideSum, Expr.value_castW]
  simp only [Matrix.of_apply, Expr.value, sideMat, wordIdxCoords_wordCast, wordIdxCoords]
  simp [sideEntry]

theorem value_sideState (acc : Expr (sideSignature fields.length) [] [0])
    (ks : List (Fin fields.length)) (x : Fin d) :
    Expr.value (sideDim d) (sideMat fields) (sideState fields acc ks) (x, ()) () =
      Expr.value (sideDim d) (sideMat fields) acc (x, ()) () *
        (ks.map (fun k => fields.get k x)).prod := by
  induction ks generalizing acc with
  | nil => simp [sideState]
  | cons k ks ih =>
    rw [sideState, ih]
    have step : Expr.value (sideDim d) (sideMat fields) (Expr.comp acc (sideDiag fields k)) (x, ()) () =
        fields.get k x * Expr.value (sideDim d) (sideMat fields) acc (x, ()) () := by
      change (Expr.value (sideDim d) (sideMat fields) (sideDiag fields k) *
        Expr.value (sideDim d) (sideMat fields) acc) (x, ()) () = _
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (x, ())]
      · rw [value_sideDiag, if_pos rfl]
      · rintro ⟨y, u⟩ _ ne
        have hy : x ≠ y := fun h => ne (by subst h; rfl)
        rw [value_sideDiag, if_neg hy, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [step, List.map_cons, List.prod_cons]
    ring

/-- **The value of the trunk** is the value of a vertex with that list and no edge. -/
theorem sideValue_trunk (ks : List (Fin fields.length)) :
    sideValue fields (sideTrunk fields ks) = ∑ x : Fin d, (ks.map (fun k => fields.get k x)).prod := by
  change (Expr.value (sideDim d) (sideMat fields) (sideSum fields) *
    Expr.value (sideDim d) (sideMat fields) (sideState fields (sideOne fields) ks)) () () = _
  rw [Matrix.mul_apply]
  change ∑ j : Fin d × Unit, _ = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_unique, show (default : Unit) = () from rfl]
  rw [value_sideSum, value_sideState, value_sideOne]
  ring

omit [CommRing K] in
/-- The token word of the state after a list of weights. -/
theorem tokens_sideState (acc : Expr (sideSignature fields.length) [] [0])
    (ks : List (Fin fields.length)) :
    (sideState fields acc ks).tokens =
      acc.tokens ++ (ks.map (fun k => [((0 : ℕ), [k.val]), ((3 : ℕ), ([] : List ℕ))])).flatten := by
  induction ks generalizing acc with
  | nil => simp [sideState]
  | cons k ks ih =>
    rw [sideState, ih]
    simp [Expr.tokens, sideDiag, Expr.tokens_castW]

omit [CommRing K] in
/-- **The token word of the trunk**, letter by letter from the list. -/
theorem tokens_sideTrunk (ks : List (Fin fields.length)) :
    (sideTrunk fields ks).tokens =
      [((0 : ℕ), [fields.length])] ++
        (ks.map (fun k => [((0 : ℕ), [k.val]), ((3 : ℕ), ([] : List ℕ))])).flatten ++
        [((0 : ℕ), [fields.length + 1]), ((3 : ℕ), ([] : List ℕ))] := by
  simp [sideTrunk, Expr.tokens, tokens_sideState, sideOne, sideSum, Expr.tokens_castW]

end Side

end SymPlGH.Evaluation.Odd.Record

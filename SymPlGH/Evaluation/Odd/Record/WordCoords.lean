module

public import SymPlGH.Evaluation.Odd.Record.Expression
public import SymPlGH.Evaluation.Odd.Fine.FrontPassage

/-!
# Coordinates of a word as a list, and the values of insertions

Lemma 13.25 (the value of a plane expression as the composite of its coupons),
Lemma 15.23 (a tree state followed by caps).

A coordinate of a word `w` (`WordIdx dim w`) is read as the list of its letters with their
indices (`coordList`); `decodeWord` reads a list back. Sums over the coordinates of a word of a
function of the list do not see how the word is bracketed (`sum_coordList_append`,
`sum_coordList_cast`). The value of a state followed by an insertion at a gap is a sum over the
input of the inserted map (`value_insert_apply`); a state, a reader and a cap inserted at a gap
are the special cases.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} (dim : Fin n → ℕ)

/-- A letter with an index of its coordinate space. -/
abbrev Coord := Σ a : Fin n, Fin (dim a)

/-- **The coordinate of a word as a list** of letters with their indices. -/
def coordList : ∀ w : List (Fin n), WordIdx dim w → List (Coord dim)
  | [], _ => []
  | a :: w, y => ⟨a, y.1⟩ :: coordList w y.2

/-- **A list read as a coordinate of a word**, `none` if its letters are not those of the word. -/
def decodeWord : ∀ w : List (Fin n), List (Coord dim) → Option (WordIdx dim w)
  | [], [] => some ()
  | a :: w, c :: cs => if h : c.1 = a then (decodeWord w cs).map fun z => (h ▸ c.2, z) else none
  | _, _ => none

variable {dim}

/-- Decoding the coordinate list of an index recovers it. -/
theorem decodeWord_coordList : ∀ (w : List (Fin n)) (y : WordIdx dim w),
    decodeWord dim w (coordList dim w y) = some y
  | [], () => rfl
  | a :: w, y => by
    simp [coordList, decodeWord, decodeWord_coordList w y.2]

/-- The coordinate list is injective. -/
theorem coordList_injective (w : List (Fin n)) : Function.Injective (coordList dim w) := by
  intro y y' h
  have := congrArg (decodeWord dim w) h
  rwa [decodeWord_coordList, decodeWord_coordList, Option.some.injEq] at this

/-- The coordinate list has the length of the word. -/
theorem length_coordList : ∀ (w : List (Fin n)) (y : WordIdx dim w), (coordList dim w y).length = w.length
  | [], _ => rfl
  | a :: w, y => by simp [coordList, length_coordList w]

/-- The coordinate list of a split index is the concatenation of the coordinate lists of its parts.
-/
theorem coordList_append : ∀ (u v : List (Fin n)) (y : WordIdx dim (u ++ v)),
    coordList dim (u ++ v) y =
      coordList dim u (appendEquiv dim u v y).1 ++ coordList dim v (appendEquiv dim u v y).2
  | [], v, y => rfl
  | a :: u, v, y => by
    change coordList dim (a :: (u ++ v)) y = _
    simp only [coordList, List.cons_append, coordList_append u v]
    rfl

/-- Sums of functions of the coordinate list do not see a rewriting of the word. -/
theorem sum_coordList_cast {M : Type} [AddCommMonoid M] {w w' : List (Fin n)} (h : w = w')
    (Φ : List (Coord dim) → M) :
    ∑ y : WordIdx dim w, Φ (coordList dim w y) = ∑ y : WordIdx dim w', Φ (coordList dim w' y) := by
  subst h; rfl

variable {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- The value of a map inserted at a gap after a state. -/
theorem value_insert_apply {l u v r : List (Fin n)} (t : Expr S [] (l ++ u ++ r)) (g : Expr S u v)
    (y : WordIdx dim (l ++ v ++ r)) :
    Expr.value dim mat (Expr.comp t (Expr.tensor (Expr.tensor (Expr.id l) g) (Expr.id r))) y () =
      ∑ z : WordIdx dim u,
        Expr.value dim mat g (appendEquiv dim l v (appendEquiv dim (l ++ v) r y).1).2 z *
          Expr.value dim mat t ((appendEquiv dim (l ++ u) r).symm
            ((appendEquiv dim l u).symm ((appendEquiv dim l v (appendEquiv dim (l ++ v) r y).1).1, z),
              (appendEquiv dim (l ++ v) r y).2)) () := by
  change (Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) g) (Expr.id r)) *
    Expr.value dim mat t) y () = _
  rw [Matrix.mul_apply, ← (appendEquiv dim (l ++ u) r).symm.sum_comp, Fintype.sum_prod_type,
    ← (appendEquiv dim l u).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.apply_symm_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Fintype.sum_eq_single (appendEquiv dim l v (appendEquiv dim (l ++ v) r y).1).1
    (fun x hx => by simp [Ne.symm hx])]
  simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ, mul_one]

/-- The coordinate list of a triple split index is the concatenation of three coordinate lists. -/
theorem coordList_symm3 (l u r : List (Fin n)) (a : WordIdx dim l) (b : WordIdx dim u)
    (c : WordIdx dim r) :
    coordList dim (l ++ u ++ r) ((appendEquiv dim (l ++ u) r).symm ((appendEquiv dim l u).symm (a, b), c)) =
      coordList dim l a ++ coordList dim u b ++ coordList dim r c := by
  rw [coordList_append, Equiv.apply_symm_apply, coordList_append, Equiv.apply_symm_apply]

/-- A triple sum can be reversed. -/
alias sum_rev3 := SymPlGH.Evaluation.Odd.Fine.sum_reverse₃

/-- **The pairing of a state with a function of coordinate lists**:
`∑_y t(y) Φ(coordinates of y)`. -/
def pairing {w : List (Fin n)} (t : Expr S [] w) (Φ : List (Coord dim) → 𝕜) : 𝕜 :=
  ∑ y : WordIdx dim w, Expr.value dim mat t y () * Φ (coordList dim w y)

/-- The pairing depends only on the values at coordinate lists. -/
theorem pairing_congr {w : List (Fin n)} (t : Expr S [] w) {Φ Ψ : List (Coord dim) → 𝕜}
    (h : ∀ y : WordIdx dim w, Φ (coordList dim w y) = Ψ (coordList dim w y)) :
    pairing mat t Φ = pairing mat t Ψ := by
  simp only [pairing, h]

/-- The entries of a map as a function of the coordinate lists of its output and input, zero off
the coordinates. -/
def mapFn {u v : List (Fin n)} (g : Expr S u v) (out inp : List (Coord dim)) : 𝕜 :=
  match decodeWord dim v out, decodeWord dim u inp with
  | some b, some z => Expr.value dim mat g b z
  | _, _ => 0

/-- The mapped function at coordinate lists is the value of the expression. -/
theorem mapFn_coordList {u v : List (Fin n)} (g : Expr S u v) (b : WordIdx dim v)
    (z : WordIdx dim u) :
    mapFn mat g (coordList dim v b) (coordList dim u z) = Expr.value dim mat g b z := by
  simp [mapFn, decodeWord_coordList]

/-- **A map inserted at a gap after a state**, in the pairing. -/
theorem pairing_insert {l u v r : List (Fin n)} (t : Expr S [] (l ++ u ++ r)) (g : Expr S u v)
    (Φ : List (Coord dim) → 𝕜) :
    pairing mat (Expr.comp t (Expr.tensor (Expr.tensor (Expr.id l) g) (Expr.id r))) Φ =
      pairing mat t (fun cs => ∑ b : WordIdx dim v,
        mapFn mat g (coordList dim v b) ((cs.drop l.length).take u.length) *
          Φ (cs.take l.length ++ coordList dim v b ++ cs.drop (l.length + u.length))) := by
  unfold pairing
  rw [← (appendEquiv dim (l ++ v) r).symm.sum_comp, Fintype.sum_prod_type,
    ← (appendEquiv dim l v).symm.sum_comp, Fintype.sum_prod_type]
  rw [← (appendEquiv dim (l ++ u) r).symm.sum_comp, Fintype.sum_prod_type,
    ← (appendEquiv dim l u).symm.sum_comp, Fintype.sum_prod_type]
  simp only [value_insert_apply, Equiv.apply_symm_apply, coordList_symm3]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hl := length_coordList l a
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_rev3]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun b _ => ?_
  have hz := length_coordList u z
  have e1 : ((coordList dim l a ++ coordList dim u z ++ coordList dim r c).drop l.length).take
      u.length = coordList dim u z := by
    simp [List.append_assoc, hl, hz]
  have e2 : (coordList dim l a ++ coordList dim u z ++ coordList dim r c).take l.length =
      coordList dim l a := by
    simp [List.append_assoc, hl]
  have e3 : (coordList dim l a ++ coordList dim u z ++ coordList dim r c).drop
      (l.length + u.length) = coordList dim r c := by
    simp [List.drop_append, hl, hz]
  rw [e1, e2, e3, mapFn_coordList]
  ring

/-- A reader at a gap does not change the value. -/
theorem value_read_insert {l r : List (Fin n)} {a : Fin n} (t : Expr S [] (l ++ [a] ++ r)) :
    Expr.value dim mat (Expr.comp t (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) =
      Expr.value dim mat t := by
  have h1 : Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) = 1 := by
    simp only [Expr.value, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  change Expr.value dim mat (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) *
    Expr.value dim mat t = _
  rw [h1, Matrix.one_mul]

/-- **A juxtaposition of two states**, in the pairing. -/
theorem pairing_tensor {w w' : List (Fin n)} (t : Expr S [] w) (t' : Expr S [] w')
    (Φ : List (Coord dim) → 𝕜) :
    pairing mat (Expr.tensor t t') Φ =
      pairing mat t (fun cs => pairing mat t' (fun cs' => Φ (cs ++ cs'))) := by
  unfold pairing
  rw [← (appendEquiv dim w w').symm.sum_comp, Fintype.sum_prod_type]
  simp only [Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, coordList_append,
    Equiv.apply_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- **The value of a closed composite** is the pairing of the state with the entries of the
costate. -/
theorem value_comp_closed {w : List (Fin n)} (t : Expr S [] w) (c : Expr S w []) :
    Expr.value dim mat (Expr.comp t c) () () = pairing mat t (mapFn mat c []) := by
  simp only [Expr.value, Matrix.mul_apply, pairing]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : mapFn mat c [] (coordList dim w y) = Expr.value dim mat c () y := by
    rw [show ([] : List (Coord dim)) = coordList dim [] () from rfl, mapFn_coordList]
  rw [this, mul_comm]

end SymPlGH.Evaluation.Odd.Record

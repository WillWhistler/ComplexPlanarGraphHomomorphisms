module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtRange

/-!
# Words of objects in any universe, and words read through the letters of a generating wire

The bookkeeping for signed coordinates read through the generation isometries (the proof of Lemma 15.72, *the
calculus of the lifts*):

* `bigWord X W`: the product of the coordinate types `X B` of the letters of a word `W` (letters in any universe);
  `bigAppend`: `bigWord X (W ++ W') ≃ bigWord X W × bigWord X W'`;
* `flatW t W`: the word of the generating wire through which a word `W` is read, letter by letter; `flatW_appendW`;
* `rx`: a matrix between the coordinates of two words, read on equal words;
* `appendEquiv_assoc`, `appendEquiv_cast_right`: the splittings of the coordinates of words of the generating wire
  are associative and compatible with equal words.

Paper: the proof of Lemma 15.72 (*the calculus of the lifts*).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open Matrix SymPlGH.Decision.Spaces.Pair

universe u

/-! ### Words in any universe -/

section Big

variable {Λ : Type u} (X : Λ → Type)

/-- **The coordinates of a word**: a point of every letter. -/
def bigWord : List Λ → Type
  | [] => Unit
  | B :: W => X B × bigWord W

variable {X} [∀ B, Fintype (X B)] [∀ B, DecidableEq (X B)]

instance bigWord.instFintype : ∀ W : List Λ, Fintype (bigWord X W)
  | [] => inferInstanceAs (Fintype Unit)
  | B :: W => letI := bigWord.instFintype W; inferInstanceAs (Fintype (X B × bigWord X W))

instance bigWord.instDecEq : ∀ W : List Λ, DecidableEq (bigWord X W)
  | [] => inferInstanceAs (DecidableEq Unit)
  | B :: W => letI := bigWord.instDecEq W; inferInstanceAs (DecidableEq (X B × bigWord X W))

variable (X)

/-- The coordinates of a joined word, split. -/
def bigAppend : ∀ W W' : List Λ, bigWord X (W ++ W') ≃ bigWord X W × bigWord X W'
  | [], _ => (Equiv.punitProd _).symm
  | _ :: W, W' => (Equiv.prodCongr (Equiv.refl _) (bigAppend W W')).trans (Equiv.prodAssoc _ _ _).symm

end Big

/-! ### Words read through the generating wire -/

section Flat

variable {Λ : Type u} {κ : Type} (t : Λ → List κ)

/-- **The word of the generating wire through which a word is read**, letter by letter. -/
def flatW : List Λ → List κ
  | [] => []
  | B :: W => t B ++ flatW W

theorem flatW_appendW : ∀ W W' : List Λ, flatW t (W ++ W') = flatW t W ++ flatW t W'
  | [], _ => rfl
  | B :: W, W' => by
    show t B ++ flatW t (W ++ W') = (t B ++ flatW t W) ++ flatW t W'
    rw [flatW_appendW W W', List.append_assoc]

end Flat

/-! ### The splittings of the coordinates of words of a calculus -/

section Split

variable {κ : Type} {S : κ → Type} [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] (K : WordCoordinates S)

/-- **The splittings are compatible with equal words** on the right. -/
theorem appendEquiv_cast_right (u : List κ) {v v' : List κ} (h : v = v') (x : K.W (u ++ v)) :
    K.appendEquiv u v' (Equiv.cast (congrArg (fun w => K.W (u ++ w)) h) x) =
      ((K.appendEquiv u v x).1, Equiv.cast (congrArg K.W h) (K.appendEquiv u v x).2) := by
  subst h
  rfl

/-- The coordinates of words that are the products of the coordinates of their letters. -/
abbrev reflCoords (S : κ → Type) [∀ a, Fintype (S a)] [∀ a, DecidableEq (S a)] : WordCoordinates S where
  W := SymPlGH.Evaluation.Odd.Codes.wordOf S
  nil := Equiv.refl _
  cons _ _ := Equiv.refl _

theorem reflCoords_cons_cast (a : κ) {l l' : List κ} (h : l = l')
    (y : SymPlGH.Evaluation.Odd.Codes.wordOf S (a :: l)) :
    Equiv.cast (congrArg (SymPlGH.Evaluation.Odd.Codes.wordOf S) (congrArg (a :: ·) h)) y =
      (y.1, Equiv.cast (congrArg (SymPlGH.Evaluation.Odd.Codes.wordOf S) h) y.2) := by
  subst h; rfl

theorem reflCoords_app_cons (a : κ) (u v : List κ) (x : SymPlGH.Evaluation.Odd.Codes.wordOf S (a :: (u ++ v))) :
    (reflCoords S).appendEquiv (a :: u) v x =
      ((x.1, ((reflCoords S).appendEquiv u v x.2).1), ((reflCoords S).appendEquiv u v x.2).2) := rfl

theorem reflCoords_app_symm_cons (a : κ) (u v : List κ) (y : S a) (y' : SymPlGH.Evaluation.Odd.Codes.wordOf S u)
    (z : SymPlGH.Evaluation.Odd.Codes.wordOf S v) :
    ((reflCoords S).appendEquiv (a :: u) v).symm ((y, y'), z) = (y, ((reflCoords S).appendEquiv u v).symm (y', z)) := by
  apply (Equiv.symm_apply_eq _).mpr
  have h := ((reflCoords S).appendEquiv u v).apply_symm_apply (y', z)
  exact (congrArg (fun p : SymPlGH.Evaluation.Odd.Codes.wordOf S u × SymPlGH.Evaluation.Odd.Codes.wordOf S v =>
    (((y, p.1) : S a × SymPlGH.Evaluation.Odd.Codes.wordOf S u), p.2)) h).symm

/-- **The splittings are associative.** -/
theorem appendEquiv_assoc : ∀ (u v w : List κ) (x : SymPlGH.Evaluation.Odd.Codes.wordOf S (u ++ (v ++ w))),
    (reflCoords S).appendEquiv (u ++ v) w
        (Equiv.cast (congrArg (SymPlGH.Evaluation.Odd.Codes.wordOf S) (List.append_assoc u v w).symm) x) =
      (((reflCoords S).appendEquiv u v).symm (((reflCoords S).appendEquiv u (v ++ w) x).1,
        ((reflCoords S).appendEquiv v w ((reflCoords S).appendEquiv u (v ++ w) x).2).1),
        ((reflCoords S).appendEquiv v w ((reflCoords S).appendEquiv u (v ++ w) x).2).2)
  | [], v, w, x => rfl
  | a :: u, v, w, x => by
    have ih := appendEquiv_assoc u v w x.2
    have e := reflCoords_cons_cast (S := S) a (List.append_assoc u v w).symm x
    rw [show (Equiv.cast (congrArg (SymPlGH.Evaluation.Odd.Codes.wordOf S) (List.append_assoc (a :: u) v w).symm) x) =
      Equiv.cast (congrArg (SymPlGH.Evaluation.Odd.Codes.wordOf S) (congrArg (a :: ·) (List.append_assoc u v w).symm))
        x from rfl, e]
    erw [reflCoords_app_cons a (u ++ v) w]
    rw [ih]
    erw [reflCoords_app_cons a u (v ++ w), reflCoords_app_symm_cons]
    rfl

end Split

/-! ### Matrices read on equal words -/

section Rx

variable {D : NumberedCalculus.Data}

/-- A matrix between the spaces of two words, read on equal words. -/
def rx {u u' v v' : List D.ι} (hu : u = u') (hv : v = v')
    (x : Matrix (NumberedCalculus.wordSpace D v) (NumberedCalculus.wordSpace D u) ℂ) :
    Matrix (NumberedCalculus.wordSpace D v') (NumberedCalculus.wordSpace D u') ℂ := by
  subst hu; subst hv; exact x

@[simp] theorem rx_rfl {u v : List D.ι}
    (x : Matrix (NumberedCalculus.wordSpace D v) (NumberedCalculus.wordSpace D u) ℂ) : rx rfl rfl x = x := rfl

end Rx

end SymPlGH.Paper.Section15Steps.SignedCoordsAt

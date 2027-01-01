module

public import SymPlGH.Decision.Compile.Bal.Univ.UnivQ
public import SymPlGH.Decision.Compile.Bal.Univ.Words
public import SymPlGH.Decision.Bounded.Interval

/-!
# The universal symmetric shape of the sharp data (Lemma 43.1)

Lemma 43.1, computing the list, and Theorem 45.2 (the universal diagram lists of Lemma 43.1 are
computed first. That preliminary algorithm uses only the integer shapes), for the symmetric generators of the sharp data
of Lemma 43.8 (the two cups and all states on the right-nested words of at most `m` letters). The integer shape
`symShape p m` has the two symmetric letters `D, D̄` of dimension `p`, a reference of dimension `1`, the two cups,
`p ^ |l|` given maps `1 → l` for every list `l` of at most `m` letters (at least the number of states on `l` when the
states on words of `j` letters span at most `p ^ j` dimensions), and the four flips. It is a symmetric shape
(`symShape_ok`), so its universal diagram lists are spanning prefixes (`Shape.prefixOK_univQ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Compile.Bal.Univ SymPlGH.Decision.Bounded

/-- **The generators of the universal symmetric shape before the flips**: the cups `1 → D D̄` (`inl true`) and
`1 → D̄ D` (`inl false`), then the slots `(l, i)`, `i < p ^ |l|`, of the states on `l` for every list `l` of at most
`m` letters. -/
def symIdx (p m : ℕ) : List (Bool ⊕ (List Bool × ℕ)) :=
  [.inl true, .inl false] ++ (boolLists m).flatMap fun l => (List.range (p ^ l.length)).map fun i => .inr (l, i)

/-- The words of a generator of the universal symmetric shape. -/
def symIdxW : Bool ⊕ (List Bool × ℕ) → Word Bool × Word Bool
  | .inl b => (.empty, .tensor (.letter b) (.letter (!b)))
  | .inr (l, _) => (.empty, canonL l)

/-- **The universal symmetric shape**: the letters `D, D̄` of dimension `p`, a reference of dimension `1`, the
generators `symIdx p m` and the flips. -/
def symShape (p m : ℕ) : Shape :=
  ([p, p], 2, [], [], [], [], [], (symIdx p m).map fun g => (tB (symIdxW g).1, tB (symIdxW g).2, 0), [], [], [],
    1, [], [])

/-- Decoding the code of a Boolean word gives it back. -/
theorem wB_decW_tB (X : Word Bool) : wB (decW (tB X)) = X := by
  rw [tB, decW_encW, wB_wE]

/-- The symmetric shape has two symmetric letters. -/
@[simp] theorem symShape_nsym (p m : ℕ) : (symShape p m).nsym = 2 := rfl

/-- The symmetric shape has a one-dimensional reference. -/
@[simp] theorem symShape_kdim (p m : ℕ) : (symShape p m).kdim = 1 := rfl

/-- The first letter of the symmetric shape has dimension `p`. -/
@[simp] theorem symShape_dim0 (p m : ℕ) : (symShape p m).dim 0 = p := rfl

/-- The symmetric generators of the symmetric shape are the coded pairs of words of the listed
    indices. -/
theorem symShape_symGens (p m : ℕ) : (symShape p m).symGens =
    (symIdx p m).map fun g => (tB (symIdxW g).1, tB (symIdxW g).2, 0) := rfl

/-- The symmetric shape has one symmetric generator per listed index. -/
theorem length_symShape_symGens (p m : ℕ) : (symShape p m).symGens.length = (symIdx p m).length := by
  rw [symShape_symGens, List.length_map]

/-- There are at least two listed indices. -/
theorem two_le_length_symIdx (p m : ℕ) : 2 ≤ (symIdx p m).length := by
  simp [symIdx]

/-- **The universal symmetric shape is a symmetric shape.** -/
theorem symShape_ok (p m : ℕ) : (symShape p m).SymShapeOK where
  nsym := rfl
  two := by rw [length_symShape_symGens]; exact two_le_length_symIdx p m
  dim := rfl
  cup0 := by
    have h2 := two_le_length_symIdx p m
    have h : (symShape p m).allSym.getD 0 ([], [], 0) =
        (tB .empty, tB (.tensor (.letter true) (.letter false)), 0) := by
      rw [Shape.allSym, List.getD_append _ _ _ _ (by rw [length_symShape_symGens]; omega)]
      rfl
    rw [h]
    exact ⟨wB_decW_tB _, wB_decW_tB _⟩
  cup1 := by
    have h2 := two_le_length_symIdx p m
    have h : (symShape p m).allSym.getD 1 ([], [], 0) =
        (tB .empty, tB (.tensor (.letter false) (.letter true)), 0) := by
      rw [Shape.allSym, List.getD_append _ _ _ _ (by rw [length_symShape_symGens]; omega)]
      rfl
    rw [h]
    exact ⟨wB_decW_tB _, wB_decW_tB _⟩

end SymPlGH.Decision.Spaces.Graded

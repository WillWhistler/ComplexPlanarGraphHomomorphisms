module

public import SymPlGH.Statement.Defs

/-!
Port orders on the raw code: gradings by finite families of wire sorts, the left-then-right shore
order of darts with row and port order on each shore, and the paired destination rank used for the
Koszul permutation.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- A finite family of wire sorts, represented by a disjoint union of finite
bases. `sortOf` says which summand a basis state belongs to, and `odd` is its
parity. Empty sorts and an empty family of sorts are allowed. -/
structure Grading (d : ℕ) where
  sortCount : ℕ
  sortOf : Fin d → Fin sortCount
  odd : Fin d → Bool

/-- Darts in left-then-right shore order, with the row and port order on each shore. -/
def orderedDarts (code : RawCode) : List (Dart code) :=
  (sidePorts code.left).map (fun edge => (edge, false)) ++
    (sidePorts code.right).map (fun edge => (edge, true))

/-- Destination order for the Koszul permutation: for each edge in numeric
order, its right (`-`) letter precedes its left (`+`) letter. -/
def pairedRank {code : RawCode} (dart : Dart code) : ℕ :=
  2 * dart.1.val + if dart.2 then 0 else 1

end SymPlGH.Statement

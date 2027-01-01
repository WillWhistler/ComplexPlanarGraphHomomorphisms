module

public import SymPlGH.Decision.Compile.Bal.Univ.SentBase

/-!
# The sentence of a spanning prefix

Lemma 43.1, computing the list: each initial segment is tested for whether it spans all compatible families,
simultaneously for `1 ≤ a ≤ k` tuples and every sequence of `a` dimensions from `0` to `p`. At a fixed
sequence this is one finite real sentence: it quantifies universally over the tuples and the `w_j`, imposes
compatibility by quantifying over the entries of a unitary, and requires the existence of common complex
coefficients expressing all `w_j` through the segment.

For a dimension sequence `ns` the sentence `oneF` quantifies universally over the entries of the
given maps of the readings and of the family (unknowns `iT`, `iW`), assumes the compatibility condition by one
universal block over the entries of a unitary for each pair of readings of equal dimension
(`pairF`), and asserts common coefficients (`concF`). Its truth is the spanning property at that
sequence (`holds_oneF`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest Finset

variable (gs : GenL) (X Y : Word Bool)

/-- The given map `g` of the reading `i` in dimension `n`, entries unknowns from the offset `o`. -/
def tS (o n i g : ℕ) : SM :=
  tabV (sz n (gtgt gs g)) (sz n (gsrc gs g)) fun r c => o + iT i g r c

/-- The symbolic table of the reading `i`: the given maps of unknowns, ordinary cups and flips. -/
def VS (o n i : ℕ) (g : ℕ) : SM := sgval n (fun g => tS gs o n i g) (gkind gs g) g

/-- The member `i` of the family, entries unknowns from the offset `o`. -/
def wS (o n i : ℕ) : SM := tabV (sz n Y) (sz n X) fun r c => o + iW i r c

/-- The unitary of unknowns on `n` coordinates. -/
def uS (n : ℕ) : SM := tabV n n fun r c => Nat.pair r c

/-- The number of complex unknowns of the unitary. -/
def mU (n : ℕ) : ℕ := Nat.pair n n

/-- The symbolic action of a symbolic `n × n` matrix on the coordinates of a word. -/
def factS (n : ℕ) (U : SM) : Word Bool → SM
  | .empty => idS 1
  | .letter true => boxS n n U
  | .letter false => tab n n fun i j => CP.conj (getE U i j)
  | .tensor V W => kronS (sz n V) (sz n V) (sz n W) (sz n W) (factS n U V) (factS n U W)

/-- The symbolic value of a token list between `X` and `Y`, `[]` when it is not one. -/
def pvS (n : ℕ) (VS' : ℕ → SM) (l : List ℕ) : SM :=
  match (decT l).bind (sov n gs VS') with
  | some (X', Y', S) => if X' = X ∧ Y' = Y then S else []
  | none => []

/-- The unitary checks. -/
def unitF (n : ℕ) : RFormula :=
  .and (eqF n n (mulS n n n (uS n) (adjS n n (uS n))) (idS n))
    (eqF n n (mulS n n n (adjS n n (uS n)) (uS n)) (idS n))

/-- The unitary carries the reading `i` to the reading `j`. -/
def carriesF (o n i j : ℕ) : RFormula :=
  andF ((List.range gs.length).filterMap fun g => if gkind gs g = 0 then
    some (eqF (sz n (gtgt gs g)) (sz n (gsrc gs g))
      (mulS (sz n (gtgt gs g)) (sz n (gtgt gs g)) (sz n (gsrc gs g)) (factS n (uS n) (gtgt gs g)) (tS gs o n i g))
      (mulS (sz n (gtgt gs g)) (sz n (gsrc gs g)) (sz n (gsrc gs g)) (tS gs o n j g) (factS n (uS n) (gsrc gs g))))
    else none)

/-- The compatibility condition for the pair of readings `i`, `j` of dimension `n`. -/
def pairF (n i j : ℕ) : RFormula :=
  allN (2 * mU n) (impF (.and (unitF n) (carriesF gs (mU n) n i j))
    (eqF (sz n Y) (sz n X)
      (mulS (sz n Y) (sz n Y) (sz n X) (factS n (uS n) Y) (wS X Y (mU n) n i))
      (mulS (sz n Y) (sz n X) (sz n X) (wS X Y (mU n) n j) (factS n (uS n) X))))

/-- The compatibility condition for the dimension sequence `ns`. -/
def hypF (ns : List ℕ) : RFormula :=
  andF ((List.range ns.length).flatMap fun i => (List.range ns.length).filterMap fun j =>
    if ns.getD i 0 = ns.getD j 0 then some (pairF gs X Y (ns.getD i 0) i j) else none)

/-- Common coefficients for the token lists `L`. -/
def concF (L : List (List ℕ)) (ns : List ℕ) : RFormula :=
  exN (2 * L.length) (andF ((List.range ns.length).map fun i =>
    eqF (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) (wS X Y L.length (ns.getD i 0) i)
      (sumS (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) ((List.range L.length).map fun l =>
        scaleS (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) (CP.var l)
          (pvS gs X Y (ns.getD i 0) (VS gs L.length (ns.getD i 0) i) (L.getD l []))))))

/-- **The sentence of a spanning prefix at one dimension sequence.** -/
def oneF (B : ℕ) (L : List (List ℕ)) (ns : List ℕ) : RFormula :=
  allN (2 * mT ns.length gs.length B) (impF (hypF gs X Y ns) (concF gs X Y L ns))

end SymPlGH.Decision.Compile.Bal.Univ

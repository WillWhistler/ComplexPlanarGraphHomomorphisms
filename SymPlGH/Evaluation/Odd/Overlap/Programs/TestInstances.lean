module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Twist

/-!
# The test overlaps of the support witness

The proof of Theorem 15.22 (an explicit implementation of the complete-tuple tests: for
the next squared norm the unused legs of the partial diagram are joined to its adjoint, for the Gram
kernel the two norm diagrams for `z, z′` are taken, and either diagram is turned into
one smaller overlap), Lemmas 12.7 and 12.8 (the cap rule).

Let `a`, `b` be the two product states of an overlap input on a word `w` of length `n`, and
`u_j(X, Y) = Σ_x conj b(x, Y) a(x, X)` the partial overlap over the first `j` positions. Each test
of the cap rule is one overlap of product states of the twisted spinor list on a word made of
copies of the regions of `w`, region by region (so every block keeps the order of its sites):

* `normRaw x j`: the word `A A B B` (`A` the first `j` positions, `B` the others); kets `a` on the
  first copies and `b`, twisted at its sites in `A`, on the second copies; bras `a` on `(A₂, B₁)`
  and `b` on `(A₁, B₂)`. Its overlap is `Σ_{X,Y} |u_j(X,Y)|²`.
* `kernRaw x x′ j`: the word `A⁴ J⁴ C⁴` (copies 1, 2 from `x`, copies 3, 4 from `x′`) (`J` the position `j`, `C` the positions after it); kets
  `a, b, a, b` on the copies `1, 2, 3, 4` of every region, the first `a` twisted at its sites in
  `A` and `J`, the second `a` at its sites in `A`, the second `b` at its site in `J`; bras `a` on
  `(2, 3, 1)`, `b` on `(1, 4, 2)`, `a` on `(4, 1, 3)`, `b` on `(3, 2, 4)` (copies in `A, J, C`).
  Its overlap is `Tr(M M′)` for the reduced operators `M`, `M′` of the two partial overlaps on the
  site `j`.

The twists are the parity bits of the plane wiring: the Koszul sign of each placement is
`Σ_{r′ < r} P_s(r) P_t(r′) + Σ_r [c_t(r) < c_s(r)] P_s(r) P_t(r)` over pairs of states, which by
homogeneity of the blocks reduces to a sum of region parities of single states.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The position of `p` in the copy `cA` of the region before `j` or the copy `cB` of the region
from `j` on, in the word `A A B B`. -/
def placeN (j n cA cB p : ℕ) : ℕ := if p < j then cA * j + p else 2 * j + cB * (n - j) + (p - j)

/-- The position of `p` in the copies `cA, cJ, cC` of the regions before `j`, at `j` and after
`j`, in the word `A⁴ J⁴ C⁴`. -/
def placeK (j n cA cJ cC p : ℕ) : ℕ :=
  if p < j then cA * j + p else if p = j then 4 * j + cJ else 4 * j + 4 + cC * (n - j - 1) + (p - j - 1)

/-- A block placed by `f` with its spinor twisted at the sites `twist`. -/
def placeBlock (spinors : SpinorList L S) (twist : ℕ → Bool) (f : ℕ → ℕ) (β : Block spinors.size) :
    Block (twistSpinors spinors).size :=
  (tIdx spinors β.1 fun k => twist (β.2.getD k 0), β.2.map f)

/-- The word `A A B B`. -/
def normWord (w : List (Fin S.types)) (j : ℕ) : List (Fin S.types) :=
  w.take j ++ w.take j ++ w.drop j ++ w.drop j

/-- The word `A⁴ J⁴ C⁴` of two words of equal length (copies `1, 2` of `A` and `C` from the
first, copies `3, 4` from the second, `J` from the first). -/
def kernWord (w w' : List (Fin S.types)) (j : ℕ) : List (Fin S.types) :=
  w.take j ++ w.take j ++ w'.take j ++ w'.take j ++ (w.drop j).take 1 ++ (w.drop j).take 1 ++
    (w.drop j).take 1 ++ (w.drop j).take 1 ++ w.drop (j + 1) ++ w.drop (j + 1) ++ w'.drop (j + 1) ++
      w'.drop (j + 1)

/-- **The norm test** `Σ |u_j|²` as one overlap. -/
def normRaw (spinors : SpinorList L S) (raw : RawProductPair S spinors.size) (j : ℕ) :
    RawProductPair S (twistSpinors spinors).size :=
  let n := raw.1.length
  (normWord raw.1 j,
    (raw.2.1.map (placeBlock spinors (fun _ => false) (placeN j n 0 0)) ++
      raw.2.2.map (placeBlock spinors (fun p => decide (p < j)) (placeN j n 1 1)),
    raw.2.1.map (placeBlock spinors (fun _ => false) (placeN j n 1 0)) ++
      raw.2.2.map (placeBlock spinors (fun _ => false) (placeN j n 0 1))))

/-- **The kernel test** `Tr(M M′)` as one overlap, `M` from the first input and `M′` from the
second (two inputs on words of equal length with the same site at `j`). -/
def kernRaw (spinors : SpinorList L S) (raw raw' : RawProductPair S spinors.size) (j : ℕ) :
    RawProductPair S (twistSpinors spinors).size :=
  let n := raw.1.length
  (kernWord raw.1 raw'.1 j,
    (raw.2.1.map (placeBlock spinors (fun p => decide (p ≤ j)) (placeK j n 0 0 0)) ++
      raw.2.2.map (placeBlock spinors (fun _ => false) (placeK j n 1 1 1)) ++
      raw'.2.1.map (placeBlock spinors (fun p => decide (p < j)) (placeK j n 2 2 2)) ++
      raw'.2.2.map (placeBlock spinors (fun p => decide (p = j)) (placeK j n 3 3 3)),
    raw.2.1.map (placeBlock spinors (fun _ => false) (placeK j n 1 2 0)) ++
      raw.2.2.map (placeBlock spinors (fun _ => false) (placeK j n 0 3 1)) ++
      raw'.2.1.map (placeBlock spinors (fun _ => false) (placeK j n 3 0 2)) ++
      raw'.2.2.map (placeBlock spinors (fun _ => false) (placeK j n 2 1 3))))

/-- The original position of a position of the word `A A B B`. -/
def origN (j n q : ℕ) : ℕ := if q < j then q else if q < 2 * j then q - j else if q < n + j then q - j else q - n

/-- The original position of a position of the word `A⁴ J⁴ C⁴`, with the copy it lies in. -/
def origK (j n q : ℕ) : ℕ × ℕ :=
  if q < 4 * j then (q % j, q / j)
  else if q < 4 * j + 4 then (j, q - 4 * j)
  else (j + 1 + (q - 4 * j - 4) % (n - j - 1), (q - 4 * j - 4) / (n - j - 1))

end Tests

end SymPlGH.Evaluation.Odd.Overlap

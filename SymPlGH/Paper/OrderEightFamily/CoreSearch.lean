module

public import Mathlib.Tactic

/-!
# A staged search over dephased cores

Computations for the classification of the dephased cores of order at most eight. A dephased core
of order `n` is a symmetric matrix with entries `i ^ e`, `e ∈ ℤ/4`, whose row and column `0` are
`1` and whose rows are pairwise orthogonal or equal. It is coded here by its matrix of exponents,
a list of `n` rows, each a list of `n` natural numbers below `4`.

The search fills the matrix row by row. Each entry on and above the diagonal of a new row is
`base x y + 2 t` modulo `4` for a bit `t`; the entries before the diagonal are given by symmetry.
A new row is kept when it is orthogonal or equal to each earlier row. When every row is filled, a
test `leaf` is applied. `search_sound` says that if the search succeeds, then `leaf` holds for
every matrix of exponents that has the shape and the row condition.

Two tests are used.

* `realLeaf`: for a real core (exponents `0` and `2`), a renumbering `π` of the colours that fixes
  `0` and a form `F` among the nondegenerate symmetric bilinear forms in normal form on `𝔽₂ᵏ`,
  `k ≤ 3`, such that the entry at `(π x, π y)` is `(-1) ^ F(x mod 2ᵏ, y mod 2ᵏ)`.
* `phaseLeaf`: one of the twelve exponent forms `xᵀ b y` of three bits with `m` twin classes and
  a renumbering `π` fixing `0` such that the entry at `(π x, π y)` is `i ^ (x mod m)ᵀ b (y mod m)`;
  or two entries of the first row of the value `∑_z K_{xz} K_{yz} K_{zz}` that are nonzero and of
  different absolute values.

Both tests compute their witnesses by a small search and then check them entry by entry, so only
the checks need a proof.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily.Cores

/-! ### Rows -/

/-- The test of two rows of exponents: with `d_z = a_z - b_z` modulo `4` and `c_k` the number of
`z` with `d_z = k`, the rows are equal (`c₁ = c₂ = c₃ = 0`) or orthogonal (`c₀ = c₂`,
`c₁ = c₃`). The counts start at `c₀, c₁, c₂, c₃`. -/
def tally : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | x :: a, y :: b, c₀, c₁, c₂, c₃ =>
      match (x + 4 - y) % 4 with
      | 0 => tally a b (c₀ + 1) c₁ c₂ c₃
      | 1 => tally a b c₀ (c₁ + 1) c₂ c₃
      | 2 => tally a b c₀ c₁ (c₂ + 1) c₃
      | _ => tally a b c₀ c₁ c₂ (c₃ + 1)
  | _, _, c₀, c₁, c₂, c₃ => (c₁ == 0 && c₂ == 0 && c₃ == 0) || (c₀ == c₂ && c₁ == c₃)

/-- Two rows of exponents are orthogonal or equal. -/
def rowsCompatible (a b : List ℕ) : Bool := tally a b 0 0 0 0

/-- The entries `base r z + 2 t` modulo `4` of row `r` at the columns `z, z + 1, …`, `k` of
them, the bits `t` read from the binary digits of `c`. -/
def suffix (base : ℕ → ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, z, c => (base r z + 2 * (c % 2)) % 4 :: suffix base r k (z + 1) (c / 2)

/-- Row `r` from the earlier rows (by symmetry) and the code `c` of its remaining `k + 1`
entries. -/
def newRow (base : ℕ → ℕ → ℕ) (r k : ℕ) (rows : List (List ℕ)) (c : ℕ) : List ℕ :=
  rows.map (fun q => q.getD r 0) ++ suffix base r (k + 1) r c

/-- The search: `k` rows remain to be filled, the next is row `r`, the rows so far are `rows`. A
new row is kept when `keep r` accepts it and it is orthogonal or equal to each earlier row. -/
def search (base : ℕ → ℕ → ℕ) (keep : ℕ → List ℕ → Bool) (leaf : List (List ℕ) → Bool) :
    ℕ → ℕ → List (List ℕ) → Bool
  | 0, _, rows => leaf rows
  | k + 1, r, rows => (List.range (2 ^ (k + 1))).all fun c =>
      !(keep r (newRow base r k rows c) &&
          rows.all fun q => rowsCompatible q (newRow base r k rows c)) ||
        search base keep leaf k (r + 1) (rows ++ [newRow base r k rows c])

/-- Rows are kept unconditionally. -/
def keepAll (_ : ℕ) (_ : List ℕ) : Bool := true

/-- Row `1` is kept when its entries from column `2` on are nondecreasing. -/
def keepSorted (r : ℕ) (row : List ℕ) : Bool :=
  r != 1 || (List.range (row.length - 3)).all fun z => row.getD (z + 2) 0 ≤ row.getD (z + 3) 0

/-- The first row: all exponents `0`. -/
def start (n : ℕ) : List (List ℕ) := [List.replicate n 0]

/-- The entry `(x, y)` of a list of rows. -/
def entry (rows : List (List ℕ)) (x y : ℕ) : ℕ := (rows.getD x []).getD y 0

/-! ### A labelling by backtracking -/

/-- Extend the labels `acc` of the first colours by labels below `labels`, `k` more colours,
accepting a label `u` for the next colour when `ok acc u`; the first complete labelling. -/
def labelSearch (ok : List ℕ → ℕ → Bool) (labels : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, acc => some acc
  | k + 1, acc => (List.range labels).findSome? fun u =>
      if ok acc u then labelSearch ok labels k (acc ++ [u]) else none

/-! ### Real cores -/

/-- Bit `j` of `u`. -/
def bit (u j : ℕ) : ℕ := u / 2 ^ j % 2

/-- The nondegenerate symmetric bilinear forms on `𝔽₂ᵏ`, `k ≤ 3`, in normal form, with values
`0, 1`: for `k = 1`, `u₀ v₀`; for `k = 2`, the hyperbolic form `u₀ v₁ + u₁ v₀` (`form = 0`) and
`u₀ v₀ + u₀ v₁ + u₁ v₀` (`form = 1`); for `k = 3`, `u₀ v₂ + u₂ v₀ + u₁ v₁`. -/
def realForm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | 1, _, u, v => bit u 0 * bit v 0 % 2
  | 2, 0, u, v => (bit u 0 * bit v 1 + bit u 1 * bit v 0) % 2
  | 2, _, u, v => (bit u 0 * bit v 0 + bit u 0 * bit v 1 + bit u 1 * bit v 0) % 2
  | _, _, u, v => (bit u 0 * bit v 2 + bit u 2 * bit v 0 + bit u 1 * bit v 1) % 2

/-- The forms of each dimension. -/
def formsOf : ℕ → List ℕ
  | 2 => [0, 1]
  | _ => [0]

/-- The vectors `δⱼ` with `F(u, δⱼ) = uⱼ`, the dual basis of the form. -/
def dualBasis : ℕ → ℕ → List ℕ
  | 1, _ => [1]
  | 2, 0 => [2, 1]
  | 2, _ => [2, 3]
  | 3, _ => [4, 2, 1]
  | _, _ => []

/-- Colours `gⱼ` with the entries `2 F(δᵢ, δⱼ)` among them. -/
def dualColours (n : ℕ) (rows : List (List ℕ)) (kp form : ℕ) : Option (List ℕ) :=
  let δ := dualBasis kp form
  labelSearch (fun acc g =>
      let i := acc.length
      entry rows g g == 2 * realForm kp form (δ.getD i 0) (δ.getD i 0) &&
        (List.range i).all fun j =>
          entry rows g (acc.getD j 0) == 2 * realForm kp form (δ.getD i 0) (δ.getD j 0))
    n kp []

/-- The label `∑ⱼ 2ʲ tⱼ` of the colour `x`, `tⱼ` the bit of its entry at `gⱼ`. -/
def dualLabel (rows : List (List ℕ)) (g : List ℕ) (x : ℕ) : ℕ :=
  ((List.range g.length).map fun j => 2 ^ j * (entry rows x (g.getD j 0) / 2)).sum

/-- The colours arranged so that position `x` holds a colour of label `x mod m`, those of one
label in increasing order. -/
def arrange (n m : ℕ) (lab : ℕ → ℕ) : List ℕ :=
  (List.range n).map fun x => ((List.range n).filter fun y => lab y == x % m).getD (x / m) n

/-- The check of an arrangement `π`: a permutation of the colours fixing `0` (a list of length
`n` with entries below `n` containing every colour), `m` divides `n`, and the entry at
`(π x, π y)` is `F (x mod m) (y mod m)`. -/
def verifyArrangement (n : ℕ) (rows : List (List ℕ)) (m : ℕ) (F : ℕ → ℕ → ℕ) (π : List ℕ) :
    Bool :=
  π.length == n && π.all (· < n) && (List.range n).all (π.contains ·) && π.getD 0 0 == 0 &&
    n % m == 0 &&
    (List.range n).all fun x => (List.range n).all fun y =>
      entry rows (π.getD x 0) (π.getD y 0) == F (x % m) (y % m)

/-- The test at the end of the search over real cores. -/
def realLeaf (n : ℕ) (rows : List (List ℕ)) : Bool :=
  [0, 1, 2, 3].any fun kp => (formsOf kp).any fun form =>
    match dualColours n rows kp form with
    | some g => verifyArrangement n rows (2 ^ kp) (fun u v => 2 * realForm kp form u v)
        (arrange n (2 ^ kp) (dualLabel rows g))
    | none => false

/-! ### Cores with a parity form -/

/-- The base exponents for colours whose parity class is `x mod 2ᵏ`. -/
def blockBase (kp form : ℕ) (x y : ℕ) : ℕ := realForm kp form (x % 2 ^ kp) (y % 2 ^ kp)

/-- The exponent `xᵀ b y` modulo `4` of three bits, `b` given by its six coefficients
`b₀₀, b₀₁, b₀₂, b₁₁, b₁₂, b₂₂`. -/
def bitForm (b : List ℕ) (x y : ℕ) : ℕ :=
  (b.getD 0 0 * (bit x 0 * bit y 0) + b.getD 1 0 * (bit x 0 * bit y 1 + bit x 1 * bit y 0) +
    b.getD 2 0 * (bit x 0 * bit y 2 + bit x 2 * bit y 0) + b.getD 3 0 * (bit x 1 * bit y 1) +
    b.getD 4 0 * (bit x 1 * bit y 2 + bit x 2 * bit y 1) + b.getD 5 0 * (bit x 2 * bit y 2)) % 4

/-- The twelve forms, by their coefficients `b₀₀, b₀₁, b₀₂, b₁₁, b₁₂, b₂₂`, with their numbers
of twin classes. -/
def twelveForms : List (List ℕ × ℕ) :=
  [([0, 0, 0, 0, 0, 0], 1), ([2, 0, 0, 0, 0, 0], 2), ([0, 2, 0, 0, 0, 0], 4),
    ([2, 2, 0, 0, 0, 0], 4), ([1, 2, 0, 0, 0, 0], 4), ([3, 2, 0, 0, 0, 0], 4),
    ([0, 0, 2, 2, 0, 0], 8), ([1, 0, 2, 2, 0, 0], 8), ([0, 1, 2, 2, 0, 0], 8),
    ([1, 1, 2, 2, 0, 0], 8), ([2, 1, 2, 2, 0, 0], 8), ([3, 1, 2, 2, 0, 0], 8)]

/-- A labelling of the colours by labels below `m` matching the form `b`. -/
def bitLabels (n : ℕ) (rows : List (List ℕ)) (b : List ℕ) (m : ℕ) : Option (List ℕ) :=
  labelSearch (fun acc u =>
      let x := acc.length
      (x != 0 || u == 0) && entry rows x x == bitForm b u u &&
        (List.range x).all fun y => entry rows x y == bitForm b u (acc.getD y 0))
    m n []

/-- The real part of `i ^ e`. -/
def ipowRe (e : ℕ) : ℤ := match e % 4 with
  | 0 => 1
  | 2 => -1
  | _ => 0

/-- The imaginary part of `i ^ e`. -/
def ipowIm (e : ℕ) : ℤ := match e % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

/-- The entry `(0, y)` of `∑_z K_{xz} K_{yz} K_{zz}`, as real and imaginary parts. -/
def loopPathRow (n : ℕ) (rows : List (List ℕ)) (y : ℕ) : ℤ × ℤ :=
  ((List.range n).map fun z => entry rows 0 z + entry rows y z + entry rows z z).foldr
    (fun e p => (p.1 + ipowRe e, p.2 + ipowIm e)) (0, 0)

/-- Two nonzero entries of the first row of `∑_z K_{xz} K_{yz} K_{zz}` with different absolute
values. -/
def loopPathFails (n : ℕ) (rows : List (List ℕ)) : Bool :=
  (List.range n).any fun y => (List.range n).any fun y' =>
    let a := loopPathRow n rows y
    let b := loopPathRow n rows y'
    a != (0, 0) && b != (0, 0) && a.1 * a.1 + a.2 * a.2 != b.1 * b.1 + b.2 * b.2

/-- The test at the end of the search over cores with a parity form. -/
def phaseLeaf (n : ℕ) (rows : List (List ℕ)) : Bool :=
  twelveForms.any (fun bm =>
      match bitLabels n rows bm.1 bm.2 with
      | some ℓ => verifyArrangement n rows bm.2 (bitForm bm.1) (arrange n bm.2 (ℓ.getD · 0))
      | none => false) ||
    loopPathFails n rows

end SymPlGH.Paper.OrderEightFamily.Cores

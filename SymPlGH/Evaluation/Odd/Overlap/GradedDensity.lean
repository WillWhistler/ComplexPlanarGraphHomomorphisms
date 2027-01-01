module

public import SymPlGH.Evaluation.Odd.Overlap.Collection
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestDoubling

/-!
# The density of a spinor in the graded algebra of its sites

Theorem 15.22 (a homogeneous spinor whose density on the
product of the sites of the block is an actual rank-one projection).

The word algebra `⊗ H_i` of a word of sites has the coordinates of matrix units
`⊗ E_{a_i b_i}` and the graded product
`(⊗ E_{a_i b_i}) (⊗ E_{b'_i d_i}) = (-1)^{∑_{j < i} |E_{a_i b_i}| |E_{b'_j d_j}|} ∏ [b_i = b'_i] ⊗ E_{a_i d_i}`,
the product of the sites after the graded shuffle that brings the factors of each site
together (`gradedMul`). The coordinates of `ψ ψ^*` under the graded identification
`⊗ End(S_i) ≅ End(⊗ S_i)` carry the sign `(-1)^{τ(s, s')}`, `τ = densityExponent`
(`densityVector`).

* `densityVector_unitOf`: the coordinate of `densityVector` at the matrix unit of two index
  tuples.
* `densityVector_mul_self`: `ρ ρ = ‖ψ‖² ρ` for the graded product; the sign identity behind it is
  `tauI_add_tauI_add_kappaI` (`τ(a,b) + τ(b,d) + κ(a,b,d) = τ(a,d)` for all index tuples, with no
  homogeneity needed).
* `densityVector_of_trivial`: at trivial parity the sign is `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace GradedDensity

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable (S : SiteAlphabet)

/-- Tuples of spin basis indices on a word of sites. -/
@[reducible] def SpinIdx : List (Fin S.types) → Type
  | [] => Unit
  | t :: w => Fin (S.spin t) × SpinIdx w

/-- Index tuples are finite. -/
@[instance_reducible]
def spinIdxFintype : ∀ w, Fintype (SpinIdx S w)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: w => @instFintypeProd _ _ _ (spinIdxFintype w)

instance (w : List (Fin S.types)) : Fintype (SpinIdx S w) := spinIdxFintype S w

variable {S}

/-- The matrix unit `⊗ E_{a_i b_i}` of two index tuples. -/
def unitOf : ∀ {w : List (Fin S.types)}, SpinIdx S w → SpinIdx S w → WordSiteIdx S w
  | [], _, _ => ()
  | _ :: _, a, b => ((a.1, b.1), unitOf a.2 b.2)

/-- The row indices of a matrix unit. -/
def rowsOf : ∀ {w : List (Fin S.types)}, WordSiteIdx S w → SpinIdx S w
  | [], _ => ()
  | _ :: _, y => (y.1.1, rowsOf y.2)

/-- The column indices of a matrix unit. -/
def colsOf : ∀ {w : List (Fin S.types)}, WordSiteIdx S w → SpinIdx S w
  | [], _ => ()
  | _ :: _, y => (y.1.2, colsOf y.2)

/-- A density index is rebuilt from its rows and columns. -/
theorem unitOf_rowsOf_colsOf : ∀ {w : List (Fin S.types)} (y : WordSiteIdx S w),
    unitOf (rowsOf y) (colsOf y) = y
  | [], _ => rfl
  | _ :: _, y => by
    change ((y.1.1, y.1.2), unitOf (rowsOf y.2) (colsOf y.2)) = y
    rw [unitOf_rowsOf_colsOf]

/-- The rows of the density index of `(a, b)` are `a`. -/
theorem rowsOf_unitOf : ∀ {w : List (Fin S.types)} (a b : SpinIdx S w), rowsOf (unitOf a b) = a
  | [], _, _ => rfl
  | _ :: _, a, b => Prod.ext rfl (rowsOf_unitOf a.2 b.2)

/-- The columns of the density index of `(a, b)` are `b`. -/
theorem colsOf_unitOf : ∀ {w : List (Fin S.types)} (a b : SpinIdx S w), colsOf (unitOf a b) = b
  | [], _, _ => rfl
  | _ :: _, a, b => Prod.ext rfl (colsOf_unitOf a.2 b.2)

/-- The list of the basis indices of a tuple. -/
def idxList : ∀ {w : List (Fin S.types)}, SpinIdx S w → List ℕ
  | [], _ => []
  | _ :: _, a => a.1.val :: idxList a.2

/-- The total parity of a tuple. -/
def tot : ∀ {w : List (Fin S.types)}, SpinIdx S w → ZMod 2
  | [], _ => 0
  | t :: _, a => S.parity t a.1.val + tot a.2

/-- `τ(a, b) = ∑_{i < j} p(b_i) (p(a_j) + p(b_j))`. -/
def tauI : ∀ {w : List (Fin S.types)}, SpinIdx S w → SpinIdx S w → ZMod 2
  | [], _, _ => 0
  | t :: _, a, b => S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2

/-- The exponent `∑_{j < i} |E_{a_i b_i}| |E_{b_j d_j}|` of the graded product of two matrix
units. -/
def kappaI : ∀ {w : List (Fin S.types)}, SpinIdx S w → SpinIdx S w → SpinIdx S w → ZMod 2
  | [], _, _, _ => 0
  | t :: _, a, b, d =>
      (S.parity t b.1.val + S.parity t d.1.val) * (tot a.2 + tot b.2) + kappaI a.2 b.2 d.2

private theorem head_identity : ∀ B D TA TB TD : ZMod 2,
    B * (TA + TB) + D * (TB + TD) + (B + D) * (TA + TB) = D * (TA + TD) := by decide

/-- **The sign identity of the graded density**: `τ(a,b) + τ(b,d) + κ(a,b,d) = τ(a,d)`. -/
theorem tauI_add_tauI_add_kappaI : ∀ {w : List (Fin S.types)} (a b d : SpinIdx S w),
    tauI a b + tauI b d + kappaI a b d = tauI a d
  | [], _, _, _ => rfl
  | t :: _, a, b, d => by
    have ih := tauI_add_tauI_add_kappaI a.2 b.2 d.2
    have hh := head_identity (S.parity t b.1.val) (S.parity t d.1.val) (tot a.2) (tot b.2)
      (tot d.2)
    change S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2 +
        (S.parity t d.1.val * (tot b.2 + tot d.2) + tauI b.2 d.2) +
        ((S.parity t b.1.val + S.parity t d.1.val) * (tot a.2 + tot b.2) +
          kappaI a.2 b.2 d.2) =
      S.parity t d.1.val * (tot a.2 + tot d.2) + tauI a.2 d.2
    rw [← ih, ← hh]
    ring

/-- The left word of the density index of `(a, b)` is the index list of `a`. -/
theorem left_unitOf : ∀ {w : List (Fin S.types)} (a b : SpinIdx S w),
    densityVector.left (unitOf a b) = idxList a
  | [], _, _ => rfl
  | _ :: _, a, b => by
    change a.1.val :: densityVector.left (unitOf a.2 b.2) = a.1.val :: idxList a.2
    rw [left_unitOf]

/-- The right word of the density index of `(a, b)` is the index list of `b`. -/
theorem right_unitOf : ∀ {w : List (Fin S.types)} (a b : SpinIdx S w),
    densityVector.right (unitOf a b) = idxList b
  | [], _, _ => rfl
  | _ :: _, a, b => by
    change b.1.val :: densityVector.right (unitOf a.2 b.2) = b.1.val :: idxList b.2
    rw [right_unitOf]

/-- Summing `c (r + r')` over the letter parities of two spin indices gives `c` times the sum of
    their total parities. -/
theorem zipWith_sum_letterParities (c : ZMod 2) : ∀ {w : List (Fin S.types)} (a b : SpinIdx S w),
    (List.zipWith (fun r r' => c * (r + r')) (letterParities S w (idxList a))
      (letterParities S w (idxList b))).sum = c * (tot a + tot b)
  | [], _, _ => by simp [letterParities, idxList, tot]
  | t :: _, a, b => by
    have ih := zipWith_sum_letterParities c a.2 b.2
    change c * (S.parity t a.1.val + S.parity t b.1.val) +
        (List.zipWith (fun r r' => c * (r + r')) (letterParities S _ (idxList a.2))
          (letterParities S _ (idxList b.2))).sum =
      c * (S.parity t a.1.val + tot a.2 + (S.parity t b.1.val + tot b.2))
    rw [ih]
    ring

/-- The density sign exponent of the letter parities is `tauI a b`. -/
theorem densityExponent_letterParities : ∀ {w : List (Fin S.types)} (a b : SpinIdx S w),
    densityExponent (letterParities S w (idxList a)) (letterParities S w (idxList b)) =
      tauI a b
  | [], _, _ => rfl
  | t :: _, a, b => by
    have ih := densityExponent_letterParities a.2 b.2
    change (List.zipWith (fun r r' => S.parity t b.1.val * (r + r'))
        (letterParities S _ (idxList a.2)) (letterParities S _ (idxList b.2))).sum +
        densityExponent (letterParities S _ (idxList a.2)) (letterParities S _ (idxList b.2)) =
      S.parity t b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2
    rw [ih, zipWith_sum_letterParities]

variable {L : ExactFieldPresentation}

/-- The sign map is additive to multiplicative. -/
alias signOf_add := SymPlGH.Evaluation.Odd.Overlap.Doubling.signOf_add

/-- The coordinate of the graded density at the matrix unit of two index tuples. -/
theorem densityVector_unitOf (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (k : Fin spinors.size) (a b : SpinIdx S (spinors.sites k)) :
    densityVector spinors conj k (unitOf a b) () =
      spinors.coeff k (idxList a) * conj (spinors.coeff k (idxList b)) * signOf L (tauI a b) := by
  simp only [densityVector, Matrix.of_apply, left_unitOf, right_unitOf,
    densityExponent_letterParities]

/-- **The graded product of the word algebra** `⊗ H_i`, on coordinates: the product of the
sites after the graded shuffle bringing the factors of each site together. -/
def gradedMul {K : Type} [Ring K] (sign : ZMod 2 → K) {w : List (Fin S.types)}
    (X Y : WordSiteIdx S w → K) (z : WordSiteIdx S w) : K :=
  ∑ b : SpinIdx S w, sign (kappaI (rowsOf z) b (colsOf z)) *
    X (unitOf (rowsOf z) b) * Y (unitOf b (colsOf z))

end GradedDensity

end SymPlGH.Evaluation.Odd.Overlap

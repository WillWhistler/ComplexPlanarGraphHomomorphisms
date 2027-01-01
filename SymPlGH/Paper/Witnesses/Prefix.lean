module

public import SymPlGH.Paper.Witnesses.Interval

/-!
# The prefix lemma: pairing by the interval rule

The combinatorial core of the prefix lemma (Section 48). The choices
form a complete binary tree of depth `L`; a node is the list of its choices,
and `f u` is the signed imbalance below the node `u`, additive at every inner
node. The witnesses are the pairs `(p, r)` of a leaf `p` and a rank
`r < |f p|`, of sign `sgn (f p)`; a leaf of weight `±1` is one witness, an
invalid code a leaf of weight `0`.

From a witness, ascend from its leaf, applying the interval rule at each node
to the two child imbalances. At the first cancellation descend in the other
child from the paired rank, inverting the rule on the surviving ranks; the
leaf reached is the partner. If the root is reached, the witness is a fixed
point and its final rank is its label in the signed interval of `f []`;
descending from the root inverts this.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

variable (f : List Bool → ℤ)

/-- The result of ascending from a witness to a node: a rank at the node, or
the partner witness found at the first cancellation. -/
inductive ClimbResult
  | root (r : ℕ)
  | partner (p : List Bool) (r : ℕ)
  deriving DecidableEq

/-- Descend `n` levels from the node `u` from its rank `r`, inverting the
interval rule at each node. -/
def descend : List Bool → ℕ → ℕ → List Bool × ℕ
  | u, 0, r => (u, r)
  | u, n + 1, r =>
      descend (u ++ [(down (f (u ++ [false])) (f (u ++ [true])) r).1]) n
        (down (f (u ++ [false])) (f (u ++ [true])) r).2

/-- Ascend from the leaf `u ++ s` with rank `r` up to the node `u`. -/
def climb : List Bool → List Bool → ℕ → ClimbResult
  | _, [], r => .root r
  | u, b :: s, r =>
      match climb (u ++ [b]) s r with
      | .root k =>
          match step (f (u ++ [false])) (f (u ++ [true])) b k with
          | .up k' => .root k'
          | .pair j =>
              .partner (descend f (u ++ [!b]) s.length j).1 (descend f (u ++ [!b]) s.length j).2
      | .partner p r' => .partner p r'

/-- The imbalance is additive at every node above depth `L`. -/
def Additive (L : ℕ) : Prop :=
  ∀ u : List Bool, u.length < L → f u = f (u ++ [false]) + f (u ++ [true])

/-- The partner of a witness. -/
def partnerOf (w : List Bool × ℕ) : List Bool × ℕ :=
  match climb f [] w.1 w.2 with
  | .root _ => w
  | .partner p r => (p, r)

/-- The label of a witness in the signed interval of the root, if it is fixed. -/
def rankOf (w : List Bool × ℕ) : ℕ :=
  match climb f [] w.1 w.2 with
  | .root k => k
  | .partner _ _ => 0

/-- The fixed witness with a given label. -/
def unrankOf (L : ℕ) (k : ℕ) : List Bool × ℕ := descend f [] L k

/-- The witnesses: a leaf at depth `L` and a rank below its absolute weight. -/
def IsWitness (L : ℕ) (w : List Bool × ℕ) : Prop := w.1.length = L ∧ w.2 < (f w.1).natAbs

/-- Two integers have the same sign. -/
def SameSign (x y : ℤ) : Prop := (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)

/-- **The prefix lemma, pairing form** (Section 48). For an additive
imbalance of depth `L`, the partner map is an involution on the witnesses
which moves a witness only to one of the opposite sign; its fixed points have
the sign of `f []`, and `rankOf` and `unrankOf` are inverse bijections between
them and the labels `0, …, |f []| - 1`. -/
def PrefixPairing : Prop :=
  ∀ (f : List Bool → ℤ) (L : ℕ), Additive f L →
    (∀ w, IsWitness f L w → IsWitness f L (partnerOf f w) ∧ partnerOf f (partnerOf f w) = w ∧
      (partnerOf f w ≠ w → (0 < f w.1 ↔ f (partnerOf f w).1 < 0)) ∧
      (partnerOf f w = w → SameSign (f w.1) (f []) ∧ rankOf f w < (f []).natAbs ∧
        unrankOf f L (rankOf f w) = w)) ∧
    ∀ k, k < (f []).natAbs →
      IsWitness f L (unrankOf f L k) ∧ partnerOf f (unrankOf f L k) = unrankOf f L k ∧
        rankOf f (unrankOf f L k) = k

end SymPlGH.Paper.Witnesses

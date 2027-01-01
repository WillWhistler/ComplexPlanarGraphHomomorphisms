module

public import SymPlGH.Problem.Ordered.OrderedPortWalshPairing
public import SymPlGH.Problem.Tied.TiedGridProductMaps

/-!
# One tied binary edge in ordered Walsh coordinates

The same two scalar coefficients act at each coordinate of a tie
group. The edge translates the two indicated labels together.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGraphDisk

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted (tiedBinaryWeight)
open SymPlGH.IsingProbes SymPlGH.Core
open scoped BigOperators Classical

variable {K G : Type} [Field K] [NeZero (2 : K)] {d n : ℕ}

/-- The two entries become the coefficients of the identity and the
simultaneous translation on the two legs. -/
def tiedPairCoefficient (weight : G × Bool → K) (g : G) (flip : Bool) : K :=
  if flip then (weight (g,true) - weight (g,false)) / 2
  else (weight (g,true) + weight (g,false)) / 2

private theorem tiedPair_fourierExpand (group : Fin d → G) (weight : G × Bool → K)
    (x y : Cube d) :
    tiedBinaryWeight group weight x y = ∑ shift : Cube d,
      (∏ i, tiedPairCoefficient weight (group i) (shift i)) *
        (booleanCharacter shift x * booleanCharacter shift y) := by
  simp only [tiedBinaryWeight, booleanCharacter, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin d) (b : Bool) =>
    tiedPairCoefficient weight (group i) b *
      ((if x i then if b then (-1 : K) else 1 else 1) *
        (if y i then if b then (-1 : K) else 1 else 1)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases x i <;> cases y i <;> simp [tiedPairCoefficient] <;>
    field_simp [NeZero.ne (2 : K)] <;> ring

/-- Translate both indicated Fourier port indices by the same mask. -/
def shiftPortPair (s : Fin n → Cube d) (i j : Fin n) (shift : Cube d) : Fin n → Cube d :=
  fun k r => if k = i ∨ k = j then (s k r).xor (shift r) else s k r

omit [NeZero (2 : K)] in
private theorem pair_shift_kernel (s x : Fin n → Cube d) (i j : Fin n) (hij : i ≠ j)
    (shift : Cube d) :
    (∏ k, booleanCharacter (K := K) (s k) (x k)) *
        (booleanCharacter shift (x i) * booleanCharacter shift (x j)) =
      ∏ k, booleanCharacter (shiftPortPair s i j shift k) (x k) := by
  have read (k : Fin n) :
      booleanCharacter (K := K) (shiftPortPair s i j shift k) (x k) =
        booleanCharacter (s k) (x k) *
          (if k = i ∨ k = j then booleanCharacter shift (x k) else 1) := by
    by_cases moved : k = i ∨ k = j
    · have key : shiftPortPair s i j shift k = (fun r => (s k r).xor (shift r)) :=
        funext fun _ => ite_eq_left moved
      rw [key, ite_eq_left moved, ← booleanCharacter_mul, booleanCharacter_symm (x k) shift]
    · have key : shiftPortPair s i j shift k = s k :=
        funext fun _ => ite_eq_right moved
      rw [key, ite_eq_right moved, mul_one]
  simp_rw [read]
  rw [Finset.prod_mul_distrib]
  congr 1
  let pair : Finset (Fin n) := {i,j}
  rw [show (fun k : Fin n => if k = i ∨ k = j then booleanCharacter (K := K) shift (x k) else 1) =
      fun k => if k ∈ pair then booleanCharacter shift (x k) else 1 by
    funext k; simp [pair]]
  rw [← Finset.prod_filter, show Finset.univ.filter (· ∈ pair) = pair by
    ext k; simp, Finset.prod_insert (by simpa [pair] using hij), Finset.prod_singleton]

/-- A literal two-slot edge supplies the simultaneous pair-translation
sum at any fixed normalization of the ordered Walsh transform. -/
theorem scaled_portWalshSum_tiedPairDressing (scale : K)
    (f h : (Fin n → Cube d) → K) (i j : Fin n) (hij : i ≠ j)
    (group : Fin d → G) (weight : G × Bool → K)
    (read : ∀ x, h x = f x * tiedBinaryWeight group weight (x i) (x j))
    (s : Fin n → Cube d) :
    scale * portWalshSum h s =
      ∑ shift : Cube d, (∏ k, tiedPairCoefficient weight (group k) (shift k)) *
        (scale * portWalshSum f (shiftPortPair s i j shift)) := by
  let coeff (shift : Cube d) := ∏ k, tiedPairCoefficient weight (group k) (shift k)
  change scale * (∑ x, portWalshWeight s x * h x) =
    ∑ shift, coeff shift * (scale * ∑ x, portWalshWeight (shiftPortPair s i j shift) x * f x)
  simp_rw [read, tiedPair_fourierExpand]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro shift _
  apply Finset.sum_congr rfl
  intro x _
  have shifted : portWalshWeight (K := K) s x * (booleanCharacter shift (x i) * booleanCharacter shift (x j)) =
      portWalshWeight (shiftPortPair s i j shift) x := pair_shift_kernel s x i j hij shift
  rw [← shifted]
  change scale * (portWalshWeight s x * (f x *
      (coeff shift * (booleanCharacter shift (x i) * booleanCharacter shift (x j))))) =
      coeff shift * (scale * (portWalshWeight s x *
        (booleanCharacter shift (x i) * booleanCharacter shift (x j)) * f x))
  ac_rfl

end SymPlGH.OrderedGraphDisk

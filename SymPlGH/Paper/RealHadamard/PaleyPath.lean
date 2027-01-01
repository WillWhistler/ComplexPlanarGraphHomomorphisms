module

public import SymPlGH.Paper.RealHadamard.Paley

/-!
# The pinned path gadget of the Paley matrix on one face

Take the twinned double `M(H)` of the Paley matrix `H` of order twelve and the path
`L₀, R₁, L₁, …, R_m, L_m` with the two bare marks `L₀, L_m`. At each `L₀, …, L_{m-1}` and at
each `R₁, …, R_m` hang two pinned leaves of the opposite shore, with indices `0, 1` and twin
bit zero. This is a tree, so all pins and both marks lie on one face.

One segment `L_{k-1}, R_k` of the path, with its four pinned leaves, has the value
`pathSegment c c'` as a function of the colours `c` of `L_{k-1}` and `c'` of `L_k`, the colour
of `R_k` summed. Gluing segments sums the colour of the common vertex, so the binary of the whole
path between its two marks is the matrix power `pathSegment ^ m`.

For marks `(false, a, u)` and `(false, b, v)` on the left shore,

  `pathSegment ^ m = 24^m 2^(m-1) (-1)^(u+v) (A^m)(a,b)`,  `A = D_L H D_R Hᵀ / 12`,

and the binary vanishes when a mark lies on the right shore: each pair of leaves inserts its two
signs `D_L` or `D_R` just before the next path edge, each summed colour of a path vertex on the
right gives the factor `2` of its twin bit, and every free internal degree is four. Since no
two powers of `A` are proportional, the pinned binaries of the paths of different lengths lie
on pairwise distinct rays, although every pin and both marks are incident with one face.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Paper.Example Matrix

/-- The pinned colour of a left leaf: index `a`, twin bit zero. -/
def leftPin (a : Fin 12) : Colour 12 := (false, a, false)

/-- The pinned colour of a right leaf: index `b`, twin bit zero. -/
def rightPin (b : Fin 12) : Colour 12 := (true, b, false)

/-- **One pinned segment** `L_{k-1}, R_k` of the path, as a function of the colours `c` of
`L_{k-1}` and `c'` of `L_k`: the two right leaves `0, 1` at `L_{k-1}`, the edges
`L_{k-1} R_k` and `R_k L_k`, and the two left leaves `0, 1` at `R_k`, whose colour `d` is
summed. -/
def pathSegment : Matrix (Colour 12) (Colour 12) ℚ := fun c c' =>
  ((twinnedDouble paley c (rightPin 0) * twinnedDouble paley c (rightPin 1) *
    ∑ d, twinnedDouble paley c d * twinnedDouble paley (leftPin 0) d *
      twinnedDouble paley (leftPin 1) d * twinnedDouble paley c' d : ℤ) : ℚ)

/-- A matrix on the indices placed on the left shore of the colours, with the twin signs. -/
def leftSigned (X : Matrix (Fin 12) (Fin 12) ℚ) : Matrix (Colour 12) (Colour 12) ℚ := fun c c' =>
  if c.1 = false ∧ c'.1 = false then
    (-1) ^ (c.2.2.toNat + c'.2.2.toNat) * X c.2.1 c'.2.1 else 0

theorem sum_colour {M : Type*} [AddCommMonoid M] (f : Colour 12 → M) :
    ∑ d, f d = ∑ r, (f (false, r, false) + f (false, r, true) +
        (f (true, r, false) + f (true, r, true))) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  abel

theorem leftSigned_apply (X : Matrix (Fin 12) (Fin 12) ℚ) (a b : Fin 12) (u v : Bool) :
    leftSigned X (false, a, u) (false, b, v) = (-1) ^ (u.toNat + v.toNat) * X a b := by
  simp [leftSigned]

theorem leftSigned_mul (X Y : Matrix (Fin 12) (Fin 12) ℚ) :
    leftSigned X * leftSigned Y = (2 : ℚ) • leftSigned (X * Y) := by
  ext c c'
  obtain ⟨s, a, u⟩ := c
  obtain ⟨s', b, v⟩ := c'
  rw [Matrix.mul_apply, sum_colour, Matrix.smul_apply, smul_eq_mul]
  cases s <;> cases s' <;> simp [leftSigned]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem leftSigned_pow (X : Matrix (Fin 12) (Fin 12) ℚ) (m : ℕ) :
    leftSigned X ^ (m + 1) = (2 : ℚ) ^ m • leftSigned (X ^ (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Matrix.smul_mul, leftSigned_mul, smul_smul, ← pow_succ, pow_succ X (m + 1)]

theorem paley_col_zero (a : Fin 12) : paley a 0 = 1 := by revert a; decide

theorem paley_row_zero (r : Fin 12) : paley 0 r = 1 := by revert r; decide

theorem paleyTransfer_apply (a b : Fin 12) :
    paleyTransfer a b = (1 / 12 : ℚ) * ((paley a 1 * paleyTriple a 1 b : ℤ) : ℚ) := by
  simp only [paleyTransfer, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, paleyTransferInt,
    Matrix.diagonal_mul, paleyLeftSign, paleyMiddle_apply, eq_intCast]

/-- **One segment is `24` times the signed transfer matrix.** -/
theorem pathSegment_eq : pathSegment = (24 : ℚ) • leftSigned paleyTransfer := by
  ext c c'
  obtain ⟨s, a, u⟩ := c
  obtain ⟨s', b, v⟩ := c'
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [pathSegment]
  rw [sum_colour]
  cases s <;> cases s' <;> simp [leftSigned, twinnedDouble, rightPin, leftPin]
  rw [paleyTransfer_apply, paley_col_zero]
  simp only [paleyTriple, paley_row_zero]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases u <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> ring

/-- **The transfer identity of the pinned path.** The binary of the path with `m + 1` segments
between its two marks is `24^(m+1) 2^m` times the signed power `A^(m+1)` of the transfer
matrix. -/
theorem pathSegment_pow (m : ℕ) :
    pathSegment ^ (m + 1) = ((24 : ℚ) ^ (m + 1) * 2 ^ m) • leftSigned
        (paleyTransfer ^ (m + 1)) := by
  rw [pathSegment_eq, smul_pow, leftSigned_pow, smul_smul]

/-- **The pinned path binaries lie on pairwise distinct rays.** Paths of different lengths,
with all pins and both marks on one face, have binaries between the marks that are not
proportional. -/
theorem pathSegment_pow_ne_smul {m m' : ℕ} (hmm : m ≠ m') (c : ℚ) :
    pathSegment ^ (m + 1) ≠ c • pathSegment ^ (m' + 1) := by
  intro h
  rw [pathSegment_pow, pathSegment_pow, smul_smul] at h
  have hk : ((24 : ℚ) ^ (m + 1) * 2 ^ m) ≠ 0 := by positivity
  refine paleyTransfer_pow_ne_smul_pow (m := m + 1) (m' := m' + 1) (by omega)
    ((24 ^ (m + 1) * 2 ^ m)⁻¹ * (c * (24 ^ (m' + 1) * 2 ^ m'))) ?_
  ext a b
  have e := congrFun (congrFun h (false, a, false)) (false, b, false)
  simp only [Matrix.smul_apply, smul_eq_mul, leftSigned_apply, Bool.toNat_false, add_zero, pow_zero,
    one_mul] at e
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← e, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

end SymPlGH.Paper.RealHadamard

module

public import SymPlGH.Hardness.Ordinary.GradedLibrary
public import SymPlGH.Hardness.Ordinary.OddLines
public import SymPlGH.Hardness.Ordinary.EvenPump
public import SymPlGH.Hardness.Ordinary.Necessity

@[expose] public section

attribute [local simp] Function.swap

/-!
# Odd invertibles, even families and pumps in the class library

Corollary 31.5, on the class matrices of
`GradedLibrary`.

* `oddMonoid`: scalar multiples of class matrices of actual binaries of
  type `(1, h - 1)` (odd at both ends, the second end conjugated). It is a
  monoid: series composition at a neutral junction, and the odd path is
  `tq · I` (Section 6).
* `evenMonoid`: scalar multiples of class matrices of twin-constant actual
  binaries.
* The odd image `(Y A) ∘ A^{∘-1}`, with `A` the class matrix of the edge,
  of an odd class matrix is an even class matrix (series composition with
  the edge and parallel composition with the conjugate bundle).
* `X ↦ X ∘ C`, `C` the class matrix of the edge with `(h-2)/2` loops at the
  second end, normalized to diagonal one, sends even to odd (Theorem 30.1: for
  an even family through `I`, first multiply entrywise by `S`).

Assuming the even class matrices lie in a `J`-flat set (Corollary 31.5, in
`ScalarLines`), the invertible odd and even class matrices lie on finitely
many lines, irreducible families of either parity through `I` in the
closure are scalar, and the class matrix of an actual pump is singular.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom SymPlGH.TwoSorted
open scoped BigOperators Matrix

variable {q : ℕ} (P : Presentation q) (L : OrdLift P)

/-- The field of the presentation has characteristic zero. -/
theorem field_charZero : CharZero P.field.K := RingHom.charZero P.field.complexEmbedding

attribute [local instance] field_charZero

/-- The class matrix of the edge. -/
def classEdge : Matrix (Fin L.order) (Fin L.order) P.field.K := res P L (edge P)

/-- Its entrywise inverse. -/
def classEdgeInv : Matrix (Fin L.order) (Fin L.order) P.field.K := fun i j => (classEdge P L i j)⁻¹

/-- Every class edge entry is nonzero. -/
theorem classEdge_ne_zero (i j : Fin L.order) : classEdge P L i j ≠ 0 := by
  intro h
  have := OrdinaryLift.entry_ne_zero (M := edge P) L (classRep P L i) (classRep P L j)
  exact this (by rw [show edge P (classRep P L i) (classRep P L j) = 0 from h, map_zero])

/-- Every class edge entry times its inverse entry is one. -/
theorem classEdge_mul_inv (i j : Fin L.order) : classEdge P L i j * classEdgeInv P L i j = 1 :=
  mul_inv_cancel₀ (classEdge_ne_zero P L i j)

/-- The common value of the `h`-th powers of the edge entries. -/
def edgePowScalar : P.field.K := classEdge P L ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩ ^ L.period

/-- Every class edge entry raised to the period is the edge power scalar. -/
theorem classEdge_pow_period (i j : Fin L.order) :
    classEdge P L i j ^ L.period = edgePowScalar P L := by
  apply P.field.complexEmbedding.injective
  rw [edgePowScalar, map_pow, map_pow]
  have h1 := OrdinaryLift.entry_pow_period (M := edge P) L (classRep P L i) (classRep P L j)
  have h2 := OrdinaryLift.entry_pow_period (M := edge P) L (classRep P L ⟨0, L.order_pos⟩)
    (classRep P L ⟨0, L.order_pos⟩)
  exact h1.trans h2.symm

/-- The edge power scalar is nonzero. -/
theorem edgePowScalar_ne_zero : edgePowScalar P L ≠ 0 :=
  pow_ne_zero _ (classEdge_ne_zero P L _ _)

/-- The `(p - 1)`-st power of a class edge entry is the edge power scalar times its inverse. -/
theorem classEdge_pow_pred (i j : Fin L.order) :
    classEdge P L i j ^ (L.period - 1) = edgePowScalar P L * classEdgeInv P L i j := by
  have h := classEdge_pow_period P L i j
  have hp := L.period_pos
  rw [← Nat.sub_add_cancel hp, pow_succ] at h
  rw [← h, classEdgeInv, mul_assoc, mul_inv_cancel₀ (classEdge_ne_zero P L i j), mul_one]

/-- The `(p - 1)`-st entrywise power of the edge lies in the library of type `(p - 1, p - 1)`. -/
theorem lib_edgePred : (Matrix.of fun i j => edge P i j ^ (L.period - 1)) ∈
    Lib P L (L.period - 1) (L.period - 1) := by
  have h := lib_pow (lib_edge P L) (L.period - 2)
  have e : L.period - 2 + 1 = L.period - 1 := by have := L.two_le_period; omega
  rw [e, one_mul] at h
  exact h

/-- The class matrix of the odd path is `r` times the class edge times its `(p - 1)`-st power. -/
theorem res_oddPath_eq :
    res P L (oddPath P L) = (L.rowSize : P.field.K) • (classEdge P L *
      Matrix.of fun i j => classEdge P L i j ^ (L.period - 1)) := by
  rw [oddPath, res_mul (b := 1) (c := L.period - 1) (by
      rw [Nat.add_sub_cancel' (L.period_pos)]; exact Nat.mod_self _)
    (covR_edge P L) (lib_edgePred P L).2.1]
  rfl

/-- The class matrix of the edge is invertible (Theorem 30.1: `S` is Hadamard). -/
theorem classEdge_isUnit : IsUnit (classEdge P L) := by
  set A' : Matrix (Fin L.order) (Fin L.order) P.field.K :=
    ((L.rowSize : P.field.K) * (pathScalar P L)⁻¹) •
      Matrix.of fun i j => classEdge P L i j ^ (L.period - 1)
  have hκ := pathScalar_ne_zero P L
  have ht : (L.rowSize : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  have h : classEdge P L * A' = 1 := by
    have e := res_oddPath_eq P L
    rw [res_oddPath] at e
    have e2 := congrArg (fun Z => (L.rowSize : P.field.K)⁻¹ • Z) e
    simp only [smul_smul, inv_mul_cancel₀ ht, one_smul] at e2
    rw [Matrix.mul_smul, ← e2, smul_smul]
    rw [show (L.rowSize : P.field.K) * (pathScalar P L)⁻¹ * ((L.rowSize : P.field.K)⁻¹ *
      pathScalar P L) = 1 by field_simp, one_smul]
  exact ⟨⟨_, _, h, mul_eq_one_comm.mp h⟩, rfl⟩

/-! ### The two monoids -/

/-- Odd class matrices: scalar multiples of class matrices of actual
binaries of type `(1, h - 1)`. -/
def oddMonoid : Submonoid (Matrix (Fin L.order) (Fin L.order) P.field.K) where
  carrier := {Y | ∃ T ∈ Lib P L 1 (L.period - 1), ∃ c : P.field.K, Y = c • res P L T}
  one_mem' := ⟨oddPath P L, oddPath_mem P L, (pathScalar P L)⁻¹, by
    rw [res_oddPath, smul_smul, inv_mul_cancel₀ (pathScalar_ne_zero P L), one_smul]⟩
  mul_mem' := by
    rintro _ _ ⟨T, hT, c, rfl⟩ ⟨U, hU, d, rfl⟩
    refine ⟨T * U, lib_mul hT hU, c * d * (L.rowSize : P.field.K)⁻¹, ?_⟩
    have ht : (L.rowSize : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
    rw [res_mul (b := L.period - 1) (c := 1) (by
        rw [Nat.sub_add_cancel L.period_pos]; exact Nat.mod_self _) hT.2.2 hU.2.1,
      smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp

/-- Even class matrices: scalar multiples of class matrices of
twin-constant actual binaries. -/
def evenMonoid : Submonoid (Matrix (Fin L.order) (Fin L.order) P.field.K) where
  carrier := {X | ∃ T ∈ Lib P L 0 0, ∃ c : P.field.K, X = c • res P L T}
  one_mem' := by
    have hm := lib_hadamard (oddPath_mem P L) (lib_transpose (oddPath_mem P L))
    have hp := L.period_pos
    have hm' := lib_congr (a' := 0) (b' := 0) (by rw [Nat.add_sub_cancel' hp]; simp)
      (by rw [Nat.sub_add_cancel hp]; simp) hm
    refine ⟨_, hm', (pathScalar P L ^ 2)⁻¹, ?_⟩
    rw [res_hadamard, res_transpose, res_oddPath]
    ext i j
    by_cases hij : i = j
    · subst hij
      have := pathScalar_ne_zero P L
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      field_simp
    · simp [Matrix.one_apply_ne hij]
  mul_mem' := by
    rintro _ _ ⟨T, hT, c, rfl⟩ ⟨U, hU, d, rfl⟩
    refine ⟨T * U, lib_mul hT hU, c * d * (L.rowSize : P.field.K)⁻¹, ?_⟩
    have ht : (L.rowSize : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
    rw [res_mul (b := 0) (c := 0) (by simp) hT.2.2 hU.2.1,
      smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp

/-- **The odd image of an odd class matrix is even** (series composition
with the edge, then parallel composition with the conjugate bundle). -/
theorem oddImage_oddMonoid {Y : Matrix (Fin L.order) (Fin L.order) P.field.K}
    (hY : Y ∈ oddMonoid P L) :
    ∃ E ∈ Lib P L 0 0, ∃ c : P.field.K,
      oddImage (classEdge P L) (classEdgeInv P L) Y = c • res P L E := by
  obtain ⟨T, hT, c, rfl⟩ := hY
  have hp := L.period_pos
  have hTE := lib_mul hT (lib_edge P L)
  have hE := lib_hadamard hTE (lib_edgePred P L)
  have hE0 := lib_congr (a' := 0) (b' := 0) (by rw [Nat.add_sub_cancel' hp]; simp)
    (by rw [Nat.add_sub_cancel' hp]; simp) hE
  refine ⟨_, hE0, c * ((L.rowSize : P.field.K) * edgePowScalar P L)⁻¹, ?_⟩
  have ht : (L.rowSize : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  have hσ := edgePowScalar_ne_zero P L
  rw [res_hadamard, res_mul (b := L.period - 1) (c := 1) (by
      rw [Nat.sub_add_cancel hp]; exact Nat.mod_self _) hT.2.2 (covL_edge P L)]
  ext i j
  simp only [oddImage, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.smul_mul]
  have e := classEdge_pow_pred P L i j
  change _ = _ * (_ * (res P L T * classEdge P L) i j * classEdge P L i j ^ (L.period - 1))
  rw [e]
  field_simp

/-! ### Even to odd -/

/-- The period of the lift is even. -/
theorem period_even : 2 ∣ L.period := L.toPeriodicLift.period_even.two_dvd

/-- The number of loops making the second end of `T ∘ edge` of type `h - 1`. -/
def loopCount : ℕ := L.period / 2 - 1

/-- The loop count satisfies `1 + 2 l = p - 1`. -/
theorem loopCount_spec : 1 + 2 * loopCount P L = L.period - 1 := by
  obtain ⟨m, hm⟩ := period_even P L
  have h2 := L.two_le_period
  unfold loopCount
  omega

/-- The class matrix of `T ↦ T ∘ edge` with `loopCount` loops at the
second end, before normalization. -/
def evenToOddRaw : Matrix (Fin L.order) (Fin L.order) P.field.K :=
  fun i j => classEdge P L i j * classEdge P L j j ^ loopCount P L

/-- Its common diagonal value. -/
def evenToOddScalar : P.field.K := evenToOddRaw P L ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩

/-- With unit core diagonal, the raw even-to-odd matrix has constant diagonal. -/
theorem evenToOddRaw_diag (hdiag : ∀ a, L.core a a = 1) (i : Fin L.order) :
    evenToOddRaw P L i i = evenToOddScalar P L := by
  apply P.field.complexEmbedding.injective
  have key : ∀ k : Fin L.order, P.field.complexEmbedding (evenToOddRaw P L k k) =
      L.scale ^ (loopCount P L + 1) := by
    intro k
    simp only [evenToOddRaw, map_mul, map_pow]
    have e : P.field.complexEmbedding (classEdge P L k k) =
        L.scale * L.rowPhase (classRep P L k) * L.rowPhase (classRep P L k) *
          L.core (L.rowClass (classRep P L k)) (L.rowClass (classRep P L k)) :=
      edge_entry P L _ _
    rw [e, hdiag, mul_one, ← pow_succ']
    have hph : (L.rowPhase (classRep P L k) * L.rowPhase (classRep P L k)) ^ (loopCount P L + 1) = 1 := by
      rw [← sq, ← pow_mul]
      have : 2 * (loopCount P L + 1) = L.period := by have := loopCount_spec P L; omega
      rw [this, phase_pow_period]
    rw [mul_assoc, mul_pow, hph, mul_one]
  rw [key, evenToOddScalar, key]

/-- The even-to-odd scalar is nonzero. -/
theorem evenToOddScalar_ne_zero : evenToOddScalar P L ≠ 0 :=
  mul_ne_zero (classEdge_ne_zero P L _ _) (pow_ne_zero _ (classEdge_ne_zero P L _ _))

/-- The even-to-odd multiplier `C`, of diagonal one. -/
def evenToOdd : Matrix (Fin L.order) (Fin L.order) P.field.K :=
  (evenToOddScalar P L)⁻¹ • evenToOddRaw P L

/-- With unit core diagonal, the even-to-odd matrix has unit diagonal. -/
theorem evenToOdd_diag (hdiag : ∀ a, L.core a a = 1) (i : Fin L.order) : evenToOdd P L i i = 1 := by
  simp [evenToOdd, evenToOddRaw_diag P L hdiag, inv_mul_cancel₀ (evenToOddScalar_ne_zero P L)]

/-- Every even-to-odd entry is nonzero. -/
theorem evenToOdd_ne_zero (i j : Fin L.order) : evenToOdd P L i j ≠ 0 := by
  simp only [evenToOdd, Matrix.smul_apply, smul_eq_mul, evenToOddRaw]
  exact mul_ne_zero (inv_ne_zero (evenToOddScalar_ne_zero P L))
    (mul_ne_zero (classEdge_ne_zero P L _ _) (pow_ne_zero _ (classEdge_ne_zero P L _ _)))

/-- **(Corollary 31.5)**: multiplying an even class matrix entrywise by `C`
gives an odd one. -/
theorem evenToOdd_mem {X : Matrix (Fin L.order) (Fin L.order) P.field.K} (hX : X ∈ evenMonoid P L) :
    (Matrix.of fun i j => X i j * evenToOdd P L i j) ∈ oddMonoid P L := by
  obtain ⟨T, hT, c, rfl⟩ := hX
  have hTe := lib_hadamard hT (lib_edge P L)
  have hl := lib_loops hTe 0 (loopCount P L)
  simp only [mul_zero, add_zero] at hl
  rw [loopCount_spec] at hl
  refine ⟨_, hl, c * (evenToOddScalar P L)⁻¹, ?_⟩
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, evenToOdd, evenToOddRaw, res,
    pow_zero, one_mul, classEdge]
  ring

/-! ### Conclusions from a `J`-flat set of even class matrices -/

variable {P L}

/-- The hypothesis supplied by Corollary 31.5: scalar multiples of the
even class matrices lie in a `J`-flat set. -/
def EvenInFlat (Z : Set (Matrix (Fin L.order) (Fin L.order) P.field.K)) : Prop :=
  JFlat Z ∧ ∀ E ∈ Lib P L 0 0, ∀ c : P.field.K, c • res P L E ∈ Z

/-- The odd image of an even member of the flat set lies in the flat set. -/
theorem oddImage_mem_flat {Z} (hZ : EvenInFlat (L := L) Z) {Y} (hY : Y ∈ oddMonoid P L) :
    oddImage (classEdge P L) (classEdgeInv P L) Y ∈ Z := by
  obtain ⟨E, hE, c, h⟩ := oddImage_oddMonoid P L hY
  rw [h]; exact hZ.2 E hE c

/-- **(Corollary 31.5)**: the invertible odd class matrices lie on finitely
many lines. -/
theorem oddMonoid_finite_lines {Z} (hZ : EvenInFlat (L := L) Z) :
    ∃ F : Finset (Matrix (Fin L.order) (Fin L.order) P.field.K),
      ∀ Y ∈ oddMonoid P L, IsUnit Y → ∃ G ∈ F, Y ∈ scalarLine G :=
  odd_units_finite_lines _ _ (classEdge_isUnit P L) (classEdge_mul_inv P L) hZ.1 _
    fun _ hY => oddImage_mem_flat hZ hY

/-- **(Corollary 31.5)**: the invertible even class matrices lie on finitely
many lines. -/
theorem evenMonoid_finite_lines (hdiag : ∀ a, L.core a a = 1) {Z} (hZ : EvenInFlat (L := L) Z) :
    ∃ F : Finset (Matrix (Fin L.order) (Fin L.order) P.field.K),
      ∀ X ∈ evenMonoid P L, IsUnit X → ∃ G ∈ F, X ∈ scalarLine G :=
  even_units_finite_lines _ _ _ (classEdge_isUnit P L) (classEdge_mul_inv P L)
    (evenToOdd_diag P L hdiag) (evenToOdd_ne_zero P L) hZ.1 _
    fun _ hX => oddImage_mem_flat hZ (evenToOdd_mem P L hX)

/-- **(Corollary 31.5)**: an irreducible family through `I` in the closure of
the odd class matrices is scalar, also at singular points. -/
theorem oddClosure_family_scalar {Z} (hZ : EvenInFlat (L := L) Z)
    (T : Set (Matrix (Fin L.order) (Fin L.order) P.field.K))
    (hT : @IsIrreducible _ (matrixFrameTopology _ _) T) (one : 1 ∈ T)
    (hsub : T ⊆ @closure _ (matrixFrameTopology _ _) (oddMonoid P L : Set _)) :
    T ⊆ scalarLine 1 := by
  apply oddFamily_scalar _ _ (classEdge_isUnit P L) (classEdge_mul_inv P L) hZ.1 T hT one
  intro Y hY
  have hcl := @closure_minimal _ (matrixFrameTopology _ _) (oddMonoid P L : Set _) _
    (fun Y hY => oddImage_mem_flat hZ hY) (isClosed_oddImage_preimage _ _ hZ.1.1)
  exact hcl (hsub hY)

/-- **(Corollary 31.5)**: an irreducible family through `I` in the closure of
the even class matrices is scalar. -/
theorem evenClosure_family_scalar (hdiag : ∀ a, L.core a a = 1) {Z} (hZ : EvenInFlat (L := L) Z)
    (T : Set (Matrix (Fin L.order) (Fin L.order) P.field.K))
    (hT : @IsIrreducible _ (matrixFrameTopology _ _) T) (one : 1 ∈ T)
    (hsub : T ⊆ @closure _ (matrixFrameTopology _ _) (evenMonoid P L : Set _)) :
    T ⊆ scalarLine 1 := by
  apply evenFamily_scalar _ _ _ (classEdge_isUnit P L) (classEdge_mul_inv P L)
    (evenToOdd_diag P L hdiag) (evenToOdd_ne_zero P L) hZ.1 T hT one
  intro Y hY
  have hcl := @closure_minimal _ (matrixFrameTopology _ _) (evenMonoid P L : Set _) _
    (fun X hX => oddImage_mem_flat hZ (evenToOdd_mem P L hX))
    (isClosed_evenImage_preimage _ _ _ hZ.1.1)
  exact hcl (hsub hY)

end SymPlGH.Hardness.Ordinary

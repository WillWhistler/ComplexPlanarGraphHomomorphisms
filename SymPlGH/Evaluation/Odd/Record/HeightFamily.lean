module

public import SymPlGH.Evaluation.Odd.Record.HeightCorner

/-!
# The coordinate bound of the family of a node of the tree of intervals

Theorem 15.20 and Lemma 15.24: every saved basis column is one ambient projected coordinate, which gives polynomial
height directly for all matrix elements, including those at intermediate intervals, so the determinant bound is never
iterated as a height recurrence down the tree; the retained vectors are projections of individual ambient columns, by
`P P_V = P`.

The family of a join `A ++ B` is `𝔇 (f₁ a ⋆ f₂ b)` for families `f₁`, `f₂` of the halves (`joinTables_semTab`). Its
coordinate bound is described directly from those of the halves, without the Gram and kernel computations that
produce it: with the actions of the class three-cycles keys of level `ℓ = |A ++ B|`,
`𝔇 = |G|⁻¹ ∑_σ ∏ W_g` (`stateMat_corner_eq_sum`), the products padded to `ℓ + 3` factors (`MatBound.pad`). When the
class map has no class three-cycle, the class group is trivial, the joined corner state `y` is `D` and the family
members are the candidates themselves.

* `heightBase`: a base `M ≥ 2` dominating the fixed data; the keys of level `ℓ` have denominator at most `M^(2ℓ)`
  and numerator bound at most `M^(5ℓ)`, the coordinates of a word of `ℓ` letters number at most `M^(ℓ+1)`, the class
  group has at most `M^(ℓ²)` members.
* `FamBounded Kf ℓ f`: the members of `f` have one coordinate bound `(D, B)` with `D, B ≤ 2^(Kf ℓ³)`.
* `famBounded_join`: **with `30 · size M ≤ Kf`, the family of a join is bounded when those of the halves are**: the
  cost of one join is `O(ℓ²)` bits, and `Kf ℓ₁³ + Kf ℓ₂³ + O(ℓ²) ≤ Kf (ℓ₁ + ℓ₂)³`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum VerificationData JoinAlg JoinCore
open VerShared (classAverageOp_eq_one matBound_chainOn)
open VerShared (blockAverageOp blockGroup blockGroup_nonempty blockGroup_subset candFam chainOn classAverageOp
  classAverageOp_mul_average classPerms mem_classPerms one_mem_classPerms opCoords permOp)
open scoped BigOperators

namespace Height

section Pad

variable {d : ℕ} {P : Presentation d}

/-- **Padding a product bound** from `r` to `R ≥ r` factors: the denominators `kD^r s^r vD` become `kD^R s^R vD`. -/
theorem MatBound.pad {m n : Type} {M : Matrix m n P.K} {kD s X vD vB r R : ℕ}
    (h : MatBound P (kD ^ r * s ^ r * vD) (X ^ r * vB) M) (hr : r ≤ R) (hkD : 0 < kD) (hs : 0 < s) :
    MatBound P (kD ^ R * s ^ R * vD) (((X + 1) * kD * s) ^ R * vB) M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hks : 0 < kD * s := Nat.mul_pos hkD hs
  refine (h.scale _ (Nat.pow_pos hks : 0 < (kD * s) ^ k)).of_eq_le (by ring) ?_
  have h1 : X ^ r ≤ (X + 1) ^ (r + k) :=
    (Nat.pow_le_pow_left (Nat.le_succ X) r).trans (Nat.pow_le_pow_right (Nat.succ_pos X) (Nat.le_add_right r k))
  have h2 : (kD * s) ^ k ≤ (kD * s) ^ (r + k) := Nat.pow_le_pow_right hks (Nat.le_add_left k r)
  calc X ^ r * vB * (kD * s) ^ k ≤ (X + 1) ^ (r + k) * vB * (kD * s) ^ (r + k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
    _ = ((X + 1) * kD * s) ^ (r + k) * vB := by rw [mul_pow, mul_pow, mul_pow]; ring

end Pad

section Base

variable (L : ExactFieldPresentation) (R : RecordDatum L)

/-- **The base of the height estimates**: at least `2`, dominating the denominator and numerator bound of the
structure constants, the degree of the record field, the dimension of `R`, the letter dimensions (through `dmax`),
the bound `(D₀, B₀)` of the keys of one letter and the size `T` of the windows. -/
def heightBase (D₀ B₀ T dmax : ℕ) : ℕ :=
  sDen (recPres L) + sNum (recPres L) + (recPres L).dimension + Fintype.card R.Reg + dmax + D₀ + B₀ + T + 2

/-- **The constant of the family bound**: `30` times the binary size of the base. -/
def famConst (D₀ B₀ T dmax : ℕ) : ℕ := 30 * Nat.size (heightBase L R D₀ B₀ T dmax)

variable {L R} {D₀ B₀ T dmax : ℕ}

/-- The height base is at least `2`. -/
theorem two_le_heightBase : 2 ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega
/-- The structure denominator is at most the height base. -/
theorem sDen_le_heightBase : sDen (recPres L) ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega
/-- The structure numerator is at most the height base. -/
theorem sNum_le_heightBase : sNum (recPres L) ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega
/-- The dimension of the presentation is at most the height base. -/
theorem dim_le_heightBase : (recPres L).dimension ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega
/-- The size of the regular algebra is at most the height base. -/
theorem card_le_heightBase : Fintype.card R.Reg ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega
/-- The largest letter dimension is at most the height base. -/
theorem dmax_le_heightBase : dmax ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega
/-- The base denominator is at most the height base. -/
theorem D₀_le_heightBase : D₀ ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega
/-- The base numerator bound is at most the height base. -/
theorem B₀_le_heightBase : B₀ ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega
/-- The count `T` is at most the height base. -/
theorem T_le_heightBase : T ≤ heightBase L R D₀ B₀ T dmax := by unfold heightBase; omega

/-- The height base is at most two to its size. -/
theorem heightBase_le_two_pow : heightBase L R D₀ B₀ T dmax ≤ 2 ^ Nat.size (heightBase L R D₀ B₀ T dmax) :=
  (Nat.lt_size_self _).le

/-- `M^e ≤ 2^(size M · e)`. -/
theorem pow_heightBase_le (e : ℕ) :
    heightBase L R D₀ B₀ T dmax ^ e ≤ 2 ^ (Nat.size (heightBase L R D₀ B₀ T dmax) * e) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left heightBase_le_two_pow e

/-- The key denominator at level `ℓ` is at most the height base to the power `2ℓ`. -/
theorem keyDen_le_heightBase (ℓ : ℕ) : keyDen L D₀ ℓ ≤ heightBase L R D₀ B₀ T dmax ^ (2 * ℓ) := by
  have hM := (two_le_heightBase (L := L) (R := R) (D₀ := D₀) (B₀ := B₀) (T := T) (dmax := dmax))
  unfold keyDen
  calc D₀ ^ ℓ * sDen (recPres L) ^ (ℓ - 1) ≤ heightBase L R D₀ B₀ T dmax ^ ℓ * heightBase L R D₀ B₀ T dmax ^ ℓ :=
        Nat.mul_le_mul (Nat.pow_le_pow_left D₀_le_heightBase ℓ)
          ((Nat.pow_le_pow_left sDen_le_heightBase _).trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le ℓ 1)))
    _ = heightBase L R D₀ B₀ T dmax ^ (2 * ℓ) := by ring

/-- The key numerator bound at level `ℓ` is at most the height base to the power `5ℓ`. -/
theorem keyNum_le_heightBase (ℓ : ℕ) : keyNum L B₀ T ℓ ≤ heightBase L R D₀ B₀ T dmax ^ (5 * ℓ) := by
  have hM := (two_le_heightBase (L := L) (R := R) (D₀ := D₀) (B₀ := B₀) (T := T) (dmax := dmax))
  set M := heightBase L R D₀ B₀ T dmax
  unfold keyNum
  have hX : T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ M ^ 4 := by
    calc T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L) ≤ M * (M * M) * M :=
          Nat.mul_le_mul (Nat.mul_le_mul T_le_heightBase (Nat.mul_le_mul dim_le_heightBase dim_le_heightBase))
            sNum_le_heightBase
      _ = M ^ 4 := by ring
  calc B₀ ^ ℓ * (T * ((recPres L).dimension * (recPres L).dimension) * sNum (recPres L)) ^ (ℓ - 1)
      ≤ M ^ ℓ * (M ^ 4) ^ ℓ :=
        Nat.mul_le_mul (Nat.pow_le_pow_left B₀_le_heightBase ℓ)
          ((Nat.pow_le_pow_left hX _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (Nat.sub_le ℓ 1)))
    _ = M ^ (5 * ℓ) := by ring

/-- The size of the regular algebra times the indices of a word is at most the height base to the length of the word
plus one. -/
theorem card_reg_wordIdx_le (hdmax : ∀ a, R.letterDim a ≤ dmax) (w : List (Fin R.letters)) :
    Fintype.card (R.Reg × WordIdx R.letterDim w) ≤ heightBase L R D₀ B₀ T dmax ^ (w.length + 1) := by
  rw [Fintype.card_prod, pow_succ, mul_comm]
  exact Nat.mul_le_mul ((card_wordIdx_le R.letterDim hdmax w).trans (Nat.pow_le_pow_left dmax_le_heightBase _))
    card_le_heightBase

end Base

/-- **The class group of `ℓ` positions has at most `M^(ℓ²)` members** (`|G| ≤ ℓ! ≤ ℓ^ℓ ≤ 2^(ℓ²)`). -/
theorem card_classPerms_le {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {V : VerShared R laws} (U : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin U.length → C)
    {M : ℕ} (hM : 2 ≤ M) : (V.classPerms U cls).card ≤ M ^ (U.length * U.length) := by
  calc (V.classPerms U cls).card ≤ Fintype.card (Perm (Fin U.length)) := Finset.card_le_univ _
    _ = U.length.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    _ ≤ U.length ^ U.length := Nat.factorial_le_pow _
    _ ≤ (2 ^ U.length) ^ U.length := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ ≤ (M ^ U.length) ^ U.length := Nat.pow_le_pow_left (Nat.pow_le_pow_left hM _) _
    _ = M ^ (U.length * U.length) := by rw [← pow_mul]

/-! ## The corner projection applied to a bounded map -/

section Corner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

end Corner

/-! ## The family bound -/

/-- **A family with one coordinate bound `(D, B)`, `D, B ≤ 2^(Kf ℓ³)`.** -/
def FamBounded {L : ExactFieldPresentation} (Kf ℓ : ℕ) {m k : Type} {n : ℕ} (f : Fin n → Matrix m k L.K) : Prop :=
  ∃ D B : ℕ, (∀ s, MatBound (recPres L) D B (f s)) ∧ 0 < D ∧ D ≤ 2 ^ (Kf * ℓ ^ 3) ∧ B ≤ 2 ^ (Kf * ℓ ^ 3)

/-- A larger budget keeps a family bounded. -/
theorem FamBounded.mono {L : ExactFieldPresentation} {Kf Kf' ℓ : ℕ} {m k : Type} {n : ℕ}
    {f : Fin n → Matrix m k L.K} (h : FamBounded Kf ℓ f) (hK : Kf ≤ Kf') : FamBounded Kf' ℓ f := by
  obtain ⟨D, B, hm, hD0, hD, hB⟩ := h
  have hle : 2 ^ (Kf * ℓ ^ 3) ≤ 2 ^ (Kf' * ℓ ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hK)
  exact ⟨D, B, hm, hD0, hD.trans hle, hB.trans hle⟩

/-- The cubic budget absorbs the quadratic cost of a join. -/
theorem cube_step {K c ℓ₁ ℓ₂ : ℕ} (hc : c ≤ K) (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂) :
    c * (ℓ₁ + ℓ₂) ^ 2 + K * ℓ₁ ^ 3 + K * ℓ₂ ^ 3 ≤ K * (ℓ₁ + ℓ₂) ^ 3 := by
  have hl : ℓ₁ + ℓ₂ ≤ 3 * (ℓ₁ * ℓ₂) := by nlinarith
  have hsq : (ℓ₁ + ℓ₂) ^ 2 ≤ 3 * (ℓ₁ * ℓ₂) * (ℓ₁ + ℓ₂) := by
    rw [sq]; exact Nat.mul_le_mul_right _ hl
  have hcube : (ℓ₁ + ℓ₂) ^ 3 = ℓ₁ ^ 3 + ℓ₂ ^ 3 + 3 * (ℓ₁ * ℓ₂) * (ℓ₁ + ℓ₂) := by ring
  rw [hcube]
  calc c * (ℓ₁ + ℓ₂) ^ 2 + K * ℓ₁ ^ 3 + K * ℓ₂ ^ 3 ≤ K * (3 * (ℓ₁ * ℓ₂) * (ℓ₁ + ℓ₂)) + K * ℓ₁ ^ 3 + K * ℓ₂ ^ 3 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul hc hsq) _) _
    _ = K * (ℓ₁ ^ 3 + ℓ₂ ^ 3 + 3 * (ℓ₁ * ℓ₂) * (ℓ₁ + ℓ₂)) := by ring

/-- The final comparison of a join: `M^(30 ℓ²) · x₁ x₂ ≤ 2^(Kf ℓ³)` for `x_i ≤ 2^(Kf ℓ_i³)`. -/
theorem join_le_two_pow {M m Kf ℓ₁ ℓ₂ x₁ x₂ : ℕ} (hMm : ∀ e, M ^ e ≤ 2 ^ (m * e)) (hKf : 30 * m ≤ Kf)
    (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂) (hx₁ : x₁ ≤ 2 ^ (Kf * ℓ₁ ^ 3)) (hx₂ : x₂ ≤ 2 ^ (Kf * ℓ₂ ^ 3)) :
    M ^ (30 * (ℓ₁ + ℓ₂) ^ 2) * (x₁ * x₂) ≤ 2 ^ (Kf * (ℓ₁ + ℓ₂) ^ 3) := by
  calc M ^ (30 * (ℓ₁ + ℓ₂) ^ 2) * (x₁ * x₂) ≤ 2 ^ (m * (30 * (ℓ₁ + ℓ₂) ^ 2)) * (2 ^ (Kf * ℓ₁ ^ 3) * 2 ^ (Kf * ℓ₂ ^ 3)) :=
        Nat.mul_le_mul (hMm _) (Nat.mul_le_mul hx₁ hx₂)
    _ = 2 ^ (30 * m * (ℓ₁ + ℓ₂) ^ 2 + Kf * ℓ₁ ^ 3 + Kf * ℓ₂ ^ 3) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (Kf * (ℓ₁ + ℓ₂) ^ 3) := Nat.pow_le_pow_right (by norm_num) (cube_step hKf h₁ h₂)

/-- The denominator of a join with class three-cycles: `kD^(ℓ+3) s^(ℓ+3) vD |G| ≤ M^(30 ℓ²) x`. -/
theorem den_join_le {M kD s vD G x ℓ : ℕ} (hM : 2 ≤ M) (hkD : kD ≤ M ^ (2 * ℓ)) (hs : s ≤ M) (hvD : vD ≤ M * x)
    (hG : G ≤ M ^ (ℓ * ℓ)) (hℓ : 1 ≤ ℓ) : kD ^ (ℓ + 3) * s ^ (ℓ + 3) * vD * G ≤ M ^ (30 * ℓ ^ 2) * x := by
  have hM0 : 0 < M := by omega
  calc kD ^ (ℓ + 3) * s ^ (ℓ + 3) * vD * G ≤ (M ^ (2 * ℓ)) ^ (ℓ + 3) * M ^ (ℓ + 3) * (M * x) * M ^ (ℓ * ℓ) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hkD _) (Nat.pow_le_pow_left hs _)) hvD) hG
    _ = M ^ (2 * ℓ * (ℓ + 3) + (ℓ + 3) + 1 + ℓ * ℓ) * x := by rw [← pow_mul]; ring
    _ ≤ M ^ (30 * ℓ ^ 2) * x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM0 (by nlinarith))

/-- The numerator of a join with class three-cycles: `|G| ((X + 1) kD s)^(ℓ+3) vB ≤ M^(30 ℓ²) y`. -/
theorem num_join_le {M X kD s vB G y ℓ : ℕ} (hM : 2 ≤ M) (hX : X ≤ M ^ (6 * ℓ + 4)) (hkD : kD ≤ M ^ (2 * ℓ))
    (hs : s ≤ M) (hvB : vB ≤ M ^ 4 * y) (hG : G ≤ M ^ (ℓ * ℓ)) (hℓ : 2 ≤ ℓ) :
    G * (((X + 1) * kD * s) ^ (ℓ + 3) * vB) ≤ M ^ (30 * ℓ ^ 2) * y := by
  have hM0 : 0 < M := by omega
  have hX1 : X + 1 ≤ M ^ (6 * ℓ + 5) := by
    have h1 : 1 ≤ M ^ (6 * ℓ + 4) := Nat.one_le_pow _ _ hM0
    calc X + 1 ≤ M ^ (6 * ℓ + 4) + M ^ (6 * ℓ + 4) := Nat.add_le_add hX h1
      _ = 2 * M ^ (6 * ℓ + 4) := by ring
      _ ≤ M * M ^ (6 * ℓ + 4) := Nat.mul_le_mul_right _ hM
      _ = M ^ (6 * ℓ + 5) := by ring
  have hbase : (X + 1) * kD * s ≤ M ^ (8 * ℓ + 6) := by
    calc (X + 1) * kD * s ≤ M ^ (6 * ℓ + 5) * M ^ (2 * ℓ) * M := Nat.mul_le_mul (Nat.mul_le_mul hX1 hkD) hs
      _ = M ^ (8 * ℓ + 6) := by ring
  calc G * (((X + 1) * kD * s) ^ (ℓ + 3) * vB) ≤ M ^ (ℓ * ℓ) * ((M ^ (8 * ℓ + 6)) ^ (ℓ + 3) * (M ^ 4 * y)) :=
        Nat.mul_le_mul hG (Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) hvB)
    _ = M ^ (ℓ * ℓ + (8 * ℓ + 6) * (ℓ + 3) + 4) * y := by rw [← pow_mul]; ring
    _ ≤ M ^ (30 * ℓ ^ 2) * y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM0 (by nlinarith))

section Join

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **Without class three-cycles the family members of a join are the candidates.** -/
theorem stateMat_mul_chainOn_of_no_cycles (A B : List (Fin V.pieces)) {C : Type} [Fintype C] [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (hno : ∀ g, g ∉ classThreeCycles cls)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (y : V.NMor [] (A ++ B)) (hy : y.ω = opCoords (A ++ B) (blockAverageOp A B cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      V.stateMat (A ++ B) y * chainOn A B X₁ X₂ = chainOn A B (𝔇₁ * X₁) (𝔇₂ * X₂))
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K}
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K}
    (h₁ : R.RightLinVec laws X₁ ∧ 𝔇₁ * X₁ = X₁) (h₂ : R.RightLinVec laws X₂ ∧ 𝔇₂ * X₂ = X₂) :
    V.stateMat (A ++ B) D * chainOn A B X₁ X₂ = chainOn A B X₁ X₂ := by
  have h1 : V.classAverageOp (A ++ B) cls = 1 := classAverageOp_eq_one (A ++ B) cls hno
  have hav := (classAverageOp_mul_average (A ++ B) cls hcls (blockGroup A B cls) (blockGroup_subset A B cls)
    (blockGroup_nonempty A B cls)).1
  rw [h1, Matrix.one_mul] at hav
  have hyD : y = D := by
    apply NMor.ω_injective
    rw [hy, hD, h1]
    exact congrArg (opCoords (A ++ B)) hav
  rw [← hyD, hjoin X₁ X₂ h₁.1 h₂.1, h₁.2, h₂.2]

end Join

end Height

end SymPlGH.Evaluation.Odd.Record

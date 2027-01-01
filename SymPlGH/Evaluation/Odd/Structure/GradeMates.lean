module

public import SymPlGH.Evaluation.Odd.Structure.OuterCarrierMates

/-!
# The charged carriers at grades `g` and `N − g` are mates (Section 15)

Theorem 15.11, Lemma 15.16, Theorem 15.1 (the
charge-typed letters `l(s, u)` with duals `l(s, −u)`).

For a charged passage with normal carrier blocks `M` whose Grams `E = M^* M` are projections and the
seam `M^N E = E`, the supported powers `S_g = M^g E` satisfy `S_g^* = S_{(N−1) g}` (`S_1^* = S_{N−1}`,
`supportedCarrierPower_pred`, and `S_a S_b = S_{a+b}`), and `S_{a + k N} = S_a`; so
`S_{N−g} = S_g^*` for `g ≤ N` (`supportedCarrierPower_sub_eq_conjTranspose`). If the passage blocks at
grade one are Hermitian, the carrier blocks are entrywise conjugate under exchange of the code points,
`M_{yx} = conj M_{xy}`, and so are their supported powers; hence the passage blocks at grade `N − g`
are the transposes of those at grade `g` (`passageBlock_mate_grade`): the carrier at grade `N − g` is
the genuine mate of the carrier at grade `g`, for every `g ≤ N`. Since the powers repeat with the
period (`carrierPowerPassage_modEq`), carriers at any two grades `x`, `y` with `x + y ≡ 0` are mates
(`passageBlock_mate_of_add`). At a support pair this gives the charged carriers of every grade, on
both sorts, with the carriers at opposite grades as mates (`OddSupportPair.chargedCarriers_mate`):
on the sort `O_L` the grades are `(N − 1) x` and `(N − 1) y`, again of sum `≡ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened

variable {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc] [DecidableEq Dc]

/-- **Supported powers at grades `g` and `N − g` are adjoint.** -/
theorem supportedCarrierPower_sub_eq_conjTranspose (M : Matrix Dc Dc ℂ) (normal : Mᴴ * M = M * Mᴴ)
    (idem : (Mᴴ * M) * (Mᴴ * M) = Mᴴ * M) {N : ℕ} (hN : 1 ≤ N)
    (seam : supportedCarrierPower M N = supportedCarrierPower M 0) {g : ℕ} (hg : g ≤ N) :
    supportedCarrierPower M (N - g) = (supportedCarrierPower M g)ᴴ := by
  have add := supportedCarrierPower_add M normal idem
  have one : supportedCarrierPower M 1 = M := supportedCarrierPower_one M normal idem
  have pred := supportedCarrierPower_pred M normal idem hN seam
  have period : ∀ a k, supportedCarrierPower M (a + k * N) = supportedCarrierPower M a := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a + (k + 1) * N = (a + k * N) + N by ring, ← add, seam, add, Nat.add_zero, ih]
  have adj : ∀ g, (supportedCarrierPower M g)ᴴ = supportedCarrierPower M ((N - 1) * g) := by
    intro g
    induction g with
    | zero =>
      simp only [supportedCarrierPower_zero, Nat.mul_zero, conjTranspose_mul, conjTranspose_conjTranspose]
    | succ g ih =>
      rw [← add g 1, conjTranspose_mul, one, ih, ← pred, add]
      congr 1
      ring
  rw [adj]
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · simp [seam]
  · obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
    rw [show (N - 1) * (m + 1) = (N - (m + 1)) + m * N by
      obtain ⟨t, rfl⟩ : ∃ t, N = t + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show t + 1 - (m + 1) = t - m by omega]
      have : m ≤ t := by omega
      zify [this]
      ring, period]

/-- Entrywise conjugation commutes with supported powers. -/
theorem supportedCarrierPower_map_conj (M : Matrix Dc Dc ℂ) (g : ℕ) :
    supportedCarrierPower (M.map (starRingEnd ℂ)) g = (supportedCarrierPower M g).map (starRingEnd ℂ) := by
  let φ := (starRingEnd ℂ).mapMatrix (m := Dc)
  have hφ : ∀ A : Matrix Dc Dc ℂ, A.map (starRingEnd ℂ) = φ A := fun _ => rfl
  have hstar : (M.map (starRingEnd ℂ))ᴴ = (Mᴴ).map (starRingEnd ℂ) := by
    ext i j
    simp [conjTranspose_apply]
  rw [supportedCarrierPower, supportedCarrierPower, hstar]
  simp only [hφ, map_mul, map_pow]

/-- **The carriers at grades `g` and `N − g` are mates**: the passage blocks at grade `N − g` are
the transposes of the opposite blocks at grade `g`. -/
theorem passageBlock_mate_grade {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ} (hN : 1 ≤ N)
    (laws : ChargedDualLaws T N) {g : ℕ} (hg : g ≤ N) (a c : Dc) :
    passageBlock (carrierPowerPassage T (N - g)) a c = (passageBlock (carrierPowerPassage T g) c a)ᵀ := by
  have one : ∀ y x, supportedCarrierPower (carrierCodePassageBlock T y x) 1 =
      carrierCodePassageBlock T y x := fun y x =>
    supportedCarrierPower_one _ (laws.normal y x) (laws.idem y x)
  have conjBlock : ∀ y x, carrierCodePassageBlock T y x =
      (carrierCodePassageBlock T x y).map (starRingEnd ℂ) := by
    intro y x
    ext a' c'
    have h := congrFun (congrFun (laws.herm a' c') x) y
    simp only [conjTranspose_apply] at h
    change star (supportedCarrierPower (carrierCodePassageBlock T y x) 1 a' c') =
      supportedCarrierPower (carrierCodePassageBlock T x y) 1 a' c' at h
    rw [one, one] at h
    rw [Matrix.map_apply, ← h]
    simp
  ext y x
  change supportedCarrierPower (carrierCodePassageBlock T y x) (N - g) a c =
    supportedCarrierPower (carrierCodePassageBlock T x y) g c a
  rw [supportedCarrierPower_sub_eq_conjTranspose _ (laws.normal y x) (laws.idem y x) hN (laws.seam y x) hg,
    conjTranspose_apply, conjBlock x y, supportedCarrierPower_map_conj, Matrix.map_apply]
  rfl

/-- **The charged powers depend on the grade modulo the period.** -/
theorem carrierPowerPassage_modEq {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ} (laws : ChargedDualLaws T N)
    {x y : ℕ} (h : x ≡ y [MOD N]) : carrierPowerPassage T x = carrierPowerPassage T y := by
  have red : ∀ z, carrierPowerPassage T z = carrierPowerPassage T (z % N) := by
    intro z
    conv_lhs => rw [← Nat.mod_add_div z N, mul_comm]
    exact carrierPowerPassage_add_mul laws (z % N) (z / N)
  rw [red x, red y, h]

/-- **Carriers at grades of sum `≡ 0` are mates.** -/
theorem passageBlock_mate_of_add {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ} (hN : 1 ≤ N)
    (laws : ChargedDualLaws T N) {x y : ℕ} (hxy : (x + y) % N = 0) (a c : Dc) :
    passageBlock (carrierPowerPassage T y) a c = (passageBlock (carrierPowerPassage T x) c a)ᵀ := by
  have hr : x % N ≤ N := (Nat.mod_lt x (by omega)).le
  have hy : y ≡ N - x % N [MOD N] := by
    apply Nat.ModEq.add_left_cancel' (x % N)
    have e1 : x % N + y ≡ x + y [MOD N] := Nat.ModEq.add_right y (Nat.mod_modEq x N)
    have e2 : x + y ≡ 0 [MOD N] := hxy
    have e3 : x % N + (N - x % N) ≡ 0 [MOD N] := by
      rw [Nat.add_sub_cancel' hr]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl N)
    exact (e1.trans e2).trans e3.symm
  rw [carrierPowerPassage_modEq laws hy, carrierPowerPassage_modEq laws (Nat.mod_modEq x N).symm]
  exact passageBlock_mate_grade hN laws hr a c

open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

end SymPlGH.Evaluation.Odd

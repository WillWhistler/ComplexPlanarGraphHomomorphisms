module

public import SymPlGH.Evaluation.Odd.Structure.OuterCarrier
public import SymPlGH.Evaluation.Odd.Opened.Dual

/-!
# The charged carrier at grade `N − 1` is the genuine mate of the carrier at grade one
# (Theorem 15.11, Lemmas 15.16 and 15.17)

Theorem 15.11, Lemma 15.16 (unitary genuine
mates), Lemma 15.17 (the pairs `V^v ⊗ V`).

At a support pair of a cyclic datum, the carrier `V` of the outer code family at grade one and the
carrier `V^v` at grade `N − 1` (`outerCarriers_of_cyclic` at `n = 1` and `n = N − 1`) are mates:
every passage block of `V^v` is the transpose of the opposite block of `V`, and conversely
(`OddSupportPair.outerCarriers_mate`). On the sort `O_R` this is `dual_blocks_transpose` for `P_R`;
on the sort `O_L` the grades are `N − 1` and `(N − 1)²`, and `(N − 1)² ≡ 1` modulo the period, at
which the powers of a charged passage repeat (`carrierPowerPassage_add_mul`). The same holds for the
left carriers. This is the mate relation in the form of the compressed-mate lemmas of the frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- The powers of a charged passage repeat with the period. -/
theorem carrierPowerPassage_add_mul {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc]
    [DecidableEq Dc] {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ} (laws : ChargedDualLaws T N) (a k : ℕ) :
    carrierPowerPassage T (a + k * N) = carrierPowerPassage T a := by
  have key : ∀ y x, supportedCarrierPower (carrierCodePassageBlock T y x) (a + k * N) =
      supportedCarrierPower (carrierCodePassageBlock T y x) a := by
    intro y x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a + (k + 1) * N = (a + k * N) + N by ring,
        ← supportedCarrierPower_add _ (laws.normal _ _) (laws.idem _ _), laws.seam,
        supportedCarrierPower_add _ (laws.normal _ _) (laws.idem _ _), Nat.add_zero, ih]
  ext y x
  change supportedCarrierPower (carrierCodePassageBlock T y.1 x.2) (a + k * N) y.2 x.1 =
    supportedCarrierPower (carrierCodePassageBlock T y.1 x.2) a y.2 x.1
  rw [key]

/-- The grade `(N − 1)²` repeats the grade one. -/
theorem carrierPowerPassage_sq_pred {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc]
    [DecidableEq Dc] {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ} (hN : 1 ≤ N) (laws : ChargedDualLaws T N) :
    carrierPowerPassage T ((N - 1) * (N - 1)) = carrierPowerPassage T 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← carrierPowerPassage_add_mul laws (m * m) 1, ← carrierPowerPassage_add_mul laws 1 m]
  congr 1
  ring

/-- The blocks at grade `N - 1` are the transposed blocks at grade one. -/
theorem passageBlock_mate {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc] [DecidableEq Dc]
    {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ} (hN : 1 ≤ N) (laws : ChargedDualLaws T N) (a c : Dc) :
    passageBlock (carrierPowerPassage T (N - 1)) a c = (passageBlock (carrierPowerPassage T 1) c a)ᵀ :=
  Opened.dual_blocks_transpose T hN laws.normal laws.idem laws.seam laws.herm a c

set_option maxHeartbeats 2000000 in
/-- **The charged carriers at grades one and `N − 1` are mates** (Theorem 15.11 and Lemma 15.16). -/
theorem OddSupportPair.outerCarriers_mate
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    ∃ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR)
      (V Vd W Wd : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      V.pass true = carrierPowerPassage P_R 1 ∧ V.pass false = carrierPowerPassage Q_R (period - 1) ∧
      Vd.pass true = carrierPowerPassage P_R (period - 1) ∧
      Vd.pass false = carrierPowerPassage Q_R ((period - 1) * (period - 1)) ∧
      W.pass true = carrierPowerPassage P_L 1 ∧ W.pass false = carrierPowerPassage Q_L (period - 1) ∧
      Wd.pass true = carrierPowerPassage P_L (period - 1) ∧
      Wd.pass false = carrierPowerPassage Q_L ((period - 1) * (period - 1)) ∧
      (∀ s j l, passageBlock (Vd.pass s) j l =
        ((passageBlock (V.pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) ∧
      (∀ s j l, passageBlock (V.pass s) j l =
        ((passageBlock (Vd.pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) ∧
      (∀ s j l, passageBlock (Wd.pass s) j l =
        ((passageBlock (W.pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) ∧
      (∀ s j l, passageBlock (W.pass s) j l =
        ((passageBlock (Wd.pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) := by
  intro VR VL P_R P_L Q_L Q_R
  have hN : 1 ≤ period := C.entryPositive
  obtain ⟨lawsPR, lawsQL, lawsPL, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  obtain ⟨hL, hR, ⟨V, v1, v2⟩, ⟨W, w1, w2⟩⟩ := pair.outerCarriers_of_cyclic C finite charts conj keep roots 1
  obtain ⟨_, _, ⟨Vd, d1, d2⟩, ⟨Wd, e1, e2⟩⟩ :=
    pair.outerCarriers_of_cyclic C finite charts conj keep roots (period - 1)
  rw [Nat.mul_one] at v2 w2
  -- the mate relation of two charged passages, both ways
  have mate : ∀ {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc] [DecidableEq Dc]
      {T : Matrix (X × Dc) (Dc × X) ℂ}, ChargedDualLaws T period → ∀ a c,
      passageBlock (carrierPowerPassage T (period - 1)) a c =
        (passageBlock (carrierPowerPassage T 1) c a)ᵀ := fun laws a c => passageBlock_mate hN laws a c
  refine ⟨hL, hR, V, Vd, W, Wd, v1, v2, d1, d2, w1, w2, e1, e2, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) j l
    · rw [d2, v2, carrierPowerPassage_sq_pred hN lawsQR]
      ext u w
      exact (congrFun (congrFun (mate lawsQR l j) w) u).symm
    · rw [d1, v1]
      ext u w
      exact congrFun (congrFun (mate lawsPR j l) u) w
  · rintro (_ | _) j l
    · rw [d2, v2, carrierPowerPassage_sq_pred hN lawsQR]
      ext u w
      exact congrFun (congrFun (mate lawsQR j l) u) w
    · rw [d1, v1]
      ext u w
      exact (congrFun (congrFun (mate lawsPR l j) w) u).symm
  · rintro (_ | _) j l
    · rw [e2, w2, carrierPowerPassage_sq_pred hN lawsQL]
      ext u w
      exact (congrFun (congrFun (mate lawsQL l j) w) u).symm
    · rw [e1, w1]
      ext u w
      exact congrFun (congrFun (mate lawsPL j l) u) w
  · rintro (_ | _) j l
    · rw [e2, w2, carrierPowerPassage_sq_pred hN lawsQL]
      ext u w
      exact congrFun (congrFun (mate lawsQL j l) u) w
    · rw [e1, w1]
      ext u w
      exact (congrFun (congrFun (mate lawsPL l j) w) u).symm

end SymPlGH.Evaluation.Odd

module

public import SymPlGH.Decision.Even.Open.Opposite

/-!
# The corner law at `Q`

Lemmas 14.6 and 14.7, in the exchanged case at the corner `Q`. The mirror of the corner law at `P`
(`CornerLawP`): for a host matrix `F` on the assignments of
its input word `w`, `Q_y F(z) = Σ_c F(h^w_{c y} z) Q_c` with the blocks `hR` of the passage of `A_R`
(`CornerLawQ`). An own leaf of the shore R passes by its own square (`cornerLawQ_own`), an opposite leaf of
the shore L by its opposite square (`cornerLawQ_opp`, through `Q_y P_x = Σ_{c,f} s_1(f, c; y, x) P_f Q_c`),
and host products pass by the sequential block formula (`cornerLawQ_one`, `cornerLawQ_mul`). The sandwich
form `Q_y F(z) Q_c = F(h^w_{c y} z) Q_c` (`cornerLawQ_sandwich`) is the identity of the move M2 at a vertex
of the shore L.

Two collapses of a fringe leaf at a corner of its own shore close the black faces with two corners:
`Pc_mul_jLeaf_false` (`P_x j_L(T) = T(x) P_x`) and `Qc_mul_jLeaf_true` (`Q_y j_R(T) = T(y) Q_y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix
open scoped BigOperators

variable {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)

/-- An own leaf of the shore L collapses at the corner `P_x`: `P_x j_L(T) = T(x) P_x`. -/
theorem Pc_mul_jLeaf_false (T : ℕ → ℂ) (x : Fin n) : Pc x * jLeaf H false T = T x.val • Pc x := by
  simp only [jLeaf, corner, Bool.false_eq_true, ite_false, Finset.mul_sum, Matrix.mul_smul, Pc_mul_Pc,
    smul_ite, smul_zero]
  rw [Finset.sum_eq_single x (fun t _ ht => by simp [ht]) (by simp)]
  simp

/-- An own leaf of the shore L collapses at the corner `P_x` on its right. -/
theorem jLeaf_false_mul_Pc (T : ℕ → ℂ) (x : Fin n) : jLeaf H false T * Pc x = T x.val • Pc x := by
  simp only [jLeaf, corner, Bool.false_eq_true, ite_false, Finset.sum_mul, Matrix.smul_mul, Pc_mul_Pc,
    smul_ite, smul_zero]
  rw [Finset.sum_eq_single x (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp

variable {H} (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0)

include hH hn in
/-- An own leaf of the shore R collapses at the corner `Q_y`: `Q_y j_R(T) = T(y) Q_y`. -/
theorem Qc_mul_jLeaf_true (T : ℕ → ℂ) (y : Fin n) : Qc H y * jLeaf H true T = T y.val • Qc H y := by
  simp only [jLeaf, corner, ite_true, Finset.mul_sum, Matrix.mul_smul, Qc_mul_Qc hH hn, smul_ite, smul_zero]
  rw [Finset.sum_eq_single y (fun t _ ht => by simp [ht]) (by simp)]
  simp

include hH hn in
/-- An own leaf of the shore R collapses at the corner `Q_y` on its right. -/
theorem jLeaf_true_mul_Qc (T : ℕ → ℂ) (y : Fin n) : jLeaf H true T * Qc H y = T y.val • Qc H y := by
  simp only [jLeaf, corner, ite_true, Finset.sum_mul, Matrix.smul_mul, Qc_mul_Qc hH hn, smul_ite, smul_zero]
  rw [Finset.sum_eq_single y (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp

variable (n H) in
/-- **The corner law at `Q`** (Lemma 14.6, the exchanged case): `Q_y F(z) = Σ_c F(h^Z_{c y} z) Q_c`
for a host matrix `F` on the assignments of its input word `w`, with the blocks `hR` of the passage of
`A_R`. -/
def CornerLawQ (dim : ℕ → ℕ) (hR : Blocks ℂ) (w : Word) (F : List ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ y : Fin n, ∀ z, Valid dim w z →
    Qc H y * F z = ∑ c : Fin n, sumOver dim w (fun z' => wordBlock n hR w c.val y.val z' z • (F z' * Qc H c))

include hH hn in
/-- **An own leaf of the shore R passes the corner `Q`.** -/
theorem cornerLawQ_own {dim : ℕ → ℕ} {hR : Blocks ℂ} {w : Word} {T : ℕ → List ℕ → ℂ}
    (hT : OwnSquare n dim hR w T) : CornerLawQ n H dim hR w (fun z => jLeaf H true (fun x => T x z)) := by
  intro y z hz
  rw [Qc_mul_jLeaf_true hH hn]
  simp only [jLeaf_true_mul_Qc hH hn, smul_smul]
  have each : ∀ c : Fin n, sumOver dim w (fun z' => (wordBlock n hR w c.val y.val z' z * T c.val z') • Qc H c) =
      (if y = c then T y.val z else 0) • Qc H c := by
    intro c
    rw [sumOver_smul_const]
    congr 1
    have own := hT y.val c.val y.isLt c.isLt z hz
    rw [show (sumOver dim w fun z' => wordBlock n hR w c.val y.val z' z * T c.val z') =
      sumOver dim w (fun z' => T c.val z' * wordBlock n hR w c.val y.val z' z) from
        sumOver_congr dim w fun _ _ => mul_comm _ _, own]
    by_cases e : y = c
    · subst e; simp
    · have : ¬ y.val = c.val := fun h => e (Fin.ext h)
      simp [e, this]
  simp only [each]
  rw [Finset.sum_eq_single y (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp

include hH hn in
/-- **An opposite leaf of the shore L passes the corner `Q`** (Lemma 14.6, the exchanged opposite
equation). -/
theorem cornerLawQ_opp {dim : ℕ → ℕ} {hR : Blocks ℂ} {w : Word} {T : ℕ → List ℕ → ℂ}
    (hT : OppSquareL n H dim hR w T) : CornerLawQ n H dim hR w (fun z => jLeaf H false (fun x => T x z)) := by
  intro y z hz
  have left : Qc H y * jLeaf H false (fun x => T x z) = ∑ c : Fin n, ∑ f : Fin n,
      (∑ x : Fin n, crossingEntry H f.val c.val y.val x.val * T x.val z) • (Pc f * Qc H c) := by
    simp only [jLeaf, corner, Bool.false_eq_true, ite_false, Finset.mul_sum, Matrix.mul_smul, Qc_mul_Pc hH hn,
      Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm]
  rw [left]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [jLeaf, corner, Bool.false_eq_true, ite_false, Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum,
    smul_smul]
  rw [sumOver_fin_sum']
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sumOver_smul_const]
  congr 1
  rw [hT y.val f.val c.val y.isLt f.isLt c.isLt z hz]
  exact sumOver_congr dim w fun z' _ => mul_comm _ _

include hH hn in
/-- The empty host product passes every corner `Q`. -/
theorem cornerLawQ_one (dim : ℕ → ℕ) (hR : Blocks ℂ) : CornerLawQ n H dim hR [] (fun _ => 1) := by
  intro y z hz
  cases hz
  simp only [sumOver, wordBlock, Matrix.one_mul, Matrix.mul_one, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single y (fun t _ ht => by
    have : ¬ t.val = y.val := fun h => ht (Fin.ext h)
    simp [this]) (by simp)]
  simp

/-- **The corner law at `Q` of a host product** (the sequential block formula). -/
theorem cornerLawQ_mul {dim : ℕ → ℕ} {hR : Blocks ℂ} {u v : Word} {F G : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLawQ n H dim hR u F) (hG : CornerLawQ n H dim hR v G) :
    CornerLawQ n H dim hR (u ++ v) (fun z => F (z.take u.length) * G (z.drop u.length)) := by
  intro y z hz
  obtain ⟨z₁, z₂, rfl, h₁, h₂⟩ := valid_append_iff.mp hz
  have l₁ : z₁.length = u.length := h₁.length
  have rhs : ∀ c : Fin n, sumOver dim (u ++ v) (fun z' => wordBlock n hR (u ++ v) c.val y.val z' (z₁ ++ z₂) •
      (F (z'.take u.length) * G (z'.drop u.length) * Qc H c)) =
      ∑ k : Fin n, sumOver dim u (fun z'₁ => sumOver dim v (fun z'₂ =>
        (wordBlock n hR u k.val y.val z'₁ z₁ * wordBlock n hR v c.val k.val z'₂ z₂) •
          (F z'₁ * G z'₂ * Qc H c))) := by
    intro c
    rw [sumOver_append_words, ← sumOver_fin_sum']
    refine sumOver_congr' dim u fun z'₁ v'₁ => ?_
    rw [← sumOver_fin_sum']
    refine sumOver_congr' dim v fun z'₂ _ => ?_
    have m₁ : z'₁.length = u.length := v'₁.length
    rw [← m₁, List.take_left' rfl, List.drop_left' rfl,
      wordBlock_append n hR v c.val z'₂ z₂ u y.val z'₁ z₁ y.isLt m₁ l₁, Finset.sum_smul]
  simp only [rhs]
  rw [← l₁, List.take_left' rfl, List.drop_left' rfl, ← Matrix.mul_assoc, hF y z₁ h₁, Finset.sum_mul,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sumOver_mul_mat, ← sumOver_fin_sum']
  refine sumOver_congr' dim u fun z'₁ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_assoc, hG k z₂ h₂, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mat_mul_sumOver, smul_sumOver']
  refine sumOver_congr' dim v fun z'₂ _ => ?_
  rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

include hH hn in
/-- **A corner `Q` on both sides of a host matrix** (the identity of M2 at a vertex of the shore L):
`Q_y F(z) Q_c = F(h^Z_{c y} z) Q_c`. -/
theorem cornerLawQ_sandwich {dim : ℕ → ℕ} {hR : Blocks ℂ} {w : Word} {F : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLawQ n H dim hR w F) (y c : Fin n) (z : List ℕ) (hz : Valid dim w z) :
    Qc H y * F z * Qc H c = sumOver dim w (fun z' => wordBlock n hR w c.val y.val z' z • (F z' * Qc H c)) := by
  rw [hF y z hz, Finset.sum_mul]
  simp only [← sumOver_mul_mat, Matrix.smul_mul, Matrix.mul_assoc, Qc_mul_Qc hH hn, mul_ite, mul_zero, smul_ite,
    smul_zero]
  rw [Finset.sum_eq_single c]
  · exact sumOver_congr' dim w fun z' _ => by simp
  · intro k _ hk
    have : ¬ c = k := fun e => hk e.symm
    simp [this]
  · simp

end SymPlGH.Decision.Even.Open

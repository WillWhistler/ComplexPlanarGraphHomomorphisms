module

public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

/-!
# Left-pinned readings carried to right-pinned readings (Lemmas 13.19, 15.16 and 15.17)

Lemma 15.17 (an old passage can move points, and the transported index is used at the far end of a
passage), Lemma 15.16 (on a copy an old passage can permute the points of a new code), Lemma 13.19.

Let the pins `Π_p` cross the products `J_h Z_z` of the images of two codes carried by coefficients `d`,
`Π_s (J_z₁ Z_z₂) = Σ_(x, s') d(s, z, x, s') J_x₁ Z_x₂ Π_(s')`. Then a reading on left-pinned factors
`Σ_t (Π_p J_h Z_z) ⊗ G_t` (`t = ((p, h), z)`) is a reading on right-pinned factors
`Σ_x (J_x₁ Z_x₂ Π_s) ⊗ (Σ_t d(p, (h, z), x, s) G_t)` (`RecordDatum.leftPinnedChart_eq_carried`); no sandwich between
distinct pins has to vanish, and nothing commutes with the pins. In a record datum the right-pinned factor
`R(c j) R(1 z) R(1 a) R(1 b)` is the right multiplication by `c · pinPoint a b j z` for a central `c`
(`RecordDatum.pinned_rightMul_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

namespace RecordDatum

section Carry

variable {Rg Pt Λ₁ Λ₂ W W' : Type} [Fintype Rg] [DecidableEq Rg] [Fintype Pt] [Fintype Λ₁] [Fintype Λ₂]

omit [DecidableEq Rg] in
private theorem sum_kron_pc {ι A B C D : Type} (u : Finset ι) (M : ι → Matrix A B ℂ) (N : Matrix C D ℂ) :
    (∑ i ∈ u, M i) ⊗ₖ N = ∑ i ∈ u, M i ⊗ₖ N := by
  ext ⟨a, c⟩ ⟨b, e⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq Rg] in
private theorem kron_sum_pc {ι A B C D : Type} (u : Finset ι) (M : Matrix A B ℂ) (N : ι → Matrix C D ℂ) :
    M ⊗ₖ (∑ i ∈ u, N i) = ∑ i ∈ u, M ⊗ₖ N i := by
  ext ⟨a, c⟩ ⟨b, e⟩
  simp only [kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **A reading on left-pinned factors is a reading on right-pinned factors with the slices carried by `d`**: if the
pins cross the products `J_z₁ Z_z₂` carried by `d`, then
`Σ_t (Π_p J_h Z_z) ⊗ G_t = Σ_x (J_x₁ Z_x₂ Π_s) ⊗ Σ_t d(p, (h, z), x, s) G_t` with `t = ((p, h), z)`, `x = (s, (x₁, x₂))`. -/
theorem leftPinnedChart_eq_carried (Pin : Pt → Matrix Rg Rg ℂ) (J : Λ₁ → Matrix Rg Rg ℂ) (Zf : Λ₂ → Matrix Rg Rg ℂ)
    (d : Pt → Λ₁ × Λ₂ → Λ₁ × Λ₂ → Pt → ℂ)
    (hcross : ∀ s z, Pin s * (J z.1 * Zf z.2) = ∑ x, ∑ s', d s z x s' • (J x.1 * Zf x.2 * Pin s'))
    (G : (Pt × Λ₁) × Λ₂ → Matrix W W' ℂ) :
    ∑ t : (Pt × Λ₁) × Λ₂, (Pin t.1.1 * J t.1.2 * Zf t.2) ⊗ₖ G t =
      ∑ x : Pt × (Λ₁ × Λ₂), (J x.2.1 * Zf x.2.2 * Pin x.1) ⊗ₖ
        ∑ t : (Pt × Λ₁) × Λ₂, d t.1.1 (t.1.2, t.2) x.2 x.1 • G t := by
  have e1 : ∀ t : (Pt × Λ₁) × Λ₂, (Pin t.1.1 * J t.1.2 * Zf t.2) ⊗ₖ G t =
      ∑ x : Pt × (Λ₁ × Λ₂), (J x.2.1 * Zf x.2.2 * Pin x.1) ⊗ₖ (d t.1.1 (t.1.2, t.2) x.2 x.1 • G t) := by
    intro t
    calc (Pin t.1.1 * J t.1.2 * Zf t.2) ⊗ₖ G t
        = (∑ x : Λ₁ × Λ₂, ∑ s', d t.1.1 (t.1.2, t.2) x s' • (J x.1 * Zf x.2 * Pin s')) ⊗ₖ G t := by
          rw [Matrix.mul_assoc]
          exact congrArg (· ⊗ₖ G t) (hcross t.1.1 (t.1.2, t.2))
      _ = ∑ x : Λ₁ × Λ₂, ∑ s', (J x.1 * Zf x.2 * Pin s') ⊗ₖ (d t.1.1 (t.1.2, t.2) x s' • G t) := by
          rw [sum_kron_pc]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sum_kron_pc]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Matrix.smul_kronecker, Matrix.kronecker_smul]
      _ = _ := by
          rw [Finset.sum_comm]
          exact (Fintype.sum_prod_type (fun x : Pt × (Λ₁ × Λ₂) =>
            (J x.2.1 * Zf x.2.2 * Pin x.1) ⊗ₖ (d t.1.1 (t.1.2, t.2) x.2 x.1 • G t))).symm
  rw [Finset.sum_congr rfl fun t _ => e1 t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kron_sum_pc]

/-- `leftPinnedChart_eq_carried` with the two kinds of factors given by name. -/
theorem leftPinnedChart_eq_carried' (Pin : Pt → Matrix Rg Rg ℂ) (J : Λ₁ → Matrix Rg Rg ℂ) (Zf : Λ₂ → Matrix Rg Rg ℂ)
    (d : Pt → Λ₁ × Λ₂ → Λ₁ × Λ₂ → Pt → ℂ)
    (hcross : ∀ s z, Pin s * (J z.1 * Zf z.2) = ∑ x, ∑ s', d s z x s' • (J x.1 * Zf x.2 * Pin s'))
    (F : (Pt × Λ₁) × Λ₂ → Matrix Rg Rg ℂ) (hF : ∀ t, F t = Pin t.1.1 * J t.1.2 * Zf t.2)
    (F' : Pt × (Λ₁ × Λ₂) → Matrix Rg Rg ℂ) (hF' : ∀ x, F' x = J x.2.1 * Zf x.2.2 * Pin x.1)
    (G : (Pt × Λ₁) × Λ₂ → Matrix W W' ℂ) :
    ∑ t, F t ⊗ₖ G t = ∑ x, F' x ⊗ₖ ∑ t : (Pt × Λ₁) × Λ₂, d t.1.1 (t.1.2, t.2) x.2 x.1 • G t := by
  simp only [hF, hF']
  exact leftPinnedChart_eq_carried Pin J Zf d hcross G

end Carry

section Datum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The point of a right-pinned factor**: `(1 b) · ((1 a) · ((1 z) · j))`, the element whose right multiplication is
`R(j) R(1 z) R(1 a) R(1 b)`. -/
def pinPoint (R : RecordDatum L) (a b j z : R.Reg → L.K) : R.Reg → L.K :=
  R.prod (R.prod R.unit b) (R.prod (R.prod R.unit a) (R.prod (R.prod R.unit z) j))

include laws in
/-- **A right-pinned factor with a central cut is a right multiplication** (Lemma 15.17): for a central `c`,
`R(c j) R(1 z) R(1 a) R(1 b) = R(c · pinPoint a b j z)`. -/
theorem pinned_rightMul {c : R.Reg → L.K} (hc : R.IsCentral c) (a b j z : R.Reg → L.K) :
    R.rightMul (R.prod c j) * R.rightMul (R.prod R.unit z) * R.rightMul (R.prod R.unit a) *
        R.rightMul (R.prod R.unit b) = R.rightMul (R.prod c (pinPoint R a b j z)) := by
  have hC : ∀ u, Commute (R.rightMul c) (R.rightMul u) := fun u => by
    show R.rightMul c * R.rightMul u = R.rightMul u * R.rightMul c
    rw [rightMul_mul_rightMul laws, rightMul_mul_rightMul laws, prod_comm_of_central hc]
  have e : R.rightMul (pinPoint R a b j z) = R.rightMul j * R.rightMul (R.prod R.unit z) *
      R.rightMul (R.prod R.unit a) * R.rightMul (R.prod R.unit b) := by
    rw [pinPoint, ← rightMul_mul_rightMul laws (R.prod R.unit b), ← rightMul_mul_rightMul laws (R.prod R.unit a),
      ← rightMul_mul_rightMul laws (R.prod R.unit z)]
  have hP : Commute (R.rightMul c)
      (R.rightMul (R.prod R.unit z) * R.rightMul (R.prod R.unit a) * R.rightMul (R.prod R.unit b)) :=
    ((hC _).mul_right (hC _)).mul_right (hC _)
  rw [← rightMul_mul_rightMul laws c j, ← rightMul_mul_rightMul laws c (pinPoint R a b j z), e]
  calc R.rightMul j * R.rightMul c * R.rightMul (R.prod R.unit z) * R.rightMul (R.prod R.unit a) *
        R.rightMul (R.prod R.unit b)
      = R.rightMul j * (R.rightMul c * (R.rightMul (R.prod R.unit z) * R.rightMul (R.prod R.unit a) *
          R.rightMul (R.prod R.unit b))) := by simp only [Matrix.mul_assoc]
    _ = R.rightMul j * ((R.rightMul (R.prod R.unit z) * R.rightMul (R.prod R.unit a) *
          R.rightMul (R.prod R.unit b)) * R.rightMul c) := by rw [hP.eq]
    _ = _ := by simp only [Matrix.mul_assoc]

include laws in
/-- `pinned_rightMul` read in `ℂ`. -/
theorem pinned_rightMul_map {c : R.Reg → L.K} (hc : R.IsCentral c) (a b j z : R.Reg → L.K) :
    (R.rightMul (R.prod c j)).map L.complexEmbedding * (R.rightMul (R.prod R.unit z)).map L.complexEmbedding *
        ((R.rightMul (R.prod R.unit a)).map L.complexEmbedding *
          (R.rightMul (R.prod R.unit b)).map L.complexEmbedding) =
      (R.rightMul (R.prod c (pinPoint R a b j z))).map L.complexEmbedding := by
  rw [← pinned_rightMul laws hc a b j z, ← Matrix.mul_assoc]
  simp only [Matrix.map_mul]

include laws in
/-- `pinned_rightMul_map` with the unit cut: `R(1 j) R(1 z) R(1 a) R(1 b) = R(pinPoint a b j z)`. -/
theorem pinned_rightMul_unit_map (a b j z : R.Reg → L.K) :
    (R.rightMul (R.prod R.unit j)).map L.complexEmbedding *
        (R.rightMul (R.prod R.unit z)).map L.complexEmbedding *
        ((R.rightMul (R.prod R.unit a)).map L.complexEmbedding *
          (R.rightMul (R.prod R.unit b)).map L.complexEmbedding) =
      (R.rightMul (pinPoint R a b j z)).map L.complexEmbedding := by
  rw [pinned_rightMul_map laws (isCentral_unit laws) a b j z, prod_unit_left' R laws]

end Datum

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

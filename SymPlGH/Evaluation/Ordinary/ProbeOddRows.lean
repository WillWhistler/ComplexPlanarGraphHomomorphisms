module

public import SymPlGH.Evaluation.Ordinary.ProbeGoodRow

@[expose] public section

attribute [local simp] Function.swap

/-!
# Good rows for a state of the pair from a transparent state

Lemmas 17.7 and 17.8. A state whose passage
blocks lie in the code is transparent through the aggregate probe: its transport is the identity
there (`probeTransport_eq_self_of_code`). For a unit state `t` of the pair, the passage of the probe
reads, block by block on the range of the probe `P`,
`Σ_q t(q) M_(p₂)(q₂) M_(p₁)(q₁) P = t(p) T P` (`pair_rowId`), with `T` the transport.

Multiplying on the left by `M_(p₂)(z)` and on the right by `M_(p₁)(x)` isolates one term
(`strand_core`): `t(x, z) M_(p₂)(z) M_(p₁)(x) P = t(p) M_(p₂)(z) T M_(p₁)(x) P`. Compare a state `g`
with a transparent state `h` (`T = 1`) that differs from it by a factor of one strand:
* `h(q) = κ(q) a(q₁)`, `g(q) = κ(q) b(q₁)`: at a row `p₁` with `κ(p) a(p₁) b(p₁) ≠ 0`, the transport
  of `g` acts on every block `M_(p₁)(x) P` by a scalar (`left_scalar_of_factor`);
* `h(q) = κ(q) a(q₂)`, `g(q) = κ(q) b(q₂)`: at a row `p₂` with `κ(p) a(p₂) b(p₂) ≠ 0`, every block
  `M_(p₂)(z)` acts on `T P` by a scalar (`right_scalar_of_factor`).
Either way the row is good for the two-control test of `g` (`TwoControl.good_of_left`,
`TwoControl.good_of_right`). This is the step of Lemma 17.7 that reads
`g(x) M_(yx) = g(y) T_g P_(yx)` on the rows of the support, obtained here from the transparency of
the reference state row by row, without the support identities of Lemma 17.7.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Transparent

variable {n : ℕ} {C : CodeAtoms (Fin n)} {Y : Type} [Fintype Y] [DecidableEq Y]
  {c : Y × Fin n → Fin n × Y → ℂ} {t : Y → ℂ}

/-- **A state whose passage blocks lie in the code is transparent through the aggregate probe**
(Section 17). -/
theorem probeTransport_eq_self_of_code (hK : KrausProbeLaws C (cableBlock c t))
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (hcode : ∀ y, cableBlock c t y ∈ C.code)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) : probeTransport c t X = X := by
  have hXt : Xᵀ ∈ probeComm C := probeComm_transpose transpose hX
  unfold probeTransport krausAct
  have e : ∀ y, cableBlock c t y * Xᵀ * (cableBlock c t y)ᴴ =
      Xᵀ * (cableBlock c t y * (cableBlock c t y)ᴴ) := fun y => by
    rw [probeComm_comm hXt (hcode y), Matrix.mul_assoc]
  simp only [e, ← Matrix.mul_sum, hK.unital, Matrix.mul_one, Matrix.transpose_transpose]

end Transparent

section Rows

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- The block of the passage of the probe over the pair is the product of the blocks over its two
strands, the first strand first. -/
theorem probeWordBlock_pair (p q : Fin n × Fin n) :
    probeWordBlock D PK pair p q = probeBlock D PK p.2 q.2 * probeBlock D PK p.1 q.1 :=
  probeWordBlock_tensor D PK (.letter ()) (.letter ()) p.1 q.1 p.2 q.2

/-- **The row identity of a state of the pair on the probe**: `Σ_q t(q) M_(p₂)(q₂) M_(p₁)(q₁) P =
t(p) T P`. -/
theorem pair_rowId {C : CodeAtoms (Fin n)} {t : Fin n × Fin n → ℂ}
    {Tf : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hm : ProbeMoves (D := D) (PK := PK) C pair t Tf)
    {Tm : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hTm : ∀ X, Tm *ᵥ entries X = entries (Tf X)) (p : Fin n × Fin n) :
    ∑ q, t q • (probeBlock D PK p.2 q.2 * probeBlock D PK p.1 q.1 * pinchChannel C) =
      t p • (Tm * pinchChannel C) := by
  apply pair_ext
  intro V
  have hmem := pinch_mem_probeComm (C := C) V
  have h := moves_mulVec hm hmem p
  rw [Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, pinch_mulVec, hTm, ← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, pinch_mulVec, probeWordBlock_pair]

end Rows

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {M : Fin n → Fin n → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

variable (hrow : ∀ y z x, M y z * M y x = if z = x then M y x else 0)
  (hMP : ∀ y x, M y x * P = P * M y x) (hsum : ∀ y, ∑ x, M y x = 1)
/-- **One term of the row identity of the pair.** -/
theorem strand_core (hrow : ∀ y z x, M y z * M y x = if z = x then M y x else 0)
    (hMP : ∀ y x, M y x * P = P * M y x) {t : Fin n × Fin n → ℂ} {A : Matrix ι ι ℂ}
    (h : ∀ p, ∑ q, t q • (M p.2 q.2 * M p.1 q.1 * P) = t p • (A * P)) (p : Fin n × Fin n)
    (x z : Fin n) :
    t (x, z) • (M p.2 z * (M p.1 x * P)) = t p • (M p.2 z * (A * (M p.1 x * P))) := by
  have h1 := congrArg (fun Z => M p.2 z * Z * M p.1 x) (h p)
  have term : ∀ q : Fin n × Fin n, M p.2 z * (t q • (M p.2 q.2 * M p.1 q.1 * P)) * M p.1 x =
      if q = (x, z) then t (x, z) • (M p.2 z * (M p.1 x * P)) else 0 := by
    intro q
    have e : M p.2 z * (M p.2 q.2 * M p.1 q.1 * P) * M p.1 x =
        (M p.2 z * M p.2 q.2) * ((M p.1 q.1 * M p.1 x) * P) := by
      simp only [Matrix.mul_assoc]
      rw [← hMP]
    rw [Matrix.mul_smul, Matrix.smul_mul, e, hrow, hrow]
    obtain ⟨q₁, q₂⟩ := q
    by_cases h2 : z = q₂
    · by_cases h3 : q₁ = x
      · subst h2; subst h3; simp
      · have : ¬ ((q₁, q₂) = (x, z)) := fun hq => h3 (Prod.mk.inj hq).1
        simp [h3, this]
    · have : ¬ ((q₁, q₂) = (x, z)) := fun hq => h2 (Prod.mk.inj hq).2.symm
      simp [h2, this]
  rw [Matrix.mul_sum, Matrix.sum_mul] at h1
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [h1, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← hMP]

include hrow hMP hsum
/-- **A good row on the first strand**: if a transparent state `h = κ a(q₁)` and the state
`g = κ b(q₁)` differ by a factor of the first strand, the transport of `g` acts by a scalar on every
block of a row `p₁` where `κ(p) a(p₁) b(p₁) ≠ 0`. -/
theorem left_scalar_of_factor {κ : Fin n × Fin n → ℂ} {a b : Fin n → ℂ} {T : Matrix ι ι ℂ}
    (hh : ∀ p, ∑ q, (κ q * a q.1) • (M p.2 q.2 * M p.1 q.1 * P) = (κ p * a p.1) • (1 * P))
    (hg : ∀ p, ∑ q, (κ q * b q.1) • (M p.2 q.2 * M p.1 q.1 * P) = (κ p * b p.1) • (T * P))
    (p : Fin n × Fin n) (hκ : κ p ≠ 0) (ha : a p.1 ≠ 0) (hb : b p.1 ≠ 0) (x : Fin n) :
    ∃ lam : ℂ, T * (M p.1 x * P) = lam • (M p.1 x * P) := by
  have hkb : κ p * b p.1 ≠ 0 := mul_ne_zero hκ hb
  have hka : κ p * a p.1 ≠ 0 := mul_ne_zero hκ ha
  let lam : ℂ := if a x = 0 then 0 else (κ p * b p.1)⁻¹ * (b x * ((κ p * a p.1) * (a x)⁻¹))
  refine ⟨lam, ?_⟩
  have each : ∀ z, M p.2 z * (T * (M p.1 x * P)) = lam • (M p.2 z * (M p.1 x * P)) := by
    intro z
    have cg := strand_core hrow hMP (t := fun q => κ q * b q.1) hg p x z
    have ch := strand_core hrow hMP (t := fun q => κ q * a q.1) hh p x z
    simp only [Matrix.one_mul] at ch
    simp only at cg
    have hΦ : M p.2 z * (T * (M p.1 x * P)) =
        (κ p * b p.1)⁻¹ • ((κ (x, z) * b x) • (M p.2 z * (M p.1 x * P))) := by
      rw [cg, smul_smul, inv_mul_cancel₀ hkb, one_smul]
    by_cases hax : a x = 0
    · have hΨ : M p.2 z * (M p.1 x * P) = 0 := by
        rw [hax, mul_zero, zero_smul] at ch
        exact (smul_eq_zero.mp ch.symm).resolve_left hka
      rw [hΦ, hΨ]
      simp
    · have hk : κ (x, z) • (M p.2 z * (M p.1 x * P)) =
          ((κ p * a p.1) * (a x)⁻¹) • (M p.2 z * (M p.1 x * P)) := by
        have := congrArg (fun Z => (a x)⁻¹ • Z) ch
        simp only [smul_smul] at this
        rw [show (a x)⁻¹ * (κ (x, z) * a x) = κ (x, z) by field_simp] at this
        rw [this, mul_comm]
      rw [hΦ, mul_comm (κ (x, z)) (b x), ← smul_smul, hk, smul_smul, smul_smul]
      simp only [lam, hax, ite_false, mul_assoc]
  calc T * (M p.1 x * P) = ∑ z, M p.2 z * (T * (M p.1 x * P)) := by
        rw [← Finset.sum_mul, hsum, Matrix.one_mul]
    _ = ∑ z, lam • (M p.2 z * (M p.1 x * P)) := Finset.sum_congr rfl fun z _ => each z
    _ = lam • (M p.1 x * P) := by
        rw [← Finset.smul_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]

/-- **A good row on the second strand**: if a transparent state `h = κ a(q₂)` and the state
`g = κ b(q₂)` differ by a factor of the second strand, every block of a row `p₂` where
`κ(p) a(p₂) b(p₂) ≠ 0` acts on `T P` by a scalar. -/
theorem right_scalar_of_factor {κ : Fin n × Fin n → ℂ} {a b : Fin n → ℂ} {T : Matrix ι ι ℂ}
    (hh : ∀ p, ∑ q, (κ q * a q.2) • (M p.2 q.2 * M p.1 q.1 * P) = (κ p * a p.2) • (1 * P))
    (hg : ∀ p, ∑ q, (κ q * b q.2) • (M p.2 q.2 * M p.1 q.1 * P) = (κ p * b p.2) • (T * P))
    (p : Fin n × Fin n) (hκ : κ p ≠ 0) (ha : a p.2 ≠ 0) (hb : b p.2 ≠ 0) (z : Fin n) :
    ∃ lam : ℂ, M p.2 z * (T * P) = lam • (M p.2 z * P) := by
  have hkb : κ p * b p.2 ≠ 0 := mul_ne_zero hκ hb
  have hka : κ p * a p.2 ≠ 0 := mul_ne_zero hκ ha
  let lam : ℂ := if a z = 0 then 0 else (κ p * b p.2)⁻¹ * (b z * ((κ p * a p.2) * (a z)⁻¹))
  refine ⟨lam, ?_⟩
  have each : ∀ x, M p.2 z * (T * (M p.1 x * P)) = lam • (M p.2 z * (M p.1 x * P)) := by
    intro x
    have cg := strand_core hrow hMP (t := fun q => κ q * b q.2) hg p x z
    have ch := strand_core hrow hMP (t := fun q => κ q * a q.2) hh p x z
    simp only [Matrix.one_mul] at ch
    simp only at cg
    have hΦ : M p.2 z * (T * (M p.1 x * P)) =
        (κ p * b p.2)⁻¹ • ((κ (x, z) * b z) • (M p.2 z * (M p.1 x * P))) := by
      rw [cg, smul_smul, inv_mul_cancel₀ hkb, one_smul]
    by_cases haz : a z = 0
    · have hΨ : M p.2 z * (M p.1 x * P) = 0 := by
        rw [haz, mul_zero, zero_smul] at ch
        exact (smul_eq_zero.mp ch.symm).resolve_left hka
      rw [hΦ, hΨ]
      simp
    · have hk : κ (x, z) • (M p.2 z * (M p.1 x * P)) =
          ((κ p * a p.2) * (a z)⁻¹) • (M p.2 z * (M p.1 x * P)) := by
        have := congrArg (fun Z => (a z)⁻¹ • Z) ch
        simp only [smul_smul] at this
        rw [show (a z)⁻¹ * (κ (x, z) * a z) = κ (x, z) by field_simp] at this
        rw [this, mul_comm]
      rw [hΦ, mul_comm (κ (x, z)) (b z), ← smul_smul, hk, smul_smul, smul_smul]
      simp only [lam, haz, ite_false, mul_assoc]
  calc M p.2 z * (T * P) = ∑ x, M p.2 z * (T * (M p.1 x * P)) := by
        rw [← Matrix.mul_sum, ← Matrix.mul_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]
    _ = ∑ x, lam • (M p.2 z * (M p.1 x * P)) := Finset.sum_congr rfl fun x _ => each x
    _ = lam • (M p.2 z * P) := by
        rw [← Finset.smul_sum, ← Matrix.mul_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]


end Core

end SymPlGH.Evaluation.Ordinary

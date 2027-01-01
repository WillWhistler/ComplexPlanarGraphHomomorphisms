module

public import SymPlGH.Evaluation.Ordinary.ProbeCodeCharge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transports have finite order

See Section 17. On pair coordinates the transport of a
state is the channel of its passage with both pairs of ports exchanged (`transportMatrix`,
`transportMatrix_mulVec`), so it is actual; composed with the aggregate probe `P_zero` it is an
actual operator whose powers lie on finitely many rays at finite type. A linear map that preserves
`D'`, is injective there and fixes `1`, and that is read by such an operator, has finite order on
`D'` (`finite_order_of_rays`): two powers on one ray differ by a scalar, which the fixed cup makes
one. This gives the finite order of Lemma 17.8 by one argument for all the states.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {C : CodeAtoms (Fin n)}

/-- Taking the vector of entries of a matrix is injective. -/
theorem probe_entries_injective {X Z : Matrix (Fin n) (Fin n) ℂ} (h : entries X = entries Z) : X = Z := by
  ext i j
  exact congrFun h (i, j)

/-- The pinching acts on the entries of a matrix as `X ↦ Σ_a P_a X P_a`. -/
theorem pinch_mulVec (X : Matrix (Fin n) (Fin n) ℂ) :
    pinchChannel C *ᵥ entries X = entries (∑ a, C.P a * X * C.P a) := by
  rw [pinchChannel, normalizedGramChannel_kraus]
  simp only [pinchKraus_apply, C.herm, Nat.cast_one, inv_one, one_smul, Matrix.mul_assoc]

/-- The pinching channel fixes every member of the probe commutant. -/
theorem pinch_mulVec_of_mem {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    pinchChannel C *ᵥ entries X = entries X := by
  rw [pinch_mulVec, pinch_fix hX]

section Abstract

variable {T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
  (hmem : ∀ X ∈ probeComm C, T X ∈ probeComm C)
include hmem

/-- Powers of the transport preserve the probe commutant. -/
theorem probe_pow_mem (k : ℕ) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    (T ^ k) X ∈ probeComm C := by
  induction k with
  | zero => simpa using hX
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hmem _ ih

/-- If the transport is injective on the probe commutant, so are its powers. -/
theorem probe_pow_inj (hinj : ∀ X ∈ probeComm C, T X = 0 → X = 0) (k : ℕ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ probeComm C) (h0 : (T ^ k) X = 0) : X = 0 := by
  induction k generalizing X with
  | zero => simpa using h0
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at h0
    exact hinj X hX (ih (hmem X hX) h0)

/-- **A transport read by an operator with finitely many power rays has finite order on the
aggregate probe** (Lemma 17.8). -/
theorem finite_order_of_rays [NeZero n] (hinj : ∀ X ∈ probeComm C, T X = 0 → X = 0)
    (hone : T 1 = 1) (Q : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hQ : ∀ X ∈ probeComm C, Q *ᵥ entries X = entries (T X))
    (rays : (Set.range fun k : ℕ => projectiveRay ℂ (Q ^ (k + 1))).Finite) :
    ∃ m, 0 < m ∧ ∀ X ∈ probeComm C, (T ^ m) X = X := by
  have hQk : ∀ k, ∀ X ∈ probeComm C, Q ^ k *ᵥ entries X = entries ((T ^ k) X) := by
    intro k
    induction k with
    | zero => intro X _; simp
    | succ k ih =>
      intro X hX
      rw [pow_succ, ← Matrix.mulVec_mulVec, hQ X hX, ih _ (hmem X hX), pow_succ,
        Module.End.mul_apply]
  have hone' : ∀ k, (T ^ k) 1 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hone, ih]
  let ray (k : ℕ) := projectiveRay ℂ (Q ^ (k + 1))
  have notInj : ¬ Function.Injective ray := fun inj =>
    (Set.infinite_of_injective_forall_mem inj (fun k => Set.mem_range_self k)).not_finite rays
  obtain ⟨a, b, hab, coll⟩ : ∃ a b, a < b ∧ ray a = ray b := by
    unfold Function.Injective at notInj
    push Not at notInj
    obtain ⟨a, b, same, diff⟩ := notInj
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact ⟨a, b, lt, same⟩
    · exact ⟨b, a, gt, same.symm⟩
  obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℂ _ _).mp coll
  have hcv : ∀ X ∈ probeComm C, (c : ℂ) • entries ((T ^ (a + 1)) X) = entries ((T ^ (b + 1)) X) := by
    intro X hX
    rw [← hQk _ X hX, ← hQk _ X hX, ← hc, Matrix.smul_mulVec]
    rfl
  have hc1 : (c : ℂ) = 1 := by
    have h := hcv 1 one_mem_probeComm
    rw [hone', hone'] at h
    have h0 := congrFun h (0, 0)
    simpa [entries, Matrix.one_apply] using h0
  refine ⟨b - a, by omega, fun X hX => ?_⟩
  have h := hcv X hX
  rw [hc1, one_smul] at h
  have h2 := probe_entries_injective h
  have h3 : (T ^ (b + 1)) X = (T ^ (a + 1)) ((T ^ (b - a)) X) := by
    rw [show b + 1 = (a + 1) + (b - a) by omega, pow_add, Module.End.mul_apply]
  have hd : (T ^ (a + 1)) (X - (T ^ (b - a)) X) = 0 := by
    rw [map_sub, ← h3, h2, sub_self]
  exact (sub_eq_zero.mp (probe_pow_inj hmem hinj (a + 1)
    (Submodule.sub_mem _ hX (probe_pow_mem hmem _ hX)) hd)).symm

end Abstract

section Cable

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The transport on pair coordinates**: the channel of the passage with both pairs of ports
exchanged. -/
def transportMatrix (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  (cableChannel c t).submatrix Prod.swap Prod.swap

/-- The transport matrix acts on entry vectors as the probe transport. -/
theorem transportMatrix_mulVec (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    transportMatrix c t *ᵥ entries X = entries (probeTransport c t X) := by
  funext p
  obtain ⟨a', b'⟩ := p
  simp only [transportMatrix, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Prod.swap,
    cableChannel_apply, entries, probeTransport_entry, Fintype.sum_prod_type, Finset.sum_mul]
  rw [sum_rot3 (fun a b y => cableW c t (y, b') b * star (cableW c t (y, a') a) * X a b)]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The transport has trivial kernel on the aggregate probe. -/
theorem probeTransport_inj {t : Y → ℂ} {c : Y × Fin n → Fin n × Y → ℂ}
    (hK : KrausProbeLaws C (cableBlock c t)) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) (h0 : probeTransport c t X = 0) :
    X = 0 := by
  have h := probeTransport_inner hK transpose X hX
  simp only [h0, Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero] at h
  have hn : ∀ a b, star (X a b) * X a b = ((Complex.normSq (X a b) : ℝ) : ℂ) := fun a b => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  simp only [hn] at h
  have h' : (∑ a, ∑ b, Complex.normSq (X a b) : ℝ) = 0 := by exact_mod_cast h.symm
  ext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun a => ∑ b, Complex.normSq (X a b))
    (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)).mp h' a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun b => Complex.normSq (X a b)) (fun b _ => Complex.normSq_nonneg _)).mp h1 b
    (Finset.mem_univ b)
  exact Complex.normSq_eq_zero.mp h2

end Cable

end SymPlGH.Evaluation.Ordinary

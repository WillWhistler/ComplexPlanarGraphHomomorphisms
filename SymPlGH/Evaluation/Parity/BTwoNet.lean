module

public import SymPlGH.Evaluation.Parity.BTwo
public import SymPlGH.Evaluation.Parity.BTwoEntries
public import SymPlGH.Util.SharedFacts

/-!
# The ring of four bowties realizes `B₂`

See Section 16. The class networks `Q E_ab`, `Q* Q E_ab`, `Q Q* Q E_ab` and
`Q* Q Q* Q E_ab` closed at `(a, b)` are built by the bowtie steps, the
conjugate edges being bundles of `h - 1` parallel edges (`h` the full
period). The closed ring has class value `n⁸ (T² E_ab)(a,b) = n⁷ B₂(a,b)`.

**Theorem** (`commute_of_ordinaryFRT`): for an ordinary lift with core
diagonal one, physical FRT makes the mixed triangle matrices commute.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly SymPlGH.Evaluation.Parity.Channel
open scoped BigOperators Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)

/-- The `(period - 1)`th power of a core entry is its conjugate. -/
theorem lift_core_pow_pred (i j : Fin L.order) :
    L.core i j ^ (L.period - 1) = star (L.core i j) :=
  (star_eq_pow_pred_of_torsion L.toPeriodicLift.period_pos (L.core_torsion' i j)).symm

/-- The core matrix of the lift is symmetric. -/
theorem lift_core_symm (i j : Fin L.order) : L.core i j = L.core j i := by
  have := congrFun (congrFun L.core_symmetric i) j
  simpa [Matrix.transpose_apply] using this.symm

include hdiag in
/-- The bowtie of `Q` for the lift in terms of the core entries. -/
theorem qTie_lift (c p p' r r' : Fin L.order) :
    (triangleDataOfLift L hdiag).qTie c p p' r r' =
      L.core c r ^ (L.period - 1) * L.core p c ^ 1 * L.core p' c ^ (L.period - 1) *
        L.core p p' ^ (L.period - 1) * L.core r' r ^ 1 * L.core c r' ^ 1 := by
  simp only [TriangleData.qTie, triangleDataOfLift, lift_core_pow_pred, pow_one]
  rw [lift_core_symm L p c, lift_core_symm L p' c, lift_core_symm L p p']
  ring

include hdiag in
/-- The bowtie of `Q*` for the lift in terms of the core entries. -/
theorem qsTie_lift (c p p' r r' : Fin L.order) :
    (triangleDataOfLift L hdiag).qsTie c p p' r r' =
      L.core c r ^ (L.period - 1) * L.core p c ^ 1 * L.core p' c ^ (L.period - 1) *
        L.core p p' ^ 1 * L.core r' r ^ (L.period - 1) * L.core c r' ^ 1 := by
  simp only [TriangleData.qsTie, triangleDataOfLift, lift_core_pow_pred, pow_one]
  rw [lift_core_symm L p c, lift_core_symm L p' c, lift_core_symm L r' r]
  ring

namespace TriangleData

variable {n : ℕ} (D : TriangleData n)

/-- Summing against a matrix unit picks out its entry. -/
theorem sum_unit (a b : Fin n) (F : Fin n → Fin n → Fin n → ℂ) :
    ∑ p, ∑ r, ∑ c, unit a b p r * F c p r = ∑ c, F c a b := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [unit]
  · intro r _ hr
    simp [unit, hr]
  · simp
  · intro p _ hp
    simp [unit, hp]
  · simp

/-- The inner product with the matrix unit at `(a, b)` is the entry at `(a, b)`. -/
theorem ip_unit (a b : Fin n) (Y : Matrix (Fin n) (Fin n) ℂ) : ip (unit a b) Y = Y a b := by
  rw [ip_apply]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
  · simp [unit]
  · intro j _ hj; simp [unit, hj]
  · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [unit, hi]
  · simp

end TriangleData

/-- A triple finite sum can be reversed. -/
theorem sum_rev3 {n : ℕ} (F : Fin n → Fin n → Fin n → ℂ) :
    ∑ p, ∑ r, ∑ c, F p r c = ∑ c, ∑ r, ∑ p, F p r c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
  rw [Finset.sum_comm]

/-- The four partial chains `Q E`, `Q* Q E`, `Q Q* Q E`, `Q* Q Q* Q E`. -/
def chainX (D : TriangleData L.order) : ℕ → Fin L.order → Fin L.order →
    Matrix (Fin L.order) (Fin L.order) ℂ
  | 0, a, b => TriangleData.unit a b
  | k + 1, a, b => if k % 2 = 0 then D.Q (chainX D k a b) else D.Qs (chainX D k a b)

/-- **The ring of four bowties** as a realized two-mark class network
with value `n⁸ (T² E_ab)(a,b)`. -/
theorem bTwo_classNet :
    ∃ d, ClassNet ι L [0, 1] d (fun v => (L.order : ℂ) ^ 8 *
      chainX L (triangleDataOfLift L hdiag) 4 (v 0) (v 1) (v 0) (v 1)) := by
  set D := triangleDataOfLift L hdiag
  have h2 : 2 ≤ L.period := L.toPeriodicLift.two_le_period
  have N0 : ClassNet ι L [0, 1] (fun _ => 0) (fun v => L.core (v 0) (v 1) ^ 0) :=
    ClassNet.base (by decide) 0 rfl rfl
  have N1 := N0.stepFirst (A := 0) (B := 1) (Po := 2) (Ro := 3) (C := 4) (by decide)
    (L.period - 1) 1 (L.period - 1) (L.period - 1) 1 1 rfl rfl rfl ⟨2, by omega⟩
  have N1' := N1.congr (g' := fun v => (L.order : ℂ) ^ 2 * chainX L D 1 (v 0) (v 1) (v 2) (v 3))
    (fun v => by
      simp only [chainX, Nat.zero_mod, ite_true]
      rw [D.Q_entry, TriangleData.sum_unit]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [qTie_lift L hdiag]
      simp)
  have N2 := N1'.step_mid (A := 0) (P := 2) (R := 3) (B := 1) (Po := 5) (Ro := 6) (C := 7)
    (by decide) (L.period - 1) 1 (L.period - 1) 1 (L.period - 1) 1 (by simp) (by simp) (by simp) ⟨2, by omega⟩
    (by simp; exact ⟨2, by omega⟩) (by simp; exact ⟨2, by omega⟩)
  have N2' := N2.congr (g' := fun v => (L.order : ℂ) ^ 4 * chainX L D 2 (v 0) (v 1) (v 5) (v 6))
    (fun v => by
      simp only [chainX, Nat.zero_mod, ite_true, Nat.one_mod, one_ne_zero, ite_false]
      rw [show (L.order : ℂ) ^ 4 = (L.order : ℂ) ^ 2 * (L.order : ℂ) ^ 2 by ring, mul_assoc,
        D.Qs_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [qsTie_lift L hdiag]
      simp only [Function.update_apply]
      simp
      ring)
  have N3 := N2'.step_mid (A := 0) (P := 5) (R := 6) (B := 1) (Po := 8) (Ro := 9) (C := 10)
    (by decide) (L.period - 1) 1 (L.period - 1) (L.period - 1) 1 1 (by simp) (by simp) (by simp) ⟨2, by omega⟩
    (by simp; exact ⟨2, by omega⟩) (by simp; exact ⟨2, by omega⟩)
  have N3' := N3.congr (g' := fun v => (L.order : ℂ) ^ 6 * chainX L D 3 (v 0) (v 1) (v 8) (v 9))
    (fun v => by
      simp only [chainX]
      rw [show (L.order : ℂ) ^ 6 = (L.order : ℂ) ^ 4 * (L.order : ℂ) ^ 2 by ring, mul_assoc]
      simp only [show (2 : ℕ) % 2 = 0 from rfl, ite_true]
      rw [D.Q_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [qTie_lift L hdiag]
      simp only [Function.update_apply]
      simp
      ring)
  have N4 := N3'.stepLast (A := 0) (P := 8) (R := 9) (B := 1) (C := 11)
    (by decide) (L.period - 1) 1 (L.period - 1) 1 (L.period - 1) 1 (by simp) ⟨2, by omega⟩
    (by simp; exact ⟨2, by omega⟩) (by simp; exact ⟨2, by omega⟩)
  refine ⟨_, N4.congr fun v => ?_⟩
  simp only [chainX, Nat.reduceMod, ite_true, one_ne_zero, ite_false, Nat.zero_mod]
  symm
  rw [show (L.order : ℂ) ^ 8 = (L.order : ℂ) ^ 6 * (L.order : ℂ) ^ 2 by ring, mul_assoc,
    D.Qs_entry]
  simp only [Finset.mul_sum]
  rw [sum_rev3]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun p _ => ?_
  rw [qsTie_lift L hdiag, lift_core_symm L (v 0) p, lift_core_symm L r (v 1)]
  simp only [Function.update_apply]
  simp
  ring

/-- The chain of length four is the triangle map applied to a matrix unit. -/
theorem chainX_four (a b : Fin L.order) :
    chainX L (triangleDataOfLift L hdiag) 4 a b =
      (triangleDataOfLift L hdiag).T ((triangleDataOfLift L hdiag).T (TriangleData.unit a b)) := by
  simp [chainX, TriangleData.T]

namespace TriangleData

variable {n : ℕ} (D : TriangleData n)

/-- `B₂(a,b) = n ‖T E_ab‖²` is a positive real. -/
theorem B2_pos (a b : Fin n) : ∃ r : ℝ, 0 < r ∧ D.B2 a b = r := by
  refine ⟨n * nsq (D.T (unit a b)), ?_, ?_⟩
  · apply mul_pos (by exact_mod_cast D.order_pos)
    rcases (nsq_nonneg (D.T (unit a b))).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : D.T (unit a b) = 0 := (nsq_eq_zero_iff _).mp h.symm
      have := D.ip_T_left (unit a b) (unit a b)
      rw [h0, ip_zero_left, D.ip_Q_unit] at this
      exact inv_ne_zero D.n_ne_zero this.symm
  · rw [B2_eq, ip_self]
    push_cast
    rfl

/-- A positive real of finite order is one. -/
alias eq_one_of_pos_of_finOrder := SymPlGH.Shared.eq_one_of_pos_of_finOrder

end TriangleData

/-- **The basis test is necessary at physical FRT** (Lemma 16.3): for
an ordinary lift with core diagonal one, physical FRT makes the mixed
triangle matrices commute. -/
theorem commute_of_ordinaryFRT (frt : OrdinaryFRT M) (a b : Fin L.order) :
    Commute ((triangleDataOfLift L hdiag).U a) ((triangleDataOfLift L hdiag).U b) := by
  set D := triangleDataOfLift L hdiag
  obtain ⟨d, N⟩ := bTwo_classNet L hdiag
  have hn : (L.order : ℂ) ≠ 0 := D.n_ne_zero
  have hG : ∀ x y : Fin L.order, (L.order : ℂ) ^ 8 * chainX L D 4 x y x y =
      (L.order : ℂ) ^ 7 * D.B2 x y := by
    intro x y
    rw [chainX_four, TriangleData.B2, TriangleData.ip_unit]
    field_simp
    ring
  apply D.commute_of_B2
  intro x y
  obtain ⟨r, hr, hB⟩ := D.B2_pos x y
  let v : ℕ → Fin L.order := Function.update (fun _ => x) 1 y
  let v' : ℕ → Fin L.order := fun _ => x
  have hv0 : v 0 = x := by simp [v]
  have hv1 : v 1 = y := by simp [v]
  have e : (L.order : ℂ) ^ 8 * chainX L D 4 (v 0) (v 1) (v 0) (v 1) = (L.order : ℂ) ^ 7 * r := by
    rw [hv0, hv1, hG, hB]
  have e' : (L.order : ℂ) ^ 8 * chainX L D 4 (v' 0) (v' 1) (v' 0) (v' 1) = (L.order : ℂ) ^ 7 := by
    simp only [v']
    rw [hG, D.B2_self, mul_one]
  have ht := N.torsion_of_frt frt v v'
    (by rw [e]; exact mul_ne_zero (pow_ne_zero _ hn) (by exact_mod_cast hr.ne'))
    (by rw [e']; exact pow_ne_zero _ hn)
  rw [e, e', mul_div_cancel_left₀ _ (pow_ne_zero _ hn)] at ht
  rw [hB, TriangleData.eq_one_of_pos_of_finOrder hr ht]
  simp

end SymPlGH.Evaluation.Parity

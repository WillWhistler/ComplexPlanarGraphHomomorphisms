module

public import SymPlGH.Paper.Section31InsertableExtras
public import SymPlGH.Paper.PrintedFirstE

/-!
# Lemma 31.2 in full (the Ising test), for insertable matrices

Insertable matrices on indices are the members of an insertable list (`IndexListInsertable`: the
list of their pullbacks has access to the problem for all plane graphs over it), and "the
indicators are insertable" means that every insertable list containing the matrix remains
insertable when the indicators are added (Section 31).

* `isingTest_together`: the Ising test for a matrix insertable together with a palette; its
  indicators are insertable together with it.
* `insertableTogether_of_realAdjoinable_indicator`: an adjoinable indicator is insertable together
  with every palette carrying the edge.
* `lemma_31_2_printed_full`: Lemma 31.2, clauses (a), (b) and (c).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsingTestFull

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.Paper.IndexInsertable
open SymPlGH.Paper.Together
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {Pal₀ : ClassPalette P}

/-- Positive Hadamard powers of a matrix insertable together with a palette. -/
theorem together_hadamardPow {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : InsertableTogether L Pal₀ M) (k : ℕ) (hk : 0 < k) :
    InsertableTogether L Pal₀ (fun a b => M a b ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa only [pow_one] using hM
  | succ k _ ih => simpa only [pow_succ] using ih.had hM

/-- **Equal even row moments** of a matrix insertable together with a palette carrying the edge,
with positive diagonal, at a problem that is not `#P`-hard. -/
theorem together_rowMoments_eq (hedge : Pal₀.Carries (edgeQbar P)) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : InsertableTogether L Pal₀ X)
    (hpos : ∀ a, 0 < X a a) (k : ℕ) (hk : 0 < k) (a b : Fin L.order) :
    ∑ j, (X a j ^ 2) ^ k = ∑ j, (X b j ^ 2) ^ k := by
  let Y : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => X a b ^ k
  have hY : InsertableTogether L Pal₀ Y := together_hadamardPow hX k hk
  have hW : InsertableTogether L Pal₀ (Y * Y.transpose) := hY.mul hY.transpose
  have hdiag : ∀ e, (Y * Y.transpose) e e = ∑ j, (X e j ^ 2) ^ k := by
    intro e
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply]
    change X e j ^ k * X e j ^ k = _
    ring
  have hposW : ∀ e, 0 < ∑ j, (X e j ^ 2) ^ k := fun e =>
    lt_of_lt_of_le (pow_pos (pow_pos (hpos e) 2) k)
      (Finset.single_le_sum (f := fun j => (X e j ^ 2) ^ k) (fun j _ => by positivity)
        (Finset.mem_univ e))
  have := hW.diag_eq hedge nh (fun e => by rw [hdiag]; exact (hposW e).le)
    (a := a) (b := b) (by rw [hdiag]; exact (hposW a).ne') (by rw [hdiag]; exact (hposW b).ne')
  rwa [hdiag, hdiag] at this

/-- The indicator of the support relation of a matrix insertable together with a palette. -/
theorem together_indicator_of_supp {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : InsertableTogether L Pal₀ M) (S : Setoid (Fin L.order))
    (hS : ∀ a b, M a b ≠ 0 ↔ S.r a b) : InsertableTogether L Pal₀ (setoidIndicator L S) := by
  have h := hM.supp
  have heq : (fun a b => if M a b ≠ 0 then (1 : ℝ) else 0) = setoidIndicator L S := by
    funext a b
    unfold setoidIndicator
    by_cases hab : S.r a b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hS a b).mpr hab)), ite_eq_left_of_eq_true _ _ (eq_true hab)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hab ((hS a b).mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hab)]
  rwa [heq] at h

/-- The indicator of the row classes of a nonnegative endpoint insertable together with a
palette. -/
theorem together_indicator_of_twin {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : InsertableTogether L Pal₀ M) (E : NonnegEndpoint M) (S : Setoid (Fin L.order))
    (hS : ∀ a b, M a = M b ↔ S.r a b) : InsertableTogether L Pal₀ (setoidIndicator L S) := by
  obtain ⟨R₀, -, read₀⟩ := id hM
  let a₀ : Fin L.order := ⟨0, L.order_pos⟩
  have hγ : SymPlGH.Bridge.qbarComplexEmbedding (R₀ a₀ a₀)⁻¹ = ((E.c⁻¹ : ℝ) : ℂ) := by
    rw [map_inv₀, read₀, E.diag]; push_cast; rfl
  have hM' := hM.smul _ E.c⁻¹ hγ
  have hval (a b : Fin L.order) : E.supp.r a b →
      E.c⁻¹ * M a b = isingEntry (E.ρ a) (E.φ a) (E.φ b) := by
    intro hab
    rw [E.form a b hab, ← mul_assoc, inv_mul_cancel₀ E.c_pos.ne', one_mul]
  have hzero (a b : Fin L.order) : ¬ E.supp.r a b → M a b = 0 := by
    intro hab
    by_contra h
    exact hab ((E.supp_iff a b).mp h)
  have h0 (a b : Fin L.order) : 0 ≤ E.c⁻¹ * M a b := by
    by_cases hab : E.supp.r a b
    · rw [hval a b hab]
      exact (isingEntry_pos_le_one (E.ρ_pos a) (E.ρ_lt_one a) _ _).1.le
    · rw [hzero a b hab, mul_zero]
  have h1 (a b : Fin L.order) : E.c⁻¹ * M a b ≤ 1 := by
    by_cases hab : E.supp.r a b
    · rw [hval a b hab]
      exact (isingEntry_pos_le_one (E.ρ_pos a) (E.ρ_lt_one a) _ _).2
    · rw [hzero a b hab, mul_zero]
      exact zero_le_one
  have h := hM'.twin h0 h1
  have heq : (fun a b => if E.c⁻¹ * M a b = 1 then (1 : ℝ) else 0) = setoidIndicator L S := by
    funext a b
    have hiff : E.c⁻¹ * M a b = 1 ↔ S.r a b := by
      rw [← hS, E.twin_iff]
      by_cases hab : E.supp.r a b
      · rw [hval a b hab, isingEntry_eq_one_iff (E.ρ_pos a) (E.ρ_lt_one a)]
        exact ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩
      · rw [hzero a b hab, mul_zero]
        exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h.1 hab⟩
    unfold setoidIndicator
    by_cases hab : S.r a b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hab)), ite_eq_left_of_eq_true _ _ (eq_true hab)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hab (hiff.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hab)]
  rwa [heq] at h

/-- **The Ising test for a matrix insertable together with a palette**: at a problem that is not
`#P`-hard, a matrix insertable together with a palette carrying the edge, with nonnegative entries,
positive semidefinite and without zero row, is a nonnegative endpoint, and the indicators of its
row classes and of its components are insertable together with it. -/
theorem isingTest_together (hedge : Pal₀.Carries (edgeQbar P)) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : InsertableTogether L Pal₀ X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) :
    ∃ E : NonnegEndpoint X,
      InsertableTogether L Pal₀ (setoidIndicator L (Setoid.ker fun a => X a)) ∧
      InsertableTogether L Pal₀ (setoidIndicator L E.supp) := by
  have hpos : ∀ a, 0 < X a a := by
    intro a
    refine lt_of_le_of_ne (nn a a) (Ne.symm fun h0 => ?_)
    obtain ⟨b, hb⟩ := full a
    exact hb (psd_eq_zero_of_diag psd h0 b)
  let a₀ : Fin L.order := ⟨0, L.order_pos⟩
  have : Nonempty (Fin L.order) := ⟨a₀⟩
  have diag : ∀ a, X a a = X a₀ a₀ := fun a =>
    hX.diag_eq hedge nh (fun e => nn e e) (hpos a).ne' (hpos a₀).ne'
  obtain ⟨E⟩ := nonnegEndpoint_of_moments X nn psd (hpos a₀) diag
    (hX.nonnegativeClass nh (fun a b => (psd_symm psd a b).symm) nn)
    (fun a b k hk => together_rowMoments_eq hedge nh hX hpos k hk a b)
  exact ⟨E, together_indicator_of_twin hX E _ fun _ _ => Iff.rfl,
    together_indicator_of_supp hX E.supp E.supp_iff⟩

/-- An adjoinable indicator (`RealAdjoinable`) is insertable together with every palette carrying
the edge. -/
theorem insertableTogether_of_realAdjoinable_indicator (hedge : Pal₀.Carries (edgeQbar P))
    {S : Setoid (Fin L.order)} (h : RealAdjoinable L (setoidIndicator L S)) :
    InsertableTogether L Pal₀ (setoidIndicator L S) := by
  obtain ⟨R, s, hs, hR, read⟩ := h
  let a₀ : Fin L.order := ⟨0, L.order_pos⟩
  have r0 : SymPlGH.Bridge.qbarComplexEmbedding (R a₀ a₀) = (s : ℂ) := by
    rw [read]; simp [setoidIndicator]
  refine ⟨(R a₀ a₀)⁻¹ • R, (ClassTogether.of_adjoinable hedge hR).smul _, fun a b => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, r0, read]
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp

/-- The two indicators of the Ising test, as a list of two complex matrices. -/
def isingIndicators (X : Matrix (Fin L.order) (Fin L.order) ℝ) (S : Setoid (Fin L.order)) :
    Fin 2 → Matrix (Fin L.order) (Fin L.order) ℂ :=
  ![fun a b => ((setoidIndicator L (Setoid.ker fun a => X a) a b : ℝ) : ℂ),
    fun a b => ((setoidIndicator L S a b : ℝ) : ℂ)]

/-- Adding two indicators insertable together with the palette of an insertable list. -/
theorem append_isingIndicators {k : ℕ} {Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ}
    (happ : ∀ {m : ℕ} (Ys : Fin m → Matrix (Fin L.order) (Fin L.order) ℂ),
        (∀ j, ∃ R : Matrix (Fin L.order) (Fin L.order) Qbar, ClassTogether L Pal₀ R ∧
          ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = Ys j a b) →
        IndexListInsertable L (Fin.append Xs Ys))
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) (S : Setoid (Fin L.order))
    (h1 : InsertableTogether L Pal₀ (setoidIndicator L (Setoid.ker fun a => X a)))
    (h2 : InsertableTogether L Pal₀ (setoidIndicator L S)) :
    IndexListInsertable L (Fin.append Xs (isingIndicators X S)) := by
  refine happ _ fun j => ?_
  fin_cases j
  · obtain ⟨R, hR, read⟩ := h1
    exact ⟨R, hR, fun a b => read a b⟩
  · obtain ⟨R, hR, read⟩ := h2
    exact ⟨R, hR, fun a b => read a b⟩

open Classical in
/-- **Lemma 31.2 (Ising test)**, clauses (a), (b) and (c), for insertable matrices: if the
problem is not `#P`-hard,
(a) every member of an insertable list on indices that is real, symmetric and nonnegative is in
the nonnegative class (each component a zero index or one of the two forms of Theorem 2.N);
(b) every even gadget value that is real, nonnegative, positive semidefinite and without zero row
is a nonnegative endpoint (constant diagonal `c > 0`, row classes of `t` indices, components of
`t 2^e`, a strict Ising product with couplings in `(0, 1)` on each component);
(c) the same holds for every member of an insertable list that is real, nonnegative, positive
semidefinite and without zero row; for such a matrix the list stays insertable when the indicators
of its row classes and of its components are added; for the matrix of (b) every insertable list
stays insertable when they are added; and for both, the entries are positive within the
components and zero between them, the rank times `t` is `m`, and a vector is in the kernel exactly
when its sums over the row classes vanish. -/
theorem lemma_31_2_printed_full (nh : ¬ IsTuringHard P) :
    (∀ {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ), IndexListInsertable L Xs →
      ∀ (i : Fin k) (X : Matrix (Fin L.order) (Fin L.order) ℝ), (∀ a b, Xs i a b = (X a b : ℂ)) →
        (∀ a b, X a b = X b a) → (∀ a b, 0 ≤ X a b) → PlanarHom.Structures.NonnegativeClass X) ∧
    (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActual P L X → (∀ a b, 0 ≤ X a b) →
      X.PosSemidef → FullRow X → Nonempty (NonnegEndpoint X)) ∧
    (∀ {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ), IndexListInsertable L Xs →
      ∀ (i : Fin k) (X : Matrix (Fin L.order) (Fin L.order) ℝ), (∀ a b, Xs i a b = (X a b : ℂ)) →
        (∀ a b, 0 ≤ X a b) → X.PosSemidef → FullRow X →
        ∃ E : NonnegEndpoint X,
          IndexListInsertable L (Fin.append Xs (isingIndicators X E.supp)) ∧
          (∀ a b, E.supp.r a b → 0 < X a b) ∧ (∀ a b, ¬ E.supp.r a b → X a b = 0) ∧
          X.rank * E.t = L.order ∧
          ∀ v : Fin L.order → ℝ,
            X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0) ∧
    (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ, ClassActual P L X → (∀ a b, 0 ≤ X a b) →
      X.PosSemidef → FullRow X →
      ∃ E : NonnegEndpoint X,
        (∀ {k : ℕ} (Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ), IndexListInsertable L Xs →
          IndexListInsertable L (Fin.append Xs (isingIndicators X E.supp))) ∧
        (∀ a b, E.supp.r a b → 0 < X a b) ∧ (∀ a b, ¬ E.supp.r a b → X a b = 0) ∧
        X.rank * E.t = L.order ∧
        ∀ v : Fin L.order → ℝ,
          X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0) := by
  refine ⟨fun Xs h i X hX hsym hnn =>
      nonnegativeClass_of_indexListInsertable L nh h i X hX hsym hnn,
    fun X hX nn psd full => ?_, fun Xs h i X hX nn psd full => ?_,
    fun X hX nn psd full => ?_⟩
  · obtain ⟨E, -⟩ := SymPlGH.Paper.IsingTest.isingTest_classActual nh hX nn psd full
    exact ⟨E⟩
  · obtain ⟨Pal₀, hedge, hmem, happ⟩ := indexListInsertable_append h
    obtain ⟨E, h1, h2⟩ := isingTest_together hedge nh (hmem i X hX) nn psd full
    obtain ⟨p, z⟩ := SymPlGH.Paper.IsingTest.nonnegEndpoint_pos_and_zero E nn
    have hr : X.rank * E.t = L.order := by simpa using E.rank_mul
    exact ⟨E, append_isingIndicators happ X E.supp h1 h2, p, z, hr,
      SymPlGH.Paper.IsingTest.nonnegEndpoint_mulVec_eq_zero_iff E⟩
  · obtain ⟨E, i1, i2, p, z, hr, ker⟩ :=
      SymPlGH.Paper.IsingTest.isingTest_classActual nh hX nn psd full
    refine ⟨E, fun Xs h => ?_, p, z, hr, ker⟩
    obtain ⟨Pal₀, hedge, -, happ⟩ := indexListInsertable_append h
    exact append_isingIndicators happ X E.supp
      (insertableTogether_of_realAdjoinable_indicator hedge i1)
      (insertableTogether_of_realAdjoinable_indicator hedge i2)

end SymPlGH.Paper.IsingTestFull

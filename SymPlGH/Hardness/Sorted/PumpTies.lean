module

public import SymPlGH.Hardness.Sorted.PumpNative
public import SymPlGH.Hardness.Sorted.PumpStationaryCube
public import SymPlGH.Problem.Paid.PaidReturnFineEquality
public import SymPlGH.Problem.Paid.PaidBinarySupport

/-!
# The block tie and the label tie of a paid stationary cube

Let `S` be a paid quotient pump whose real table is
`S.real_table i₀ i₀ • cubeR lab ρ` with `0 < ρ < 1`. On the physical
colours of its shore the pump reads
`c · cubeT ρ (lab (class a)).1 (lab (class b)).1`, `c > 0`.

* The support of the pump is the **block tie** `[block a = block b]`,
  since `cubeT` vanishes exactly across blocks; it is paid by the support
  payment `PaidNativeSchurBinary.withSupport`.
* The unit level of the pump divided by `c` is the **label tie**
  `[(lab (class a)).1 = (lab (class b)).1]`, since `frameTable ρ x y ≤ 1`
  with equality exactly at `x = y`; it is paid by the unit-level payment
  `exists_paidFineEquality_of_normalizedReturn`.

Both ties and the pump itself are labels of one paid language that
retains every label of `S.payment`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open Channel
open scoped BigOperators

/-! ### The frame table below one -/

/-- For parameters in `(0, 1)`, every frame entry is at most one. -/
theorem frameTable_le_one {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (x y : Fin e → Bool) : frameTable ρ x y ≤ 1 := by
  unfold frameTable
  refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
  · split_ifs
    · exact zero_le_one
    · exact (hρ i).1.le
  · split_ifs
    · exact le_rfl
    · exact (hρ i).2.le

/-- For parameters in `(0, 1)`, a frame entry is one exactly on the diagonal. -/
theorem frameTable_eq_one_iff {e : ℕ} {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (x y : Fin e → Bool) : frameTable ρ x y = 1 ↔ x = y := by
  constructor
  · intro top
    by_contra nd
    obtain ⟨i, different⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact nd (funext h)
    have pos (j : Fin e) : 0 < (if x j = y j then (1 : ℝ) else ρ j) := by
      split_ifs
      · exact one_pos
      · exact (hρ j).1
    have bound (j : Fin e) : (if x j = y j then (1 : ℝ) else ρ j) ≤ 1 := by
      split_ifs
      · exact le_rfl
      · exact (hρ j).2.le
    have lt : (∏ j, if x j = y j then (1 : ℝ) else ρ j) < ∏ _j : Fin e, (1 : ℝ) :=
      Finset.prod_lt_prod₀ (fun j _ => pos j) (fun j _ => bound j)
        ⟨i, Finset.mem_univ i, by simpa [different] using (hρ i).2⟩
    have : frameTable ρ x y < 1 := by simpa [frameTable] using lt
    exact this.ne top
  · rintro rfl
    simp [frameTable]

/-! ### The pump on physical colours -/

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
  {tag : Fin 2} {k e m : ℕ}

/-- The pump on the physical colours of its shore. -/
theorem pump_read (S : D.PaidQuotientPump tag) (lab : Fin q ≃ Lab k e × Fin m) (ρ : Fin e → ℝ)
    (i₀ : Fin q)
    (cube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ)
    (a b : crossDomains l r tag) :
    F.complexEmbedding (S.ambientTable a.val b.val) =
      (S.real_table i₀ i₀ : ℂ) *
        cubeT ρ (lab (D.quotientClass a.val)).1 (lab (D.quotientClass b.val)).1 := by
  rw [S.pullback a b, S.read]
  have := congrFun (congrFun cube (D.quotientClass a.val)) (D.quotientClass b.val)
  simpa [cubeR] using this

/-- For parameters in `(0, 1)`, a weighted cube entry is nonzero exactly when the blocks agree. -/
theorem cubeT_ne_zero_iff {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (i i' : Lab k e) :
    cubeT ρ i i' ≠ 0 ↔ i.1 = i'.1 := by
  unfold cubeT
  by_cases h : i.1 = i'.1
  · simp only [h, ite_true, ne_eq, Complex.ofReal_eq_zero, iff_true]
    exact (frameTable_pos (fun t => (hρ t).1) _ _).ne'
  · simp [h]

/-- For parameters in `(0, 1)`, a weighted cube entry is one exactly on the diagonal. -/
theorem cubeT_eq_one_iff {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (i i' : Lab k e) :
    cubeT ρ i i' = 1 ↔ i = i' := by
  unfold cubeT
  by_cases h : i.1 = i'.1
  · simp only [h, ite_true]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, Complex.ofReal_inj, frameTable_eq_one_iff hρ]
    constructor
    · intro hx
      exact Prod.ext h hx
    · rintro rfl
      rfl
  · simp only [h, ite_false]
    constructor
    · intro z
      exact absurd z zero_ne_one
    · rintro rfl
      exact absurd rfl h

/-- For parameters in `(0, 1)`, every weighted cube entry is a real number in `[0, 1]`. -/
theorem cubeT_range {ρ : Fin e → ℝ} (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (i i' : Lab k e) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ cubeT ρ i i' = (v : ℂ) := by
  unfold cubeT
  by_cases h : i.1 = i'.1
  · exact ⟨frameTable ρ i.2 i'.2, (frameTable_pos (fun t => (hρ t).1) _ _).le,
      frameTable_le_one hρ _ _, by simp [h]⟩
  · exact ⟨0, le_rfl, zero_le_one, by simp [h]⟩

/-- Re-select one placed label of a paid language. -/
def reselect {s t : Fin 2} {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}
    (Q : D.PaidNativeSchurBinary s t A) (i : Fin Q.count) (placed : Q.policy i s t) :
    D.PaidNativeSchurBinary s t (Q.tables i) :=
  { count := Q.count
    tables := Q.tables
    policy := Q.policy
    original := Q.original
    selected := i
    originalTable := Q.originalTable
    originalPolicy := Q.originalPolicy
    selectedTable := rfl
    placed := placed
    access := Q.access }

/-- **The block tie and the label tie of a paid stationary cube.** One
paid language retaining every label of the pump's payment carries the
pump, the block tie and the label tie, all placed on the pump's shore. -/
theorem exists_paidPumpTies (S : D.PaidQuotientPump tag) (lab : Fin q ≃ Lab k e × Fin m)
    (ρ : Fin e → ℝ) (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (i₀ : Fin q)
    (positive : 0 < S.real_table i₀ i₀)
    (cube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ) :
    ∃ (A : Matrix (Fin (l+r)) (Fin (l+r)) F.K) (Q : D.PaidNativeSchurBinary tag tag A)
      (pump blockTie labelTie : Fin Q.count),
      (∀ i, ∃ j, Q.tables j = S.payment.tables i ∧ Q.policy j = S.payment.policy i) ∧
      Q.tables pump = S.ambientTable ∧ Q.policy pump tag tag ∧
      Q.policy blockTie tag tag ∧ Q.policy labelTie tag tag ∧
      (∀ a b : crossDomains l r tag, Q.tables blockTie a.val b.val =
        if (lab (D.quotientClass a.val)).1.1 = (lab (D.quotientClass b.val)).1.1 then 1 else 0) ∧
      (∀ a b : crossDomains l r tag, Q.tables labelTie a.val b.val =
        if (lab (D.quotientClass a.val)).1 = (lab (D.quotientClass b.val)).1 then 1 else 0) := by
  set P := S.payment with hP
  have readC := pump_read S lab ρ i₀ cube
  have cpos : (S.real_table i₀ i₀ : ℂ) ≠ 0 := by
    exact_mod_cast positive.ne'
  -- the block tie
  have support : ∀ a b : crossDomains l r tag, S.ambientTable a.val b.val ≠ 0 ↔
      (lab (D.quotientClass a.val)).1.1 = (lab (D.quotientClass b.val)).1.1 := by
    intro a b
    rw [← cubeT_ne_zero_iff hρ, ← (map_ne_zero F.complexEmbedding), readC a b]
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero cpos h⟩
  let Q₁ := P.withSupport
  have blockRead := P.withSupport_reads_component
    (fun a : crossDomains l r tag => (lab (D.quotientClass a.val)).1.1) support
  -- the label tie, on the language of `Q₁` with the pump re-selected
  have pumpPlaced : Q₁.policy (Fin.castAdd 1 P.selected) tag tag := by
    rw [(P.withSupport_retains P.selected).2]
    exact P.placed
  let Q₂ := reselect Q₁ (Fin.castAdd 1 P.selected) pumpPlaced
  have pumpTable : Q₁.tables (Fin.castAdd 1 P.selected) = S.ambientTable := by
    rw [(P.withSupport_retains P.selected).1, P.selectedTable]
  have tableC : F.complexEmbedding (S.table i₀ i₀) ≠ 0 := by
    rw [S.read]
    exact cpos
  have tableNe : S.table i₀ i₀ ≠ 0 := fun h => tableC (by rw [h, map_zero])
  let scale : F.Kˣ := Units.mk0 _ tableNe
  have normalized : ∀ a b : crossDomains l r tag,
      F.complexEmbedding (Q₁.tables (Fin.castAdd 1 P.selected) a.val b.val / (scale : F.K)) =
        cubeT ρ (lab (D.quotientClass a.val)).1 (lab (D.quotientClass b.val)).1 := by
    intro a b
    rw [pumpTable, map_div₀, readC a b]
    simp only [scale, Units.val_mk0, S.read]
    field_simp
  obtain ⟨E, Q, ⟨rename, retains⟩, read⟩ := D.exists_paidFineEquality_of_normalizedReturn Q₂ scale
    (fun a : crossDomains l r tag => (lab (D.quotientClass a.val)).1)
    (fun a b => by
      obtain ⟨v, h0, h1, hv⟩ := cubeT_range hρ (lab (D.quotientClass a.val)).1
        (lab (D.quotientClass b.val)).1
      exact ⟨v, h0, h1, by rw [normalized a b, hv]⟩)
    (fun a b => by
      rw [← cubeT_eq_one_iff hρ, ← normalized a b]
      constructor
      · intro h
        rw [h, map_one]
      · intro h
        apply F.complexEmbedding.injective
        rw [h, map_one])
  refine ⟨E, Q, rename (Fin.castAdd 1 P.selected), rename (Fin.last P.count), Q.selected,
    fun i => ⟨rename (Fin.castAdd 1 i), ?_⟩, ?_, ?_, ?_, Q.placed, ?_, ?_⟩
  · exact ⟨(retains (Fin.castAdd 1 i)).1.trans (P.withSupport_retains i).1,
      (retains (Fin.castAdd 1 i)).2.trans (P.withSupport_retains i).2⟩
  · exact (retains (Fin.castAdd 1 P.selected)).1.trans pumpTable
  · exact ((retains (Fin.castAdd 1 P.selected)).2 ▸ pumpPlaced :)
  · exact ((retains (Fin.last P.count)).2 ▸ Q₁.placed :)
  · intro a b
    rw [show Q.tables (rename (Fin.last P.count)) a.val b.val = Q₂.tables (Fin.last P.count) a.val b.val from
      congrFun (congrFun (retains (Fin.last P.count)).1 a.val) b.val]
    refine (blockRead a b).trans ?_
    congr 1
  · intro a b
    rw [Q.selectedTable]
    apply F.complexEmbedding.injective
    rw [read a b]
    split_ifs <;> simp

end SymPlGH.Hardness.Sorted.Pump

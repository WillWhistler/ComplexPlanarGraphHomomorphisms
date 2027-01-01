module

public import SymPlGH.Hardness.Ordinary.ClassLevel
public import SymPlGH.Hardness.Ordinary.ClassLattice
public import SymPlGH.Hardness.Ordinary.ChartData
public import SymPlGH.Hardness.Ordinary.ResidualCompare

/-!
# The codes `E` and `F` of the selected pump are exactly adjoinable

Section 34 and Lemmas 31.2 and 31.3:
for a separated chart of the selected pump `X`, the support relation of
`X` is the code `F` (same outer and residual label) and its twin relation
is the code `E` (same outer, residual and active label). Their `0/1`
indicators are exact adjoinable: the support indicator by the support
step, the twin indicator by the twin step applied to `X` divided by its
scale, whose entries lie in `(0, 1]` on the support and equal one exactly
on twins (`0 < ρ < 1`). The code projections are these indicators divided
by the class sizes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The relation of the code `F`: same outer and residual label. -/
abbrev SameF (C : SeparatedChart P L X) (u v : Fin L.order) : Prop :=
  (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1

/-- The relation of the code `E`: same outer, residual and active label. -/
abbrev SameE (C : SeparatedChart P L X) (u v : Fin L.order) : Prop :=
  SameF C u v ∧ (C.label u).2.2.1 = (C.label v).2.2.1

/-- A product of reals in `(0, 1]` lies in `(0, 1]`. -/
theorem finset_prod_mem_Ioc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 < f i ∧ f i ≤ 1) : 0 < (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s absent ih =>
    have ha := h a (Finset.mem_insert_self a s)
    obtain ⟨p, le⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert absent]
    exact ⟨mul_pos ha.1 p, by nlinarith [ha.1, ha.2]⟩

/-- A product of reals in `(0, 1]` is one exactly when every factor is. -/
alias finset_prod_eq_one_iff := SymPlGH.Hardness.Ordinary.NoPump.prod_eq_one_iff_of_mem_Ioc

/-- The pump of the chart divided by its scale. -/
theorem pump_div_scale (C : SeparatedChart P L X) (u v : Fin L.order) :
    X u v / C.scale = if SameF C u v then
      ∏ c, (if (C.label u).2.2.1 c = (C.label v).2.2.1 c then 1 else C.ρ (C.label u).1 c) else 0 := by
  rw [C.pump_form u v, mul_div_cancel_left₀ _ C.scale_pos.ne']

/-- Every coordinate factor of the selected pump lies in `(0, 1]`. -/
alias pump_factor_bounds := SymPlGH.Hardness.Ordinary.NoPump.pump_factor_mem

/-- **The code `F` is exactly adjoinable**: the support indicator of the
selected pump. -/
theorem sameF_exactAdjoinable (C : SeparatedChart P L X) (hX : ClassActualPump P L X) :
    ExactAdjoinable L (fun u v => if SameF C u v then 1 else 0) := by
  have hR : RealAdjoinable L X := realAdjoinable_of_classActual hX.2 hX.1.1
  have e : (fun u v => if SameF C u v then (1 : ℝ) else 0) = fun u v => if X u v ≠ 0 then 1 else 0 := by
    funext u v
    have hd := pump_div_scale C u v
    split_ifs at hd with hF
    · have hpos : 0 < X u v / C.scale := by
        rw [hd]
        exact Finset.prod_pos fun c _ => (pump_factor_bounds C u v c).1
      have : X u v ≠ 0 := fun h0 => by rw [h0, zero_div] at hpos; exact lt_irrefl _ hpos
      rw [ite_eq_left_iff.mpr (fun h => absurd hF h), ite_eq_left_iff.mpr (fun h => absurd this h)]
    · rw [div_eq_zero_iff] at hd
      have : X u v = 0 := hd.resolve_right C.scale_pos.ne'
      rw [ite_eq_right_iff.mpr (fun h => absurd h hF), ite_eq_right_iff.mpr (fun h => absurd this h)]
  rw [e]
  exact exactAdjoinable_iff.mpr ⟨hR.supp, fun a b => by
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩⟩

/-- **The code `E` is exactly adjoinable**: the twin indicator of the
selected pump divided by its scale. -/
theorem sameE_exactAdjoinable (C : SeparatedChart P L X) (hX : ClassActualPump P L X) :
    ExactAdjoinable L (fun u v => if SameE C u v then 1 else 0) := by
  have hR : RealAdjoinable L X := realAdjoinable_of_classActual hX.2 hX.1.1
  let M : Matrix (Fin L.order) (Fin L.order) ℝ := fun u v => X u v / C.scale
  have hM : RealAdjoinable L M := by
    refine RealAdjoinable.of_pos_mul (M := M) C.scale_pos ?_
    convert hR using 2 with u v
    simp only [M]
    field_simp [C.scale_pos.ne']
  have bounds (u v : Fin L.order) : 0 ≤ M u v ∧ M u v ≤ 1 := by
    simp only [M, pump_div_scale]
    split_ifs
    · obtain ⟨p, le⟩ := finset_prod_mem_Ioc Finset.univ _ fun c _ => pump_factor_bounds C u v c
      exact ⟨p.le, le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have e : (fun u v => if SameE C u v then (1 : ℝ) else 0) = fun u v => if M u v = 1 then 1 else 0 := by
    funext u v
    have key : M u v = 1 ↔ SameE C u v := by
      simp only [M, pump_div_scale]
      split_ifs with hF
      · rw [finset_prod_eq_one_iff _ _ fun c _ => pump_factor_bounds C u v c]
        constructor
        · intro hall
          refine ⟨hF, funext fun c => ?_⟩
          have := hall c (Finset.mem_univ c)
          by_contra hne
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at this
          exact (C.ρ_lt_one _ _).ne this
        · rintro ⟨-, hx⟩ c _
          rw [ite_eq_left_iff.mpr (fun h => absurd (congrFun hx c) h)]
      · exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h.1 hF⟩
    by_cases h : SameE C u v
    · rw [ite_eq_left_iff.mpr (fun e => absurd h e), ite_eq_left_iff.mpr (fun e => absurd (key.mpr h) e)]
    · rw [ite_eq_right_iff.mpr (fun e => absurd e h),
        ite_eq_right_iff.mpr (fun e => absurd (key.mp e) h)]
  rw [e]
  exact exactAdjoinable_iff.mpr ⟨hM.twin (fun u v => (bounds u v).1) (fun u v => (bounds u v).2),
    fun a b => by
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩⟩

end SymPlGH.Hardness.Ordinary

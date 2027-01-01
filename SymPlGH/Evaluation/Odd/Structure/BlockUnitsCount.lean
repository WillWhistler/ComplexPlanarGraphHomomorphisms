module

public import SymPlGH.Evaluation.Odd.Structure.BlockUnitsCentre
public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosure
public import SymPlGH.Evaluation.Odd.Structure.RangeCrossedCentral
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentreFacts
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCentre
public import SymPlGH.Evaluation.Odd.Structure.LiteralUnitGram

/-!
# Complete block units from the minimal idempotents of the centre and the count of the blocks (Lemma 15.17)

See Lemma 15.17.

For a range vacuum `B` with its centre projection `Z = sepMorW D mul unit self`, let `p_i` be states on the range of
the vacuum fixed by `Z`, orthogonal idempotents for the product summing to the unit, nonzero, with self-adjoint left
multiplications `Q_i` passed literally by the self-passage on both legs (the minimal projections of the centre code).
When the endomorphisms of the unit are scalars and the closure of `Z` by the cup of the vacuum is the number of the
`p_i` (Lemma 15.17):

* `RangeCentre.stateLMul_central_of_fix`: each `p_i` is central, its left and right multiplications agree (the
  self-passage passes `p_i` as it passes the unit, so the crossed centrality of a state fixed by `Z` is centrality);
* `RangeCentre.stateLMul_sepMorW_comm_of_fix`: `Q_i Z = Z Q_i`;
* `RangeCentre.unit_cut_adjoint_unit`: `η Q_i η^* = p_i p_i^*`, a nonzero real multiple of the identity;
* `RangeCentre.BlockUnits.ofCount`, `RangeCentre.BlockUnits.ofCount_complete`: **complete block units**, with the
  norms `p_i η^* = d_B` and the cut centre `Q_i Z Q_i = d_B⁻¹ p_i^* p_i` from the closures
  (`RangeCentre.blockCut_of_closures`), hence `Z = Σ_i d_B⁻¹ p_i^* p_i` (`sepMorW_eq_sum_of_cuts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} {B : RangeCentre D H}

section Fixed

variable {x : 𝟙_ C ⟶ H}

/-- **A state on the range whose left multiplication the self-passage passes literally is passed literally**:
`λ⁻¹ (x ⊗ 1) s = e ρ⁻¹ (1 ⊗ x)`. -/
theorem self_state_of_left (hx : x ≫ B.e = x)
    (hsl : (stateLMul B.mul x ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul x)) :
    (λ_ H).inv ≫ (x ▷ H) ≫ B.self = B.e ≫ (ρ_ H).inv ≫ (H ◁ x) := by
  conv_lhs => rw [← B.unit_stateLMul_of_supp hx]
  rw [comp_whiskerRight, Category.assoc, hsl, ← Category.assoc, ← Category.assoc,
    Category.assoc ((λ_ H).inv), B.self_unit, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, B.unit_stateLMul_of_supp hx]

/-- **A state fixed by the centre projection whose left multiplication the self-passage passes literally is central**
(Lemma 15.17): its left and right multiplications agree. -/
theorem stateLMul_central_of_fix (hx : x ≫ B.e = x) (hZ : x ≫ sepMorW D B.mul B.unit B.self = x)
    (hsl : (stateLMul B.mul x ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul x)) :
    stateLMul B.mul x = stateRMul B.mul x :=
  (B.toRangePassage.central_of_sepMorW hx hZ (self_state_of_left hx hsl)).symm

/-- **The cut of a central state passed literally by the self-passage commutes with the centre projection.** -/
theorem stateLMul_sepMorW_comm_of_central (hcen : stateLMul B.mul x = stateRMul B.mul x)
    (hsr : (H ◁ stateLMul B.mul x) ≫ B.self = B.self ≫ (stateLMul B.mul x ▷ H)) :
    stateLMul B.mul x ≫ sepMorW D B.mul B.unit B.self = sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul x := by
  refine comp_sepMorW_comm (stateLMul_mul_left B.mul_assoc x) ?_ hsr
  rw [hcen]
  exact stateRMul_mul_right B.mul_assoc x

end Fixed

section Count

variable {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → (𝟙_ C ⟶ H))

/-- `η Q_i η^* = p_i p_i^*` for a self-adjoint idempotent cut `Q_i = L(p_i)` of a state on the range. -/
theorem unit_cut_adjoint_unit (i : ι) (hsupp : p i ≫ B.e = p i)
    (hidem : p i ≫ stateLMul B.mul (p i) = p i)
    (hadj : D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i)) :
    B.unit ≫ stateLMul B.mul (p i) ≫ D.adjoint B.unit = p i ≫ D.adjoint (p i) := by
  have hQQ : stateLMul B.mul (p i) ≫ stateLMul B.mul (p i) = stateLMul B.mul (p i) := by
    rw [stateLMul_comp B.mul_assoc, hidem]
  have hpa : D.adjoint (p i) = stateLMul B.mul (p i) ≫ D.adjoint B.unit := by
    have h := congrArg D.adjoint (B.unit_stateLMul_of_supp hsupp)
    rw [D.adjoint_comp, hadj] at h
    exact h.symm
  calc B.unit ≫ stateLMul B.mul (p i) ≫ D.adjoint B.unit
      = B.unit ≫ (stateLMul B.mul (p i) ≫ stateLMul B.mul (p i)) ≫ D.adjoint B.unit := by rw [hQQ]
    _ = (B.unit ≫ stateLMul B.mul (p i)) ≫ (stateLMul B.mul (p i) ≫ D.adjoint B.unit) := by
        simp only [Category.assoc]
    _ = p i ≫ D.adjoint (p i) := by rw [B.unit_stateLMul_of_supp hsupp, hpa]

/-- **The norm of a nonzero state against itself is a nonzero real scalar** when the endomorphisms of the unit are
scalars, for a faithful positive state on the unit. -/
theorem exists_real_gram (rows : D.toComplexDagger.RowState (𝟙_ C))
    (hscal : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, t = c • 𝟙 (𝟙_ C)) (y : 𝟙_ C ⟶ H) (hy : y ≠ 0) :
    ∃ b : ℝ, b ≠ 0 ∧ y ≫ D.adjoint y = (b : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨c, hc⟩ := hscal (y ≫ D.adjoint y)
  have hone : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h0
    exact hy (by rw [← Category.id_comp y, h0, Limits.zero_comp])
  have hsa : D.adjoint (y ≫ D.adjoint y) = y ≫ D.adjoint y := by
    rw [D.adjoint_comp, D.adjoint_adjoint]
  have hcc : (starRingEnd ℂ) c = c := by
    have h := hsa
    rw [hc, map_smulₛₗ, D.adjoint_id] at h
    have h2 : ((starRingEnd ℂ) c - c) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hone)
  have hre : ((c.re : ℝ) : ℂ) = c := Complex.conj_eq_iff_re.mp hcc
  refine ⟨c.re, ?_, by rw [hre, hc]⟩
  intro h0
  have hc0 : c = 0 := by rw [← hre, h0, Complex.ofReal_zero]
  apply hy
  apply rows.faithful H y
  rw [hc, hc0, zero_smul, map_zero]

/-- **The two block facts of the minimal idempotents of the centre from the count** (Lemma 15.17):
`Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` and `η Q_i η^* = d_B`. -/
theorem blockCut_facts_of_count (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (hscal : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, t = c • 𝟙 (𝟙_ C))
    (hsupp : ∀ i, p i ≫ B.e = p i) (hfix : ∀ i, p i ≫ sepMorW D B.mul B.unit B.self = p i)
    (hsum : ∑ i, p i = B.unit) (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hne : ∀ i, p i ≠ 0)
    (hadj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i))
    (hsl : ∀ i, (stateLMul B.mul (p i) ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul (p i)))
    (hsr : ∀ i, (H ◁ stateLMul B.mul (p i)) ≫ B.self = B.self ≫ (stateLMul B.mul (p i) ▷ H))
    (hcount : frobeniusClosure D B.mul B.unit (sepMorW D B.mul B.unit B.self) =
      (Fintype.card ι : ℂ) • 𝟙 (𝟙_ C)) (i : ι) :
    stateLMul B.mul (p i) ≫ sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (p i) =
        ((B.dB : ℂ))⁻¹ • (D.adjoint (B.unit ≫ stateLMul B.mul (p i)) ≫ B.unit ≫ stateLMul B.mul (p i)) ∧
      B.unit ≫ stateLMul B.mul (p i) ≫ D.adjoint B.unit = (B.dB : ℂ) • 𝟙 (𝟙_ C) := by
  have hidem : ∀ j, p j ≫ stateLMul B.mul (p j) = p j := fun j => by rw [hprod j j, ite_eq_left rfl]
  have hb : ∀ j, ∃ b : ℝ, b ≠ 0 ∧ B.unit ≫ stateLMul B.mul (p j) ≫ D.adjoint B.unit = (b : ℂ) • 𝟙 (𝟙_ C) :=
    fun j => by
      obtain ⟨b, hb0, hb⟩ := exists_real_gram (rows (𝟙_ C)) hscal (p j) (hne j)
      exact ⟨b, hb0, (unit_cut_adjoint_unit p j (hsupp j) (hidem j) (hadj j)).trans hb⟩
  choose b hb0 hb using hb
  have hsumQ : ∑ j, stateLMul B.mul (p j) = B.e := by
    rw [← stateLMul_sum, hsum]
    exact B.unit_mul
  have hZe : sepMorW D B.mul B.unit B.self ≫ ∑ j, stateLMul B.mul (p j) = sepMorW D B.mul B.unit B.self := by
    rw [hsumQ, B.toRangePassage.sepMorW_proj]
  refine B.blockCut_of_closures rows B.toRangePassage.sepMorW_idem B.unit_sepMorW (fun j => stateLMul B.mul (p j))
    (fun j => by rw [stateLMul_comp B.mul_assoc, hidem j]) hadj
    (fun j => stateLMul_sepMorW_comm_of_central (stateLMul_central_of_fix (hsupp j) (hfix j) (hsl j)) (hsr j))
    (fun j => stateLMul_mul_left B.mul_assoc (p j))
    (fun j => by rw [stateLMul_central_of_fix (hsupp j) (hfix j) (hsl j)]; exact stateRMul_mul_right B.mul_assoc _)
    b hb0 hb (by rw [hZe]; exact hcount) i

/-- **Complete block units from the minimal idempotents of the centre and the count of the blocks** (Lemma 15.17):
states on the range fixed by `Z`, nonzero orthogonal idempotents for the product summing to the unit, with self-adjoint
left multiplications passed literally by the self-passage on both legs, when the endomorphisms of the unit are scalars
and the closure of `Z` is their number. -/
def BlockUnits.ofCount (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (hscal : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, t = c • 𝟙 (𝟙_ C))
    (hsupp : ∀ i, p i ≫ B.e = p i) (hfix : ∀ i, p i ≫ sepMorW D B.mul B.unit B.self = p i)
    (hsum : ∑ i, p i = B.unit) (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hne : ∀ i, p i ≠ 0)
    (hadj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i))
    (hsl : ∀ i, (stateLMul B.mul (p i) ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul (p i)))
    (hsr : ∀ i, (H ◁ stateLMul B.mul (p i)) ≫ B.self = B.self ≫ (stateLMul B.mul (p i) ▷ H))
    (hcount : frobeniusClosure D B.mul B.unit (sepMorW D B.mul B.unit B.self) =
      (Fintype.card ι : ℂ) • 𝟙 (𝟙_ C)) :
    B.BlockUnits ι (𝟙 (𝟙_ C)) :=
  BlockUnits.ofCuts p hsupp hsum hprod (fun i => stateLMul_central_of_fix (hsupp i) (hfix i) (hsl i)) hadj hsl hsr
    (fun i => by
      have h := (blockCut_facts_of_count p rows hscal hsupp hfix hsum hprod hne hadj hsl hsr hcount i).2
      rwa [← Category.assoc, B.unit_stateLMul_of_supp (hsupp i)] at h)
    (fun i => stateLMul_sepMorW_comm_of_central (stateLMul_central_of_fix (hsupp i) (hfix i) (hsl i)) (hsr i))
    (fun i => (blockCut_facts_of_count p rows hscal hsupp hfix hsum hprod hne hadj hsl hsr hcount i).1)

/-- **The block units from the minimal idempotents of the centre and the count are complete.** -/
theorem BlockUnits.ofCount_complete (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (hscal : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, t = c • 𝟙 (𝟙_ C))
    (hsupp : ∀ i, p i ≫ B.e = p i) (hfix : ∀ i, p i ≫ sepMorW D B.mul B.unit B.self = p i)
    (hsum : ∑ i, p i = B.unit) (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hne : ∀ i, p i ≠ 0)
    (hadj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i))
    (hsl : ∀ i, (stateLMul B.mul (p i) ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul (p i)))
    (hsr : ∀ i, (H ◁ stateLMul B.mul (p i)) ≫ B.self = B.self ≫ (stateLMul B.mul (p i) ▷ H))
    (hcount : frobeniusClosure D B.mul B.unit (sepMorW D B.mul B.unit B.self) =
      (Fintype.card ι : ℂ) • 𝟙 (𝟙_ C)) :
    (BlockUnits.ofCount p rows hscal hsupp hfix hsum hprod hne hadj hsl hsr hcount).Complete where
  orth := hprod
  sum := hsum

/-- The block units of `BlockUnits.ofCount` are the given states. -/
theorem BlockUnits.ofCount_p (rows : ∀ X : C, D.toComplexDagger.RowState X)
    (hscal : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, t = c • 𝟙 (𝟙_ C))
    (hsupp : ∀ i, p i ≫ B.e = p i) (hfix : ∀ i, p i ≫ sepMorW D B.mul B.unit B.self = p i)
    (hsum : ∑ i, p i = B.unit) (hprod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0)
    (hne : ∀ i, p i ≠ 0)
    (hadj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i))
    (hsl : ∀ i, (stateLMul B.mul (p i) ▷ H) ≫ B.self = B.self ≫ (H ◁ stateLMul B.mul (p i)))
    (hsr : ∀ i, (H ◁ stateLMul B.mul (p i)) ≫ B.self = B.self ≫ (stateLMul B.mul (p i) ▷ H))
    (hcount : frobeniusClosure D B.mul B.unit (sepMorW D B.mul B.unit B.self) =
      (Fintype.card ι : ℂ) • 𝟙 (𝟙_ C)) (i : ι) :
    (BlockUnits.ofCount p rows hscal hsupp hfix hsum hprod hne hadj hsl hsr hcount).p i = p i := rfl

end Count

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure

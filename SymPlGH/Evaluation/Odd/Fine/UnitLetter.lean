module

public import SymPlGH.Evaluation.Odd.Fine.NaturalLetter
public import SymPlGH.Evaluation.Frames.CarrierUnit
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# The opened algebra of a carrier with a natural product and a natural unit (Lemma 13.19)

Lemma 13.19 and Section 15 (`E_s = F(End(V_s))` with the
special product and the unit `q^(1/2) I`).

For a carrier `P` of a code family with a special dagger Frobenius product `μ` and unit `u`, both
natural for the codes (`Carrier.Hom (P ⊗ P) P μ`, `Carrier.Hom ℂ P u`), on a slot resolution:

* `compPass_block_unit`: every block of the compressed passage maps `u` to `[l' = l] u` (the unit
  carrier is passed literally, so its cable blocks are the deltas of the frame);
* `compPass_unitNatural`: the adjoint of the compressed passage passes `u`, in the form used by
  the opened Frobenius law;
* `unitLetterData`: the opening with the product `μ` and the unit `u` is an opened letter at every
  passing component. With `u` the row of ones this is `naturalLetterData`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

/-- The ordered product of the deltas of two tuples is the delta of the tuples. -/
theorem ofFn_prod_delta : ∀ {N : ℕ} {T : Fin N → Type} [∀ i, DecidableEq (T i)] (a c : ∀ i, T i),
    (List.ofFn fun i => if a i = c i then (1 : Matrix Unit Unit ℂ) else 0).prod =
      if a = c then 1 else 0
  | 0, T, _, a, c => by
    have : a = c := funext fun i => Fin.elim0 i
    simp [this]
  | N + 1, T, _, a, c => by
    rw [List.ofFn_succ, List.prod_cons,
      ofFn_prod_delta (T := fun i => T i.succ) (fun i => a i.succ) (fun i => c i.succ)]
    have split : (a = c) ↔ (a 0 = c 0 ∧ (fun i : Fin N => a i.succ) = fun i : Fin N => c i.succ) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun h1 j
    by_cases e0 : a 0 = c 0
    · by_cases e1 : (fun i : Fin N => a i.succ) = fun i : Fin N => c i.succ
      · rw [ite_eq_left e0, ite_eq_left e1, ite_eq_left (split.mpr ⟨e0, e1⟩), Matrix.one_mul]
      · rw [ite_eq_left e0, ite_eq_right e1, ite_eq_right (fun h => e1 (split.mp h).2),
          Matrix.mul_zero]
    · rw [ite_eq_right e0, ite_eq_right (fun h => e0 (split.mp h).1), Matrix.zero_mul]

section Blocks

variable {U X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A passage whose blocks map `u` to the deltas has its adjoint passing `u`**: from
`B_(l' l) u = [l' = l] u` and unitarity, `cᴴ (u ⊗ 1) = (1 ⊗ u) J` with `J` the empty flip. -/
theorem passNatural_unit_of_blocks {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1)
    {u : Matrix Y Unit ℂ} (h : ∀ l' l, passageBlock c l' l * u = if l' = l then u else 0) :
    MatrixPassNatural unitCarrierPassage cᴴ u := by
  set S : Matrix (Unit × X) (X × Unit) ℂ := (unitCarrierPassage (H := X))ᴴ with hSdef
  have hS : ∀ a b, passageBlock S a b = if a = b then 1 else 0 := by
    intro a b
    ext ⟨⟩ ⟨⟩
    by_cases e : a = b
    · subst e; simp [hSdef, passageBlock, unitCarrierPassage]
    · simp [hSdef, passageBlock, unitCarrierPassage, e]
  have nat : c * ((1 : Matrix X X ℂ) ⊗ₖ u) = (u ⊗ₖ (1 : Matrix X X ℂ)) * S := by
    rw [matrixCarrierNaturality_iff_block]
    intro a b
    rw [h, hS]
    split_ifs <;> simp
  have SS : S * Sᴴ = 1 := by
    rw [hSdef, conjTranspose_conjTranspose]
    exact (unitCarrierPassage_unitary (X := X)).1
  unfold MatrixPassNatural
  calc cᴴ * (u ⊗ₖ (1 : Matrix X X ℂ)) = cᴴ * ((u ⊗ₖ (1 : Matrix X X ℂ)) * S) * Sᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, SS, Matrix.mul_one]
    _ = cᴴ * c * ((1 : Matrix X X ℂ) ⊗ₖ u) * Sᴴ := by rw [← nat, Matrix.mul_assoc cᴴ c]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ u) * unitCarrierPassage := by
        rw [cu, Matrix.one_mul, hSdef, conjTranspose_conjTranspose]
        rfl

/-- The unit passing the adjoint of a passage, in entries. -/
theorem unitPasses_of_passNatural {c : Matrix (Y × X) (X × Y) ℂ} {u : Matrix Y Unit ℂ}
    (h : MatrixPassNatural unitCarrierPassage cᴴ u) (s : X) (y' : Y) (b : X) :
    ∑ y, u y () * cᴴ (s, y') (y, b) = if s = b then u y' () else 0 := by
  have e := congrFun (congrFun h (s, y')) ((), b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, unitCarrierPassage,
    submatrix_apply, Matrix.one_apply, Fintype.univ_punit, Finset.sum_singleton] at e
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [← e]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

variable {μ : Matrix Y (Y × Y) ℂ} {u : Matrix Y Unit ℂ}

/-- In a special dagger Frobenius algebra, contracting the unit against the left input of `μ` gives
    the identity. -/
theorem sum_unit_mul_left (hS : SpecialDaggerFrobeniusMatrix μ u 1) (y'' y₁ : Y) :
    ∑ y', u y' () * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0 := by
  have h := congrFun (congrFun hS.leftUnit y'') y₁
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
  rw [← h]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single y₁]
  · simp [insertLeftUnit, kroneckerMap_apply, Matrix.one_apply, mul_comm]
  · intro b _ hb
    simp [insertLeftUnit, kroneckerMap_apply, Matrix.one_apply, hb]
  · simp

/-- In a special dagger Frobenius algebra, contracting the unit against the right input of `μ`
    gives the identity. -/
theorem sum_mul_unit_right (hS : SpecialDaggerFrobeniusMatrix μ u 1) (y'' y : Y) :
    ∑ y₁, μ y'' (y, y₁) * u y₁ () = if y'' = y then 1 else 0 := by
  have h := congrFun (congrFun hS.rightUnit y'') y
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun c _ => by
      simp [insertRightUnit, kroneckerMap_apply, Matrix.one_apply, hb]) (by simp)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  simp [insertRightUnit, kroneckerMap_apply, Matrix.one_apply]

end Blocks

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The blocks of the compressed passage map a natural unit to the deltas.** -/
theorem compPass_block_unit {u : Matrix Y Unit ℂ}
    (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P u) (l' l : Fin k) :
    passageBlock (F.compPass P sort R.ι) l' l * u = if l' = l then u else 0 := by
  have hA : ∀ A C : F.Tup sort,
      passageBlock (F.framePassage P sort) A C * u = if A = C then u else 0 := by
    intro A C
    simp only [CodeFamily.framePassage, SymPlGH.Evaluation.Odd.Opened.passageBlock_cablePass,
      SymPlGH.Evaluation.Odd.Opened.cableBlocks]
    rw [ofFn_prod_intertwines _
      (fun i => passageBlock ((CodeFamily.Carrier.unitC F).pass (sort i)) (A i) (C i)) u
      (fun i => hu (sort i) (A i) (C i))]
    simp only [CodeFamily.Carrier.unitC_block]
    rw [ofFn_prod_delta]
    split_ifs <;> simp
  rw [CodeFamily.passageBlock_compPass, Matrix.sum_mul]
  simp only [Matrix.sum_mul, Matrix.smul_mul, hA]
  have e : ∀ A : F.Tup sort, (∑ C : F.Tup sort,
      (star (R.ι A l') * R.ι C l) • (if A = C then u else 0)) = (star (R.ι A l') * R.ι A l) • u := by
    intro A
    rw [Finset.sum_eq_single A (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [e, ← Finset.sum_smul]
  have hι := congrFun (congrFun R.iso l') l
  rw [Matrix.mul_apply, Matrix.one_apply] at hι
  simp only [conjTranspose_apply] at hι
  rw [hι]
  split_ifs <;> simp

/-- **The adjoint of the compressed passage passes a natural unit of the carrier.** -/
theorem compPass_unitNatural {u : Matrix Y Unit ℂ}
    (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P u) :
    MatrixPassNatural unitCarrierPassage (F.compPass P sort R.ι)ᴴ u :=
  passNatural_unit_of_blocks (R.compPass_unitary' P).1 (compPass_block_unit R P hu)

variable {μ : Matrix Y (Y × Y) ℂ} {u : Matrix Y Unit ℂ} (hS : SpecialDaggerFrobeniusMatrix μ u 1)
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- **The opened carrier with a natural product and a natural unit at a component**: an opened
letter with the product `μ` and the unit `u`. -/
def unitLetterData (hμ : CodeFamily.Carrier.Hom (P.tensor P) P μ)
    (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P u)
    (pass : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ)) :
    OpenedLetterData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp where
  Y := Y
  c := F.compPass P sort R.ι
  cu := (R.compPass_unitary' _).1
  cu' := (R.compPass_unitary' _).2
  passMul := R.compPass_mul' _
  μ := μ
  u := columnTensor R.unitCol u
  hN := by
    have uc := F.compPass_unitary P sort R.ι R.iso (R.comm _)
    exact Structure.opened_specialDaggerFrobenius _ _ _ _ _ R.specialDaggerFrobenius hS uc.1 uc.2
      (compPass_natK R _) (compPass_coproductNatural_of_hom R P hμ) (compPass_unitK R _)
      (compPass_unitNatural R P hu)
  ε := fun y => u y ()
  hε := unitPasses_of_passNatural (compPass_unitNatural R P hu)
  hεμ := sum_unit_mul_left hS
  hμε := sum_mul_unit_right hS
  pass := pass

end SymPlGH.Evaluation.Odd.Fine

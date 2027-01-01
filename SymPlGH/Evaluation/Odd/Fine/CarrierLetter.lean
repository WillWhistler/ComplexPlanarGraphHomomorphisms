module

public import SymPlGH.Evaluation.Odd.Fine.FineLetter
public import SymPlGH.Evaluation.Odd.Fine.FrameCopy
public import SymPlGH.Evaluation.Odd.Fine.LetterCentral
public import SymPlGH.Evaluation.Odd.Chains.BimImagePositions
public import SymPlGH.Evaluation.Frames.CarrierTensor
public import SymPlGH.Core.CarrierSquareSupport
public import SymPlGH.Core.CyclicCarrierPowers
public import SymPlGH.Core.HadamardClassIncidencePassage
public import SymPlGH.Core.FrobeniusCentralIdempotent

/-!
# The opened algebra of a COPY carrier at a component Lemma 15.17, Lemma 13.19

Lemma 15.17 (`z_c` is central in `𝒜`; `N := F(A)` with the
product `F(μ)` and the unit `F(η)` is a special dagger Frobenius algebra), Lemma 15.16 (the passages of the outer
codes through `D_L` are natural for its COPY on both strands),
Section 13, Lemma 13.19 (opened points).

The two laws of a passage `P` of a code through a carrier with coordinate COPY are the carrier
column law `CarrierMagic` (naturality for the coproduct of the carrier) and the carrier row sums
`CarrierRowUnit` (the unit of the carrier passes). They hold:

* for the literal exchange (`carrierMagic_literal`, `carrierRowUnit_literal`);
* for the neutral power `P_0` of a passage whose Gram projections form a magic array
  (`carrierMagic_powerZero`, `carrierRowUnit_powerZero`): the carrier-indexed blocks of `P_0` are
  those Gram projections;
* for the restriction of a passage to the span of the normalized indicators of a partition kept by
  every block (`carrierMagic_restrictPass`, `carrierRowUnit_restrictPass`): an entry of the
  restricted block is the sum of the entries of the original block over a class, read at any row
  of the class.

For a carrier of a code family with both laws, on a slot resolution, the opening with the COPY
product is an opened letter at every passing component (`carrierLetterData`), the same
construction as for a fine strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Laws

variable {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

/-- **The literal exchange has the carrier column law.** -/
theorem carrierMagic_literal : CarrierMagic (coordinateCodeExchange (D := C) (X := X)) := by
  intro u w x a c
  simp only [coordinateCodeExchange_block]
  by_cases hwu : w = u
  · subst hwu
    rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
    by_cases hac : a = c
    · subst hac; simp [Matrix.one_apply]
    · by_cases hxa : x = a
      · subst hxa; simp [Matrix.one_apply, hac]
      · simp [Matrix.one_apply, hac, hxa]
  · rw [Finset.sum_eq_zero fun v _ => by
      by_cases hv : v = u
      · subst hv; simp [hwu]
      · simp [hv]]
    split_ifs <;> simp

/-- **The literal exchange passes the unit of the carrier.** -/
theorem carrierRowUnit_literal : CarrierRowUnit (coordinateCodeExchange (D := C) (X := X)) := by
  intro u w a
  simp only [coordinateCodeExchange_block]
  by_cases h : w = u
  · subst h; simp [Matrix.one_apply]
  · simp [h, Ne.symm h]

variable (T : Matrix (X × C) (C × X) ℂ)

/-- The blocks of the zeroth power passage are the transposed blocks of the support passage of the
    code passage block. -/
theorem passageBlock_powerZero (v u : C) (x a : X) :
    passageBlock (carrierPowerPassage T 0) v u x a =
      passageBlock (carrierSupportPassage (carrierCodePassageBlock T)) x a v u := by
  simp [passageBlock, carrierPowerPassage, supportedCarrierPower_zero, carrierSupportPassage]

/-- **The neutral power has the carrier column law** when the Gram projections of the
carrier-indexed blocks form a magic array (Section 13). -/
theorem carrierMagic_powerZero
    (magic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock T))) :
    CarrierMagic (carrierPowerPassage T 0) := by
  intro u w x a c
  simp only [passageBlock_powerZero]
  have h := congrFun (congrFun (magic.rowProduct x c a) w) u
  rw [Matrix.mul_apply] at h
  rw [Finset.sum_congr rfl fun v _ => mul_comm _ _, h]
  by_cases hac : a = c
  · subst hac; simp
  · simp [hac, Ne.symm hac]

/-- **The neutral power passes the unit of the carrier** when the Gram projections form a magic
array. -/
theorem carrierRowUnit_powerZero
    (magic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock T))) :
    CarrierRowUnit (carrierPowerPassage T 0) := by
  intro u w a
  simp only [passageBlock_powerZero]
  have h := congrFun (congrFun (magic.columnSum a) w) u
  rw [Matrix.sum_apply, Matrix.one_apply] at h
  rw [h]
  by_cases e : u = w
  · subst e; simp
  · simp [e, Ne.symm e]

end Laws

section Restrict

variable {Y Z U : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype U]
  [DecidableEq U]

/-- The indicators of the classes of `π`, with weight `α`. -/
def classIndicator (π : Y → Z) (α : ℂ) : Matrix Y Z ℂ :=
  Matrix.of fun x l => if π x = l then α else 0

variable (π : Y → Z) (α : ℂ)

/-- The entry of the class indicator times `M` at `(x, w)` is `α * M (π x) w`. -/
theorem classIndicator_mul_apply {W : Type} (M : Matrix Z W ℂ) (x : Y) (w : W) :
    (classIndicator π α * M) x w = α * M (π x) w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π x)]
  · simp [classIndicator]
  · intro b _ hb; simp [classIndicator, Ne.symm hb]
  · simp

/-- Entries of `B` times the class indicator. -/
theorem mul_classIndicator_apply {W : Type} (B : Matrix W Y ℂ) (w : W) (κ : Z) :
    (B * classIndicator π α) w κ = α * ∑ a, if π a = κ then B w a else 0 := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : π a = κ <;> simp [classIndicator, h, mul_comm]

/-- Entries of the adjoint class indicator times `N`. -/
theorem classIndicator_adj_mul_apply {W : Type} (N : Matrix Y W ℂ) (l : Z) (w : W) :
    ((classIndicator π α)ᴴ * N) l w = starRingEnd ℂ α * ∑ x, if π x = l then N x w else 0 := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : π x = l <;> simp [classIndicator, h, RCLike.star_def]

/-- An isometric class indicator has `|α|²` times each class size equal to one. -/
theorem classIndicator_norm (iso : (classIndicator π α)ᴴ * classIndicator π α = 1) (l : Z) :
    starRingEnd ℂ α * α * ((Finset.univ.filter fun x => π x = l).card : ℂ) = 1 := by
  have h := congrFun (congrFun iso l) l
  rw [classIndicator_adj_mul_apply, one_apply_eq] at h
  rw [← h, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, mul_assoc, Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : π x = l <;> simp [classIndicator, hx]

/-- An isometric class indicator has nonzero scale and nonempty classes. -/
theorem classIndicator_fibre (iso : (classIndicator π α)ᴴ * classIndicator π α = 1) (l : Z) :
    α ≠ 0 ∧ ∃ x, π x = l := by
  have h := classIndicator_norm π α iso l
  refine ⟨fun h0 => by simp [h0] at h, ?_⟩
  by_contra hne
  have empty : (Finset.univ.filter fun x => π x = l) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x _ hx => hne ⟨x, hx⟩
  rw [empty] at h
  simp at h

variable {π α}

/-- An entry of a restricted block is the class sum of the original block at any row of the
class, when the block keeps the span of the indicators. -/
theorem restrict_entry (iso : (classIndicator π α)ᴴ * classIndicator π α = 1) (B : Matrix Y Y ℂ)
    (inv : B * classIndicator π α =
      classIndicator π α * ((classIndicator π α)ᴴ * B * classIndicator π α)) (x : Y) (κ : Z) :
    ((classIndicator π α)ᴴ * B * classIndicator π α) (π x) κ =
      ∑ a, if π a = κ then B x a else 0 := by
  have hα := (classIndicator_fibre π α iso κ).1
  have e := congrFun (congrFun inv x) κ
  rw [mul_classIndicator_apply, classIndicator_mul_apply] at e
  exact (mul_left_cancel₀ hα e).symm

/-- **The restriction to the span of class indicators keeps the carrier column law.** -/
theorem carrierMagic_restrictPass {p : Matrix (Y × U) (U × Y) ℂ} (hp : CarrierMagic p)
    (iso : (classIndicator π α)ᴴ * classIndicator π α = 1)
    (inv : ∀ a b, passageBlock p a b * classIndicator π α =
      classIndicator π α * ((classIndicator π α)ᴴ * passageBlock p a b * classIndicator π α)) :
    CarrierMagic (CodeFamily.Carrier.restrictPass p (classIndicator π α)) := by
  intro u w l κ κ'
  obtain ⟨x, rfl⟩ := (classIndicator_fibre π α iso l).2
  simp only [CodeFamily.Carrier.passageBlock_restrictPass, restrict_entry iso _ (inv _ _)]
  have key : ∀ a c, (∑ v, (if π a = κ then passageBlock p v u x a else 0) *
      (if π c = κ' then passageBlock p w v x c else 0)) =
      if π a = κ ∧ π c = κ' ∧ a = c then passageBlock p w u x a else 0 := by
    intro a c
    by_cases ha : π a = κ <;> by_cases hc : π c = κ'
    · simp only [ha, hc, ite_true, true_and]
      exact hp u w x a c
    all_goals simp [ha, hc]
  calc (∑ v, (∑ a, if π a = κ then passageBlock p v u x a else 0) *
        (∑ c, if π c = κ' then passageBlock p w v x c else 0))
      = ∑ v, ∑ a, ∑ c, (if π a = κ then passageBlock p v u x a else 0) *
          (if π c = κ' then passageBlock p w v x c else 0) := by
        simp only [Finset.sum_mul_sum]
    _ = ∑ a, ∑ c, ∑ v, (if π a = κ then passageBlock p v u x a else 0) *
          (if π c = κ' then passageBlock p w v x c else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, if π a = κ ∧ π c = κ' ∧ a = c then passageBlock p w u x a else 0 := by
        simp only [key]
    _ = ∑ a, if π a = κ ∧ π a = κ' then passageBlock p w u x a else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · simp
    _ = if κ = κ' then ∑ a, (if π a = κ then passageBlock p w u x a else 0) else 0 := by
        by_cases hk : κ = κ'
        · subst hk; simp
        · rw [ite_eq_right hk]
          exact Finset.sum_eq_zero fun a _ => by
            rw [ite_eq_right fun h => hk (h.1.symm.trans h.2)]

/-- **The restriction to the span of class indicators keeps the carrier row sums.** -/
theorem carrierRowUnit_restrictPass {p : Matrix (Y × U) (U × Y) ℂ} (hp : CarrierRowUnit p)
    (iso : (classIndicator π α)ᴴ * classIndicator π α = 1) :
    CarrierRowUnit (CodeFamily.Carrier.restrictPass p (classIndicator π α)) := by
  intro u w κ
  simp only [CodeFamily.Carrier.passageBlock_restrictPass]
  set B := passageBlock p w u
  calc ∑ l, ((classIndicator π α)ᴴ * B * classIndicator π α) l κ
      = ∑ l, starRingEnd ℂ α * ∑ x, if π x = l then (B * classIndicator π α) x κ else 0 := by
        simp only [Matrix.mul_assoc, classIndicator_adj_mul_apply]
    _ = starRingEnd ℂ α * ∑ x, (B * classIndicator π α) x κ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        exact Finset.sum_congr rfl fun x _ => by simp
    _ = starRingEnd ℂ α * α * ∑ a, if π a = κ then ∑ x, B x a else 0 := by
        simp only [mul_classIndicator_apply, ← Finset.mul_sum, mul_assoc]
        congr 2
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    _ = if u = w then 1 else 0 := by
        have rows : ∀ a, (∑ x, B x a) = if u = w then 1 else 0 := hp u w
        simp only [rows]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have norm := classIndicator_norm π α iso κ
        split_ifs
        · rw [mul_one, norm]
        · simp

end Restrict

section Letter

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- **The unit of a carrier with row sums passes the compressed passage.** -/
theorem compPass_unitPasses (hU : ∀ t, CarrierRowUnit (P.pass t)) (s : Fin k) (y' : Y) (b : Fin k) :
    ∑ y, (fun _ => (1 : ℂ)) y * (F.compPass P sort R.ι)ᴴ (s, y') (y, b) =
      if s = b then (fun _ => (1 : ℂ)) y' else 0 := by
  have h := congrFun (congrFun (compPass_unitA R P hU) (s, y')) ((), b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, onesCol, of_apply,
    unitCarrierPassage, submatrix_apply, Matrix.one_apply, mul_one, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.univ_punit, Finset.sum_singleton] at h
  simpa using h

/-- **Lemma 15.17 for a COPY carrier**: the opening `K ⊗ Y` of a carrier whose code passages have
the carrier column law and row sums, with the product `(m ⊗ μ)(I ⊗ cᴴ ⊗ I)` through the compressed
passage and `μ` the coordinate product, is a special dagger Frobenius algebra. -/
theorem carrier_opened_specialDaggerFrobenius (hM : ∀ t, CarrierMagic (P.pass t))
    (hU : ∀ t, CarrierRowUnit (P.pass t)) :
    SpecialDaggerFrobeniusMatrix
      (Structure.openedMul (F.compMulOf sort R.ι) (F.compPass P sort R.ι)ᴴ (coordinateCopy (C := Y))ᴴ)
      (columnTensor R.unitCol (onesCol Y)) 1 := by
  have u := F.compPass_unitary P sort R.ι R.iso (R.comm _)
  have natA := compPass_copyNatural R P hM
  rw [← conjTranspose_conjTranspose (coordinateCopy (C := Y))] at natA
  exact Structure.opened_specialDaggerFrobenius _ _ _ _ _ R.specialDaggerFrobenius
    coordinateCopy_specialDaggerFrobenius u.1 u.2 (compPass_natK R _) natA (compPass_unitK R _)
    (compPass_unitA R _ hU)

variable {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V)
  (hp : V * Vᴴ ∈ R.refAlg)

/-- **The opened COPY carrier at a component** passing the carrier: an opened letter with the
coordinate product and the unit of ones. -/
def carrierLetterData (hM : ∀ t, CarrierMagic (P.pass t)) (hU : ∀ t, CarrierRowUnit (P.pass t))
    (pass : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ)) :
    OpenedLetterData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp where
  Y := Y
  c := F.compPass P sort R.ι
  cu := (R.compPass_unitary' _).1
  cu' := (R.compPass_unitary' _).2
  passMul := R.compPass_mul' _
  μ := (coordinateCopy (C := Y))ᴴ
  u := columnTensor R.unitCol (onesCol Y)
  hN := carrier_opened_specialDaggerFrobenius R P hM hU
  ε := fun _ => 1
  hε := compPass_unitPasses R P hU
  hεμ := sum_one_mul_coordinateCopy_adj_left
  hμε := sum_coordinateCopy_adj_mul_one
  pass := pass

end Letter

end SymPlGH.Evaluation.Odd.Fine

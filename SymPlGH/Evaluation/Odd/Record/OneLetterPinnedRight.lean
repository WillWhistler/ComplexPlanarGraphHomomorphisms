module

public import SymPlGH.Evaluation.Odd.Record.GapTotalFix
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRColumns
public import SymPlGH.Evaluation.Odd.Record.PinnedCopyAct
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedSideRCut

/-!
# The single-letter expansion of the right action of a pinned copy (Lemma 15.17)

Lemma 15.17.

The right total at the unit is a right multiplication beside the identity (`middle_total_atUnit`); a copy passing a
letter turns its carried right action into a single-letter action (`stateActRO_to_single`), whose twisted value is
the pinned sum `Σ F_t R_h ⊗ Σ_b w(h, b) P_t col(b, t)` (`one_letter_pinned_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {T H : Type} [Fintype T] [DecidableEq T] [Fintype H]

/-- The unit value of `s` times the right multiplication by `x` on one letter is `s` times the
complex right multiplication tensored with the identity. -/
theorem middle_total_atUnit (s : L.K) (x : R.Reg → L.K) (a : Fin R.letters) :
    R.unitValC laws (s • otensor laws (rmulO laws x) (oid laws [a])) =
      L.complexEmbedding s • ((R.rightMul x).map L.complexEmbedding ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) ℂ)) := by
  rw [unitValC_smul_eq, unitValC_otensor_oid]
  congr 1
  ext i j
  change L.complexEmbedding (atUnit (R.regAlgebra laws) (rmulO laws x) (i.1, ()) (j.1, ())) *
      (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) ℂ) i.2 j.2 =
    L.complexEmbedding (R.rightMul x i.1 j.1) * _
  rw [atUnit_rmulO, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

/-- The right state action of `q` through `B` equals the left state action through `B ∘ Pa`, when
`Pa` passes `q` across the letter. -/
theorem stateActRO_to_single (a : Fin R.letters) {v : List (Fin R.letters)}
    (q : R.OMap [] v) (B : R.OMap ([a] ++ v) [a]) (Pa : R.OMap (v ++ [a]) ([a] ++ v))
    (ha : ocomp laws Pa (otensor laws q (oid laws [a])) = otensor laws (oid laws [a]) q) :
    stateActRO laws q B = stateActO laws q (ocomp laws B Pa) := by
  unfold stateActRO stateActO
  rw [← ha, ocomp_assoc]
  rfl

/-- Given expansions of the unit values of `q` and of `B Pa`, `c` times the unit value of the twist
    by `g` of the right state action of `q` through `B` is a sum over `t` and `h` of the twisted
    products of `F t` and `Z h`, tensored with the weighted products of the expanded factors. -/
theorem one_letter_pinned_right (a : Fin R.letters) {v : List (Fin R.letters)}
    {q : R.OMap [] v} (hq : R.OBimod laws q)
    {B : R.OMap ([a] ++ v) [a]} (hB : R.OBimod laws B)
    {Pa : R.OMap (v ++ [a]) ([a] ++ v)} (hp : R.OBimod laws Pa)
    (ha : ocomp laws Pa (otensor laws q (oid laws [a])) = otensor laws (oid laws [a]) q)
    (c : ℂ) (g : R.Perms)
    (F : T → Matrix R.Reg R.Reg ℂ) (hf : ∀ s t, F s * F t = if s = t then F s else 0)
    (P : T → Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim (v ++ [a])) ℂ)
    (hP : R.unitValC laws (ocomp laws B Pa) = ∑ t, F t ⊗ₖ P t)
    (w : H × H → ℂ) (Z : H → Matrix R.Reg R.Reg ℂ)
    (C : H → T → Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim []) ℂ)
    (hcf : R.unitValC laws q =
      ∑ j : H × H, (∑ t, F t ⊗ₖ C j.2 t) *
        ((w j • Z j.1) ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) ℂ))) :
    let α := (R.slotAction g).map L.complexEmbedding
    let β := (R.slotAction g⁻¹).map L.complexEmbedding
    c • R.unitValC laws (otwist laws g (stateActRO laws q B)) =
      ∑ t, ∑ h, ((α * F t * β) * (α * Z h * β)) ⊗ₖ
          (∑ b, w (h,b) • (c • (P t * colExt [a] (C b t)))) := by
  intro α β
  have hab : β * α = 1 := by
    unfold α β
    rw [← Matrix.map_mul, RecordDatum.slotAction_inv_mul R laws, Matrix.map_one _ (map_zero _) (map_one _)]
  have aux (t : T) (h : H) : (α * F t * β) * (α * Z h * β) = α * (F t * Z h) * β := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc β α, hab, Matrix.one_mul]
  have hu := unitValC_stateActO_pinnedCopy hq (obimod_ocomp hB hp) F hf P hP
    (fun j : H × H => w j • Z j.1) (fun j t => C j.2 t) hcf
  have hs := unitValC_otwist_kron (laws := laws) g _ _ _ hu
  rw [stateActRO_to_single a q B Pa ha, hs, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [show ∀ (f : H → T → Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) ℂ),
      (∑ h, ∑ t, f h t) = ∑ t, ∑ h, f h t from fun _ => Finset.sum_comm]
  have ks {d : Type} (M : Matrix R.Reg R.Reg ℂ) (Y : H → Matrix d d ℂ) :
      M ⊗ₖ (∑ b, Y b) = ∑ b, M ⊗ₖ Y b := by
    ext
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker, aux, Finset.smul_sum, ks,
    Matrix.kronecker_smul, smul_comm c]
  rfl
end SymPlGH.Evaluation.Odd.Record.RecordDatum

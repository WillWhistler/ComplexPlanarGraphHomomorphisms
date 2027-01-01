module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftBraid
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftTrace

/-!
# The laws of the whole lifts of realized vacua

Lemma 15.17 (the whole lifted vacua: the dagger Frobenius laws, the crossings, the
passages through the letters natural for the products, units and passages, the cup and cap squares), Lemma 15.16 (the
slot closure of the scalar algebra).

For realized vacua at a component with their laws in the corner and the cup and cap squares of their passages, the
whole lifts satisfy all their laws (`wholeLifts_laws`): the Frobenius laws are read from the whole blocks of the corner
(`blockReads`), the incidence laws are those of the incidences and the supports of the vacua (the incidence of a whole
type is its incidence cut by the supports of its two blocks), the crossings and the passages are those of the whole
blocks cut by the incidences, and the slot closure is that of the scalar algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The product of two central elements acting equally on both sides of a letter acts equally on both sides of
it.** -/
theorem ocut_oid_prod_letter {z z' : R.Reg → L.K} (hz : R.IsCentral z) (hz' : R.IsCentral z') {c : Fin R.letters}
    (hl : ocut R z (oid laws [c]) = rcut laws z (oid laws [c]))
    (hl' : ocut R z' (oid laws [c]) = rcut laws z' (oid laws [c])) :
    ocut R (R.prod z z') (oid laws [c]) = rcut laws (R.prod z z') (oid laws [c]) := by
  rw [← ocut_ocut laws, hl', ← rcut_ocut laws hz, hl, rcut_rcut hz hz']

namespace RecordVacua

variable {X : RecordVacua laws} {Y : X.Vacua} (hY : Y.Laws)
include hY

/-- **The laws of the whole lifts of realized vacua** (Lemmas 15.16 and 15.17). -/
theorem wholeLifts_laws (hcc : X.CupCap) : X.wholeLifts.Laws where
  obimod_proj t := X.obimod_projR t
  obimod_mul t := X.obimod_mulW t
  obimod_unit t := X.obimod_unitW t
  obimod_pass t c := X.obimod_passR t c
  obimod_cross t t' := X.obimod_crossW t t'
  proj_idem t := (blockReads hY t).proj_idem
  proj_adj t := (blockReads hY t).proj_adj
  inc_central t := by
    obtain ⟨v, i, j, d⟩ := t
    have hc := prod_central_idem laws ⟨X.z_central v d, X.z_idem v d⟩
      (prod_central_idem laws ⟨X.s_central v i, X.s_idem v i⟩ ⟨X.s_central v j, X.s_idem v j⟩)
    refine ⟨hc.1, ?_, hc.2⟩
    show R.star (R.prod (X.z v d) (R.prod (X.s v i) (X.s v j))) = R.prod (X.z v d) (R.prod (X.s v i) (X.s v j))
    rw [star_prod laws, star_prod laws, X.z_star, X.s_star, X.s_star, prod_comm_of_central (X.s_central v j) (X.s v i),
      ← prod_comm_of_central (X.z_central v d)]
  inc_letter t c := by
    obtain ⟨v, i, j, d⟩ := t
    exact ocut_oid_prod_letter (X.z_central v d) (R.isCentral_prod laws (X.s_central v i) (X.s_central v j))
      (X.z_letter v d c) (ocut_oid_prod_letter (X.s_central v i) (X.s_central v j) (X.s_letter v i c)
        (X.s_letter v j c))
  proj_inc t := by
    obtain ⟨v, i, j, d⟩ := t
    have hT := obimod_otensor (X.obimod_Q v i) (X.obimod_Q v j)
    have hi : ocut R (X.s v i) (otensor laws (X.Q v i) (X.Q v j)) = otensor laws (X.Q v i) (X.Q v j) := by
      rw [← otensor_ocut_left laws (X.s_central v i), X.Q_s]
    have hj : ocut R (X.s v j) (otensor laws (X.Q v i) (X.Q v j)) = otensor laws (X.Q v i) (X.Q v j) := by
      rw [← rcut_eq_ocut_of_letters laws (X.s_central v j) (X.s_letter v j) _ hT, ← otensor_rcut_right,
        rcut_eq_ocut_of_letters laws (X.s_central v j) (X.s_letter v j) _ (X.obimod_Q v j), X.Q_s]
    show ocut R (X.z v d) (otensor laws (X.Q v i) (X.Q v j)) =
      ocut R (R.prod (X.z v d) (R.prod (X.s v i) (X.s v j))) (ocut R (X.z v d) (otensor laws (X.Q v i) (X.Q v j)))
    rw [← ocut_ocut laws, ← ocut_ocut laws, ocut_ocut laws (X.s v j) (X.z v d),
      prod_comm_of_central (X.s_central v j), ← ocut_ocut laws, hj, ocut_ocut laws (X.s v i) (X.z v d),
      prod_comm_of_central (X.s_central v i), ← ocut_ocut laws, hi, ocut_ocut laws, X.z_idem]
  mul_proj t := (blockReads hY t).mul_proj
  proj_mul t := (blockReads hY t).proj_mul
  proj_unit t := (blockReads hY t).proj_unit
  mul_assoc t := (blockReads hY t).mul_assoc
  unit_mul t := (blockReads hY t).unit_mul
  mul_unit t := (blockReads hY t).mul_unit
  frobenius t := (blockReads hY t).frobenius
  loop_mul t := (blockReads hY t).loop_mul
  loop_unit t := (blockReads hY t).loop_unit
  separable t := (blockReads hY t).separable
  dim_pos t := b_pos hY t.1
  cross_eq t t' := X.wholeLifts_cross t t'
  cross_inv t t' := by
    refine wordRd_injective laws (obimod_ocomp (X.obimod_crossW t' t) (X.obimod_crossW t t'))
      (obimod_otensor (X.obimod_projR t) (X.obimod_projR t')) ?_
    rw [wordRd_ocomp laws (X.obimod_crossW t t') (X.obimod_crossW t' t),
      wordRd_otensor laws (X.obimod_projR t) (X.obimod_projR t')]
    exact wordRd_cross_inv hY t t'
  pass_proj t c := passR_proj hY t c
  pass_unitary t c := passR_unitary hY t c
  pass_mul t c := passR_mul hY t c
  pass_unit t c := passR_unit hY t c
  pass_natural_proj t t' := passPhys_natural_proj hY t t'
  pass_natural_mul t t' := passPhys_natural_mul hY t t'
  pass_natural_unit t t' := passPhys_natural_unit hY t t'
  pass_natural_pass t t' c := passPhys_natural_pass hY t t' c
  pass_cup t c := passPhys_cup hY hcc t c
  pass_cap t c := passPhys_cap hY hcc t c
  slot_scalar g hg z hz hzt := wholeLifts_slot_scalar g hg z hz hzt

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

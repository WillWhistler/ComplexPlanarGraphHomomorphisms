module

public import SymPlGH.Evaluation.Odd.Record.PhaseAction
public import SymPlGH.Evaluation.Odd.Record.ProjWord

/-!
# The verification data as one member of the phase calculation

See Section 23.

`VerificationData.phaseAction V`: the neutral side of the verification data, the juxtaposed words of the letter
algebras `H_a = [a, a^v]` of the pieces with the compressed structure maps, the unit state and the action through the
nested crossing (`VerificationData.phaseActLin`), its corner the identity of `R`; `VerificationData.phaseComp V`: its
component as a member, with the actual maps and the fibre of the verification data. The actual maps of the member are
the actual neutral maps of the verification data, by definition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws)

/-- **The action of the states of a word on its physical word**, as a linear map. -/
def phaseActLin (U : List (Fin V.pieces)) :
    R.OMap [] (R.jflat V.base U) →ₗ[L.K] R.OMap (U.map V.base) (U.map V.base) where
  toFun := act laws V.pass U
  map_add' y y' := by
    unfold RecordDatum.act
    rw [ocomp_add_right, otensor_add_left, ocast_add, ocomp_add_right, ocast_add]
  map_smul' c y := by
    unfold RecordDatum.act
    rw [ocomp_smul_right, otensor_smul_left, ocast_smul, ocomp_smul_right, ocast_smul]
    rfl

/-- **The neutral side of the verification data**: the juxtaposed words of the letter algebras, the compressed
structure maps, the unit state and the action through the nested crossing. -/
def phaseAction : PhaseAction V.toShared where
  nw := R.jflat V.base
  nw_nil := rfl
  nw_append := jflat_append V.base
  projWord := projWord laws V.proj
  mul a := compress laws V.proj (U := [a, a]) (V := [a]) (letterMul laws a)
  unit a := compress laws V.proj (U := []) (V := [a]) (letterUnit laws a)
  symm a c := compress laws V.proj (RecordDatum.symm laws V.pass a c)
  unitState := RecordDatum.unitState laws V.proj
  act := V.phaseActLin
  corner := R.unit

/-- **The component of the verification data as a member**: its actual maps and fibre, the pieces read at the
component being those it does not cut to zero. -/
def phaseComp : PhaseComp V.phaseAction where
  comp := V.comp
  comp_central := V.comp_central
  comp_idem := V.comp_idem
  comp_star := (V.avail_central V.comp V.comp_avail).2.2
  comp_ne_zero := V.avail_ne_zero V.comp V.comp_avail
  comp_corner := (prod_eq_leftMul_mulVec V.comp R.unit).trans (leftMul_mulVec_unit laws V.comp)
  Live := V.toComp.Live
  dead_zero p hp := by
    have h0 : ocut R V.comp (V.proj p) = 0 := not_not.mp hp
    have h1 : ocut R V.comp (otensor laws (V.proj p) (oid laws ([] : List (Fin R.letters)))) = 0 := by
      rw [← otensor_ocut_left laws V.comp_central, h0, otensor_zero_left]
    have key : ∀ {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v),
        ocut R V.comp f = 0 → ocut R V.comp (ocast R hu hv f) = 0 := by
      intro u v u' v' hu hv f hf
      rw [ocut_ocast, hf, ocast_zero]
    have e : V.phaseAction.projWord [p] = ocast R (jflat_cons V.base p []).symm (jflat_cons V.base p []).symm
        (otensor laws (V.proj p) (oid laws ([] : List (Fin R.letters)))) := rfl
    rw [e]
    exact key _ _ _ h1
  actual := V.actual
  omega := V.omega
  actual_cut := V.actual_cut
  actual_proj := V.actual_proj
  actual_bimodule f hf := ⟨(V.actual_bimodule f hf).1, (V.actual_bimodule f hf).2.1, (V.actual_bimodule f hf).2.2⟩
  id_mem := V.id_mem
  mul_mem := V.mul_mem
  unit_mem := V.unit_mem
  symm_mem := V.symm_mem
  comp_mem := V.comp_mem
  tensor_mem := V.tensor_mem
  adj_mem := V.adj_mem
  omega_comp := V.omega_comp
  omega_id := V.omega_id
  omega_tensor := V.omega_tensor
  omega_adj := V.omega_adj
  omega_faithful_span := V.omega_faithful_span
  omega_even := V.omega_even
  omega_mul := V.omega_mul
  omega_unit := V.omega_unit
  omega_symm := V.omega_symm
  unit_scalar := V.unit_scalar

end VerificationData

end SymPlGH.Evaluation.Odd.Record

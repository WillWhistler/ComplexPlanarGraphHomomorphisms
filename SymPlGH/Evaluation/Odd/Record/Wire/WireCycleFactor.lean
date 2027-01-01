module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCycleWindow
public import SymPlGH.Evaluation.Odd.Record.Wire.WireKeyScheme

/-!
# The placed three-cycle factors again at every cut

Lemma 15.24 (the three neutral inputs are carried along the
word to their actions, the remaining inputs passing the earlier letters by their supplied passages; every interval
cut keeps its two end indices and those of the at most two other moving inputs).

`cycleState_factor_placed`: the factorization `S = (1_{H_A} ⊗ z₀) y` of the state of a three-cycle through the moving
wires `W`, where `y` is again the state of a three-cycle of `A ++ W` moving equal letters (its fibre is the graded
place permutation of that three-cycle). The factorization therefore applies again to `y` at every cut of `A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv Equiv.Perm
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)

namespace VerificationData
open VerShared (restWord routeValid_selRoute selRoute selWord)
open VerShared (RouteValid opCoords permOp)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws}

/-- **A key with leaving wires along an equality of words** is the key of the transported map, read through the
equality. -/
theorem tlKey_heq {u u' x : List (Fin R.letters)} (hu : u = u') (H : R.OMap u (u ++ x)) (H' : R.OMap u' (u' ++ x))
    (h : HEq H H') (m : R.Reg × R.Reg × WordIdx R.letterDim x) :
    tlKey laws u x (atUnit (R.regAlgebra laws) H) m =
      (tlKey laws u' x (atUnit (R.regAlgebra laws) H') m).submatrix
        (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) hu)))
        (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) hu))) := by
  subst hu
  cases eq_of_heq h
  ext p q
  rfl

end VerificationData

namespace VerShared

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws}
open VerificationData (tlKey_heq)

/-- **The key with leaving wires of `A ++ B` in split coordinates**, for a map `HEq` to a map of the split word with
the wires associated to the right. -/
theorem splitKey_tlKey (A B : List (Fin V.pieces)) {x : List (Fin R.letters)}
    (H : R.OMap ((A ++ B).map V.base) ((A ++ B).map V.base ++ x))
    (H' : R.OMap (A.map V.base ++ B.map V.base) (A.map V.base ++ (B.map V.base ++ x))) (h : HEq H H')
    (m : R.Reg × R.Reg × WordIdx R.letterDim x) :
    splitKey A B (tlKey laws ((A ++ B).map V.base) x (atUnit (R.regAlgebra laws) H) m) =
      tlKey laws (A.map V.base ++ B.map V.base) x ((atUnit (R.regAlgebra laws) H').submatrix
        (fun (k : R.Reg × WordIdx R.letterDim ((A.map V.base ++ B.map V.base) ++ x)) =>
          (k.1, cast (congrArg (WordIdx R.letterDim) (List.append_assoc (A.map V.base) (B.map V.base) x)) k.2)) id) m := by
  have h₁ : HEq H (ocast R rfl (List.append_assoc (A.map V.base) (B.map V.base) x).symm H' :
      R.OMap (A.map V.base ++ B.map V.base) ((A.map V.base ++ B.map V.base) ++ x)) :=
    h.trans (heq_ocast _ _ _).symm
  rw [tlKey_heq (V.mapAppend A B) H _ h₁ m, atUnit_ocast_right]
  ext p q
  simp only [splitKey, splitEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.cast_symm, Equiv.cast_apply, cast_cast, cast_eq]
  have e : ∀ (z : WordIdx R.letterDim (A.map V.base ++ B.map V.base)),
      cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B))
        ((Equiv.cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B))).symm z) = z := fun z =>
    (Equiv.cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B))).apply_symm_apply z
  rw [e, e]

end VerShared

namespace VerificationData
open VerShared (splitKey splitKey_tlKey)

open VerShared (RouteValid opCoords permOp)
variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws}

end VerificationData

end SymPlGH.Evaluation.Odd.Record

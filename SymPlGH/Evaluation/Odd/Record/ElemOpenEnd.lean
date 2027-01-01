module

public import SymPlGH.Evaluation.Odd.Record.ElemChain
public import SymPlGH.Evaluation.Odd.Record.RightLinClosure
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.PassageRange

/-!
# Open-end elements

Lemma 15.24 (the values of open elements and the columns of the chain composites).

The open-end elements of a word (`IsOE`) are left-linear opened maps from the unit, right-linear for the transported
right action on their value, and fixed by the neutral projection: the tensor of opened maps (`otensor`) contracts the
input column of its first factor with the left end of its second factor, so the encoding of a value `x` is `r ↦ x r`.
Actual states are open-end (`isOE_nmor`); open-end elements are closed under tensor products and products
(`isOE_sTen`, `isOE_sMul`); their actions are right-linear (`olin_sAct`) and keep right-linear vectors right-linear
(`sAct_rightLinVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : VerificationData R laws)

/-- **Actual states are open-end elements.** -/
theorem isOE_nmor {K : List (Fin W.pieces)} (y : W.NMor [] K) : W.IsOE K y.1 := by
  obtain ⟨f, hf⟩ := y
  have hb := W.obimod_actual hf
  refine ⟨hb.1, hb.2.2, ?_⟩
  have h := W.actual_proj _ _ f hf
  show ocomp laws (projWord laws W.proj K) f = f
  conv_lhs => rw [← h]
  unfold compress
  rw [ocomp_assoc, W.projWord_idem']
  exact h

/-- **The tensor product of open-end elements is open-end.** -/
theorem isOE_sTen (K K' : List (Fin W.pieces)) (x : W.St laws K) (y : W.St laws K') (hx : W.IsOE K x)
    (hy : W.IsOE K' y) : W.IsOE (K ++ K') (W.sTen x y) := by
  refine ⟨leftLinear_ocast _ _ (leftLinear_otensor laws _ _), olin_ocast _ _ (olin_otensor hx.2.1 hy.2.1), ?_⟩
  unfold sTen
  rw [projWord_append laws W.proj W.obimod_proj K K', ← ocast_ocomp,
    otensor_ocomp laws _ _ _ _ hx.2.1 (W.obimod_projWord0 K').2.1, hx.2.2, hy.2.2]

/-- **The product of open-end elements is open-end.** -/
theorem isOE_sMul (K : List (Fin W.pieces)) (x y : W.St laws K) (hx : W.IsOE K x) (hy : W.IsOE K y) :
    W.IsOE K (W.sMul K x y) := by
  have hm := W.wordMul0_mem K
  refine ⟨R.leftLinear_compNode laws (W.obimod_neutral hm).1 _,
    olin_ocomp (W.obimod_neutral hm).2.2 (W.isOE_sTen _ _ x y hx hy).2.1, ?_⟩
  rw [sMul, ocomp_assoc, W.projWord_ocomp_neutral hm]

/-- **The action of an open-end element is right-linear.** -/
theorem olin_sAct (K : List (Fin W.pieces)) (x : W.St laws K) (hx : W.IsOE K x) :
    R.OLin laws (RecordDatum.act laws W.pass K x) :=
  olin_ocast _ _ (olin_ocomp (olin_otensor (olin_oid _) (olin_capWord _))
    (olin_ocast _ _ (olin_otensor (olin_ocomp (obimod_nest laws W.pass W.obimod_pass K).2.2 hx.2.1) (olin_oid _))))

/-- **The action of an open-end element keeps right-linear vectors right-linear.** -/
theorem sAct_rightLinVec (K : List (Fin W.pieces)) (x : W.St laws K) (hx : W.IsOE K x)
    (v : Matrix (R.Reg × WordIdx R.letterDim (K.map W.base)) (R.Reg × Unit) L.K) (hv : R.RightLinVec laws v) :
    R.RightLinVec laws (W.sAct K x * v) :=
  RightLin.mul (W.olin_sAct K x hx) hv

end VerificationData

end SymPlGH.Evaluation.Odd.Record

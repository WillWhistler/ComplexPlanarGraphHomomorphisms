module

public import SymPlGH.Evaluation.Odd.Record.NeutralWordAt
public import SymPlGH.Evaluation.Odd.Record.TransportUnbend

/-!
# Right multiplication in the neutral algebra of a word at a member

Lemma 15.24 (the compressed neutral objects `C_I = D_I H_I D_I` with the full restricted tracial metric;
right multiplication uses the reversed direction and the other order of multiplication).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.rmul C U x w`: **right multiplication by an element** `x` of the word `U` on maps `w` into its neutral
  word, `w ↦ m (w ⊗ x)`; `PhaseComp.rmul_assoc`: `w (p q) = (w p) q`; `PhaseComp.lmul_rmul`: left and right
  multiplications commute, `x (w q) = (x w) q`; `PhaseComp.rmul_ocomp`: right multiplication commutes with
  composition on the right for a factor commuting with the left action of `R`.
* `VerificationData.rightMulMat`, `VerificationData.rightMulMat_conjTranspose`: right multiplication in site
  coordinates, and right multiplication by the adjoint is its adjoint (the full restricted tracial metric).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx SiteIdx siteParity sgn)
open RecordDatum
open scoped BigOperators Kronecker

/-! ## Right multiplication in site coordinates -/

namespace VerificationData

variable {np : ℕ} {spin : Fin np → ℕ} {parity : Fin np → ℕ → ZMod 2}

/-- **Right multiplication in site coordinates**: the word product site matrix with the right factor `Z` (the fibre
image of `m (1 ⊗ z)` for a state `z` read as `Z`), on the coordinates `(x, ())` of `U ++ []`. -/
def rightMulMat (U : List (Fin np)) (Z : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    SiteMatrix ℂ (pieceSites spin parity) U U :=
  Matrix.of fun y x => ((wordMulMat U : SiteMatrix ℂ (pieceSites spin parity) (U ++ U) U) *
    siteKron (1 : SiteMatrix ℂ (pieceSites spin parity) U U) (opCoordsOf parity U Z)) y
      ((Overlap.siteAppendEquiv (pieceSites spin parity) U []).symm (x, ()))

/-- **Right multiplication by the adjoint is the adjoint of right multiplication** in site coordinates. -/
theorem rightMulMat_conjTranspose (U : List (Fin np)) (Z : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) :
    rightMulMat (parity := parity) U Zᴴ = (rightMulMat (parity := parity) U Z)ᴴ := by
  ext y x
  rw [Matrix.conjTranspose_apply]
  simp only [rightMulMat, Matrix.of_apply]
  rw [rightMulMat_apply, rightMulMat_apply]
  unfold opCoordsOf
  simp only [Matrix.of_apply, Matrix.mul_apply, opOf_siteUnitVec, Matrix.conjTranspose_apply, ite_mul, zero_mul]
  by_cases hc : spinorDensity.rowOf y = spinorDensity.rowOf x
  · simp only [hc, true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul', star_sgn]
    ring
  · have hc' : ¬ spinorDensity.rowOf x = spinorDensity.rowOf y := fun h => hc h.symm
    simp [hc, hc']

end VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- A word followed by the neutral word of the empty word is the word. -/
theorem nw_append_nw_nil' (B : List (Fin R.letters)) : B ++ A.nw [] = B := by
  rw [A.nw_nil, List.append_nil]

variable (C) in
/-- **Right multiplication by an element of a word** at the member, on maps into its neutral word: `w ↦ m (w ⊗ x)`
(Lemma 15.24, right multiplication in the other order). -/
def rmul (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x : A.St U) (w : R.OMap B (A.nw U)) :
    R.OMap B (A.nw U) :=
  ocomp laws (NMor.wordMul C U).1 (ocast R (nw_append_nw_nil' B) (A.nw_append U U).symm (otensor laws w x))

/-- The product of two elements is right multiplication on the first. -/
theorem sMul_eq_rmul (U : List (Fin V.pieces)) (x y : A.St U) : C.sMul U y x = rmul C U x y := rfl

/-- Neutral right multiplication is additive in the element. -/
theorem rmul_add_left (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x x' : A.St U)
    (w : R.OMap B (A.nw U)) : rmul C U (x + x') w = rmul C U x w + rmul C U x' w := by
  rw [rmul, rmul, rmul, otensor_add_right, ocast_add, ocomp_add_right]

/-- Neutral right multiplication commutes with scalars in the element. -/
theorem rmul_smul_left (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (c : L.K) (x : A.St U)
    (w : R.OMap B (A.nw U)) : rmul C U (c • x) w = c • rmul C U x w := by
  rw [rmul, rmul, otensor_smul_right, ocast_smul, ocomp_smul_right]

/-- Neutral right multiplication commutes with linear combinations in the element. -/
theorem rmul_sum_left (U : List (Fin V.pieces)) {B : List (Fin R.letters)} {ι : Type} (s : Finset ι) (c : ι → L.K)
    (x : ι → A.St U) (w : R.OMap B (A.nw U)) :
    rmul C U (∑ i ∈ s, c i • x i) w = ∑ i ∈ s, c i • rmul C U (x i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := rmul_smul_left (C := C) U (0 : L.K) (0 : A.St U) w
    simpa using h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, rmul_add_left, rmul_smul_left, ih]

/-- **The identity of a word fixes a right multiplication.** -/
theorem id_ocomp_rmul (hA : A.Laws) (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x : A.St U)
    (w : R.OMap B (A.nw U)) : ocomp laws (NMor.id C U).1 (rmul C U x w) = rmul C U x w := by
  rw [rmul, ocomp_assoc, id_ocomp_actual hA (NMor.wordMul C U).2]

/-- A right multiplication is left-linear. -/
theorem leftLinear_rmul (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x : A.St U) (w : R.OMap B (A.nw U)) :
    R.LeftLinear (rmul C U x w) :=
  R.leftLinear_compNode laws (C.actual_bimodule _ (NMor.wordMul C U).2).1 _

/-- A right multiplication of right-linear maps is right-linear. -/
theorem olin_rmul (U : List (Fin V.pieces)) {B : List (Fin R.letters)} {x : A.St U} {w : R.OMap B (A.nw U)}
    (hx : R.OLin laws x) (hw : R.OLin laws w) : R.OLin laws (rmul C U x w) :=
  olin_ocomp (C.actual_bimodule _ (NMor.wordMul C U).2).2.2 (olin_ocast _ _ (olin_otensor hw hx))

/-- **A right multiplication along a rewriting of the source word.** -/
theorem rmul_ocast (U : List (Fin V.pieces)) {B B' : List (Fin R.letters)} (h : B = B') (x : A.St U)
    (w : R.OMap B (A.nw U)) : rmul C U x (ocast R h rfl w) = ocast R h rfl (rmul C U x w) := by
  subst h
  rfl

/-- **Right multiplication commutes with composition on the right**, for a factor `x` commuting with the left action of
`R` and a left-linear right-linear `g`: `m (w ⊗ x) ∘ g = m ((w ∘ g) ⊗ x)`. -/
theorem rmul_ocomp (U : List (Fin V.pieces)) {B B' : List (Fin R.letters)} (x : A.St U) (w : R.OMap B (A.nw U))
    (g : R.OMap B' B) (hx : R.LeftComm laws x) (hgl : R.LeftLinear g) (hgr : R.OLin laws g) :
    ocomp laws (rmul C U x w) g = rmul C U x (ocomp laws w g) := by
  rw [rmul, rmul, ← ocomp_assoc]
  congr 1
  have e1 : otensor laws (ocomp laws w g) x =
      ocomp laws (otensor laws w x) (otensor laws g (oid laws (A.nw []))) := by
    rw [otensor_ocomp laws _ _ _ _ hgr hx, ocomp_oid_right]
  rw [e1]
  apply eq_of_heq
  have e0 : B ++ A.nw [] = B := nw_append_nw_nil' B
  have e0' : B' ++ A.nw [] = B' := nw_append_nw_nil' B'
  have h1 : HEq (otensor laws g (oid laws (A.nw []))) (otensor laws g (oid laws ([] : List (Fin R.letters)))) :=
    heq_otensor rfl rfl A.nw_nil A.nw_nil HEq.rfl (heq_oid A.nw_nil)
  have h2 : HEq (otensor laws g (oid laws ([] : List (Fin R.letters)))) g := by
    rw [otensor_oid_nil laws g hgl]
    exact heq_ocast _ _ _
  have hf : HEq g (otensor laws g (oid laws (A.nw []))) := (h1.trans h2).symm
  exact (heq_ocomp e0'.symm e0.symm (A.nw_append U U) (heq_ocast _ _ _) hf).trans (heq_ocast _ _ _).symm

/-- **Right multiplication is associative** (Section 15): for a right-linear `w` fixed by the identity of the
word and right-linear `p`, `q` with `q` fixed by the identity, `w (p q) = (w p) q`. -/
theorem rmul_assoc (hA : A.Laws) (U : List (Fin V.pieces)) {B : List (Fin R.letters)} {p q : A.St U}
    (w : R.OMap B (A.nw U)) (hw : R.OLin laws w) (hp : R.OLin laws p) (hwi : ocomp laws (NMor.id C U).1 w = w)
    (hqi : ocomp laws (NMor.id C U).1 q = q) :
    rmul C U (C.sMul U p q) w = rmul C U q (rmul C U p w) := by
  have hm := C.actual_bimodule _ (NMor.wordMul C U).2
  have hi := C.actual_bimodule _ (NMor.id C U).2
  have hwp : R.OLin laws (otensor laws w p) := olin_otensor hw hp
  have eB : B ++ A.nw [] = B := nw_append_nw_nil' B
  have hR : rmul C U (C.sMul U p q) w = ocomp laws
      ((NMor.wordMul C U).comp ((NMor.id C U).tensor (NMor.wordMul C U))).1
      (ocast R (by rw [A.nw_nil, List.append_nil]) (A.nw_append U (U ++ U)).symm
        (otensor laws w (A.sTen p q))) := by
    show ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws w (ocomp laws (NMor.wordMul C U).1
      (A.sTen p q)))) = ocomp laws (ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws
        (NMor.id C U).1 (NMor.wordMul C U).1))) _
    conv_lhs => rw [← hwi, ← otensor_ocomp laws _ _ _ _ hw hm.2.1]
    rw [ocast_ocomp laws _ (A.nw_append U (U ++ U)).symm, ocomp_assoc]
  have hL : rmul C U q (rmul C U p w) = ocomp laws
      ((NMor.wordMul C U).comp ((NMor.wordMul C U).tensor (NMor.id C U))).1
      (ocast R (by rw [A.nw_nil, List.append_nil]) (A.nw_append (U ++ U) U).symm
        (otensor laws (ocast R eB (A.nw_append U U).symm (otensor laws w p)) q)) := by
    show ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws (ocomp laws (NMor.wordMul C U).1
      (ocast R _ _ (otensor laws w p))) q)) = ocomp laws (ocomp laws (NMor.wordMul C U).1 (ocast R _ _
        (otensor laws (NMor.wordMul C U).1 (NMor.id C U).1))) _
    conv_lhs => rw [← hqi, ← otensor_ocomp laws _ _ _ _ (olin_ocast _ _ hwp) hi.2.1]
    rw [ocast_ocomp laws _ (A.nw_append (U ++ U) U).symm, ocomp_assoc]
  rw [hR, hL, NMor.wordMul_assoc hA U]
  apply eq_of_heq
  have e0 : A.nw [] = A.nw [] ++ A.nw [] := by rw [A.nw_nil]; rfl
  refine heq_ocomp rfl (congrArg A.nw (List.append_assoc U U U).symm) rfl (NMor.heq_castSrc _ _) ?_
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  refine (heq_otensor rfl rfl e0 (A.nw_append U U) HEq.rfl (heq_ocast _ _ _)).trans ?_
  refine (heq_otensor_assoc w p q).symm.trans ?_
  exact heq_otensor eB (A.nw_append U U).symm rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- **Left and right multiplications commute** (Section 15): for a right-linear `x` fixed by the projection of the
word, a right-linear `w` and `q` fixed by the identity, `x (w q) = (x w) q`. -/
theorem lmul_rmul (hA : A.Laws) (U : List (Fin V.pieces)) {B : List (Fin R.letters)} {x q : A.St U}
    (w : R.OMap B (A.nw U)) (hx : R.OLin laws x) (hw : R.OLin laws w) (hxP : ocomp laws (A.projWord U) x = x)
    (hqi : ocomp laws (NMor.id C U).1 q = q) :
    lmul C U x (rmul C U q w) = rmul C U q (lmul C U x w) := by
  have hm := C.actual_bimodule _ (NMor.wordMul C U).2
  have hi := C.actual_bimodule _ (NMor.id C U).2
  have hxw : R.OLin laws (otensor laws x w) := olin_otensor hx hw
  -- the cut on the first factor is absorbed by the word product
  have habs : ∀ {Y : List (Fin R.letters)} (F : R.OMap Y (A.nw (U ++ U))),
      ocomp laws (NMor.wordMul C U).1 (ocut R C.comp F) = ocomp laws (NMor.wordMul C U).1 F := by
    intro Y F
    rw [ocomp_ocut_right laws C.comp_central _ _ hm.1 hm.2.1, ocut_ocomp, C.actual_cut _ _ _ (NMor.wordMul C U).2]
  have hxi : ocomp laws (NMor.id C U).1 x = ocut R C.comp x := by
    show ocomp laws (ocut R C.comp (A.projWord U)) x = _
    rw [← ocut_ocomp, hxP]
  have hL : lmul C U x (rmul C U q w) = ocomp laws
      ((NMor.wordMul C U).comp ((NMor.id C U).tensor (NMor.wordMul C U))).1
      (ocast R (by rw [A.nw_nil]; rfl) (A.nw_append U (U ++ U)).symm (otensor laws x
        (ocast R (nw_append_nw_nil' B) (A.nw_append U U).symm (otensor laws w q)))) := by
    symm
    show ocomp laws (ocomp laws (NMor.wordMul C U).1 (ocast R _ _
        (otensor laws (NMor.id C U).1 (NMor.wordMul C U).1))) _ =
      ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws x (ocomp laws (NMor.wordMul C U).1
        (ocast R _ _ (otensor laws w q)))))
    rw [← ocomp_assoc, ← ocast_ocomp, otensor_ocomp laws _ _ _ _ hx hm.2.1, hxi,
      otensor_ocut_left laws C.comp_central, ← ocut_ocast, habs]
  have hR : rmul C U q (lmul C U x w) = ocomp laws
      ((NMor.wordMul C U).comp ((NMor.wordMul C U).tensor (NMor.id C U))).1
      (ocast R (by rw [A.nw_nil, List.append_nil]) (A.nw_append (U ++ U) U).symm
        (otensor laws (ocast R (by rw [A.nw_nil]; rfl) (A.nw_append U U).symm (otensor laws x w)) q)) := by
    show ocomp laws (NMor.wordMul C U).1 (ocast R _ _ (otensor laws (ocomp laws (NMor.wordMul C U).1
      (ocast R _ _ (otensor laws x w))) q)) = ocomp laws (ocomp laws (NMor.wordMul C U).1 (ocast R _ _
        (otensor laws (NMor.wordMul C U).1 (NMor.id C U).1))) _
    conv_lhs => rw [← hqi, ← otensor_ocomp laws _ _ _ _ (olin_ocast _ _ hxw) hi.2.1]
    rw [ocast_ocomp laws _ (A.nw_append (U ++ U) U).symm, ocomp_assoc]
  rw [hL, hR, NMor.wordMul_assoc hA U]
  apply eq_of_heq
  have e0 : A.nw [] ++ B = B := by rw [A.nw_nil]; rfl
  have e0' : B ++ A.nw [] = B := nw_append_nw_nil' B
  refine heq_ocomp rfl (congrArg A.nw (List.append_assoc U U U).symm) rfl (NMor.heq_castSrc _ _) ?_
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  refine (heq_otensor rfl rfl e0'.symm (A.nw_append U U) HEq.rfl (heq_ocast _ _ _)).trans ?_
  refine (heq_otensor_assoc x w q).symm.trans ?_
  exact heq_otensor e0 (A.nw_append U U).symm rfl rfl (heq_ocast _ _ _).symm HEq.rfl

end PhaseComp

end SymPlGH.Evaluation.Odd.Record

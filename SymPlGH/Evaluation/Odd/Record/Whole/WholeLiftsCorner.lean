module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsOfVacua
public import SymPlGH.Evaluation.Odd.Structure.WholeLiftFormulas
public import SymPlGH.Evaluation.Odd.Structure.WholeLiftCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole lifts of realized vacua read from the corner

Lemma 15.16 (the whole lifted vacuum at a component), Lemma 15.17
(the vacuum written on the host), Lemma 15.17 (the whole algebra), Lemma 15.17 (the cut by an incidence).

For realized vacua at a component with their laws (`RecordVacua`, `Vacua`, `Vacua.Laws`), the whole lifts of the range
vacua of the corner (`RangeVacua.wholeBlock`) are read on the opened words and cut by the incidences (`wholeAt`),
supported on the incidences cut by the supports of the two blocks (`wholeAt_supp`); the
record range projection, product and unit of a whole type read as the projection, the scaled product and the scaled
unit of `wholeAt` (`wordRd_projR`, `wordRd_wholeMul`, `wordRd_wholeUnit`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (RangeCentre RangeVacua RangeBlockAt RangeBlock cutBy)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Central units of equal central elements are equal. -/
theorem centralUnit_congr {z z' : R.refAlgebra laws} (h : z = z') (hz : ∀ a, z * a = a * z)
    (hz' : ∀ a, z' * a = a * z') : Chains.BimCat.centralUnit (F := R.refFrobenius laws) z hz =
      Chains.BimCat.centralUnit z' hz' := by
  subst h
  rfl

namespace RecordVacua

variable (X : RecordVacua laws)

/-- **The incidence as a component of the reference.** -/
def incComp (v : X.V) (d : X.Inc v) : WordComponent laws :=
  ⟨X.z v d, X.z_central v d, X.z_star v d, X.z_idem v d, X.z_letter v d⟩

/-- For central idempotents with `w z = w`, composing their central word elements gives that of
    `w`, the smaller one. -/
theorem wordCentral_comp {z w : R.Reg → L.K} (hz : R.IsCentral z) (hw : R.IsCentral w)
    (hzw : R.prod w z = w) : wordCentral laws hz ≫ wordCentral laws hw = wordCentral laws hw := by
  have e : (R.refCentral laws w * R.refCentral laws z) = R.refCentral laws w := by
    rw [refCentral_mul, hzw]
  have key : Chains.BimCat.centralUnit (F := R.refFrobenius laws) (R.refCentral laws z) (refCentral_comm hz) ≫
      Chains.BimCat.centralUnit (R.refCentral laws w) (refCentral_comm hw) =
      Chains.BimCat.centralUnit (R.refCentral laws w) (refCentral_comm hw) := by
    rw [Chains.BimCat.centralUnit_comp]
    exact centralUnit_congr e _ _
  show ((R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws z) (refCentral_comm hz) ≫
      (R.openedUnitIso laws).hom : R.openedObj laws [] ⟶ R.openedObj laws []) ≫
      ((R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws w) (refCentral_comm hw) ≫
        (R.openedUnitIso laws).hom) =
    (R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws w) (refCentral_comm hw) ≫
      (R.openedUnitIso laws).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% key]

/-- **The incidences lie below the component.** -/
theorem oW_incComp (v : X.V) (d : X.Inc v) : X.oW ≫ (X.incComp v d).oW = (X.incComp v d).oW :=
  wordCentral_comp X.central (X.z_central v d) (by rw [IsCentral.prod_comm R (X.z_central v d), X.z_le])

/-- Central word elements of equal elements are equal. -/
theorem wordCentral_congr {z z' : R.Reg → L.K} (hz : R.IsCentral z) (hz' : R.IsCentral z') (h : z = z') :
    wordCentral laws hz = wordCentral laws hz' := by
  subst h
  rfl

/-- **The composite of the actions of two central elements is the action of their product.** -/
theorem wordCentral_comp_prod {z w : R.Reg → L.K} (hz : R.IsCentral z) (hw : R.IsCentral w)
    (hwz : R.IsCentral (R.prod w z)) : wordCentral laws hz ≫ wordCentral laws hw = wordCentral laws hwz := by
  have e : R.refCentral laws w * R.refCentral laws z = R.refCentral laws (R.prod w z) := by
    rw [refCentral_mul]
  have key : Chains.BimCat.centralUnit (F := R.refFrobenius laws) (R.refCentral laws z) (refCentral_comm hz) ≫
      Chains.BimCat.centralUnit (R.refCentral laws w) (refCentral_comm hw) =
      Chains.BimCat.centralUnit (R.refCentral laws (R.prod w z)) (refCentral_comm hwz) := by
    rw [Chains.BimCat.centralUnit_comp]
    exact centralUnit_congr e _ _
  show ((R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws z) (refCentral_comm hz) ≫
      (R.openedUnitIso laws).hom : R.openedObj laws [] ⟶ R.openedObj laws []) ≫
      ((R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws w) (refCentral_comm hw) ≫
        (R.openedUnitIso laws).hom) =
    (R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws (R.prod w z)) (refCentral_comm hwz) ≫
      (R.openedUnitIso laws).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% key]

/-! ### The letters of the corner -/

/-- The block projection corner represents its reading. -/
theorem rep_cQ (v : X.V) (i : X.ι v) : Corner.Rep (X.cQ v i) (wordRd laws (X.Q v i)) := X.rep_cMk _ _ _ _

/-- The crossing corner represents its reading. -/
theorem rep_ccross (v w : X.V) : Corner.Rep (X.ccross v w) (wordRd laws (X.vcross v w)) := X.rep_cMk _ _ _ _

/-- The product corner represents its reading. -/
theorem rep_cmul (v : X.V) : Corner.Rep (X.cmul v) (wordRd laws (X.mul v)) := X.rep_cMk _ _ _ _

/-- The unit corner represents its reading. -/
theorem rep_cunit (v : X.V) : Corner.Rep (X.cunit v) (wordRd laws (X.unit v)) := X.rep_cMk _ _ _ _

/-- The passage corner represents its reading. -/
theorem rep_cpass (v : X.V) (c : Fin R.letters) : Corner.Rep (X.cpass v c) (wordRd laws (X.pass v c)) :=
  X.rep_cMk _ _ _ _

variable {X}

/-- The self-crossing of a vacuum cut by a block is self-adjoint up to the order of the cut. -/
theorem adjoint_cQ_ccross (Y : X.Vacua) (v : X.V) (i : X.ι v) :
    X.dag.adjoint ((X.cQ v i ⊗ₘ X.cQ v i) ≫ X.ccross v v) = X.ccross v v ≫ (X.cQ v i ⊗ₘ X.cQ v i) := by
  have hs : X.dag.adjoint (X.ccross v v) = X.ccross v v := by
    rw [← Y.vac_self v]
    exact (Y.vac v).self_adjoint
  have hq : X.dag.adjoint (X.cQ v i) = X.cQ v i := by
    rw [← Y.cuts_Q v i]
    exact (Y.cuts v).adj i
  rw [X.dag.adjoint_comp, hs, Fine.adjoint_tensorHom', hq]

/-- Closes the bimodule conditions of composites of the maps of realized vacua. -/
local macro "obimod_rv" : tactic =>
  `(tactic| (repeat' (first
    | with_reducible apply obimod_ocomp | with_reducible apply obimod_otensor | with_reducible apply obimod_ocast
    | with_reducible apply RecordVacua.obimod_Q | with_reducible apply RecordVacua.obimod_mul
    | with_reducible apply RecordVacua.obimod_unit | with_reducible apply RecordVacua.obimod_vcross)))

/-! ### The product and the unit of the whole blocks -/

variable {Y : X.Vacua} (hY : Y.Laws)

/-- **The product of the whole block of the corner reads as the record whole product.** -/
theorem rep_wholeMul (v : X.V) (i j : X.ι v) :
    Corner.Rep ((Vacua.rv hY).wholeBlock ⟨v, i⟩ ⟨v, j⟩).mul (wordRd laws (X.wmulR v i j) :) := by
  rw [RangeVacua.wholeBlock_mul]
  simp only [RangeVacua.bCross, Vacua.rv_bQ, Y.vac_self, Y.vac_mul]
  rw [adjoint_cQ_ccross Y v i]
  unfold wmulR twistR twistMidR mopR mbR bcrossR
  simp (disch := obimod_rv) only [wordRd_ocomp, wordRd_otensor, wordRd_ocast]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_word_assoc, eqToHom_word_assoc_symm]
  have hQ := X.rep_cQ v
  have hc := X.rep_ccross v v
  have hm := X.rep_cmul v
  exact Corner.rep_comp (Corner.rep_tensorHom (Corner.rep_tensorHom (hQ i) (hQ j))
      (Corner.rep_tensorHom (hQ i) (hQ j)))
    (Corner.rep_comp (Corner.rep_associator_hom _ _ _)
    (Corner.rep_comp (Corner.rep_tensorHom (hQ i)
        (Corner.rep_comp (Corner.rep_tensorHom (hQ j) (Corner.rep_tensorHom (hQ i) (hQ j)))
        (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
        (Corner.rep_comp (Corner.rep_tensorHom (Corner.rep_comp (Corner.rep_tensorHom (hQ j) (hQ i)) hc) (hQ j))
        (Corner.rep_comp (Corner.rep_tensorHom (Corner.rep_tensorHom (hQ i) (hQ j)) (hQ j))
          (Corner.rep_associator_hom _ _ _))))))
    (Corner.rep_comp (Corner.rep_tensorHom (hQ i) (Corner.rep_tensorHom (hQ i) (Corner.rep_tensorHom (hQ j) (hQ j))))
    (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
      (Corner.rep_tensorHom (Corner.rep_comp hc (Corner.rep_comp (Corner.rep_tensorHom (hQ i) (hQ i))
          (Corner.rep_comp hm (hQ i))))
        (Corner.rep_comp hm (hQ j)))))))

/-- **The unit of the whole block of the corner reads as the record whole unit.** -/
theorem rep_wholeUnit (v : X.V) (i j : X.ι v) :
    Corner.Rep ((Vacua.rv hY).wholeBlock ⟨v, i⟩ ⟨v, j⟩).unit (wordRd laws (X.wunitR v i j) :) := by
  rw [RangeVacua.wholeBlock_unit]
  simp only [Vacua.rv_bQ, Y.vac_unit]
  unfold wunitR
  simp (disch := obimod_rv) only [wordRd_ocomp, wordRd_otensor, wordRd_ocast]
  rw [eqToHom_word_nil (laws := laws) []]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Corner.rep_comp (Corner.rep_leftUnitor_inv _) (Corner.rep_tensorHom
    (Corner.rep_comp (X.rep_cunit v) (X.rep_cQ v i)) (Corner.rep_comp (X.rep_cunit v) (X.rep_cQ v j)))

/-! ### The whole lifts cut by the incidences -/

/-- The left action of `o` after the unit insertion of `z` is the unit insertion of `o ≫ z`. -/
theorem lact_comp_unitLeft (o z : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)) (A : WordCat laws) :
    lact o A ≫ Chains.unitLeft z A = Chains.unitLeft (o ≫ z) A :=
  lact_comp o z A

/-- **The cut by a projection below the component absorbs the projection of a cut object.** -/
theorem cutBy_und {A B : X.Cat} (hA : X.IsCut A) {φ : A ⟶ B} {F : A.obj.obj.X ⟶ B.obj.obj.X}
    (hφ : Corner.Rep φ F) {z : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)} (hoz : X.oW ≫ z = z) :
    cutBy z (Corner.und φ) = cutBy z F := by
  unfold cutBy
  rw [hφ, hA.1, lact_natural X.oW F, Category.assoc, lact_comp_unitLeft, hoz]

/-- The cut of a reading by a central element of the record is the cut of its reading. -/
theorem wordRd_ocut_eq {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z) {f : R.OMap u v}
    (hf : R.OBimod laws f) : wordRd laws (ocut R z f) = cutBy (wordCentral laws hz) (wordRd laws f) := by
  rw [wordRd_ocut laws hz hf]
  exact Chains.unitLeft_natural _ _

/-- **The support of the whole block of a whole type cut by its incidence** is its incidence `z s_i s_j`. -/
theorem wholeAt_supp (t : X.WT) :
    Corner.und ((Y.cuts t.1).sB t.2.1 ≫ (Y.cuts t.1).sB t.2.2.1) ≫ (X.incComp t.1 t.2.2.2).oW =
      wordCentral laws (X.isCentral_inc t) := by
  have hs := R.isCentral_prod laws (X.s_central t.1 t.2.2.1) (X.s_central t.1 t.2.1)
  have h1 : (X.sW t.1 t.2.1 ≫ X.sW t.1 t.2.2.1) ≫ wordCentral laws (X.z_central t.1 t.2.2.2) =
      wordCentral laws (X.isCentral_inc t) := by
    rw [wordCentral_comp_prod (X.s_central _ _) (X.s_central _ _) hs,
      wordCentral_comp_prod hs (X.z_central _ _) (R.isCentral_prod laws (X.z_central _ _) hs)]
    exact wordCentral_congr _ _ (by rw [prod_comm_of_central (X.s_central t.1 t.2.2.1)])
  have key : Corner.und ((Y.cuts t.1).sB t.2.1 ≫ (Y.cuts t.1).sB t.2.2.1) = X.sW t.1 t.2.1 ≫ X.sW t.1 t.2.2.1 :=
    congrArg₂ (· ≫ ·) (Y.cuts_s t.1 t.2.1) (Y.cuts_s t.1 t.2.2.1)
  exact (congrArg (· ≫ wordCentral laws (X.z_central t.1 t.2.2.2)) key).trans h1

/-- **The whole lift of a whole type** (Section 15): the whole block of the corner at the two blocks of the
type, read on the opened words and cut by the incidence of the type; supported on the incidence cut by the supports of
the two blocks. -/
def wholeAt (t : X.WT) : RangeBlockAt (wordDagger laws) (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)
    (wordCentral laws (X.isCentral_inc t)) :=
  (((Vacua.rv hY).wholeBlock ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩).ofCorner.cutAtComp (X.incComp t.1 t.2.2.2).oW_idem
    (X.incComp t.1 t.2.2.2).oW_adj ((X.incComp t.1 t.2.2.2).unitCommutes_word _)).congrSupp
      (wholeAt_supp (Y := Y) t)

/-- The projection of the whole datum at a type is the whole projection. -/
theorem wholeAt_e (t : X.WT) : (wholeAt hY t).e = wordRd laws (X.projR t) := by
  change cutBy (X.incComp t.1 t.2.2.2).oW (Corner.und ((Vacua.rv hY).bQ ⟨t.1, t.2.1⟩ ⊗ₘ
    (Vacua.rv hY).bQ ⟨t.1, t.2.2.1⟩)) = _
  rw [Vacua.rv_bQ, Vacua.rv_bQ, cutBy_und (X.isCut_HH _ _) (Corner.rep_tensorHom (X.rep_cQ _ _) (X.rep_cQ _ _))
    (X.oW_incComp _ _), projR, wordRd_ocut_eq (X.z_central _ _) (obimod_otensor (X.obimod_Q _ _) (X.obimod_Q _ _)),
    wordRd_otensor laws (X.obimod_Q _ _) (X.obimod_Q _ _)]
  rfl

/-- The product of the whole datum at a type is the cut whole product. -/
theorem wholeAt_mul (t : X.WT) :
    (wholeAt hY t).mul = wordRd laws (ocut R (X.z t.1 t.2.2.2) (X.wmulR t.1 t.2.1 t.2.2.1)) := by
  change cutBy (X.incComp t.1 t.2.2.2).oW (Corner.und ((Vacua.rv hY).wholeBlock ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩).mul) = _
  rw [cutBy_und (X.isCut_tensor (X.isCut_HH _ _) (X.isCut_HH _ _)) (rep_wholeMul hY _ _ _) (X.oW_incComp _ _),
    wordRd_ocut_eq (X.z_central _ _) (X.obimod_wmulR _ _ _)]
  rfl

/-- The unit of the whole datum at a type is the cut whole unit. -/
theorem wholeAt_unit (t : X.WT) :
    (wholeAt hY t).unit = wordRd laws (ocut R (X.z t.1 t.2.2.2) (X.wunitR t.1 t.2.1 t.2.2.1)) := by
  change cutBy (X.incComp t.1 t.2.2.2).oW (Corner.und ((Vacua.rv hY).wholeBlock ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩).unit) = _
  rw [cutBy_und X.isCut_unit (rep_wholeUnit hY _ _ _) (X.oW_incComp _ _),
    wordRd_ocut_eq (X.z_central _ _) (X.obimod_wunitR _ _ _)]
  rfl

/-- The dimension of the whole datum at a type is the squared block size. -/
theorem wholeAt_dB (t : X.WT) : (wholeAt hY t).dB = ((X.b t.1 : ℕ) : ℝ) ^ 2 := by
  change (Y.vac t.1).dB * (Y.vac t.1).dB = _
  rw [Y.dB_eq, sq]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

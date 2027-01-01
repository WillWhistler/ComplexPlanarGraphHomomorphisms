module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftWords
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLifts
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants

/-!
# The whole lifts of realized vacua

Lemmas 15.16 and 15.17 (the whole lifted vacuum, its passages and crossings),
Lemma 15.17 (the whole algebra `A = T_a T_b^op` of an ordered pair of blocks with `T_a = X_a^op`;
the product on its orthonormal points has coefficient `1/√b`, so its unit at each point has coefficient `√b`),
Lemma 15.17 (the cut by an incidence).

For realized vacua at a component (`RecordVacua`), a whole type is a vacuum `v` with two blocks `i`, `j` and an
incidence `d`; its ambient word is the host of `v` written twice.

* The record maps of a whole type: the crossing of the blocks (`bcrossR`), the braided-opposite product of the first
  block (`mopR`), the product of the second (`mbR`), the twist (`twistR`), the whole product `wmulR` and unit
  `wunitR`, the passage of a block through a letter (`bpassR`) and of the whole type (`wpassR`, the block `j` first).
* `RecordVacua.wholeLifts`: the whole lifts with the range projection `ocut z (Q_i ⊗ Q_j)`, the product and unit
  scaled by `√b` and its inverse and cut by the incidence, the passages cut by the incidence, the crossing of two types
  the passage of the first through the ambient word of the second cut by the two range projections, loops `b` on the
  incidence cut by the supports of the two blocks (`z s_i s_j`) and the slot translates.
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

namespace RecordVacua

variable (X : RecordVacua laws)

/-- **The whole types**: a vacuum with two blocks and an incidence. -/
abbrev WT : Type := Σ v : X.V, X.ι v × X.ι v × X.Inc v

/-! ### The record maps of a whole type -/

/-- The crossing of the block `j` with the block `i` of a vacuum. -/
def bcrossR (v : X.V) (j i : X.ι v) : R.OMap (X.host v ++ X.host v) (X.host v ++ X.host v) :=
  ocomp laws (X.vcross v v) (otensor laws (X.Q v j) (X.Q v i))

/-- The braided-opposite product of a block: the product of the block after its self-crossing. -/
def mopR (v : X.V) (i : X.ι v) : R.OMap (X.host v ++ X.host v) (X.host v) :=
  ocomp laws (ocomp laws (X.Q v i) (X.mul v)) (ocomp laws (otensor laws (X.Q v i) (X.Q v i)) (X.vcross v v))

/-- The product of a block. -/
def mbR (v : X.V) (j : X.ι v) : R.OMap (X.host v ++ X.host v) (X.host v) :=
  ocomp laws (X.Q v j) (X.mul v)

/-- The middle factor of the twist: the crossing of the blocks beside the block cuts. -/
def twistMidR (v : X.V) (i j : X.ι v) :
    R.OMap (X.host v ++ (X.host v ++ X.host v)) (X.host v ++ (X.host v ++ X.host v)) :=
  ocomp laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (otensor laws (X.Q v i) (X.Q v j)) (X.Q v j)))
    (ocomp laws (otensor laws (X.bcrossR v j i) (X.Q v j))
      (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (X.Q v j) (otensor laws (X.Q v i) (X.Q v j)))))

/-- **The twist of two copies of a whole type**: the crossing of the block `j` of the first copy with the block `i`
of the second, beside the block cuts. -/
def twistR (v : X.V) (i j : X.ι v) :
    R.OMap ((X.host v ++ X.host v) ++ (X.host v ++ X.host v)) ((X.host v ++ X.host v) ++ (X.host v ++ X.host v)) :=
  ocomp laws (ocast R rfl (List.append_assoc _ _ _).symm
      (otensor laws (X.Q v i) (otensor laws (X.Q v i) (otensor laws (X.Q v j) (X.Q v j)))))
    (ocomp laws (otensor laws (X.Q v i) (X.twistMidR v i j))
      (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (otensor laws (X.Q v i) (X.Q v j)) (otensor laws (X.Q v i) (X.Q v j)))))

/-- **The whole product** (Lemma 15.17): the twist followed by the braided-opposite product of the first block and the
product of the second. -/
def wmulR (v : X.V) (i j : X.ι v) :
    R.OMap ((X.host v ++ X.host v) ++ (X.host v ++ X.host v)) (X.host v ++ X.host v) :=
  ocomp laws (otensor laws (X.mopR v i) (X.mbR v j)) (X.twistR v i j)

/-- **The whole unit**: the units of the two blocks. -/
def wunitR (v : X.V) (i j : X.ι v) : R.OMap [] (X.host v ++ X.host v) :=
  ocast R (List.nil_append []) rfl
    (otensor laws (ocomp laws (X.Q v i) (X.unit v)) (ocomp laws (X.Q v j) (X.unit v)))

/-- The passage of a block through a letter: the passage of the vacuum cut by the block on both sides. -/
def bpassR (v : X.V) (k : X.ι v) (c : Fin R.letters) : R.OMap (X.host v ++ [c]) ([c] ++ X.host v) :=
  ocomp laws (otensor laws (oid laws [c]) (X.Q v k)) (ocomp laws (X.pass v c) (otensor laws (X.Q v k) (oid laws [c])))

/-- **The passage of a whole type through a letter** (Lemma 15.16): the block `j` passes first, then the block
`i`. -/
def wpassR (v : X.V) (i j : X.ι v) (c : Fin R.letters) :
    R.OMap ((X.host v ++ X.host v) ++ [c]) ([c] ++ (X.host v ++ X.host v)) :=
  ocomp laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (X.bpassR v i c) (oid laws (X.host v))))
    (ocomp laws (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws (oid laws (X.host v)) (X.bpassR v j c)))
      (ocast R rfl (List.append_assoc _ _ _) (oid laws ((X.host v ++ X.host v) ++ [c]))))

/-! ### The bimodule property -/

/-- The right block crossing is a bimodule map. -/
theorem obimod_bcrossR (v : X.V) (j i : X.ι v) : R.OBimod laws (X.bcrossR v j i) :=
  obimod_ocomp (X.obimod_vcross v v) (obimod_otensor (X.obimod_Q v j) (X.obimod_Q v i))

/-- The right block multiplication operator is a bimodule map. -/
theorem obimod_mopR (v : X.V) (i : X.ι v) : R.OBimod laws (X.mopR v i) :=
  obimod_ocomp (obimod_ocomp (X.obimod_Q v i) (X.obimod_mul v))
    (obimod_ocomp (obimod_otensor (X.obimod_Q v i) (X.obimod_Q v i)) (X.obimod_vcross v v))

/-- The right block product is a bimodule map. -/
theorem obimod_mbR (v : X.V) (j : X.ι v) : R.OBimod laws (X.mbR v j) :=
  obimod_ocomp (X.obimod_Q v j) (X.obimod_mul v)

/-- The right middle twist is a bimodule map. -/
theorem obimod_twistMidR (v : X.V) (i j : X.ι v) : R.OBimod laws (X.twistMidR v i j) :=
  obimod_ocomp (obimod_ocast _ _ (obimod_otensor (obimod_otensor (X.obimod_Q v i) (X.obimod_Q v j))
      (X.obimod_Q v j)))
    (obimod_ocomp (obimod_otensor (X.obimod_bcrossR v j i) (X.obimod_Q v j))
      (obimod_ocast _ _ (obimod_otensor (X.obimod_Q v j) (obimod_otensor (X.obimod_Q v i) (X.obimod_Q v j)))))

/-- The right twist is a bimodule map. -/
theorem obimod_twistR (v : X.V) (i j : X.ι v) : R.OBimod laws (X.twistR v i j) :=
  obimod_ocomp (obimod_ocast _ _ (obimod_otensor (X.obimod_Q v i) (obimod_otensor (X.obimod_Q v i)
      (obimod_otensor (X.obimod_Q v j) (X.obimod_Q v j)))))
    (obimod_ocomp (obimod_otensor (X.obimod_Q v i) (X.obimod_twistMidR v i j))
      (obimod_ocast _ _ (obimod_otensor (obimod_otensor (X.obimod_Q v i) (X.obimod_Q v j))
        (obimod_otensor (X.obimod_Q v i) (X.obimod_Q v j)))))

/-- The right whole product is a bimodule map. -/
theorem obimod_wmulR (v : X.V) (i j : X.ι v) : R.OBimod laws (X.wmulR v i j) :=
  obimod_ocomp (obimod_otensor (X.obimod_mopR v i) (X.obimod_mbR v j)) (X.obimod_twistR v i j)

/-- The right whole unit is a bimodule map. -/
theorem obimod_wunitR (v : X.V) (i j : X.ι v) : R.OBimod laws (X.wunitR v i j) :=
  obimod_ocast _ _ (obimod_otensor (obimod_ocomp (X.obimod_Q v i) (X.obimod_unit v))
    (obimod_ocomp (X.obimod_Q v j) (X.obimod_unit v)))

/-- The right block passage is a bimodule map. -/
theorem obimod_bpassR (v : X.V) (k : X.ι v) (c : Fin R.letters) : R.OBimod laws (X.bpassR v k c) :=
  obimod_ocomp (obimod_otensor (obimod_oid laws [c]) (X.obimod_Q v k))
    (obimod_ocomp (X.obimod_pass v c) (obimod_otensor (X.obimod_Q v k) (obimod_oid laws [c])))

/-- The right whole passage is a bimodule map. -/
theorem obimod_wpassR (v : X.V) (i j : X.ι v) (c : Fin R.letters) : R.OBimod laws (X.wpassR v i j c) :=
  obimod_ocomp (obimod_ocast _ _ (obimod_otensor (X.obimod_bpassR v i c) (obimod_oid laws _)))
    (obimod_ocomp (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (X.obimod_bpassR v j c)))
      (obimod_ocast _ _ (obimod_oid laws _)))

/-! ### The whole lifts -/

/-- The range projection of a whole type. -/
def projR (t : X.WT) : R.OMap (X.host t.1 ++ X.host t.1) (X.host t.1 ++ X.host t.1) :=
  ocut R (X.z t.1 t.2.2.2) (otensor laws (X.Q t.1 t.2.1) (X.Q t.1 t.2.2.1))

/-- The passage of a whole type through a letter, cut by its incidence. -/
def passR (t : X.WT) (c : Fin R.letters) :
    R.OMap ((X.host t.1 ++ X.host t.1) ++ [c]) ([c] ++ (X.host t.1 ++ X.host t.1)) :=
  ocut R (X.z t.1 t.2.2.2) (X.wpassR t.1 t.2.1 t.2.2.1 c)

/-- **The whole lifts of realized vacua** (Section 15): the crossing of two types is the passage
of the first through the ambient word of the second, cut by the two range projections. -/
abbrev wholeLifts : R.WholeLifts laws where
  T := X.WT
  word t := X.host t.1 ++ X.host t.1
  proj := X.projR
  mul t := ocut R (X.z t.1 t.2.2.2) (X.sqrtb t.1 • X.wmulR t.1 t.2.1 t.2.2.1)
  unit t := ocut R (X.z t.1 t.2.2.2) ((X.sqrtb t.1)⁻¹ • X.wunitR t.1 t.2.1 t.2.2.1)
  dim t := X.b t.1
  inc t := R.prod (X.z t.1 t.2.2.2) (R.prod (X.s t.1 t.2.1) (X.s t.1 t.2.2.1))
  pass := X.passR
  cross t t' := ocomp laws (otensor laws (X.projR t') (X.projR t))
    (ocomp laws (letterCable laws (X.projR t) (X.passR t) (X.host t'.1 ++ X.host t'.1))
      (otensor laws (X.projR t) (X.projR t')))
  slot g t := ⟨X.slotV g t.1, X.slotι g _ t.2.1, X.slotι g _ t.2.2.1, X.slotInc g _ t.2.2.2⟩
  slotGroup := X.slotGroup

/-- The inclusion of a type is the product of its central element and its two block idempotents. -/
theorem wholeLifts_inc (t : X.WT) :
    X.wholeLifts.inc t = R.prod (X.z t.1 t.2.2.2) (R.prod (X.s t.1 t.2.1) (X.s t.1 t.2.2.1)) := rfl

/-- **The incidence of a whole type is central.** -/
theorem isCentral_inc (t : X.WT) : R.IsCentral (X.wholeLifts.inc t) :=
  R.isCentral_prod laws (X.z_central t.1 t.2.2.2)
    (R.isCentral_prod laws (X.s_central t.1 t.2.1) (X.s_central t.1 t.2.2.1))

/-- **The passage of a whole type through a word is the record cable of its passages.** -/
theorem passPhys_eq (t : X.WT) : ∀ x : List (Fin R.letters),
    X.wholeLifts.passPhys t x = letterCable laws (X.projR t) (X.passR t) x
  | [] => rfl
  | c :: x => by
    simp only [WholeLifts.passPhys, letterCable]
    rw [passPhys_eq t x]

/-- **The crossing of two whole types is the compressed passage** (the law `cross_eq`). -/
theorem wholeLifts_cross (t t' : X.WT) :
    X.wholeLifts.cross t t' = ocomp laws (otensor laws (X.wholeLifts.proj t') (X.wholeLifts.proj t))
      (ocomp laws (X.wholeLifts.passPhys t (X.wholeLifts.word t'))
        (otensor laws (X.wholeLifts.proj t) (X.wholeLifts.proj t'))) := by
  rw [passPhys_eq]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

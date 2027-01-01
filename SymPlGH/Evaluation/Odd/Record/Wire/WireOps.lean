module

public import SymPlGH.Evaluation.Odd.Record.PhysicalActionMulStep

/-!
# Moving inputs carried along an interval

Lemma 15.24 (the three neutral inputs are carried along
the word to their actions, the remaining inputs passing the earlier letters by their supplied passages, so that at
most three moving factors are needed; each entry is computed down the tree, a moving neutral input passing
every ordinary letter by a fixed map and meeting its action at its letter, and every interval cut keeps its two
end indices and those of the at most two other moving inputs).

The moving inputs are wires of letter algebras: a word `W` of pieces, read on its juxtaposed physical word
`jflat W`. For an interval `I` of the word, wires `W₁` entering at its left end and wires `W₂` leaving at its
right end, the action of a map `z : H_{W₁} → H_I H_{W₂}` on the interval is the opened map
`wireOp W₁ I W₂ z : H_{W₁} T_I → T_I H_{W₂}`: the image of `z` on `H_I` acts on `T_I`, the dual letter of every
piece of `I` passing the later letter algebras, the leaving wires among them, by the adjoint passages and capping
its input letter (`bendW`).

* `bendW I W₂ : H_I H_{W₂} T_I → T_I H_{W₂}`: the bend of `H_I` against `T_I`, the wires `W₂` passed by the dual
  letters of `I`; for `W₂ = []` it is the bend `V.bend I` (`bendW_nil_right`).
* `wireOp W₁ I W₂ z := bendW I W₂ ∘ (z ⊗ 1_{T_I})`; the action of a state `y` of `H_U` is `wireOp [] U [] y`
  (`act_heq_wireOp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The bend of `H_I` against `T_I` with leaving wires `W₂`** (Section 15): `H_I H_{W₂} T_I → T_I H_{W₂}`;
the dual letter of the first piece of `I` passes the rest of `H_I` and the wires by the adjoint passages and caps
its input letter (`capBack`), then the rest of `I` is bent. -/
def bendW : ∀ (I W₂ : List (Fin V.pieces)),
    R.OMap ((R.jflat V.base I ++ R.jflat V.base W₂) ++ I.map V.base) (I.map V.base ++ R.jflat V.base W₂)
  | [], W₂ => ocast R (by simp [jflat_nil]) (by simp) (oid laws (R.jflat V.base W₂))
  | a :: I, W₂ =>
      ocast R (by simp [jflat_cons, jflat_append]) (by simp)
        (ocomp laws (otensor laws (oid laws [V.base a]) (bendW I W₂))
          (otensor laws (oid laws [V.base a])
            (ocast R (v' := (R.jflat V.base I ++ R.jflat V.base W₂) ++ I.map V.base) rfl (by simp [jflat_append])
              (otensor laws (V.capBack a (I ++ W₂)) (oid laws (I.map V.base))))))

/-- **The action on an interval with moving inputs** (Section 15): for wires `W₁` entering at the left end
of the interval `I` and wires `W₂` leaving at its right end, `z : H_{W₁} → H_I H_{W₂}` acts as
`bendW I W₂ ∘ (z ⊗ 1_{T_I}) : H_{W₁} T_I → T_I H_{W₂}`. -/
def wireOp (W₁ I W₂ : List (Fin V.pieces)) (z : R.OMap (R.jflat V.base W₁) (R.jflat V.base (I ++ W₂))) :
    R.OMap (R.jflat V.base W₁ ++ I.map V.base) (I.map V.base ++ R.jflat V.base W₂) :=
  ocomp laws (V.bendW I W₂)
    (ocast R rfl (by simp [jflat_append]) (otensor laws z (oid laws (I.map V.base))))

/-- The wire bend is a bimodule map. -/
theorem obimod_bendW : ∀ I W₂ : List (Fin V.pieces), R.OBimod laws (V.bendW I W₂)
  | [], _ => obimod_ocast _ _ (obimod_oid laws _)
  | a :: I, W₂ => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_bendW I W₂))
      (obimod_otensor (obimod_oid laws _) (obimod_ocast _ _ (obimod_otensor (V.obimod_capBack a _)
        (obimod_oid laws _)))))

/-- The wire operation on a bimodule map is a bimodule map. -/
theorem obimod_wireOp (W₁ I W₂ : List (Fin V.pieces)) {z : R.OMap (R.jflat V.base W₁) (R.jflat V.base (I ++ W₂))}
    (hz : R.OBimod laws z) : R.OBimod laws (V.wireOp W₁ I W₂ z) :=
  obimod_ocomp (V.obimod_bendW I W₂) (obimod_ocast _ _ (obimod_otensor hz (obimod_oid laws _)))

/-- The cap backs of equal words are heterogeneously equal. -/
theorem heq_capBack (a : Fin V.pieces) {U U' : List (Fin V.pieces)} (h : U = U') :
    HEq (V.capBack a U) (V.capBack a U') := by
  subst h
  rfl

/-- The wire bends of equal words are heterogeneously equal. -/
theorem heq_bendW {I I' W W' : List (Fin V.pieces)} (hI : I = I') (hW : W = W') :
    HEq (V.bendW I W) (V.bendW I' W') := by
  subst hI hW
  rfl

/-- **Without leaving wires `bendW` is the bend** of `H_I` against `T_I`. -/
theorem bendW_nil_right : ∀ I : List (Fin V.pieces), HEq (V.bendW I []) (V.bend I)
  | [] => by
    refine HEq.trans ?_ (V.bend_nil).symm
    exact heq_ocast _ _ _
  | a :: I => by
    refine HEq.trans ?_ (V.bend_cons a I).symm
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp (by simp [jflat_nil, jflat_append]) (by simp [jflat_nil, jflat_append]) (by simp [jflat_nil, jflat_append])
      (heq_otensor rfl rfl (by simp [jflat_nil, jflat_append]) (by simp [jflat_nil, jflat_append]) HEq.rfl (bendW_nil_right I)) ?_
    refine heq_otensor rfl rfl (by simp [jflat_nil, jflat_append]) (by simp [jflat_nil, jflat_append]) HEq.rfl ?_
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    exact heq_otensor (by simp [jflat_nil, jflat_append]) (by simp [jflat_nil, jflat_append]) rfl rfl
      (V.heq_capBack a (List.append_nil I)) HEq.rfl

/-- **The action of a state is its action on the whole word without moving inputs** (Section 15):
`act U y = wireOp [] U [] y`. -/
theorem act_heq_wireOp (U : List (Fin V.pieces)) (y : R.OMap [] (R.jflat V.base U)) (hy : R.OBimod laws y) :
    HEq (RecordDatum.act laws V.pass U y)
      (V.wireOp [] U [] (ocast R rfl (by simp [jflat_nil, jflat_append]) y)) := by
  refine (V.act_heq_bend U y hy).trans ?_
  unfold wireOp
  refine heq_ocomp (by simp [jflat_nil, jflat_append]) (by simp [jflat_nil, jflat_append]) (by simp [jflat_nil, jflat_append]) (V.bendW_nil_right U).symm ?_
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  exact heq_otensor rfl (by simp [jflat_nil, jflat_append]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record

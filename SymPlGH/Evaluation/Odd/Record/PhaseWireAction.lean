module

public import SymPlGH.Evaluation.Odd.Record.PhaseAction
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.VerificationPieces
public import SymPlGH.Evaluation.Odd.Record.ProjWord
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful

/-!
# The opened action of moving wires

Lemma 15.24 (physically the three neutral inputs are carried along the word to their actions, the remaining
inputs passing the earlier letters by their supplied passages: a moving neutral input passes every ordinary letter by
a fixed map and meets its action at its letter, keeping at every interval cut its two end indices and those of the at
most two other moving inputs; for a physical test the three inputs run along the interval by the specified passages
and act at their destinations; the restricted passage of a moving word and its passage coefficients), Lemma 15.17.

* `PhaseWire A`: over the neutral side `A`, the action of a map `z : H_{W₁} → H_I H_{W₂}` on an interval `I`, the
  wires `W₁` entering at its left end and the wires `W₂` leaving at its right end:
  `wact W₁ I W₂ z : H_{W₁} T_I → T_I H_{W₂}`.
* `PhaseWire.Laws`: without wires it is the action of the states; it carries bimodule maps to bimodule maps; on the
  empty interval it is the map itself.
* `PhaseWire.CutLaws F`: in a family of members, on `I₁ I₂` the action of `(1_{H_{I₁}} ⊗ τ g) z₁` is the action of
  `z₁` on `I₁` followed by the action of `g` on `I₂`, for a map `g` at the member reached at the right end of `I₁`
  and its transport `τ g` along `I₁`, both sides cut by the member at the left end (Lemma 15.17: the transport of the
  supports through the pieces).
* `PhaseWire.rpass`: the restricted passage of the moving word `μ` past the receiving word `ν`, the action on `ν` of
  the unit state of `ν` beside the neutral projection of `μ`, the wires `μ` entering and leaving.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The opened action of moving wires** (Section 15): for wires `W₁` entering at the left end
of an interval `I` and wires `W₂` leaving at its right end, a map `z : H_{W₁} → H_I H_{W₂}` acts as
`wact W₁ I W₂ z : H_{W₁} T_I → T_I H_{W₂}`. -/
structure PhaseWire {S : VerShared R laws} (A : PhaseAction S) where
  wact : ∀ W₁ I W₂ : List (Fin S.pieces),
    R.OMap (A.nw W₁) (A.nw (I ++ W₂)) →ₗ[L.K] R.OMap (A.nw W₁ ++ I.map S.base) (I.map S.base ++ A.nw W₂)

namespace PhaseWire

variable {S : VerShared R laws} {A : PhaseAction S}

variable (A) in
/-- `1_{H_{I₁}} ⊗ z` as a map `H_{I₁ W} → H_{I₁ W'}`. -/
def idTensor (I₁ : List (Fin S.pieces)) {W W' : List (Fin S.pieces)} (z : R.OMap (A.nw W) (A.nw W')) :
    R.OMap (A.nw (I₁ ++ W)) (A.nw (I₁ ++ W')) :=
  ocast R (A.nw_append I₁ W).symm (A.nw_append I₁ W').symm (otensor laws (oid laws (A.nw I₁)) z)

/-- The neutral word of the empty word followed by the letters of `U` is the letters of `U`. -/
theorem nw_nil_append_map (U : List (Fin S.pieces)) : A.nw [] ++ U.map S.base = U.map S.base := by
  rw [A.nw_nil, List.nil_append]

/-- The letters of `U` are the letters of `U` followed by the neutral word of the empty word. -/
theorem map_append_nw_nil (U : List (Fin S.pieces)) : U.map S.base = U.map S.base ++ A.nw [] := by
  rw [A.nw_nil, List.append_nil]

variable (Wa : PhaseWire A)

/-- **The laws of the opened action** (Section 15): without wires it is the action of the states of the word;
it carries bimodule maps to bimodule maps and commutes with central cuts; on the empty interval a bimodule map acts as
itself; a bimodule map of the entering wires is applied before them; and the unit states are bimodule maps. -/
structure Laws : Prop where
  wact_act : ∀ (U : List (Fin S.pieces)) (y : R.OMap (A.nw []) (A.nw U)), R.OBimod laws y →
    Wa.wact [] U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) y) =
      ocast R (nw_nil_append_map U).symm (map_append_nw_nil U) (A.act U y)
  obimod_wact : ∀ (W₁ I W₂ : List (Fin S.pieces)) (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))),
    R.OBimod laws z → R.OBimod laws (Wa.wact W₁ I W₂ z)
  wact_ocut : ∀ (W₁ I W₂ : List (Fin S.pieces)) {c : R.Reg → L.K}, R.IsCentral c →
    ∀ z : R.OMap (A.nw W₁) (A.nw (I ++ W₂)), Wa.wact W₁ I W₂ (ocut R c z) = ocut R c (Wa.wact W₁ I W₂ z)
  wact_nil : ∀ (W₁ W₂ : List (Fin S.pieces)) (z : R.OMap (A.nw W₁) (A.nw ([] ++ W₂))),
    R.OBimod laws z → Wa.wact W₁ [] W₂ z = ocast R (by simp) (by simp) z
  wact_comp : ∀ (W₀ W₁ I W₂ : List (Fin S.pieces)) (h : R.OMap (A.nw W₀) (A.nw W₁))
    (z : R.OMap (A.nw W₁) (A.nw (I ++ W₂))), R.OBimod laws h →
      Wa.wact W₀ I W₂ (ocomp laws z h) = ocomp laws (Wa.wact W₁ I W₂ z) (otensor laws h (oid laws (I.map S.base)))
  obimod_unitState : ∀ U : List (Fin S.pieces), R.OBimod laws (A.unitState U)

/-- **The cut law of the opened action in a family of members** (Section 15): along a word `I₁`
reaching `j` from `i`, for a bimodule map `z₁ : H_{W₁} → H_{I₁} H_W` and an actual map `g : H_W → H_{I₂} H_{W₂}` at
`j`, the action on `I₁ I₂` of `(1_{H_{I₁}} ⊗ τ g) z₁` is the action of `z₁` on `I₁`, the wires `W` leaving, followed
by the action of `g` on `I₂`, both cut by the member `i`. -/
structure CutLaws (F : PhaseFamily A) : Prop where
  wact_append : ∀ (i : F.ι) (I₁ : List (Fin S.pieces)) (j : F.ι), F.trm i I₁ = some j →
    ∀ (W₁ W I₂ W₂ : List (Fin S.pieces)) (z₁ : R.OMap (A.nw W₁) (A.nw (I₁ ++ W)))
      (g : R.OMap (A.nw W) (A.nw (I₂ ++ W₂))), R.OBimod laws z₁ → g ∈ (F.F j).actual W (I₂ ++ W₂) →
      ocut R (F.F i).comp (Wa.wact W₁ (I₁ ++ I₂) W₂
          (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
            (ocomp laws (idTensor A I₁ (F.tau I₁ W (I₂ ++ W₂) g)) z₁))) =
        ocut R (F.F i).comp (ocast R (by simp) (by simp)
          (ocomp laws (otensor laws (oid laws (I₁.map S.base)) (Wa.wact W I₂ W₂ g))
            (ocast R rfl (List.append_assoc _ _ _) (otensor laws (Wa.wact W₁ I₁ W z₁) (oid laws (I₂.map S.base))))))

variable (A) in
/-- **The unit of `ν` beside the moving word `μ`**: `H_μ → H_ν H_μ`, `y ↦ u_ν ⊗ y`, the unit state of `ν` beside the
neutral projection of `μ`. -/
def unitLeft (ν μ : List (Fin S.pieces)) : R.OMap (A.nw μ) (A.nw (ν ++ μ)) :=
  ocast R (by rw [A.nw_nil]; rfl) (A.nw_append ν μ).symm (otensor laws (A.unitState ν) (A.projWord μ))

/-- **The restricted passage** of the moving word `μ` past the receiving word `ν` (Lemma 15.24):
`H_μ T_ν → T_ν H_μ`, the action on `ν` of the unit of `ν` beside the moving word, the wires `μ` entering and leaving. -/
def rpass (ν μ : List (Fin S.pieces)) : R.OMap (A.nw μ ++ ν.map S.base) (ν.map S.base ++ A.nw μ) :=
  Wa.wact μ ν μ (unitLeft A ν μ)

/-! ## Words up to equality -/

/-- The cut respects heterogeneous equality along equalities of words. -/
theorem heq_ocut_of {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (c : R.Reg → L.K)
    {f : R.OMap u v} {f' : R.OMap u' v'} (hf : HEq f f') : HEq (ocut R c f) (ocut R c f') := by
  subst hu hv
  cases eq_of_heq hf
  rfl

/-- The identity of a word equal to the empty word is a left unit of a left-linear map. -/
theorem heq_otensor_oid_left {w u v : List (Fin R.letters)} (hw : w = []) (f : R.OMap u v) (hf : R.LeftLinear f) :
    HEq (otensor laws (oid laws w) f) f := by
  subst hw
  rw [oid_nil_otensor laws f hf]

/-! ## The unit beside the moving word -/

/-- **An actual map is fixed by the neutral projections on both sides.** -/
theorem projWord_comp_actual (hA : A.Laws) {C : PhaseComp A} {U W : List (Fin S.pieces)}
    {f : R.OMap (A.nw U) (A.nw W)} (hf : f ∈ C.actual U W) :
    ocomp laws (A.projWord W) f = f ∧ ocomp laws f (A.projWord U) = f := by
  have hP := C.actual_proj U W f hf
  constructor
  · conv_lhs => rw [← hP]
    rw [ocomp_assoc, hA.projWord_idem, hP]
  · conv_lhs => rw [← hP]
    rw [← ocomp_assoc, ← ocomp_assoc, hA.projWord_idem, hP]

/-- **An actual map of the moving word passes the unit beside it**: `(u_ν ⊗ P_W) f = (1_ν ⊗ f)(u_ν ⊗ P_U)`, both
being `u_ν ⊗ f`. -/
theorem unitLeft_comp (hA : A.Laws) {ν : List (Fin S.pieces)} (hu : R.OBimod laws (A.unitState ν))
    {C : PhaseComp A} {U W : List (Fin S.pieces)} {f : R.OMap (A.nw U) (A.nw W)} (hf : f ∈ C.actual U W) :
    ocomp laws (unitLeft A ν W) f = ocomp laws (idTensor A ν f) (unitLeft A ν U) := by
  have hfb := C.actual_bimodule f hf
  obtain ⟨hPf, hfP⟩ := projWord_comp_actual hA hf
  have hn : A.nw U = A.nw [] ++ A.nw U := by rw [A.nw_nil]; rfl
  have hn' : A.nw W = A.nw [] ++ A.nw W := by rw [A.nw_nil]; rfl
  have hL : HEq (ocomp laws (unitLeft A ν W) f) (otensor laws (A.unitState ν) f) := by
    have h1 : HEq (ocomp laws (unitLeft A ν W) f)
        (ocomp laws (otensor laws (A.unitState ν) (A.projWord W)) (otensor laws (oid laws (A.nw [])) f)) :=
      heq_ocomp hn hn' (A.nw_append ν W) (heq_ocast _ _ _)
        (heq_otensor_oid_left A.nw_nil f hfb.1).symm
    refine h1.trans (heq_of_eq ?_)
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (hA.obimod_projWord W), ocomp_oid_right, hPf]
  have hR : HEq (ocomp laws (idTensor A ν f) (unitLeft A ν U)) (otensor laws (A.unitState ν) f) := by
    have h1 : HEq (ocomp laws (idTensor A ν f) (unitLeft A ν U))
        (ocomp laws (otensor laws (oid laws (A.nw ν)) f) (otensor laws (A.unitState ν) (A.projWord U))) :=
      heq_ocomp hn (A.nw_append ν U) (A.nw_append ν W) (heq_ocast _ _ _) (heq_ocast _ _ _)
    refine h1.trans (heq_of_eq ?_)
    rw [otensor_ocomp_obimod laws _ _ _ _ hu hfb, ocomp_oid_left laws _ hu.1, hfP]
  exact eq_of_heq (hL.trans hR.symm)

/-! ## The restricted passage of a transported map -/

/-! ## The gap law from the cut law -/

/-- The phase family's transport respects heterogeneous equality along equalities of words. -/
theorem heq_tau (F : PhaseFamily A) (Lw : List (Fin S.pieces)) {U U' V V' : List (Fin S.pieces)} (hU : U = U')
    (hV : V = V') {f : R.OMap (A.nw U) (A.nw V)} {f' : R.OMap (A.nw U') (A.nw V')} (hf : HEq f f') :
    HEq (F.tau Lw U V f) (F.tau Lw U' V' f') := by
  subst hU hV
  cases eq_of_heq hf
  rfl

/-- Actual maps stay actual after transporting the target along an equality of words. -/
theorem mem_actual_cast (C : PhaseComp A) {U V V' : List (Fin S.pieces)} (h : V = V')
    {f : R.OMap (A.nw U) (A.nw V)} (hf : f ∈ C.actual U V) : ocast R rfl (congrArg A.nw h) f ∈ C.actual U V' := by
  subst h
  exact hf

/-- The passage of the neutral word of the empty word passes every left multiplication. -/
theorem passes_nw_nil (z : R.Reg → L.K) : Passes (R.leftMul z) (wordPassage (R.refPassage laws) (A.nw [])) := by
  rw [A.nw_nil]
  exact passes_trivial _

/-- Composition with zero on the left is zero. -/
alias ocomp_zero_left' := SymPlGH.Evaluation.Odd.Record.RecordDatum.ocomp_zero_left

/-- The readers of a word are a bimodule map, those of the pieces being bimodule maps. -/
theorem obimod_readerWord_of (hA : A.Laws) : ∀ U : List (Fin S.pieces), R.OBimod laws (readerWord laws S.reader U)
  | [] => obimod_oid laws []
  | a :: U => obimod_otensor (hA.obimod_reader a) (obimod_readerWord_of hA U)

variable (A) in
/-- **The unit state of a word cut by a member.** -/
def cutUnit (C : PhaseComp A) (U : List (Fin S.pieces)) : R.OMap (A.nw []) (A.nw U) :=
  ocut R C.comp (A.unitState U)

end PhaseWire

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Even.Direct.Even.EvenFrameParts
public import SymPlGH.Evaluation.Odd.Record.FrameStateAct

/-!
# The actual elements of the code placement and the root state

Lemma 14.24 (the regular projection is imposed once at the exterior, as in Lemma 13.28, and at a fixed boundary once in
its root reading), Theorem 13.16 and Section 15.

At a placement of the codes on the words of a palette with isometric charts (`codeWord`, `codeChart`), the actual
elements of the regular range are the compressions of the frame states that are members of the bank of the frame cable
(`frameStateAct`). With the identities, units, COPY products and crossings of the codes as members, the finite type of
the palette and algebraic charts, they are actual elements of the regular range (`frameActuals`).

When the actual elements of the even datum are those of the codes of a placement of its member frame
(`EvenDatumCore.actuals = frameActuals …`), the root of the datum, a minimal nonzero available projection, is the
compression of a member frame state (`EvenDatumCore.exists_rootState`): the root inputs of `EvenDatumCore.frameParts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Even.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)

section Actuals

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (codeWord : σ → SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin qP ⊕ Fin qP) (F.X s) ℂ)

/-- **The actual elements of a code placement** (for Lemma 14.32): the compressions of the member frame states of
the frame cable. -/
def frameActuals (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ Rp.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (shores (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s))) (currents (codeWord s))
      (orderedProductChart (codeChart s) (codeChart s)) (codeChart s))
    (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    (unit : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank
      (shores (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp))) (shores (codeWord s))
      (currents (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp))) (currents (codeWord s))
      (emptyChart qP) (codeChart s))
    (hfin : (ResidueBoundaryGadget.rays Rp (operatorContour
      (shores (.empty : SymPlGH.Decision.Spaces.Word (SymPlGH.Evaluation.Odd.Typed.Letter Rp)))
      (shores (frameCableWord fun i => codeWord (sort i))))).Finite)
    (algChart : ∀ s z x, IsAlgebraic ℚ (codeChart s z x)) (algι : ∀ t r, IsAlgebraic ℚ (R.ι t r)) :
    RangeActuals R where
  act := frameStateAct sort R codeWord codeChart
  act_unit := frameStateAct_unit sort R codeWord codeChart unit
  act_prod := frameStateAct_prod sort R codeWord codeChart iso wire mul cross
  act_smul := frameStateAct_smul sort R codeWord codeChart
  act_finite := frameStateAct_finite sort R codeWord codeChart iso hfin
  act_algebraic := frameStateAct_algebraic sort R codeWord codeChart iso algChart algι

end Actuals

section Root

variable {L : ExactFieldPresentation} (D : RecordDatum L) (F : CodeFamily D.sorts) {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {k : ℕ} (R : F.SlotResolution sort k) {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (S : SlotPlacementData D F (Rp := Rp)) (A : RangeActuals R)

/-- **The actual elements are those of the codes of the placement**: the compressions of the member frame states of
its frame cable. -/
def ActualsOfPlacement : Prop :=
  ∀ z, A.act z ↔ frameStateAct sort R S.codeWord S.codeChart z

variable {D F sort R S A}

/-- An actual element is the compression of a member frame state at the placement. -/
theorem exists_stateMem_of_act (hA : ActualsOfPlacement D F sort R S A) {h : Fin k → ℂ} (hh : A.act h) :
    ∃ w₀ : F.Tup sort → ℂ, R.ιᴴ *ᵥ w₀ = h ∧ RootStateMem D F sort S w₀ := by
  obtain ⟨w₀, hw₀, hr⟩ := (hA h).mp hh
  exact ⟨w₀, hr.symm, S.bankMem_slotStateCol sort hw₀⟩

end Root

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- **The root of the datum is the compression of a member frame state** (Section 15): when the actual elements of the
datum are those of the codes of a placement of its member frame, the root, a nonzero available projection, is actual. -/
theorem exists_rootState (S : SlotPlacementData (C.datum f conj) C.family (Rp := Rp))
    (hact : ActualsOfPlacement (C.datum f conj) C.family C.sort C.resolution S C.actuals) :
    ∃ w₀ : C.family.Tup C.sort → ℂ, C.resolution.ιᴴ *ᵥ w₀ = C.root ∧
      RootStateMem (C.datum f conj) C.family C.sort S w₀ := by
  obtain ⟨⟨_, _, h0act⟩, hne, _⟩ := C.root_available
  exact exists_stateMem_of_act hact (h0act.resolve_left hne)

end EvenDatumCore

end SymPlGH.Record.Direct

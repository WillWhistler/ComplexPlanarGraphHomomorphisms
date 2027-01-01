module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacua
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.MiddleCut
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.ComponentTransport
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

/-!
# The trivial record vacuum

Lemmas 15.16 and 15.17 (realized vacua and their whole lifts).

Over any record datum with its laws the whole reference is a component (`unitComponent`), and one vacuum on the empty
word, with its projection, product, unit, block cut and passages the identities and one incidence the unit, is a family
of realized vacua at it (`trivialRecordVacua`). The cable of its passages through a word is the identity
(`letterCable_oid`), so the cup and cap squares hold (`trivialRecordVacua_cupCap`), and every bimodule map of a letter
passes its passages, so every bimodule reader passes it (`trivialRecordVacua_readers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### The whole reference as a component -/

include laws in
theorem star_unit_eq : R.star R.unit = R.unit := by
  have h := adj_leftMul' laws R.unit
  rw [leftMul_unit laws, R.adj_one] at h
  have h2 := leftMul_mulVec_unit laws (R.star R.unit)
  rw [← h, Matrix.one_mulVec] at h2
  exact h2.symm

theorem unit_letter (c : Fin R.letters) :
    ocut R R.unit (oid laws [c]) = rcut laws R.unit (oid laws [c]) := by
  rw [ocut_unit laws, rcut_unit_left (obimod_oid laws [c]).1]

/-- **The whole reference as a component.** -/
def unitComponent : WordComponent laws where
  o := R.unit
  central := R.isCentral_unit laws
  star_eq := star_unit_eq laws
  idem := R.prod_unit_left' laws R.unit
  letter := unit_letter laws

/-! ### The trivial record vacuum -/

/-- **The trivial record vacuum**: one vacuum on the empty word, its projection, product, unit and block cut the
identity of the empty word, its passages the identities of the letters, the support of its block and its one
incidence the unit, block dimension one. -/
@[reducible] def trivialRecordVacua : RecordVacua laws where
  toWordComponent := unitComponent laws
  V := Unit
  host _ := []
  e _ := oid laws []
  mul _ := oid laws []
  unit _ := oid laws []
  pass _ c := oid laws [c]
  ι _ := Unit
  Q _ _ := oid laws []
  s _ _ := R.unit
  Inc _ := Unit
  z _ _ := R.unit
  b _ := 1
  sqrtb _ := 1
  slotV _ v := v
  slotι _ _ i := i
  slotInc _ _ d := d
  slotGroup := ⊤
  obimod_e _ := obimod_oid laws []
  obimod_mul _ := obimod_oid laws []
  obimod_unit _ := obimod_oid laws []
  obimod_pass _ c := obimod_oid laws [c]
  obimod_Q _ _ := obimod_oid laws []
  cut_e _ := ocut_unit laws _
  cut_mul _ := ocut_unit laws _
  cut_unit _ := ocut_unit laws _
  cut_pass _ _ := ocut_unit laws _
  cut_Q _ _ := ocut_unit laws _
  z_central _ _ := R.isCentral_unit laws
  z_star _ _ := star_unit_eq laws
  z_idem _ _ := R.prod_unit_left' laws R.unit
  z_letter _ _ c := unit_letter laws c
  z_le _ _ := R.prod_unit_left' laws R.unit
  s_central _ _ := R.isCentral_unit laws
  s_star _ _ := star_unit_eq laws
  s_idem _ _ := R.prod_unit_left' laws R.unit
  s_letter _ _ c := unit_letter laws c
  s_le _ _ := R.prod_unit_left' laws R.unit
  Q_s _ _ := ocut_unit laws _
  sqrtb_spec _ := by simp
  slot_host _ _ := rfl
  slot_Q g _ _ _ := by
    rw [otwist_oid laws g []]
    rfl
  slot_s g _ _ _ := laws.slotAction_unit g
  slot_z g _ _ _ := laws.slotAction_unit g
  slot_surj _ _ v i j d := ⟨v, i, j, d, rfl⟩

namespace RecordVacua

local notation "TV" => trivialRecordVacua laws

variable {p : ℕ} {base : Fin p → Fin R.letters}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Decision.Even.Open.StateVac
public import SymPlGH.Decision.Even.Open.PlaneCert
public import SymPlGH.Decision.Even.Open.PlaneZero

/-!
# The vacua of the banks are plane at a certificate

Section 42 (the other elementary old maps are the old cups and caps, vacua, current products and transports;
these maps are tested for allowedness, and all elementary and initial old maps and the other decomposition
comparisons are required to belong after encoding, which is called allowed
membership). At a passing certificate the vacuum
of every current of the bank roles is in the region maps (`VacPlane`). With remainders, the vacuum slot of the
current is a listed generator from the empty word (`OGLaws.vac`), and its reading is a generated state
(`vacPlane_cert`). Without remainders every dimension is zero, so a one-letter word carries no assignment
(`vacPlane_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert (evenAug)

variable {c : SheetCode} {cc : Option CycCode} {s : Bal.Shape} {A : ℕ → FM} {L : List ℝ}

/-- **The vacua are plane at a passing certificate with remainders**: the vacuum slot of every current of the bank
roles is a listed generator from the empty word (`OGLaws.vac`), read as a generated state on the letter of the
current. -/
theorem vacPlane_cert (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    VacPlane (certBank (Cert.bankRolesOf s)) (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A))
      (planeOf hv hlits hex ha hD hl hs hok hpos) := by
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hPc := Cert.pcLaws_of_moreP (Cert.evenValid_moreP_of_moreG hvG) hlits hex
  have hlt : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → (Cert.pRolesOf s).rem a < s.nrem :=
    fun a ha' => (hPc.rem a.1 ha' a.2).1
  have hnd := (Cert.complLaws_of_moreQ hv hlits hex).curLetters
  rintro sh M ⟨m, hm, -, rfl⟩
  rw [planeOf_mem]
  refine RGenMap.genState_iff.mpr (RGenMap.congr (rGenMap_of_catGens (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos)
    (fun a ha' => certRemF_val (hlt a ha')) hlt (fun a ha' => (hPc.rem a.1 ha' a.2).2) hD hl
    (Shape.slotModel_trivFlat ha hs hok.nsym) hok.nsym hok.kdim (X := []) (Y := Cert.curWord m)
    ((Cert.ogLaws_of_moreG hvG hlits hex).vac m hm)) fun y x hy hx => ?_)
  obtain rfl := valid_nil hx
  obtain ⟨a, rfl, -⟩ := valid_single hy
  show (evenAug s (Cert.layOf s)).mat A m.2.2.1 (Cert.flatOf (Cert.dimsOf (Cert.rolesOf s).dim [m.2.1]) [a])
      (Cert.flatOf (Cert.dimsOf (Cert.rolesOf s).dim []) []) =
    certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A) m.2.1 a
  rw [flatOf_nil, flatOf_single, certVac_of_mem hnd _ hm a]

/-- **The vacua are plane at a passing certificate without remainders**: every dimension is zero, so a one-letter
word carries no assignment. -/
theorem vacPlane_zero (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (h0 : s.nrem = 0) :
    VacPlane (certBank (Cert.bankRolesOf s)) (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A))
      (planeZero hv hlits hex ha hs hok h0) := by
  intro _ M _ l hl
  exact absurd (valid_zero (dim_zero_of_nrem hv hlits hex h0) hl).1 (List.cons_ne_nil M [])

end SymPlGH.Decision.Even.Open

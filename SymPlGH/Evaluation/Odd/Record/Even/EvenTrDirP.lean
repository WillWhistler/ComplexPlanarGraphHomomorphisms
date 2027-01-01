module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrBlockP
public import SymPlGH.Evaluation.Odd.Record.StripDirections

/-!
# The label of the directions of the bent transports as a program

Lemma 14.36 (the direction fibres at `γ` are the fibres of the label `z ↦` the representative of `x_(v,γ)(z)`,
computed at a complete assignment by the fixed banks), Lemma 14.37 (the bent transport evaluated from the inside out).

At a transport node the walk computes the probe entry of the bent transport at a column: the stored value of the nest of
the segments at the column applied to the identity of the selected letter of the bounded read (`tbStripEntryP`, the
entry read by `tbInnerProgram`). The label of the directions at the column is the code of the representative of that entry
(`tbStripDirP`, `tbStripDirProgram_run`). When the entry represents a probe row in a reduced bank, the representative is the
representative index of the row (`ProbeTables.dirOf_of_represents`), so the program reads the label of the directions
of the row (`stripDirQ_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

namespace ProbeTables

variable (P : ProbeTables M hsize Λ val)

/-- **The representative of a probe entry**, none off the entries with a representative. -/
def entryRepr : P.Entry → Option (Fin P.n)
  | some (some (_, i)) => some i
  | _ => none

/-- The index of a representative, the last index off the representatives. -/
def reprIdx : Option (Fin P.n) → Fin (P.n + 1)
  | some i => i.castSucc
  | none => Fin.last _

/-- **The representative index of a represented row is the representative of the entry** (Lemma 14.37), in a reduced
bank. -/
theorem dirOf_of_represents (hred : ReducedFamily L.K P.rep) {e : P.Entry} {x : M.PRow} (h : P.Represents e x) :
    P.dirOf x = P.reprIdx (P.entryRepr e) := by
  obtain ⟨hne, hv⟩ := h
  rcases e with _ | _ | ⟨g, i⟩
  · exact absurd rfl hne
  · have hx : x = 0 := hv.symm
    have hlast : P.dirOf x = Fin.last _ := by
      by_contra hl
      obtain ⟨r, μ, hμ, he⟩ := (P.dirOf_ne_last_iff x).mp hl
      rw [hx] at he
      exact smul_ne_zero hμ (P.rep_ne r) he.symm
    rw [hlast]
    rfl
  · have hx : x = ((val g : L.Kˣ) : L.K) • P.rep i := hv.symm
    rw [(P.dirOf_eq_castSucc_iff hred x i).mpr ⟨_, Units.ne_zero _, hx⟩]
    rfl

end ProbeTables

namespace EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)
  (Pt : ProbeTables M hsize Λ val)
  (clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters))
  (trProgram : Program (SymPlGH.Record.Direct.Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (gateEP : Program (SymPlGH.Record.Direct.Letter × ℕ × R.Perms) Pt.LEntry
    (prodBitEncoding letterBits (prodBitEncoding NB permsBits)) (plBits Pt LB))
  (idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits Pt LB))
  (s₀ : Σ a : Fin R.letters, Fin (R.readerCount a)) (WG WI : ℕ)

local notation "X" => linBits T LB Gl d
local notation "I" => LIn T Gl d

/-- **The probe entry of the bent transport at a column** (Lemma 14.37): the stored value of the nest of the segments
at the column applied to the identity of the selected letter of the bounded read at the list `1` (the entry read by
`tbInnerProgram`). -/
def tbStripEntryP (c' : Fin M.blocks) : Program I Pt.Entry X (peBits Pt LB) :=
  (applyValProgram Pt LB).comp (((svColGetProgram Pt LB c').comp ((constant _ (finBitEncoding M.blocks) c').fanout
    (tbNestProgram T LB Gl d Pt trProgram gateEP idEP WG WI))).fanout
      (pColTableProgram Pt LB fun c₁ => idEP.comp ((tbM1Program T LB Gl d clP s₀).fanout ((constant _ permsBits 1).fanout
        (constant _ (finBitEncoding M.blocks) c₁)))))

/-- The program of the strip entry of a bent transport applies the nested strip value to the identity column. -/
theorem tbStripEntryProgram_run (c' : Fin M.blocks) (lin : I) :
    (tbStripEntryP T LB Gl d Pt clP trProgram gateEP idEP s₀ WG WI c').run lin =
      applyVal Pt ((tbNestProgram T LB Gl d Pt trProgram gateEP idEP WG WI).run lin c')
        (fun c₁ => idEP.run ((tbM1Program T LB Gl d clP s₀).run lin, 1, c₁)) := by
  simp [tbStripEntryP]

variable (r : ℕ) (enc : Fin (Pt.n + 1) → Fin r)

/-- The representative of a probe entry as a program. -/
def entryReprProgram : Program Pt.Entry (Option (Fin Pt.n)) (peBits Pt LB) (optionBitEncoding (finBitEncoding Pt.n)) :=
  optCaseE (Program.identity (peBits Pt LB))
    (optCaseE (projectFirst _ _) ((optionSome (finBitEncoding Pt.n)).comp ((projectSecond _ _).comp (projectFirst _ _)))
      (constant _ _ none))
    (constant _ _ none)

/-- The program of the representative of an entry returns it. -/
@[simp] theorem entryReprProgram_run (e : Pt.Entry) : (entryReprProgram LB Pt).run e = Pt.entryRepr e := by
  rcases e with _ | _ | ⟨g, i⟩ <;> simp [entryReprProgram, optCaseE_run, ProbeTables.entryRepr]

/-- **The label of the directions of the bent transport at a column, as a program** (Lemma 14.36): the code of the
representative of the probe entry of the bent transport at the column. -/
def tbStripDirP (c' : Fin M.blocks) : Program I (Fin r) X (finBitEncoding r) :=
  (ofFiniteDomain (optionBitEncoding (finBitEncoding Pt.n)) (finBitEncoding r) fun o => enc (Pt.reprIdx o)).comp
    ((entryReprProgram LB Pt).comp (tbStripEntryP T LB Gl d Pt clP trProgram gateEP idEP s₀ WG WI c'))

/-- The program of the direction of a bent transport returns the encoded index of the representative of the strip
entry. -/
theorem tbStripDirProgram_run (c' : Fin M.blocks) (lin : I) :
    (tbStripDirP T LB Gl d Pt clP trProgram gateEP idEP s₀ WG WI r enc c').run lin =
      enc (Pt.reprIdx (Pt.entryRepr ((tbStripEntryP T LB Gl d Pt clP trProgram gateEP idEP s₀ WG WI c').run lin))) := by
  simp [tbStripDirP]

/-- **The program reads the label of the directions of the row of the bent transport** (Lemma 14.36): at an input of the
walk computed from a query, when the probe entry of the bent transport at a column of `ok` represents the row of the
column, in a reduced bank. -/
theorem stripDirQ_value (hred : ReducedFamily L.K Pt.rep) {N q : ℕ} {Q : Type} {eQ : BitEncoding Q}
    (inProgram : Program Q I eQ X) (ok : Fin M.blocks → Prop) (x : Fin M.blocks → (Fin N → Fin q) → M.PRow)
    (qy : Q) {lin : I} (hin : inProgram.run qy = lin) {col : Fin M.blocks} (hok : ok col) (z : Fin N → Fin q)
    (hent : Pt.Represents ((tbStripEntryP T LB Gl d Pt clP trProgram gateEP idEP s₀ WG WI col).run lin) (x col z)) :
    ((tbStripDirP T LB Gl d Pt clP trProgram gateEP idEP s₀ WG WI r enc col).comp inProgram).run qy =
      enc (Pt.stripDir ok x col z) := by
  rw [Program.comp_run, hin, tbStripDirProgram_run, Pt.stripDir_of_ok ok x hok z, Pt.dirOf_of_represents hred hent]

end EvenProg

end SymPlGH.Evaluation.Odd.Record

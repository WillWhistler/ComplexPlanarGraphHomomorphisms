module
public import SymPlGH.Paper.Section14PlusWrapOwnLift

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat ws
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat ws a))

variable {F : ℕ → ℕ → H → Prop} {Δ : Disc Letter 𝐀} {cs : List CupRow} {l : H}

theorem BandRowLift.nil (a : Term Letter 𝐀) : BandRowLift Cat ws T F a [] l :=
  fun _ hc => absurd hc List.not_mem_nil

/-- Regarding a disc as a singleton body does not change the lift. -/
theorem BandRowLift.disc (hd : BandRowLift Cat ws T F (Δ.term 𝐊) cs l) :
    BandRowLift Cat ws T F ((Body.disc Δ .nil).term 𝐊) (cupPrefR [Step.tens_l] cs) l := by
  intro c hc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
  have h₀ : 𝐨 (.ident []) = 1 := (ins_id_empty Cat ws T).2
  change F u.2.2.1 (bandSt u) (tLift 𝐨 (Δ.term 𝐊) u.1 (permLift (𝐨 (.ident [])) l))
  rw [h₀, permLift, inv_one, one_mul]
  exact hd u hu

/-- A free cup contributes one row starting at its own leaf. -/
theorem BandRowLift.cup {o : ℕ} {Y : Word} (h : F o 0 l) :
    BandRowLift Cat ws T F ((Disc.bend Y).term 𝐊) [bandRow [] o 0] l := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact h

/-- Closing a disc preserves every row of the first arm of the composite. -/
theorem BandRowLift.close {L Y R : Word} {a : 𝐀} (hd : BandRowLift Cat ws T F (Δ.term 𝐊) cs l) :
    BandRowLift Cat ws T F ((Disc.pairing Δ L Y R a).term 𝐊) (cupPrefR [Step.compL] cs) l := by
  intro c hc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
  exact hd u hu

/-- The row invariant for the disc and body stored at one node. -/
def BandPartsLift (Cat : PlusCatalogue P) (ws : WordProgram) (T : LiftedLetters RT P.R.letters H)
    (F : ℕ → ℕ → H → Prop) (N : NodeParts P) (rows : List CupRow × List CupRow) (l : H) : Prop :=
  (∀ d, N.disc = some d → BandRowLift Cat ws T F (d.term 𝐊) rows.1 l) ∧
  (∀ b, N.body = some b → BandRowLift Cat ws T F (b.term 𝐊) rows.2 l)

theorem BandPartsLift.empty (N : NodeParts P) : BandPartsLift Cat ws T F N ([], []) l :=
  ⟨fun _ _ => .nil _, fun _ _ => .nil _⟩

theorem BandPartsLift.of_disc {port : Option (Term Letter 𝐀)}
    (hd : BandRowLift Cat ws T F (Δ.term 𝐊) cs l) :
    BandPartsLift Cat ws T F ⟨some Δ, some (.disc Δ .nil), port⟩ (cs, cupPrefR [Step.tens_l] cs) l := by
  constructor
  · intro d he
    obtain rfl := Option.some.inj he
    exact hd
  · intro b he
    obtain rfl := Option.some.inj he
    exact hd.disc

theorem BandPartsLift.discParts (hd : BandRowLift Cat ws T F (Δ.term 𝐊) cs l) :
    BandPartsLift Cat ws T F (Section14Composite.discParts Δ) (cs, cupPrefR [Step.tens_l] cs) l :=
  BandPartsLift.of_disc hd


end SymPlGH.Paper.Section14Record

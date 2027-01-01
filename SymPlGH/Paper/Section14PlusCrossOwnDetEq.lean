module

public import SymPlGH.Paper.Section14PlusCrossOwnDetBase
public import SymPlGH.Paper.Section14PlusDetachedEqLevel
public import SymPlGH.Paper.Section14PlusDetachedEqColour

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

local notation "𝐃" b:arg => flatten Cat r.program (Disc.term 𝐊 b)
local notation "𝐈" => flatten Cat r.program (.ident [])

/-- At a readout with no crossing the output words agree. The geometry has no entries. -/
theorem Record.detPartLift_readout (i : ℕ) (s : Bool) (k p j o : ℕ)
    {tm e : CExpr P.R.signature} (ht : Cat.readoutMap r.program rleg i s k 0 p j = some tm) :
    Record.DetPartLift Cat K r T tm (readDisc0 Cat r.program s k p e) o [] := by
  have hWl : Cat.Listed (Cat.wl (Cat.readoutWire s k)) := fun a ha => Cat.wl_listed _ a ha
  have hocc : Cat.occAt r.program (rleg) i j (Cat.readout s k) [Cat.colourLetter s false]
      (Cat.wl (Cat.readoutWire s k)) = some tm := by
    simpa only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt] using ht
  have hout : outLettersC P.X 𝐖 tm = (Cat.wl (Cat.readoutWire s k)).map P.X.letterOf :=
    occAt_out (legLetters_stdLegS _ _ i) hWl hocc
  intro iT vbT lT _
  refine ⟨?_, fun _ h => by cases h⟩
  change 𝐎 tm = 𝐎 (.tensor (Cat.idPorts r.program
    (Section14Composite.leafPorts Cat r.program (Cat.wl (Cat.readoutWire s k)))) 𝐈)
  rw [outPC_tensor, show 𝐎 𝐈 = 1 from (ins_id_empty Cat r.program T).2, one_mul, rotOut_id T P.X hWl,
    outPC, hout]

/-- At an equality tensor the lift for the remaining legs passes the first subtree.
The identity after the first subtree has trivial output. -/
theorem Record.detPartLift_eq (s : Bool) {o : ℕ}
    {dup dupD a b : CExpr P.R.signature} (hdup : leafCount dup = 6)
    {Dr Dt : Disc Letter 𝐀} {er et : List GeomEntry}
    (hr : Record.DetPartLift Cat K r T a Dr (o + 6) er)
    (ht : Record.DetPartLift Cat K r T b Dt (o + 6 + leafCount a) et) :
    Record.DetPartLift Cat K r T (.comp dup (.tensor a b)) (eqDisc Cat r.program s dupD Dr Dt) o
      (prefE [Step.compR, Step.tens_l] er ++ prefE [Step.compR, Step.tens_r, Step.tens_l] et) := by
  intro iT vbT l hpos
  have hpr := hpos.compR.tens_l
  have hpt := hpos.compR.tens_r
  rw [hdup] at hpr hpt
  obtain ⟨hor, hEr⟩ := hr _ _ _ hpr
  obtain ⟨hot, hEt⟩ := ht _ _ _ hpt
  have h0 : 𝐎 𝐈 = 1 := (ins_id_empty Cat r.program T).2
  change 𝐎 a = 𝐎 (𝐃 Dr) at hor
  change 𝐎 b = 𝐎 (𝐃 Dt) at hot
  constructor
  · change 𝐎 (.comp dup (.tensor a b)) = 𝐎 (.tensor (𝐃 Dr) (.tensor (𝐃 Dt) 𝐈))
    rw [outPC_comp, outPC_tensor, outPC_tensor, outPC_tensor, h0, one_mul, hor, hot]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      change bandTLift Cat K r T _ _
        (tLift 𝐨 (Dr.term 𝐊) u.1 (permLift (𝐎 (.tensor (𝐃 Dt) 𝐈)) l))
      rw [outPC_tensor, h0, one_mul, ← hot]
      exact hEr u hu
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      change bandTLift Cat K r T _ _ (tLift 𝐨 (Dt.term 𝐊) u.1 (permLift (𝐎 𝐈) l))
      rw [h0, permLift, inv_one, one_mul]
      exact hEt u hu


end SymPlGH.Paper.Section14Record

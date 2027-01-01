module

public import SymPlGH.Complexity.Structured.Definition
public import SymPlGH.Complexity.TM2.OutputSize
public import PlanarHom.PairProjectionMachines
public import PlanarHom.MachinePairing

/-!
# Structured operations for PlanarHom's framed product code

The bounded TM2 scanner uses PlanarHom's product codec. These
operations expose its two components and build the same code from two
physical programs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity

/-- View a local Boolean codec as the identical PlanarHom codec. -/
def planarHomEncoding {α : Type}
    (encoding : BitEncoding α) :
    PlanarHom.Complexity.BitEncoding α where
  encode := encoding.encode
  decode := encoding.decode
  decode_encode := encoding.decode_encode

/-- The PlanarHom framed product, retained as a local `BitEncoding`. -/
def planarHomProductEncoding {α β : Type}
    (first : BitEncoding α) (second : BitEncoding β) :
    BitEncoding (α × β) :=
  ((planarHomEncoding first).prod
    (planarHomEncoding second)).toFinEncoding

/-- First projection from a PlanarHom framed product word. -/
noncomputable def planarHomProjectFirst
    {α β : Type}
    (first : BitEncoding α) (second : BitEncoding β) :
    Program (α × β) α
      (planarHomProductEncoding first second) first := by
  let witness :=
    PlanarHom.Complexity.PairProjectionMachines.fstEncodingComputer
      (planarHomEncoding first) (planarHomEncoding second)
  let hp : PolytimeComputable
      (planarHomProductEncoding first second) first Prod.fst :=
    ⟨witness⟩
  exact {
    run := Prod.fst
    outputSize :=
      SymPlGH.Complexity.TM2OutputSize.polytime_output_size hp
    polytime := hp
  }

/-- Second projection from a PlanarHom framed product word. -/
noncomputable def planarHomProjectSecond
    {α β : Type}
    (first : BitEncoding α) (second : BitEncoding β) :
    Program (α × β) β
      (planarHomProductEncoding first second) second := by
  let witness :=
    PlanarHom.Complexity.PairProjectionMachines.sndEncodingComputer
      (planarHomEncoding first) (planarHomEncoding second)
  let hp : PolytimeComputable
      (planarHomProductEncoding first second) second Prod.snd :=
    ⟨witness⟩
  exact {
    run := Prod.snd
    outputSize :=
      SymPlGH.Complexity.TM2OutputSize.polytime_output_size hp
    polytime := hp
  }

/-- Pair two physical results using PlanarHom's product codec. -/
noncomputable def planarHomFanout
    {Input First Second : Type}
    {inputEncoding : BitEncoding Input}
    {firstEncoding : BitEncoding First}
    {secondEncoding : BitEncoding Second}
    (first : Program Input First inputEncoding firstEncoding)
    (second : Program Input Second inputEncoding secondEncoding) :
    Program Input (First × Second)
      inputEncoding
      (planarHomProductEncoding firstEncoding secondEncoding) := by
  let hf : Turing.TM2ComputableInPolyTime
      inputEncoding.encode firstEncoding.encode first.run :=
    Classical.choice first.polytime
  let hg : Turing.TM2ComputableInPolyTime
      inputEncoding.encode secondEncoding.encode second.run :=
    Classical.choice second.polytime
  let witness := PlanarHom.MachinePairing.pairComputers
    (ea := planarHomEncoding inputEncoding)
    (eb := planarHomEncoding firstEncoding)
    (ec := planarHomEncoding secondEncoding)
    hf hg
  let hp : PolytimeComputable inputEncoding
      (planarHomProductEncoding firstEncoding secondEncoding)
      (fun input => (first.run input, second.run input)) :=
    ⟨witness⟩
  exact {
    run := fun input => (first.run input, second.run input)
    outputSize :=
      SymPlGH.Complexity.TM2OutputSize.polytime_output_size hp
    polytime := hp
  }

/-- The program returns the first component of a pair in the product code. -/
@[simp] theorem planarHomProjectFirst_run
    {α β : Type} (first : BitEncoding α)
    (second : BitEncoding β) (pair : α × β) :
    (planarHomProjectFirst first second).run pair = pair.1 :=
  rfl

/-- The program returns the second component of a pair in the product code. -/
@[simp] theorem planarHomProjectSecond_run
    {α β : Type} (first : BitEncoding α)
    (second : BitEncoding β) (pair : α × β) :
    (planarHomProjectSecond first second).run pair = pair.2 :=
  rfl

/-- The program pairs the outputs of two programs on the same input in the product code. -/
@[simp] theorem planarHomFanout_run
    {Input First Second : Type}
    {inputEncoding : BitEncoding Input}
    {firstEncoding : BitEncoding First}
    {secondEncoding : BitEncoding Second}
    (first : Program Input First inputEncoding firstEncoding)
    (second : Program Input Second inputEncoding secondEncoding)
    (input : Input) :
    (planarHomFanout first second).run input =
      (first.run input, second.run input) :=
  rfl

end SymPlGH.Complexity.Structured

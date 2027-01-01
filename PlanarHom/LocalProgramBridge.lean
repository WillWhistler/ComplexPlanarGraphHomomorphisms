module

public import PlanarHom.MachineOutputTransport
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Source machine results as local structured programs

The source `FP` interface and the local `Program` interface use the same
standard TM2 model. This bridge only changes the mathematical type of an
output encoding when its codewords are literally equal.
-/

@[expose] public section

namespace PlanarHom.Complexity

/-- View a local checked encoding through the source bit-encoding record. -/
def BitEncoding.ofLocal {α : Type} (e : SymPlGH.BitEncoding α) :
    BitEncoding α where
  encode := e.encode
  decode := e.decode
  decode_encode := e.decode_encode

/-- A local structured program is also a source FP machine when both sides
use the same literal bit words. This preserves its standard TM2 witness. -/
theorem FP.ofLocalProgram {α β : Type}
    {ea : SymPlGH.BitEncoding α}
    {eb : SymPlGH.BitEncoding β}
    (program : SymPlGH.Complexity.Structured.Program α β ea eb) :
    FP (BitEncoding.ofLocal ea) (BitEncoding.ofLocal eb) program.run := by
  rcases program.polytime with ⟨witness⟩
  exact ⟨witness⟩

/-- Register a source polynomial-time TM2 in the local program algebra,
with an explicit equality of result codewords. -/
noncomputable def FP.toLocalProgram {α β : Type}
    {ea : BitEncoding α} {eb : BitEncoding β}
    (localOutput : SymPlGH.BitEncoding β)
    {f : α → β} (hf : FP ea eb f)
    (sameWords : ∀ b, eb.encode b = localOutput.encode b) :
    SymPlGH.Complexity.Structured.Program α β
      ea.toFinEncoding localOutput := by
  have hlocal : FP ea (BitEncoding.ofLocal localOutput) f :=
    hf.transportOutput (fun a => sameWords (f a))
  let computer := Classical.choice hlocal
  exact SymPlGH.Complexity.Structured.Program.ofPolytime
    ea.toFinEncoding localOutput f ⟨computer⟩

@[simp] theorem FP.toLocalProgram_run {α β : Type}
    {ea : BitEncoding α} {eb : BitEncoding β}
    (localOutput : SymPlGH.BitEncoding β)
    {f : α → β} (hf : FP ea eb f)
    (sameWords : ∀ b, eb.encode b = localOutput.encode b)
    (a : α) :
    (hf.toLocalProgram localOutput sameWords).run a = f a := by
  simp [toLocalProgram, SymPlGH.Complexity.Structured.Program.ofPolytime]

end PlanarHom.Complexity

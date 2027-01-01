/-
Extracted from `planar-homomorphisms-lean/PlanarHom/RestrictedListFoldMachines.lean`
and `PlanarHom/PromisePolynomialTime.lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
The TM2 encoding arguments use the current Mathlib API.
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.Complexity

@[expose] public section

noncomputable section
namespace PlanarHom.Complexity

namespace BitEncoding

/-- Restrict an input to a proof-carrying subset without changing its codeword. -/
noncomputable def restrict {α : Type} (e : BitEncoding α) (P : α → Prop) :
    BitEncoding {a // P a} := by
  classical
  exact {
    encode := fun a => e.encode a.val
    decode := fun s => do
      let a ← e.decode s
      if h : P a then some ⟨a, h⟩ else none
    decode_encode := by intro a; simp [e.decode_encode, a.property] }

end BitEncoding

/-- An actual polynomial-time TM2 computer on the original raw words satisfying
the mathematical input promise. -/
def PromiseProblem.InFP (P : PromiseProblem) : Prop :=
  FP (BitEncoding.bits.restrict P.valid) BitEncoding.bits
    (fun x => P.value x.val)

/-- The TM2 program certified by promised polynomial-time membership. -/
def PromiseProblem.InFP.computer {P : PromiseProblem} (h : P.InFP) :
    Turing.TM2ComputableInPolyTime
      (BitEncoding.bits.restrict P.valid).toFinEncoding.encode
      BitEncoding.bits.toFinEncoding.encode (fun x => P.value x.val) :=
  Classical.choice h

/-- Its direct raw-word execution specification uses the original input length. -/
def PromiseProblem.InFP.outputs {P : PromiseProblem} (h : P.InFP)
    (raw : Bits) (valid : P.valid raw) :
    Turing.TM2OutputsInTime h.computer.tm
      (raw.map h.computer.inputAlphabet.symm)
      (some ((P.value raw).map h.computer.outputAlphabet.symm))
      (h.computer.time.eval raw.length) :=
  h.computer.outputsFun ⟨raw, valid⟩

end PlanarHom.Complexity

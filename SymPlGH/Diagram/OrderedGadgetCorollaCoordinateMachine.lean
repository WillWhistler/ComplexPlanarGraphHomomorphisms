module

public import SymPlGH.Complexity.Structured.FinitePiPermutation
public import SymPlGH.Diagram.OrderedGadgetCorollaMachine

/-!
# Coordinate reversal for the canonical finite-table tensor encoding

For fixed domain size and arity, enumerate the finite assignment type and
store tensor values in that order. Reversing the tensor's ordered input ports
permutes this finite coordinate table. The fixed permutation program gives a
standard polynomial-time TM2 under this concrete, decodable encoding, and
therefore a machine for the external-order typed corolla.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type}

noncomputable def assignmentEquivFin (d arity : ℕ) :
    Assignment d arity ≃
      Fin (Fintype.card (Assignment d arity)) :=
  Fintype.equivFin _

def reverseAssignmentEquiv (d arity : ℕ) :
    Equiv.Perm (Assignment d arity) where
  toFun assignment := assignment ∘ Fin.revPerm
  invFun assignment := assignment ∘ Fin.revPerm
  left_inv assignment := by
    funext port
    simp [Function.comp_def, Fin.revPerm_apply, Fin.rev_rev]
  right_inv assignment := by
    funext port
    simp [Function.comp_def, Fin.revPerm_apply, Fin.rev_rev]

noncomputable def reverseAssignmentIndexPerm (d arity : ℕ) :
    Equiv.Perm (Fin (Fintype.card (Assignment d arity))) :=
  ((assignmentEquivFin d arity).symm.trans
    (reverseAssignmentEquiv d arity)).trans
      (assignmentEquivFin d arity)

/-- Store the values of one finite-domain tensor in a fixed enumeration of
its assignments, with a decoder back to the function. -/
noncomputable def canonicalSignatureEncoding
    (valueEncoding : BitEncoding R) (d arity : ℕ) :
    BitEncoding (Signature R d arity) := by
  let vectorEncoding :=
    homogeneousFinitePiEncoding valueEncoding
      (Fintype.card (Assignment d arity))
  let enumeration := assignmentEquivFin d arity
  exact {
    encode := fun tensor =>
      vectorEncoding.encode
        (fun index => tensor (enumeration.symm index))
    decode := fun bits => do
      let values ← vectorEncoding.decode bits
      some (fun assignment => values (enumeration assignment))
    decode_encode := by
      intro tensor
      simp [vectorEncoding.decode_encode]
  }

theorem canonicalSignatureEncoding_encode
    (valueEncoding : BitEncoding R) (d arity : ℕ)
    (tensor : Signature R d arity) :
    (canonicalSignatureEncoding valueEncoding d arity).encode tensor =
      (homogeneousFinitePiEncoding valueEncoding
        (Fintype.card (Assignment d arity))).encode
          (fun index =>
            tensor ((assignmentEquivFin d arity).symm index)) :=
  rfl

theorem reverseAssignmentIndexPerm_apply
    (d arity : ℕ)
    (index : Fin (Fintype.card (Assignment d arity))) :
    (assignmentEquivFin d arity).symm
        (reverseAssignmentIndexPerm d arity index) =
      (assignmentEquivFin d arity).symm index ∘ Fin.revPerm := by
  simp [reverseAssignmentIndexPerm, reverseAssignmentEquiv]

/-- For fixed domain and arity, coordinate reversal is a standard
polynomial-time TM2 under the canonical finite-table tensor encoding. -/
noncomputable def reverseSignatureProgram
    (valueEncoding : BitEncoding R) (default : R)
    (d arity : ℕ) :
    Program (Signature R d arity) (Signature R d arity)
      (canonicalSignatureEncoding valueEncoding d arity)
      (canonicalSignatureEncoding valueEncoding d arity) where
  run tensor inputs := tensor (inputs ∘ Fin.revPerm)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun tensor : Signature R d arity =>
        (fun index : Fin (Fintype.card (Assignment d arity)) =>
          tensor ((assignmentEquivFin d arity).symm index)))
      (function := fun tensor : Signature R d arity =>
        (fun inputs : Assignment d arity =>
          tensor (inputs ∘ Fin.revPerm)))
      (raw :=
        (permuteFinitePiProgram valueEncoding default
          (reverseAssignmentIndexPerm d arity)).outputSize)
    · intro tensor
      rfl
    · intro tensor
      rw [canonicalSignatureEncoding_encode]
      congr 1
      funext index
      rw [permuteFinitePiProgram_run,
        reverseAssignmentIndexPerm_apply]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun tensor : Signature R d arity =>
        (fun index : Fin (Fintype.card (Assignment d arity)) =>
          tensor ((assignmentEquivFin d arity).symm index)))
      (function := fun tensor : Signature R d arity =>
        (fun inputs : Assignment d arity =>
          tensor (inputs ∘ Fin.revPerm)))
      (raw :=
        (permuteFinitePiProgram valueEncoding default
          (reverseAssignmentIndexPerm d arity)).polytime)
    · intro tensor
      rfl
    · intro tensor
      rw [canonicalSignatureEncoding_encode]
      congr 1
      funext index
      rw [permuteFinitePiProgram_run,
        reverseAssignmentIndexPerm_apply]

/-- The reverse signature program evaluates `tensor` at the inputs read in reverse order. -/
@[simp]
theorem reverseSignatureProgram_run
    (valueEncoding : BitEncoding R) (default : R)
    (d arity : ℕ)
    (tensor : Signature R d arity)
    (inputs : Assignment d arity) :
    (reverseSignatureProgram valueEncoding default d arity).run
        tensor inputs =
      tensor (inputs ∘ Fin.revPerm) :=
  rfl

end SymPlGH.Diagram.OrderedGadget

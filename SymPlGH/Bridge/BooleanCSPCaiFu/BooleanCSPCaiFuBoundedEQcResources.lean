module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution

/-!
# Canonical finite truncations of the Cai–Fu even-parity family

A finite palette cannot carry a distinct even-parity corolla at every
arity. This module constructs the exact truncation needed for each
fixed source arity, including its physical resource labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped Classical BigOperators

variable {F : Type} [Field F]

private theorem caiFuHammingWeight_append_rev
    (arity : ℕ) (output : Fin 2)
    (middle : Fin arity → Fin 2) :
    booleanHammingWeight
        (Fin.append ![output] (middle ∘ Fin.revPerm)) =
      output.val + booleanHammingWeight middle := by
  unfold booleanHammingWeight
  rw [Fin.sum_univ_add]
  simp [Fin.append, Function.comp_def]
  exact Equiv.sum_comp Fin.revPerm (fun i => (middle i).val)

/-- Reindexing a Boolean word along a cast `Fin n = Fin m` keeps its Hamming weight. -/
theorem caiFuHammingWeight_cast
    {n m : ℕ} (h : n = m) (bits : Fin m → Fin 2) :
    booleanHammingWeight (bits ∘ Fin.cast h) =
      booleanHammingWeight bits := by
  cases h
  rfl

/-- The canonical `EQᶜ` table: unit weight exactly on even Boolean
assignments, at any ordered arity. -/
def caiFuEvenParitySignature (arity : ℕ) :
    Statement.Signature F 2 where
  arity := arity
  table bits :=
    if booleanHammingWeight bits % 2 = 0 then 1 else 0

/-- The even-parity signature of arity `1 + arity` is one on an output bit and middle bits of even
    total weight, and zero otherwise. -/
theorem caiFuEvenParitySignature_readout
    (arity : ℕ) (output : Fin 2)
    (middle : Fin arity → Fin 2) :
    (caiFuEvenParitySignature (F := F) (1 + arity)).table
        (Fin.append ![output] (middle ∘ Fin.revPerm)) =
      if (booleanHammingWeight middle + output.val) % 2 = 0
        then 1 else 0 := by
  simp only [caiFuEvenParitySignature, caiFuHammingWeight_append_rev]
  rw [Nat.add_comm output.val (booleanHammingWeight middle)]

/-- Keep the original right language but provide literal `EQᶜ`
corollas for every arity from zero through `maxArity + 1`.
The extra arity is the parity readout gate for a right source of
arity at most `maxArity`. -/
def caiFuBoundedEQcPalette (right : List (Statement.Signature F 2))
    (maxArity : ℕ) : Palette F 2 where
  left := (List.range (maxArity + 2)).map
    (caiFuEvenParitySignature (F := F))
  right := right

/-- The exact field representation is unchanged by the finite
`EQᶜ` truncation. -/
def caiFuBoundedEQcPresentation (P : Presentation 2)
    (maxArity : ℕ) : Presentation 2 :=
  { P with palette :=
      caiFuBoundedEQcPalette P.palette.right maxArity }

/-- The left symbol of the truncated even-parity palette at a given arity is the even-parity
    signature of that arity. -/
theorem caiFuBoundedEQc_get
    (right : List (Statement.Signature F 2))
    (maxArity arity : ℕ) (h : arity < maxArity + 2) :
    (caiFuBoundedEQcPalette right maxArity).left.get
        ⟨arity, by simp [caiFuBoundedEQcPalette]; exact h⟩ =
      caiFuEvenParitySignature arity := by
  simp [caiFuBoundedEQcPalette, List.get_eq_getElem,
    List.getElem_map, List.getElem_range]

def caiFuZeroPinOfGet
    (palette : Palette F 2) (label : Fin palette.left.length)
    (sig : Statement.Signature F 2)
    (hget : palette.left.get label = sig)
    (harity : sig.arity = 1)
    (htable : ∀ state : Fin 2,
      sig.table (![state] ∘ Fin.cast harity) =
        if state = 0 then 1 else 0) :
    CaiFuZeroPinResource palette := by
  cases hget
  exact ⟨label, harity, htable⟩

def caiFuParityGateOfGet
    (palette : Palette F 2) (label : Fin palette.left.length)
    (sig : Statement.Signature F 2) (arity : ℕ)
    (hget : palette.left.get label = sig)
    (harity : sig.arity = 1 + arity)
    (htable : ∀ output middle,
      sig.table
        ((Fin.append ![output] (middle ∘ Fin.revPerm)) ∘
          Fin.cast harity) =
        if (booleanHammingWeight middle + output.val) % 2 = 0
          then 1 else 0) :
    CaiFuEvenParityGateResource palette arity := by
  cases hget
  exact ⟨label, harity, htable⟩

/-- The canonical arity-one `EQᶜ` symbol is the physical unit-weight
zero pin used by Cai–Fu's cap schedule. -/
def caiFuBoundedEQcZeroPin
    (right : List (Statement.Signature F 2))
    (maxArity : ℕ) :
    CaiFuZeroPinResource (caiFuBoundedEQcPalette right maxArity) := by
  let label : Fin (caiFuBoundedEQcPalette right maxArity).left.length :=
    ⟨1, by simp [caiFuBoundedEQcPalette]⟩
  have hget :
      (caiFuBoundedEQcPalette right maxArity).left.get label =
        caiFuEvenParitySignature 1 := by
    simpa [label] using caiFuBoundedEQc_get right maxArity 1
      (by omega)
  apply caiFuZeroPinOfGet
    (caiFuBoundedEQcPalette right maxArity) label
    (caiFuEvenParitySignature 1) hget rfl
  intro state
  fin_cases state <;>
    simp [caiFuEvenParitySignature, booleanHammingWeight]

set_option backward.proofsInPublic true in
/-- Each bounded canonical `EQᶜ` palette contains the exact parity
readout corolla at every arity needed for a right source up to the
bound, with its reversed gluing order checked. -/
def caiFuBoundedEQcEvenParity
    (right : List (Statement.Signature F 2))
    (maxArity arity : ℕ) (hbound : arity ≤ maxArity) :
    CaiFuEvenParityGateResource
      (caiFuBoundedEQcPalette right maxArity) arity := by
  let label : Fin (caiFuBoundedEQcPalette right maxArity).left.length :=
    ⟨arity + 1, by simp [caiFuBoundedEQcPalette]; omega⟩
  have hget :
      (caiFuBoundedEQcPalette right maxArity).left.get label =
        caiFuEvenParitySignature (arity + 1) := by
    simpa [label] using caiFuBoundedEQc_get right maxArity
      (arity + 1) (by omega)
  apply caiFuParityGateOfGet
    (caiFuBoundedEQcPalette right maxArity) label
    (caiFuEvenParitySignature (arity + 1)) arity hget
    (by simp [caiFuEvenParitySignature, Nat.add_comm])
  intro output middle
  simpa [caiFuEvenParitySignature, caiFuHammingWeight_cast,
    Nat.add_comm] using
    caiFuEvenParitySignature_readout (F := F) arity output middle

/-- The bounded equality presentation keeps the right signatures. -/
@[simp] theorem caiFuBoundedEQcPresentation_right
    (P : Presentation 2) (maxArity : ℕ) :
    (caiFuBoundedEQcPresentation P maxArity).palette.right =
      P.palette.right := rfl

end SymPlGH.Bridge

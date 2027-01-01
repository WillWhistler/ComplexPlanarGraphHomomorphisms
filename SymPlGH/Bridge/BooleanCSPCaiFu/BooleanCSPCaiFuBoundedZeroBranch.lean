module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710NamedTargetCoverage
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbeddingProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFirstContractionActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeTernaryBase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeFixedCopyMenu
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryPowers
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
/-!
# Zero/sign branch in the literal bounded copy palette

The fixed degree-zero-through-five direct-copy palette contains the
named EQ₁ and EQ₂ rows consumed by the physical zero-probe split.
Combining these literal rows with the checked five-power/cube-root
orbit split leaves exactly the fourth-root branch or a costed binary
or parity query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- The degree-one direct copy row is the exact named EQ₁ resource. -/
def caiFuBoundedCopyNamedOne (P : Presentation 2) :
    CaiFuNamedLeftCopyOne
      (caiFuBoundedCopyPalette P.palette.right 4) := by
  let label := caiFuFivePowerCopyLabel P.palette.right 0
  have hget :
      (caiFuBoundedCopyPalette P.palette.right 4).left.get label =
        caiFuCopySignature (F := P.K) 1 := by
    simpa [label] using
      caiFuFivePowerCopyLabel_get (F := P.K) P.palette.right 0
  have harity :
      ((caiFuBoundedCopyPalette P.palette.right 4).left.get label).arity = 1 := by
    rw [hget]
    rfl
  refine ⟨label, harity, ?_⟩
  intro state
  generalize hsig :
    (caiFuBoundedCopyPalette P.palette.right 4).left.get label = sig
      at hget harity ⊢
  cases hget
  have hbits : (![state] ∘ Fin.cast harity) = ![state] := by
    funext port
    fin_cases port
    rfl
  rw [hbits]
  have hcopy := caiFuCopySignature_append_table
    (F := P.K) 0 ![state] (fun i : Fin 0 => i.elim0)
  have happend :
      Fin.append ![state] (fun i : Fin 0 => i.elim0) = ![state] := by
    funext port
    fin_cases port
    rfl
  have hempty : (fun i : Fin 0 => i.elim0) =
      (fun _ => state) := by
    funext port
    exact port.elim0
  rw [happend, hempty] at hcopy
  simpa using hcopy

/-- The degree-two direct copy row is the exact named EQ₂ resource. -/
def caiFuBoundedCopyNamedTwo (P : Presentation 2) :
    CaiFuNamedLeftCopyTwo
      (caiFuBoundedCopyPalette P.palette.right 4) := by
  let label := caiFuFivePowerCopyLabel P.palette.right 1
  have hget :
      (caiFuBoundedCopyPalette P.palette.right 4).left.get label =
        caiFuCopySignature (F := P.K) 2 := by
    simpa [label] using
      caiFuFivePowerCopyLabel_get (F := P.K) P.palette.right 1
  have harity :
      ((caiFuBoundedCopyPalette P.palette.right 4).left.get label).arity = 2 := by
    rw [hget]
    rfl
  refine ⟨label, harity, ?_⟩
  intro first second
  generalize hsig :
    (caiFuBoundedCopyPalette P.palette.right 4).left.get label = sig
      at hget harity ⊢
  cases hget
  have hbits : (![first, second] ∘ Fin.cast harity) =
      ![first, second] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  have hcopy := caiFuCopySignature_append_two_table
    (F := P.K) 0 ![first, second] (fun i : Fin 0 => i.elim0)
  have happend :
      Fin.append ![first, second] (fun i : Fin 0 => i.elim0) =
        ![first, second] := by
    funext port
    fin_cases port <;> rfl
  have hempty : (fun i : Fin 0 => i.elim0) =
      (fun _ => first) := by
    funext port
    exact port.elim0
  rw [happend, hempty] at hcopy
  simpa using hcopy

end SymPlGH.Bridge

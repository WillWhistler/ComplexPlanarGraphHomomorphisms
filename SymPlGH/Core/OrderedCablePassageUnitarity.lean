module

public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Core.OrderedCablePassage
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# Unitary ordered passage through code ports

The zero-width passage is the empty flip. The one-port
passage is a reindexing of the supplied crossing, and
concatenation preserves both unitary equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The empty flip has both unitary equations. -/
theorem unitCarrierPassage_unitary :
    (unitCarrierPassage (H := X))ᴴ * (unitCarrierPassage (H := X)) = 1 ∧
      (unitCarrierPassage (H := X)) * (unitCarrierPassage (H := X))ᴴ = 1 := by
  let L := Equiv.prodUnique X Unit
  let R := Equiv.uniqueProd X Unit
  change ((1 : Matrix X X ℂ).submatrix L R)ᴴ * (1 : Matrix X X ℂ).submatrix L R = 1 ∧
    (1 : Matrix X X ℂ).submatrix L R * ((1 : Matrix X X ℂ).submatrix L R)ᴴ = 1
  exact reindexPassage_unitary L R 1 (by simp) (by simp)

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- A change of cable coordinates preserves both unitary laws. -/
theorem reindexMatrixPassage_unitary (e : U ≃ V) (p : Matrix (X × V) (V × X) ℂ)
    (source : pᴴ * p = 1) (target : p * pᴴ = 1) :
    let q := reindexMatrixPassage e p
    qᴴ * q = 1 ∧ q * qᴴ = 1 :=
  reindexPassage_unitary ((Equiv.refl X).prodCongr e) (e.prodCongr (Equiv.refl X)) p source target

omit [Fintype U] [DecidableEq U] in
/-- The ordered zero-width passage is the empty flip in the
zero-port cable coordinates. -/
theorem orderedCablePassage_zero_eq (p : Matrix (X × U) (U × X) ℂ) :
    orderedCablePassage p 0 =
      reindexMatrixPassage (Equiv.ofUnique (Fin 0 → U) Unit) (unitCarrierPassage (H := X)) := by
  ext ⟨x, a⟩ ⟨b, y⟩
  simp [orderedCablePassage, unitCarrierPassage, reindexMatrixPassage]

private theorem orderedCablePassage_zero_unitary (p : Matrix (X × U) (U × X) ℂ) :
    (orderedCablePassage p 0)ᴴ * orderedCablePassage p 0 = 1 ∧
      orderedCablePassage p 0 * (orderedCablePassage p 0)ᴴ = 1 := by
  rw [orderedCablePassage_zero_eq]
  exact reindexMatrixPassage_unitary (Equiv.ofUnique (Fin 0 → U) Unit) unitCarrierPassage
    (unitCarrierPassage_unitary (X := X)).1 (unitCarrierPassage_unitary (X := X)).2

private theorem orderedCablePassage_one_unitary (p : Matrix (X × U) (U × X) ℂ)
    (source : pᴴ * p = 1) (target : p * pᴴ = 1) :
    (orderedCablePassage p 1)ᴴ * orderedCablePassage p 1 = 1 ∧
      orderedCablePassage p 1 * (orderedCablePassage p 1)ᴴ = 1 := by
  let port : (Fin 1 → U) ≃ U :=
    ⟨fun a => a 0, fun u _ => u, fun a => funext (fun i => congrArg a (Fin.eq_zero i).symm), fun _ => rfl⟩
  have order : orderedCablePassage p 1 = reindexMatrixPassage port p := by
    ext ⟨x, a⟩ ⟨b, y⟩
    simp [orderedCablePassage, reindexMatrixPassage, List.ofFn_succ, passageBlock, port]
  rw [order]
  exact reindexMatrixPassage_unitary port p source target

/-- The ordered passage is unitary at every finite cable width. -/
theorem orderedCablePassage_unitary (p : Matrix (X × U) (U × X) ℂ)
    (source : pᴴ * p = 1) (target : p * pᴴ = 1) (n : ℕ) :
    let q := orderedCablePassage p n
    qᴴ * q = 1 ∧ q * qᴴ = 1 := by
  induction n with
  | zero => exact orderedCablePassage_zero_unitary p
  | succ n ih =>
    have last := orderedCablePassage_one_unitary p source target
    have step := successiveCablePassage_unitary (orderedCablePassage p n) (orderedCablePassage p 1)
      ih.1 ih.2 last.1 last.2
    change (orderedCablePassage p (n + 1))ᴴ * orderedCablePassage p (n + 1) = 1 ∧
      orderedCablePassage p (n + 1) * (orderedCablePassage p (n + 1))ᴴ = 1
    rw [orderedCablePassage_append]
    exact reindexMatrixPassage_unitary (Fin.appendEquiv n 1).symm _ step.1 step.2

end SymPlGH.CopyPartition

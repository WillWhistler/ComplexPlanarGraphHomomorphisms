module

public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.OrderedCablePassageUnitarity

/-!
# Carrier multiplication through an ordered cable

The successive word has the same matrix whether it is
assembled by carriers or by code ports. Consequently a
carrier merge natural at a single code port is natural
through the entire ordered cable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
/-- Cable reindexing changes the intermediate base label by the same
bijection as the end labels. -/
theorem successiveCarrierPassage_reindex (e : V ≃ U)
    (p : Matrix (X × U) (U × X) ℂ) (q : Matrix (Y × U) (U × Y) ℂ) :
    successiveCarrierPassage (reindexMatrixPassage e p) (reindexMatrixPassage e q) =
      reindexMatrixPassage e (successiveCarrierPassage p q) := by
  ext ⟨⟨x₁, y₁⟩, v₁⟩ ⟨v₀, x₀, y₀⟩
  rw [successiveCarrierPassage_apply]
  change (∑ h : V, p (x₁, e h) (e v₀, x₀) * q (y₁, e v₁) (e h, y₀)) =
    successiveCarrierPassage p q ((x₁, y₁), e v₁) (e v₀, (x₀, y₀))
  rw [successiveCarrierPassage_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable [DecidableEq X] [DecidableEq Y]

omit [Fintype U] [Fintype V] [Fintype X] [Fintype Y] in
private theorem successiveCarrierPassage_unit :
    successiveCarrierPassage (unitCarrierPassage (H := X)) (unitCarrierPassage (H := Y)) =
      unitCarrierPassage (H := X × Y) := by
  ext ⟨⟨x₁, y₁⟩, a⟩ ⟨b, x₀, y₀⟩
  by_cases x : x₁ = x₀ <;> by_cases y : y₁ = y₀ <;>
    simp [successiveCarrierPassage_apply, unitCarrierPassage, x, y]

private def onePortEquiv : (Fin 1 → U) ≃ U :=
  ⟨fun a => a 0, fun u _ => u, fun a => funext (fun i => congrArg a (Fin.eq_zero i).symm), fun _ => rfl⟩

omit [Fintype U] [Fintype V] in
private theorem orderedCablePassage_one_eq (p : Matrix (X × U) (U × X) ℂ) :
    orderedCablePassage p 1 = reindexMatrixPassage onePortEquiv p := by
  ext ⟨x, a⟩ ⟨b, y⟩
  simp [orderedCablePassage, reindexMatrixPassage, List.ofFn_succ, passageBlock, onePortEquiv]

omit [Fintype V] in
/-- The word built by successive carriers agrees with the ordered cable
of the one-port word passage. -/
theorem orderedCablePassage_successiveCarrierPassage
    (p : Matrix (X × U) (U × X) ℂ) (q : Matrix (Y × U) (U × Y) ℂ) (n : ℕ) :
    orderedCablePassage (successiveCarrierPassage p q) n =
      successiveCarrierPassage (orderedCablePassage p n) (orderedCablePassage q n) := by
  have one : orderedCablePassage (successiveCarrierPassage p q) 1 =
      successiveCarrierPassage (orderedCablePassage p 1) (orderedCablePassage q 1) := by
    rw [orderedCablePassage_one_eq, orderedCablePassage_one_eq, orderedCablePassage_one_eq,
      successiveCarrierPassage_reindex]
  induction n with
  | zero =>
    simp only [orderedCablePassage_zero_eq, successiveCarrierPassage_reindex, successiveCarrierPassage_unit]
  | succ n ih =>
    change orderedCablePassage (successiveCarrierPassage p q) (n + 1) = _
    rw [orderedCablePassage_append (successiveCarrierPassage p q), ih, one,
      orderedCablePassage_append p n 1, orderedCablePassage_append q n 1,
      successiveCarrierPassage_reindex, successiveCarrierPassage_successiveCablePassage]

end SymPlGH.CopyPartition

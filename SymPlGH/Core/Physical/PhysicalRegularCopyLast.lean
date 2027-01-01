module

public import SymPlGH.Core.Physical.PhysicalRegularExtraWire
public import SymPlGH.Core.CopyLastWireMatrix

/-!
# COPY into the last slot of the physical regular summand

Comparisons among the old slots commute with the COPY inclusion of
the final wire. Comparisons before that slot are localized away
from the copy, and a comparison using the copied slot can be carried
to a consecutive comparison by a permutation of the earlier ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
  (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "D" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 1)
local notation "E₀" => physicalCopyPairTest (n := n) R square braid
local notation "E₁" => physicalCopyPairTest (n := n + 1) R square braid
local notation "last₀" => Fin.last (n + 1)
local notation "cast₀" => (Fin.castSuccEmb : Fin (n + 1) ↪ Fin (n + 2))
local notation "cast₁" => (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₁" => physicalExchangeRepresentation (n := n + 2) R square braid
local notation "τ₀" => Perm.viaEmbeddingHom cast₀
local notation "τ₁" => Perm.viaEmbeddingHom cast₁

include self fix natural in
private theorem copyLast_consecutive :
    E₁ (cast₁ (cast₀ (Fin.last n))) (cast₁ last₀) * D =
      D * E₀ (cast₀ (Fin.last n)) last₀ := by
  rw [physicalCopyPairTest_consecutive R square braid self fix natural (by rfl : _ + 1 = _),
    physicalCopyPairTest_consecutive R square braid self fix natural (by rfl : _ + 1 = _)]
  apply diagonal_copyLastWireMatrix
  intro x
  change (if appendLastCopy x ((Fin.last n).castSucc.castSucc) =
      appendLastCopy x (Fin.last (n + 1)).castSucc then (1 : ℂ) else 0) =
    (if x (Fin.last n).castSucc = x last₀ then 1 else 0)
  simp only [appendLastCopy, Fin.snoc_castSucc]

private theorem copyLast_prefixExchange (σ : Perm (Fin (n + 1))) :
    ρ₁ (τ₁ (τ₀ σ)) * D = D * ρ₀ (τ₀ σ) := by
  rw [physicalExchangeRepresentation_viaEmbedding R square braid cast₁ (by intro i; rfl),
    physicalExchangeRepresentation_viaEmbedding R square braid cast₀ (by intro i; rfl),
    localizeMatrix_trans]
  apply copyLastWireMatrix_localize
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

include self fix natural in
private theorem copyLast_prefixAndLast (i : Fin (n + 1)) :
    E₁ (cast₁ (cast₀ i)) (cast₁ last₀) * D = D * E₀ (cast₀ i) last₀ := by
  let σ : Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) i
  have yes : τ₀ σ (cast₀ (Fin.last n)) = cast₀ i := by
    change (σ.viaEmbedding cast₀) (cast₀ (Fin.last n)) = cast₀ i
    rw [Perm.viaEmbedding_apply, Equiv.swap_apply_left]
  have fixed : τ₀ σ last₀ = last₀ := by
    apply Perm.viaEmbedding_apply_of_notMem
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  have yes' : τ₁ (τ₀ σ) (cast₁ (cast₀ (Fin.last n))) = cast₁ (cast₀ i) := by
    change ((τ₀ σ).viaEmbedding cast₁) (cast₁ (cast₀ (Fin.last n))) = _
    rw [Perm.viaEmbedding_apply, yes]
  have fixed' : τ₁ (τ₀ σ) (cast₁ last₀) = cast₁ last₀ := by
    change ((τ₀ σ).viaEmbedding cast₁) (cast₁ last₀) = _
    rw [Perm.viaEmbedding_apply, fixed]
  have cov₀ := physicalCopyPairTest_covariant R square braid self fix (τ₀ σ)
    (cast₀ (Fin.last n)) last₀
  rw [yes, fixed] at cov₀
  have cov₁ := physicalCopyPairTest_covariant R square braid self fix (τ₁ (τ₀ σ))
    (cast₁ (cast₀ (Fin.last n))) (cast₁ last₀)
  rw [yes', fixed'] at cov₁
  rw [← cov₀, ← cov₁]
  unfold conjugateByPermutation
  have inv : ρ₁ (τ₁ (τ₀ σ)⁻¹) * D = D * ρ₀ (τ₀ σ)⁻¹ := by
    simpa only [map_inv] using copyLast_prefixExchange R square braid σ⁻¹
  simp only [Matrix.mul_assoc]
  rw [← map_inv τ₁, inv, ← Matrix.mul_assoc (E₁ _ _) D, copyLast_consecutive R square braid self fix natural,
    Matrix.mul_assoc, ← Matrix.mul_assoc (ρ₁ _) D, copyLast_prefixExchange R square braid,
    Matrix.mul_assoc]

include self fix natural in
/-- Adding a COPY at the final port preserves the action of every
physical equality test among the previous ports. -/
theorem physicalCopyPairTest_copyLast (i j : Fin (n + 2)) :
    E₁ (cast₁ i) (cast₁ j) * D = D * E₀ i j := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · rw [physicalCopyPairTest_symm R square braid self fix (cast₁ last₀),
        physicalCopyPairTest_symm R square braid self fix last₀]
      exact copyLast_prefixAndLast R square braid self fix natural j
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · exact copyLast_prefixAndLast R square braid self fix natural i
    · cases n with
      | zero =>
        have same : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        rw [same]
        simp
      | succ k =>
        let f : Fin (k + 2) ↪ Fin (k + 3) := Fin.castSuccEmb
        let g : Fin (k + 3) ↪ Fin (k + 4) := Fin.castSuccEmb
        have embed : PreservesConsecutivePorts f := by intro a; rfl
        have embed' : PreservesConsecutivePorts (f.trans g) := by intro a; rfl
        change physicalCopyPairTest R square braid ((f.trans g) i) ((f.trans g) j) * _ =
          _ * physicalCopyPairTest R square braid (f i) (f j)
        rw [← physicalCopyPairTest_localize R square braid self fix natural _ embed' i j,
          ← physicalCopyPairTest_localize R square braid self fix natural _ embed i j]
        apply copyLastWireMatrix_localize
        rintro ⟨a, ha⟩
        exact Fin.castSucc_ne_last a ha

end SymPlGH.CopyPartition

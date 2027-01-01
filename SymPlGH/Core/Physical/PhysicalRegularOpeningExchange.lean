module

public import SymPlGH.Core.Physical.PhysicalRegularFinalSlotExchange
public import SymPlGH.Core.Physical.PhysicalRegularTwoWireOpening

/-!
# Exchange on the opened regular code

The pair of copied old slots can be relabelled to the last two
positions. This relabelling is disjoint from the exchange of the
new wires. If both copies come from one slot, the copied diagonal
is fixed.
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

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "V" => physicalRegularTwoSlotCopy (n := n) R square braid self fix natural
local notation "B" => physicalRegularTwoWireOpening (n := n) R square braid self fix natural
local notation "D₀" => copyLastWireMatrix (C := C) (K := ℂ) (n := 0)
local notation "D₊" => copyLastWireMatrix (C := C) (K := ℂ) (n := n + 2)
local notation "T" => placedExchange R (Fin.last (n + 2))
local notation "f" => (Fin.castSuccEmb : Fin (n + 2) ↪ Fin (n + 3))
local notation "g" => (Fin.castSuccEmb : Fin (n + 3) ↪ Fin (n + 4))
local notation "ρ₀" => physicalExchangeRepresentation (n := n + 1) R square braid
local notation "ρ₂" => physicalExchangeRepresentation (n := n + 3) R square braid
local notation "lift₁" => Perm.viaEmbeddingHom f
local notation "lift₂" => Perm.viaEmbeddingHom g
local notation "prev" => Fin.castSucc (Fin.last n)
local notation "last₀" => Fin.last (n + 1)

include fix in
private theorem placedExchange_copyLast_fixed : T * D₊ = D₊ := by
  have fixed : R * D₀ = D₀ := by
    ext y x
    rw [mul_copyLastWireMatrix]
    have constant : appendLastCopy x = fun _ => x 0 := by
      funext j
      fin_cases j <;> rfl
    change R y (appendLastCopy x) = if appendLastCopy x = y then 1 else 0
    rw [constant, fix]
    by_cases eq : y = (fun _ => x 0)
    · subst y
      simp
    · simp [eq, Ne.symm eq]
  have place : prefixWireMatrix (n + 2) R = T := by
    rw [prefixWireMatrix_eq_localize, placedExchange]
    congr 1
  simpa only [prefixWireMatrix_mul, prefixWireMatrix_copyLastWireMatrix, place] using
    congrArg (prefixWireMatrix (n + 2)) fixed

include square braid in
private theorem externalExchange_commutes_lift (σ : Perm (Fin (n + 2))) :
    Commute T (ρ₂ (lift₂ (lift₁ σ))) := by
  have move : ρ₂ (lift₂ (lift₁ σ)) = localizeMatrix (Function.Embedding.trans f g) (ρ₀ σ) := by
    rw [physicalExchangeRepresentation_viaEmbedding R square braid g (by intro a; rfl),
      physicalExchangeRepresentation_viaEmbedding R square braid f (by intro a; rfl),
      localizeMatrix_trans]
  rw [move, placedExchange]
  apply localizeMatrix_commute
  intro a b eq
  have val : n + 2 + a.val = b.val := congrArg Fin.val eq
  have := b.isLt
  omega

/-- The actual exchange of the two new code wires swaps their slot
indices in the opening. -/
theorem physicalRegularTwoSlotCopy_exchange (i j : Fin (n + 2)) :
    T * V i j = V j i := by
  by_cases same : i = j
  · subst j
    rw [physicalRegularTwoSlotCopy_same R square braid self fix natural i,
      ← Matrix.mul_assoc, placedExchange_copyLast_fixed R fix]
  · let source : Fin 2 → Fin (n + 2) := ![prev, last₀]
    let target : Fin 2 → Fin (n + 2) := ![i, j]
    have distinct : prev ≠ last₀ := Fin.castSucc_ne_last _
    have first : source.Injective := by
      intro a b eq
      fin_cases a <;> fin_cases b <;> simp_all [source, Ne.symm distinct]
    have second : target.Injective := by
      intro a b eq
      fin_cases a <;> fin_cases b <;> simp_all [target]
    obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair source target first second
    have hi : σ prev = i := hσ 0
    have hj : σ last₀ = j := hσ 1
    have along := physicalRegularTwoSlotCopy_covariant R square braid self fix natural σ prev last₀
    have back := physicalRegularTwoSlotCopy_covariant R square braid self fix natural σ last₀ prev
    rw [hi, hj] at along back
    have commute := (externalExchange_commutes_lift R square braid σ).eq
    have final := physical_regular_final_slot_exchange (n := n) R square braid self fix natural
    have move : (T * V i j) * ρ₀ σ = V j i * ρ₀ σ := by
      calc
        _ = T * (ρ₂ (lift₂ (lift₁ σ)) * V prev last₀) := by rw [Matrix.mul_assoc, ← along]
        _ = ρ₂ (lift₂ (lift₁ σ)) * (T * V prev last₀) := by
          rw [← Matrix.mul_assoc, commute, Matrix.mul_assoc]
        _ = _ := by rw [final, back]
    simpa only [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] using
      congrArg (fun X => X * ρ₀ σ⁻¹) move

/-- The two-slot opening transports the physical exchange to the
literal swap of the opened slots. -/
theorem physicalRegularOpening_exchange_matrix (full : Fintype.card C = n + 2) :
    B * T * Bᴴ = fun a b => if a.1.1 = b.1.2 ∧ a.1.2 = b.1.1 then O a.2 b.2 else 0 := by
  ext ⟨⟨i, j⟩, x⟩ ⟨⟨k, l⟩, y⟩
  have read : (B * T * Bᴴ) ((i, j), x) ((k, l), y) = ((V i j)ᴴ * T * V k l) x y := by
    simp only [physicalRegularTwoWireOpening, Matrix.mul_apply, regularSlotOpeningMatrix,
      Matrix.conjTranspose_apply, star_star]
  rw [read, Matrix.mul_assoc, physicalRegularTwoSlotCopy_exchange R square braid self fix natural,
    physicalRegularTwoSlotCopy_adjoint_mul R square braid self fix natural full]
  by_cases same : i = l ∧ j = k <;> simp [same]

end SymPlGH.CopyPartition

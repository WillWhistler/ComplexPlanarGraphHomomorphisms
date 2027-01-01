module

public import SymPlGH.Core.IndexedPhysicalPairProjection
public import SymPlGH.Core.RegularProductMatchingCopy
public import SymPlGH.Core.CableFrobeniusIntersection

/-!
# The range projection of a physical cable COPY

The range satisfies the matching tests between its two blocks.
Their joint projection and the copied range have the same trace,
so they are equal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical

/-- If `p` holds exactly on the range of the embedding `f`, the sum over `y` of the indicator of `p
    y` is the cardinality of `X`. -/
theorem sum_indicator_eq_card_of_range {X W : Type*} [Fintype X] [Fintype W]
    (f : X ↪ W) (p : W → Prop) (read : ∀ y, p y ↔ y ∈ Set.range f) :
    (∑ y : W, if p y then (1 : ℂ) else 0) = (Fintype.card X : ℂ) := by
  have image : Finset.univ.filter p = Finset.univ.map f := by
    ext y
    simp [read]
  rw [← Finset.sum_filter, image, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_map, Finset.card_univ]

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin ((n + 2) + (n + 2)) → C)
local notation "ι" => (Fin.castAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "κ" => (Fin.natAddEmb (n + 2) : Fin (n + 2) ↪ Fin ((n + 2) + (n + 2)))
local notation "a" => (Fin.appendEquiv (n + 2) (n + 2) : H × H ≃ W)
local notation "D" => physicalCableCopy (n := n) R square braid
local notation "G" => groupedPhysicalCableCopy (n := n) R square braid
local notation "E" => indexedPhysicalPairProjection R square braid self fix natural ι κ

include self in
/-- The grouped cable copy is an isometry. -/
theorem groupedPhysicalCableCopy_adjoint_mul :
    Gᴴ * G = (1 : Matrix H H ℂ) := by
  have iso := physicalCableCopy_adjoint_mul (n := n) R square braid self
  unfold physicalCableCopy at iso
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at iso
  exact iso

include self fix natural in
/-- The matching equality tests give the range projection on
numbered ports. -/
theorem groupedPhysicalCableCopy_range :
    G * Gᴴ = E := by
  let P : Matrix W W ℂ := E
  let Q : Matrix W W ℂ := G * Gᴴ
  let p := indexedPairPartition ι κ
  have part : P = physicalPartitionProjection R square braid self fix natural p :=
    indexedPhysicalPairProjection_eq_partition R square braid self fix natural ι κ
      (fun x y h => Function.Embedding.injective ι (congrArg Prod.fst h))
  have read : P * G = G := indexedPhysicalPairProjection_absorb R square braid self fix natural ι κ G
    (groupedPhysicalCableCopy_matching_test R square braid self fix natural)
  have absorb : P * Q = Q := by
    change P * (G * Gᴴ) = G * Gᴴ
    rw [← Matrix.mul_assoc, read]
  have adjP : Pᴴ = P := by rw [part, physicalPartitionProjection_adjoint R square braid self fix natural]
  have adjQ : Qᴴ = Q := by simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have squareP : P * P = P := by
    rw [part, physicalPartitionProjection_mul R square braid self fix natural, sup_idem]
  have iso := groupedPhysicalCableCopy_adjoint_mul (n := n) R square braid self
  have squareQ : Q * Q = Q := by
    change (G * Gᴴ) * (G * Gᴴ) = G * Gᴴ
    rw [← Matrix.mul_assoc, Matrix.mul_assoc G Gᴴ G, iso, Matrix.mul_one]
  have traceQ : Q.trace = (Fintype.card H : ℂ) := by
    change (G * Gᴴ).trace = _
    rw [Matrix.trace_mul_comm G Gᴴ, iso, Matrix.trace_one]
  let dup : H ↪ W := ⟨fun x => a (x, x), fun x y equal => congrArg Prod.fst (Equiv.injective a equal)⟩
  have traceP : P.trace = (Fintype.card H : ℂ) := by
    rw [part, physicalPartitionProjection_trace_sum R square braid self fix natural]
    exact sum_indicator_eq_card_of_range dup (fun y => p ≤ Setoid.ker y) (by
      intro y
      rw [indexedPairPartition_le_ker_iff]
      obtain ⟨⟨x, z⟩, rfl⟩ := (Equiv.surjective a) y
      constructor
      · intro observe
        have equal : x = z := by
          funext i
          have test := observe i
          change Fin.append x z (i.castAdd q) = Fin.append x z (Fin.natAdd q i) at test
          simpa only [Fin.append_left, Fin.append_right] using test
        exact ⟨x, congrArg (fun u => a (x, u)) equal⟩
      · rintro ⟨u, h⟩
        have same : (u, u) = (x, z) := (Equiv.injective a) h
        have left : u = x := congrArg Prod.fst same
        have right : u = z := congrArg Prod.snd same
        subst x
        subst z
        intro i
        exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _).symm)
  exact (projection_eq_of_absorb_of_trace P Q adjP adjQ squareP squareQ absorb (traceP.trans traceQ.symm)).symm

include self fix natural in
/-- The matching equality projection in two-block coordinates. -/
theorem physicalCableCopy_range :
    D * Dᴴ = Matrix.submatrix E a a := by
  unfold physicalCableCopy
  rw [Matrix.conjTranspose_submatrix]
  have eq := Matrix.submatrix_mul_equiv G Gᴴ a (Equiv.refl H) a
  simpa only [Equiv.coe_refl, groupedPhysicalCableCopy_range R square braid self fix natural] using eq

end SymPlGH.CopyPartition

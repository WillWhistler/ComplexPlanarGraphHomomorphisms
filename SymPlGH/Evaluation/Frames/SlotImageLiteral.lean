module

public import SymPlGH.Evaluation.Frames.SlotImages
public import SymPlGH.Evaluation.Frames.SlotMoves

/-!
# The slot image of a point is the regular projection of its literal slot embedding

See Lemma 13.19 (each coordinate embedding `γ_i : D_s → K` taking a
function to its value at slot `i` intertwines the passages) and Lemma 13.15 (the crossing of two codes need not
exchange their basis vectors, but it flips the units: Diagonal lemma, "exchanges `η` with every
vector in either order").

The coherent exchange of a code moves a basis vector placed among units as a literal permutation
would (`physicalExchangeRepresentation_mulVec_point`): every crossing it passes has a unit on one of
its two strands, and the unit flips are literal. Consequently the slot image of a point `c` at slot
`j` in the regular range of a multi-sort frame (`CodeFamily.slotImageOn`) is the regular projection
of the literal slot embedding `slotEmbedding j`, the tensor product of the code units at the other
slots with the basis vector at slot `j` (`CodeFamily.slotImageOn_eq_regular`). The literal
embedding is an actual palette map at the frame cable (the units and the wire of the code), while
the regular projection is not.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The unit flip in the other order: an involutive exchange moves a basis vector on the first
wire, with a unit on the second, to the second wire. -/
theorem copyUnitFlip_symm {R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ} (square : R * R = 1)
    (flip : SatisfiesCopyUnitFlip R) (c : C) :
    R *ᵥ (fun x => if x (0 : Fin 2) = c then 1 else 0) = fun y => if y (1 : Fin 2) = c then 1 else 0 := by
  have h := congrArg (R *ᵥ ·) (flip c)
  simp only [Matrix.mulVec_mulVec, square, Matrix.one_mulVec] at h
  exact h.symm

/-- **A basis vector among units is moved literally by the coherent exchange**: for an involutive
exchange satisfying the braid relation and the unit flip, the exchange of a permutation `π` sends the
vector with the basis vector `c` at wire `k` and units elsewhere to the same vector at wire `π k`. -/
theorem physicalExchangeRepresentation_mulVec_point {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ)
    (square : R * R = 1) (braid : SatisfiesAdjacentBraid R) (flip : SatisfiesCopyUnitFlip R)
    (π : Perm (Fin (n + 1))) (k : Fin (n + 1)) (c : C) :
    physicalExchangeRepresentation R square braid π *ᵥ (fun x => if x k = c then 1 else 0) =
      fun y => if y (π k) = c then 1 else 0 := by
  let ρ : Perm (Fin (n + 1)) →* _ := physicalExchangeRepresentation R square braid
  let stable : Submonoid (Perm (Fin (n + 1))) :=
    { carrier := {τ | ∀ k c, ρ τ *ᵥ (fun x => if x k = c then (1 : ℂ) else 0) =
        fun y => if y (τ k) = c then 1 else 0}
      one_mem' := by
        intro k c
        change ρ 1 *ᵥ _ = _
        rw [map_one, Matrix.one_mulVec]
        rfl
      mul_mem' := by
        intro a b ha hb k c
        change ρ (a * b) *ᵥ _ = _
        rw [map_mul, ← Matrix.mulVec_mulVec, hb k c, ha (b k) c]
        rfl }
  have unit := SymPlGH.Evaluation.Frames.RegularMoves.fixUnit R flip
  have gen : ∀ i : Fin n, adjacentSwap i ∈ stable := by
    intro i k c
    change physicalExchangeRepresentation R square braid (adjacentSwap i) *ᵥ _ = _
    rw [physicalExchangeRepresentation_swap, placedExchange]
    set f := adjacentWirePorts i with hf
    have p0 : f 0 = i.castSucc := Fin.ext (Nat.add_zero _)
    have p1 : f 1 = i.succ := Fin.ext rfl
    funext a
    by_cases hk : k ∈ Set.range f
    · obtain ⟨p, rfl⟩ := hk
      have hv : (fun x : Fin (n + 1) → C => if x (f p) = c then (1 : ℂ) else 0) =
          fun b => (fun y : Fin 2 → C => if y p = c then (1 : ℂ) else 0) (b ∘ f) *
            (fun _ : {j // j ∉ Set.range f} → C => (1 : ℂ)) (fun j => b j.val) := by
        funext b; simp
      rw [hv]
      refine (localizeMatrix_mulVec_factor f R (fun y : Fin 2 → C => if y p = c then (1 : ℂ) else 0)
        (fun _ => (1 : ℂ)) a).trans ?_
      rw [mul_one]
      fin_cases p
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [copyUnitFlip_symm square flip c]
        simp only [Function.comp_apply, p0, p1, adjacentSwap, swap_apply_left]
      · simp only [Fin.mk_one, Fin.isValue]
        rw [flip c]
        simp only [Function.comp_apply, p0, p1, adjacentSwap, swap_apply_right]
    · have hv : (fun x : Fin (n + 1) → C => if x k = c then (1 : ℂ) else 0) =
          fun b => (fun _ : Fin 2 → C => (1 : ℂ)) (b ∘ f) *
            (fun w : {j // j ∉ Set.range f} → C => if w ⟨k, hk⟩ = c then (1 : ℂ) else 0)
              (fun j => b j.val) := by
        funext b; simp
      rw [hv]
      refine (localizeMatrix_mulVec_factor f R (fun _ : Fin 2 → C => (1 : ℂ))
        (fun w : {j // j ∉ Set.range f} → C => if w ⟨k, hk⟩ = c then (1 : ℂ) else 0) a).trans ?_
      rw [unit, one_mul]
      have h0 : k ≠ i.castSucc := fun h => hk ⟨0, by rw [p0, h]⟩
      have h1 : k ≠ i.succ := fun h => hk ⟨1, by rw [p1, h]⟩
      simp only [adjacentSwap, swap_apply_of_ne_of_ne h0 h1]
  have top : stable = ⊤ := by
    rw [eq_top_iff, ← adjacentSwap_closure n, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact gen i
  have mem : π ∈ stable := by rw [top]; trivial
  exact mem k c

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv
open scoped Matrix Kronecker

/-- **The literal slot embedding** `γ_j` of a frame (Lemma 13.19): the basis vector at
slot `j`, the units of the codes at the other slots; in coordinates `γ_j (t, x) = [t_j = x]`. -/
def slotEmbedding {N : ℕ} {C : Fin N → Type} [∀ i, DecidableEq (C i)] (j : Fin N) :
    Matrix (∀ i, C i) (C j) ℂ :=
  Matrix.of fun t x => if t j = x then 1 else 0

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {n : ℕ} (sort : Fin (n + 2) → σ)

/-- The fused slot point is the regular projection of the literal slot vector of the fused code. -/
theorem fusedSlotPoint_eq_regular (c : F.Pt) (j : Fin (n + 2)) :
    F.fusedSlotPoint c j = F.fQ n * Matrix.of fun (v : Fin (n + 2) → F.Pt) (_ : Unit) =>
      if v j = c then (1 : ℂ) else 0 := by
  have last : horizontalCableMatrix (cableUnitMatrix (C := F.Pt) (n + 1))
      (1 : Matrix (Fin 1 → F.Pt) (Fin 1 → F.Pt) ℂ) * oneWireBasisPoint (fun _ => c) =
      Matrix.of fun (v : Fin (n + 2) → F.Pt) (_ : Unit) => if v (Fin.last (n + 1)) = c then (1 : ℂ) else 0 := by
    rw [RegularMoves.units_eq_append]
    ext v u
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ => c)]
    · simp only [appendWireMatrix_apply, oneWireBasisPoint, Matrix.of_apply, ite_true, mul_one]
      simp [cableUnitMatrix]
    · intro y _ hy
      simp only [oneWireBasisPoint, Matrix.of_apply]
      simp [hy]
    · simp
  have move := physicalExchangeRepresentation_mulVec_point F.fR F.fR_square F.fR_braid F.fR_flip
    (swap (Fin.last (n + 1)) j) (Fin.last (n + 1)) c
  rw [swap_apply_left] at move
  unfold fusedSlotPoint physicalRegularSlotPoint physicalRegularSlotMap
  rw [Matrix.mul_assoc, Matrix.mul_assoc, last]
  congr 1
  ext v u
  have e := congrFun move v
  simp only [Matrix.mulVec, dotProduct] at e
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact e

/-- **The literal slot column of the code `s` at slot `j`** on the frame on `sort`:
`(t, x) ↦ [⟨sort j, t_j⟩ = ⟨s, x⟩]`. At `s = sort j` it is the literal slot embedding
(`slotColumn_self`); at another sort it vanishes. -/
def slotColumn {N : ℕ} (sort : Fin N → σ) (j : Fin N) (s : σ) : Matrix (F.Tup sort) (F.X s) ℂ :=
  Matrix.of fun t x => if (⟨sort j, t j⟩ : F.Pt) = ⟨s, x⟩ then 1 else 0

/-- The slot column of a slot at its own sort is the literal slot embedding. -/
theorem slotColumn_self {N : ℕ} (sort : Fin N → σ) (j : Fin N) :
    F.slotColumn sort j (sort j) = slotEmbedding (C := fun i => F.X (sort i)) j := by
  ext t x
  simp [slotColumn, slotEmbedding]

/-- The sector of the literal fused slot vector of a point `⟨s, x⟩` is the literal slot column. -/
theorem sectorMat_slotVector (j : Fin (n + 2)) (s : σ) (x : F.X s) :
    (F.sectorMat sort)ᴴ * (Matrix.of fun (v : Fin (n + 2) → F.Pt) (_ : Unit) =>
      if v j = ⟨s, x⟩ then (1 : ℂ) else 0) = (F.slotColumn sort j s).submatrix id (fun _ : Unit => x) := by
  ext t u
  rw [Matrix.mul_apply, Finset.sum_eq_single (F.sectorEmb sort t)]
  · simp only [sectorMat, slotColumn, sectorEmb, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.submatrix_apply, id, ite_true, star_one, one_mul]
    exact if_congr Iff.rfl rfl rfl
  · intro v _ hv
    simp [sectorMat, hv]
  · simp

/-- **The slot image of a point is the regular projection of its literal slot column**
(Lemma 13.19): `z_j(x) = O γ_j(e_x)` on the frame on `sort`. -/
theorem slotImageOn_eq_regular (j : Fin (n + 2)) (s : σ) (x : F.X s) :
    F.slotImageOn sort j ⟨s, x⟩ =
      F.regularProjectionOn sort * (F.slotColumn sort j s).submatrix id (fun _ : Unit => x) := by
  have hJJ : F.sectorMat sort * (F.sectorMat sort)ᴴ = F.sortProjection sort := F.sectorMat_range sort
  have hJΛ : (F.sectorMat sort)ᴴ * F.sortProjection sort = (F.sectorMat sort)ᴴ := by
    rw [← hJJ, ← Matrix.mul_assoc, F.sectorMat_iso sort, Matrix.one_mul]
  rw [slotImageOn, fusedSlotPoint_eq_regular, ← sectorMat_slotVector F sort j s x, regularProjectionOn]
  change _ = (F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort * _
  set V : Matrix (Fin (n + 2) → F.Pt) Unit ℂ := Matrix.of fun v _ => if v j = ⟨s, x⟩ then 1 else 0
  calc (F.sectorMat sort)ᴴ * (F.fQ n * V)
      = (F.sectorMat sort)ᴴ * F.sortProjection sort * F.fQ n * V := by rw [hJΛ, Matrix.mul_assoc]
    _ = (F.sectorMat sort)ᴴ * (F.fQ n * F.sortProjection sort) * V := by
        rw [F.fusedRegular_sortProjection n sort]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hJJ]; simp only [Matrix.mul_assoc]

end CodeFamily

end SymPlGH.Evaluation.Frames

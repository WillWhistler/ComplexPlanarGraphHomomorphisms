module

public import SymPlGH.Evaluation.Frames.SlotResolutionExists
public import SymPlGH.Evaluation.Frames.CompressedPassageProduct
public import SymPlGH.Evaluation.Frames.RegularProjection
public import SymPlGH.Core.Physical.PhysicalRegularPassage
public import SymPlGH.Core.OrderedTwoPortPassage

/-!
# Rule 2 of (Lemma 13.27): the cables intertwine the slot permutations

Lemma 13.27: `α_g` moving factor `i` to `g_s(i)` is a unitary algebra automorphism with
`α_g γ_i = γ_{g_s(i)}`, and the cables intertwine it; at a passage `(I ⊗ π_h) χ_Y (π_g^* ⊗ I)` vanishes for
`h ≠ g` and is the identity `W_g` for `h = g`, by moving `α_h` back through `c_Y`.

For a carrier `P` of the family the passage of the frame on `sort` through `P` is the cable of the
code passages (`framePassage`). In the fused code it is the cable of the fused passage read on the
sector (`framePassage_eq_fused`). The cable of the fused passage commutes with the coherent
exchanges (the half-braid of the fused code with itself through `P`), with the fused regular
projection (`cable_regular` of the one-code library, applied to the fused code), and with
the sort projections (the passage keeps the sorts).

* `slotExchange_cable`: the cable intertwines the slot exchanges, `c (S_g ⊗ 1) = (1 ⊗ S_g) c`.
* `framePassage_regular`: the cable commutes with the regular projection.
* For a slot resolution `R`: `R.comm` (the cable commutes with `ι ιᴴ`), `R.mulIn` (the product of
  two elements of the regular range lies in the range), `R.passage_slotAction` (the compressed
  passage `compPass` intertwines `α`, in the form of `RecordDatum.Laws.passage_slotAction`), and
  `compMul_eq_compMulOf`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened Equiv Finset
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

/-- The fused cable only connects tuples with equal sorts. -/
theorem cableBlocks_fusedPass_ne_zero : ∀ {k : ℕ} (a c : Fin k → F.Pt) (y z : Y),
    cableBlocks (fun _ : Fin k => F.fusedPass P) a c y z ≠ 0 → ∀ i, (a i).1 = (c i).1
  | 0, a, c, y, z, _ => fun i => i.elim0
  | k + 1, a, c, y, z, h => by
    rw [cableBlocks_succ, Matrix.mul_apply] at h
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : F.carrierBlock P (a 0) (c 0) y w ≠ 0 := left_ne_zero_of_mul hw
    have h2 := cableBlocks_fusedPass_ne_zero (fun i => a i.succ) (fun i => c i.succ) w z
      (right_ne_zero_of_mul hw)
    intro i
    refine Fin.cases ?_ (fun j => h2 j) i
    by_contra hne
    exact h1 (by rw [F.carrierBlock_ne P (Ne.symm hne)]; rfl)

/-- On tuples of given sorts the fused cable is the cable of the code passages. -/
theorem cableBlocks_fusedPass_sector : ∀ {k : ℕ} (w : Fin k → σ) (a c : ∀ i, F.X (w i)),
    cableBlocks (fun _ : Fin k => F.fusedPass P) (fun i => (⟨w i, a i⟩ : F.Pt))
        (fun i => (⟨w i, c i⟩ : F.Pt)) = cableBlocks (fun i => P.pass (w i)) a c
  | 0, w, a, c => by simp [cableBlocks]
  | k + 1, w, a, c => by
    rw [cableBlocks_succ, cableBlocks_fusedPass_sector (fun i => w i.succ) (fun i => a i.succ)
      (fun i => c i.succ), passageBlock_fusedPass, carrierBlock_mk, cableBlocks_succ]

variable {n : ℕ} (sort : Fin (n + 2) → σ)

/-- The cable of the fused passage over `n + 2` slots. -/
abbrev fusedCable (n : ℕ) : Matrix (Y × (Fin (n + 2) → F.Pt)) ((Fin (n + 2) → F.Pt) × Y) ℂ :=
  orderedCablePassage (F.fusedPass P) (n + 2)

/-- The entries of the fused cable of a carrier are the cable blocks of its fused passage. -/
theorem fusedCable_apply (y : Y) (v w : Fin (n + 2) → F.Pt) (z : Y) :
    F.fusedCable P n (y, v) (w, z) = cableBlocks (fun _ : Fin (n + 2) => F.fusedPass P) v w y z := rfl

/-- **The passage of the frame is the fused cable on the sector.** -/
theorem framePassage_eq_fused :
    F.framePassage P sort = ((1 : Matrix Y Y ℂ) ⊗ₖ (F.sectorMat sort)ᴴ) * F.fusedCable P n *
      (F.sectorMat sort ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨y, x⟩ ⟨x', z⟩
  simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, conjTranspose_apply, sectorMat, of_apply,
    apply_ite star, star_one, star_zero, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  rw [fusedCable_apply]
  change cablePass (fun i => P.pass (sort i)) (y, x) (x', z) = _
  rw [cablePass, ← F.cableBlocks_fusedPass_sector P sort x x']
  rfl

/-- The fused cable of a carrier intertwines every slot exchange. -/
theorem fusedCable_exchange (π : Perm (Fin (n + 2))) :
    F.fusedCable P n * (F.fρ n π ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ n π) * F.fusedCable P n :=
  physicalExchangeRepresentation_passNatural F.fR F.fR_square F.fR_braid (F.fusedCable P n)
    (fun i => (F.fusedPass_braid P).ordered_exchange_square.localize_adjacent_wire_ports
      (F.fusedPass P) F.fR i) π

/-- The fused cable of a carrier intertwines the regular projection. -/
theorem fusedCable_regular :
    F.fusedCable P n * (F.fQ n ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.fQ n) * F.fusedCable P n :=
  F.fused.cable_regular () (F.fusedCarrier P) n

/-- The fused cable of a carrier intertwines the sort projection of every sort word. -/
theorem fusedCable_sector :
    F.fusedCable P n * (F.sortProjection sort ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.sortProjection sort) * F.fusedCable P n := by
  ext ⟨y, v⟩ ⟨w, z⟩
  simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, sortProjection, diagonal_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
    sum_ite_eq', mem_univ, ite_true]
  by_cases h : F.fusedCable P n (y, v) (w, z) = 0
  · simp [h]
  · have hs := F.cableBlocks_fusedPass_ne_zero P v w y z h
    have e : (∀ i, (w i).1 = sort i) ↔ (∀ i, (v i).1 = sort i) := by
      constructor
      · intro hw i; rw [hs i, hw]
      · intro hv i; rw [← hs i, hv]
    simp only [e]
    split_ifs <;> simp

/-- A matrix natural for the fused cable gives, read on the sector, a matrix natural for the
passage of the frame. -/
theorem framePassage_restrict (A : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)
    (hA : F.fusedCable P n * (A ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ A) * F.fusedCable P n) :
    F.framePassage P sort * (((F.sectorMat sort)ᴴ * A * F.sectorMat sort) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((F.sectorMat sort)ᴴ * A * F.sectorMat sort)) * F.framePassage P sort := by
  have hJJ : F.sectorMat sort * (F.sectorMat sort)ᴴ = F.sortProjection sort := F.sectorMat_range sort
  have hJiso : (F.sectorMat sort)ᴴ * F.sectorMat sort = 1 := F.sectorMat_iso sort
  have hJΛ : (F.sectorMat sort)ᴴ * F.sortProjection sort = (F.sectorMat sort)ᴴ := by
    rw [← hJJ, ← Matrix.mul_assoc, hJiso, Matrix.one_mul]
  have hΛJ : F.sortProjection sort * F.sectorMat sort = F.sectorMat sort := by
    rw [← hJJ, Matrix.mul_assoc, hJiso, Matrix.mul_one]
  have hC := F.fusedCable_sector P sort
  have ko : ∀ {U V W : Type} [Fintype V] (X : Matrix U V ℂ) (Z : Matrix V W ℂ),
      (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) = (X * Z) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intros; rw [← mul_kronecker_mul, Matrix.one_mul]
  have ok : ∀ {U V W : Type} [Fintype V] (X : Matrix U V ℂ) (Z : Matrix V W ℂ),
      ((1 : Matrix Y Y ℂ) ⊗ₖ X) * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) = (1 : Matrix Y Y ℂ) ⊗ₖ (X * Z) := by
    intros; rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [framePassage_eq_fused]
  set J := F.sectorMat sort
  set Λ := F.sortProjection sort
  set C := F.fusedCable P n
  have kJ : (J ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Jᴴ * A * J) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (Λ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * (J ⊗ₖ (1 : Matrix Y Y ℂ))) := by
    rw [ko, ko, ko, ← hJJ]; simp only [Matrix.mul_assoc]
  have kJ' : ((1 : Matrix Y Y ℂ) ⊗ₖ (Jᴴ * A * J)) * ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (Jᴴ * A)) * ((1 : Matrix Y Y ℂ) ⊗ₖ Λ) := by
    rw [ok, ok, ← hJJ]; simp only [Matrix.mul_assoc]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * C * (J ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((Jᴴ * A * J) ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * (C * (Λ ⊗ₖ (1 : Matrix Y Y ℂ))) *
          ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * (J ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [Matrix.mul_assoc _ (J ⊗ₖ _), kJ]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ Λ)) * (C * (A ⊗ₖ (1 : Matrix Y Y ℂ))) *
          (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [hC]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (Jᴴ * A)) * C * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [ok, hJΛ, hA, ← Matrix.mul_assoc, ok]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (Jᴴ * A)) * (((1 : Matrix Y Y ℂ) ⊗ₖ Λ) * C) *
          (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← hC]; simp only [Matrix.mul_assoc, ko, hΛJ]
    _ = _ := by
        rw [← Matrix.mul_assoc, ← kJ']; simp only [Matrix.mul_assoc]

/-- Slot exchanges of sortwise slot permutations commute with the sort projection. -/
theorem fρ_slotPerm_sortProjection (g : SlotPerm (F.slotCount sort)) :
    F.fρ n (slotPerm sort g) * F.sortProjection sort =
      F.sortProjection sort * F.fρ n (slotPerm sort g) := by
  rw [F.fusedExchange_sortProjection n (slotPerm sort g) sort]
  congr 2
  funext i
  rw [← map_inv, sort_slotPerm sort]

/-- **Rule 2 of Lemma 13.27, uncompressed: the cables intertwine the slot exchanges.** -/
theorem slotExchange_cable (g : SlotPerm (F.slotCount sort)) :
    F.framePassage P sort * (F.slotExchange sort g ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.slotExchange sort g) * F.framePassage P sort :=
  F.framePassage_restrict P sort _ (F.fusedCable_exchange P (slotPerm sort g))

/-- **The cable transports the regular pattern** (Lemmas 13.19 and 13.28) on the frame of `sort`. -/
theorem framePassage_regular :
    F.framePassage P sort * (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.regularProjectionOn sort) * F.framePassage P sort :=
  F.framePassage_restrict P sort _ (F.fusedCable_regular P)

/-- A passage natural for `S` and coordinates `ι` whose range projection commutes with `S`: the
compressed passage intertwines the compression of `S`. -/
theorem compress_passNatural {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}
    (c : Matrix (Y × T) (T × Y) ℂ) (ι : Matrix T (Fin k) ℂ) (S : Matrix T T ℂ) (iso : ιᴴ * ι = 1)
    (hS : c * (S ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ S) * c)
    (hP : S * (ι * ιᴴ) = (ι * ιᴴ) * S) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ * S * ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (ιᴴ * S * ι)) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have r : ι * (ιᴴ * S * ι) = S * ι := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hP, Matrix.mul_assoc, Matrix.mul_assoc, iso,
      Matrix.mul_one]
  have l : (ιᴴ * S * ι) * ιᴴ = ιᴴ * S := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso,
      Matrix.one_mul]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ * S * ι) ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (c * (S ⊗ₖ (1 : Matrix Y Y ℂ))) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (ι ⊗ₖ _), ← mul_kronecker_mul, r, Matrix.one_mul,
          show (S * ι) ⊗ₖ (1 : Matrix Y Y ℂ) = (S ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) by
            rw [← mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hS, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
          show (1 : Matrix Y Y ℂ) ⊗ₖ (ιᴴ * S) =
            ((1 : Matrix Y Y ℂ) ⊗ₖ (ιᴴ * S * ι)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) by
            rw [← mul_kronecker_mul, Matrix.one_mul, l]]
        simp only [Matrix.mul_assoc]

/-- The compressed product `compMul` is `compMulOf` of the compressed passage. -/
theorem compMul_eq_compMulOf {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) :
    F.compMul sort ι = F.compMulOf sort ι := by
  ext t ⟨x, z⟩
  simp only [compMul, compMulOf, of_apply, Matrix.mul_apply, kronecker_apply, conjTranspose_apply,
    Fintype.sum_prod_type, sum_mul, mul_assoc]
  exact (sum_rotate_three _).symm

/-- The fused frame multiplication intertwines the regular sort projection on its left input. -/
theorem fusedMul_regular_central :
    F.fusedMul (n + 2) * ((F.sortProjection sort * F.fQ n) ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) =
      (F.sortProjection sort * F.fQ n) * F.fusedMul (n + 2) := by
  have hΛQ : F.fQ n * F.sortProjection sort = F.sortProjection sort * F.fQ n :=
    F.fusedRegular_sortProjection n sort
  have Eadj : (F.sortProjection sort * F.fQ n)ᴴ = F.sortProjection sort * F.fQ n := by
    rw [conjTranspose_mul, show (F.fQ n)ᴴ = F.fQ n from F.fused.regularProjection_adjoint () n,
      F.sortProjection_adjoint, hΛQ]
  have DE : ((F.sortProjection sort * F.fQ n) ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
      F.fD n = F.fD n * (F.sortProjection sort * F.fQ n) := by
    rw [show (F.sortProjection sort * F.fQ n) ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ) =
      (F.sortProjection sort ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
        (F.fQ n ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, F.fD_regular n,
      ← Matrix.mul_assoc, F.fD_sector n sort, Matrix.mul_assoc]
  have h := congrArg conjTranspose DE
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Eadj] at h
  rw [F.fusedMul_eq_fD n, h]

/-- Slot exchanges commute with the regular projection on the sort word. -/
theorem slotExchange_regular (g : SlotPerm (F.slotCount sort)) :
    F.slotExchange sort g * F.regularProjectionOn sort =
      F.regularProjectionOn sort * F.slotExchange sort g := by
  have hJJ : F.sectorMat sort * (F.sectorMat sort)ᴴ = F.sortProjection sort := F.sectorMat_range sort
  have hJiso : (F.sectorMat sort)ᴴ * F.sectorMat sort = 1 := F.sectorMat_iso sort
  have hJΛ : (F.sectorMat sort)ᴴ * F.sortProjection sort = (F.sectorMat sort)ᴴ := by
    rw [← hJJ, ← Matrix.mul_assoc, hJiso, Matrix.one_mul]
  have hΛJ : F.sortProjection sort * F.sectorMat sort = F.sectorMat sort := by
    rw [← hJJ, Matrix.mul_assoc, hJiso, Matrix.mul_one]
  have hρΛ := F.fρ_slotPerm_sortProjection sort g
  have hρQ : F.fρ n (slotPerm sort g) * F.fQ n = F.fQ n * F.fρ n (slotPerm sort g) :=
    physicalDistinctTupleProjection_commute F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
      F.fR_natural (slotPerm sort g)
  have hJJ' : ∀ {W : Type} (X : Matrix (Fin (n + 2) → F.Pt) W ℂ),
      F.sectorMat sort * ((F.sectorMat sort)ᴴ * X) = F.sortProjection sort * X := by
    intros; rw [← Matrix.mul_assoc, hJJ]
  have hJΛ' : ∀ {W : Type} (X : Matrix (Fin (n + 2) → F.Pt) W ℂ),
      (F.sectorMat sort)ᴴ * (F.sortProjection sort * X) = (F.sectorMat sort)ᴴ * X := by
    intros; rw [← Matrix.mul_assoc, hJΛ]
  have hρΛ' : ∀ {W : Type} (X : Matrix (Fin (n + 2) → F.Pt) W ℂ),
      F.fρ n (slotPerm sort g) * (F.sortProjection sort * X) =
        F.sortProjection sort * (F.fρ n (slotPerm sort g) * X) := by
    intros; rw [← Matrix.mul_assoc, hρΛ, Matrix.mul_assoc]
  have hρQ' : ∀ {W : Type} (X : Matrix (Fin (n + 2) → F.Pt) W ℂ),
      F.fQ n * (F.fρ n (slotPerm sort g) * X) = F.fρ n (slotPerm sort g) * (F.fQ n * X) := by
    intros; rw [← Matrix.mul_assoc, ← hρQ, Matrix.mul_assoc]
  change (F.sectorMat sort)ᴴ * F.fρ n (slotPerm sort g) * F.sectorMat sort *
      ((F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort) =
    (F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort *
      ((F.sectorMat sort)ᴴ * F.fρ n (slotPerm sort g) * F.sectorMat sort)
  simp only [Matrix.mul_assoc]
  rw [hJJ', hρΛ', hJΛ', hJJ', ← hρΛ', hΛJ, hρQ']

namespace SlotResolution

variable {F} {sort} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The cable commutes with the range projection of the coordinates** (the `comm` hypothesis of
the compressed passage). -/
theorem comm : F.framePassage P sort * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * F.framePassage P sort := by
  rw [R.range]
  exact F.framePassage_regular P sort

/-- **Rule 2 of Lemma 13.27, compressed**: the compressed passage through a carrier intertwines the
slot action, in the form of `RecordDatum.Laws.passage_slotAction`. -/
theorem passage_slotAction (g : SlotPerm (F.slotCount sort)) (y' : Y) (v u : Fin k) (y : Y) :
    ∑ t, F.compPass P sort R.ι (y', v) (t, y) * R.α g t u =
      ∑ t, R.α g v t * F.compPass P sort R.ι (y', t) (u, y) := by
  have hS : R.α g = R.ιᴴ * F.slotExchange sort g * R.ι := R.α_def g
  have hP : F.slotExchange sort g * (R.ι * R.ιᴴ) = (R.ι * R.ιᴴ) * F.slotExchange sort g := by
    rw [R.range]; exact F.slotExchange_regular sort g
  have key := compress_passNatural (F.framePassage P sort) R.ι (F.slotExchange sort g) R.iso
    (F.slotExchange_cable P sort g) hP
  rw [← hS] at key
  have e := congrFun (congrFun key (y', v)) (u, y)
  change (F.compPass P sort R.ι * (R.α g ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) (u, y) =
    (((1 : Matrix Y Y ℂ) ⊗ₖ R.α g) * F.compPass P sort R.ι) (y', v) (u, y) at e
  simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at e
  rw [Finset.sum_comm] at e
  simpa only [sum_ite_eq, mem_univ, ite_true] using e

/-- **Products of elements of the regular range lie in the range** (the `mulIn` hypothesis of the
compressed passage). -/
theorem mulIn (c : F.Tup sort) (x z : Fin k) :
    ∑ t, R.ι c t * F.compMulOf sort R.ι t (x, z) =
      ∑ e, ∑ f, F.frameMul sort c (e, f) * R.ι e x * R.ι f z := by
  have hJJ : F.sectorMat sort * (F.sectorMat sort)ᴴ = F.sortProjection sort := F.sectorMat_range sort
  have hJiso : (F.sectorMat sort)ᴴ * F.sectorMat sort = 1 := F.sectorMat_iso sort
  have hΛJ : F.sortProjection sort * F.sectorMat sort = F.sectorMat sort := by
    rw [← hJJ, Matrix.mul_assoc, hJiso, Matrix.mul_one]
  have hΛQ : F.fQ n * F.sortProjection sort = F.sortProjection sort * F.fQ n :=
    F.fusedRegular_sortProjection n sort
  set ιV := F.sectorMat sort * R.ι with hιV
  have hι : (F.sectorMat sort)ᴴ * ιV = R.ι := by rw [hιV, ← Matrix.mul_assoc, hJiso, Matrix.one_mul]
  have hJι : F.sectorMat sort * ((F.sectorMat sort)ᴴ * ιV) = ιV := by rw [hι]
  have hiso : ιVᴴ * ιV = 1 := by
    rw [hιV, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (F.sectorMat sort), hJiso,
      Matrix.one_mul, R.iso]
  have hrange : ιV * ιVᴴ = F.sortProjection sort * F.fQ n := by
    rw [hιV, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.ι, R.range,
      regularProjectionOn]
    change F.sectorMat sort * ((F.sectorMat sort)ᴴ * F.fQ n * F.sectorMat sort * (F.sectorMat sort)ᴴ) = _
    rw [Matrix.mul_assoc _ (F.sectorMat sort), hJJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ,
      Matrix.mul_assoc, hΛQ, ← Matrix.mul_assoc, show F.sortProjection sort * F.sortProjection sort =
        F.sortProjection sort from F.sortProjection_idem sort]
  have central := F.fusedMul_regular_central sort
  have h1 : F.compMulOf sort R.ι = cMul (F.fusedMul (n + 2)) ιV := by
    rw [← compMul_eq_compMulOf]
    have := F.compMul_sectorMat sort ιV hJι
    rwa [hι] at this
  have h2 : F.frameMul sort * (R.ι ⊗ₖ R.ι) =
      (F.sectorMat sort)ᴴ * (F.fusedMul (n + 2) * (ιV ⊗ₖ ιV)) := by
    rw [frameMul_eq_sectorMat, hιV, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
  have h3 : R.ι * cMul (F.fusedMul (n + 2)) ιV =
      (F.sectorMat sort)ᴴ * (F.fusedMul (n + 2) * (ιV ⊗ₖ ιV)) := by
    calc R.ι * cMul (F.fusedMul (n + 2)) ιV
        = (F.sectorMat sort)ᴴ * ((ιV * ιVᴴ) * F.fusedMul (n + 2) * (ιV ⊗ₖ ιV)) := by
          conv_lhs => rw [← hι]
          simp only [cMul, Matrix.mul_assoc]
      _ = (F.sectorMat sort)ᴴ * (F.fusedMul (n + 2) *
            (((F.sortProjection sort * F.fQ n) ⊗ₖ (1 : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ)) *
              (ιV ⊗ₖ ιV))) := by
          rw [hrange, ← central]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← mul_kronecker_mul, ← hrange, Matrix.mul_assoc, hiso, Matrix.mul_one, Matrix.one_mul]
  have key : R.ι * F.compMulOf sort R.ι = F.frameMul sort * (R.ι ⊗ₖ R.ι) := by
    rw [h1, h3, h2]
  have e := congrFun (congrFun key c) (x, z)
  simp only [Matrix.mul_apply, kronecker_apply, Fintype.sum_prod_type] at e
  simpa only [mul_assoc] using e

end SlotResolution

end SymPlGH.Evaluation.Frames.CodeFamily

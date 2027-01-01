module

public import SymPlGH.Evaluation.Odd.Fine.SlotSwapSector
public import SymPlGH.Evaluation.Odd.Record.Member.MemberPlacement
public import SymPlGH.Decision.GroupBound.SubfieldMatrices
public import SymPlGH.Core.Physical.PhysicalCopyLocality

/-!
# The regular projection in the native coordinates of the frame (Lemma 13.28, Sections 41 and 44)

Lemma 13.28 (the full frame splits by the equality patterns). The regular part `K = OA` consists of
bijective lists (Lemma 13.28), and the single joins and the insertion
have representatives over `ℚ(ζ_h)` (Sections 41 and 44).

A placement of a code family puts the frame on the slots of sorts `w` at the ordered product of the code charts
(`fCh`). Read through these charts, a matrix of the frame becomes a matrix in the native coordinates of the palette
(`fNat`). When the self-passages and the mixed exchanges of the codes, their COPY products and their wires are, read
through the charts, multiples of matrices over a subfield `T` closed under conjugation, so is every exchange of two
adjacent slots, and every pair test of the regular projection is then over `T` exactly, being idempotent:

* `fCh_succ`, `fCh_iso`, `fCh_wire`: the chart of a frame of at least two slots is the Kronecker product of the chart of
  its first slot with the chart of the others; it is isometric, and its range projection is over `T`;
* `fNat_headKron_inField`: the identity on the first slot tensored with an operator on the others reads as the range
  projection of the first chart tensored with the reading of the operator;
* `fNat_frontSwapMat`: the exchange of the first two slots reads as a multiple of a matrix over `T`;
* `sector_fTest_succ`, `sector_fTest_transfer`: the pair tests of slots after the first are the identity on the first
  slot tensored with pair tests, and the exchange of the first two slots carries the pair test of the slots `0`, `a` to
  that of `1`, `a`;
* `fNat_fTest`: **every pair test between slots of one sort reads over `T`**;
* `fNat_regularProjectionOn`: **the regular projection reads over `T`**: it is the product of the complements of the
  pair tests.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Decision.GroupBound
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- **A two-slot operator beside a rest, conjugated by three charts**: the operator read through the first two charts,
tensored with the range projection of the third. -/
theorem kron3_conj {P0 P1 Pr X0 X1 Y : Type*} [Fintype X0] [Fintype X1] [Fintype Y] [DecidableEq Y]
    (A : Matrix P0 X0 ℂ) (B : Matrix P1 X1 ℂ) (R : Matrix Pr Y ℂ) (M : Matrix (X1 × X0) (X0 × X1) ℂ) :
    (B ⊗ₖ (A ⊗ₖ R)) * (M ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X1 X0 Y).symm
        (Equiv.prodAssoc X0 X1 Y).symm * (A ⊗ₖ (B ⊗ₖ R))ᴴ =
      (((B ⊗ₖ A) * M * (A ⊗ₖ B)ᴴ) ⊗ₖ (R * Rᴴ)).submatrix (Equiv.prodAssoc P1 P0 Pr).symm
        (Equiv.prodAssoc P0 P1 Pr).symm := by
  rw [← Matrix.kronecker_assoc' B A R, ← Matrix.kronecker_assoc' A B R, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **A two-slot operator beside a rest, conjugated by three charts, without exchange.** -/
theorem kron3_conj' {P0 P1 Pr X0 X1 Y : Type*} [Fintype X0] [Fintype X1] [Fintype Y] [DecidableEq Y]
    (A : Matrix P0 X0 ℂ) (B : Matrix P1 X1 ℂ) (R : Matrix Pr Y ℂ) (M : Matrix (X0 × X1) (X0 × X1) ℂ) :
    (A ⊗ₖ (B ⊗ₖ R)) * (M ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X0 X1 Y).symm
        (Equiv.prodAssoc X0 X1 Y).symm * (A ⊗ₖ (B ⊗ₖ R))ᴴ =
      (((A ⊗ₖ B) * M * (A ⊗ₖ B)ᴴ) ⊗ₖ (R * Rᴴ)).submatrix (Equiv.prodAssoc P0 P1 Pr).symm
        (Equiv.prodAssoc P0 P1 Pr).symm := by
  rw [← Matrix.kronecker_assoc' A B R, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

/-- `kron3_conj` read through equivalences of the pins and of the tuples of three charts. -/
theorem kron3_sub {P0 P1 Pr X0 X1 Y α α' β β' : Type*} [Fintype X0] [Fintype X1] [Fintype Y] [DecidableEq Y]
    [Fintype β] [Fintype β'] (A : Matrix P0 X0 ℂ) (B : Matrix P1 X1 ℂ) (R : Matrix Pr Y ℂ)
    (M : Matrix (X1 × X0) (X0 × X1) ℂ) (P' : α' ≃ P1 × (P0 × Pr)) (Q' : β' ≃ X1 × (X0 × Y))
    (P : α ≃ P0 × (P1 × Pr)) (Q : β ≃ X0 × (X1 × Y)) :
    (B ⊗ₖ (A ⊗ₖ R)).submatrix P' Q' * ((M ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X1 X0 Y).symm
        (Equiv.prodAssoc X0 X1 Y).symm).submatrix Q' Q * ((A ⊗ₖ (B ⊗ₖ R)).submatrix P Q)ᴴ =
      ((((B ⊗ₖ A) * M * (A ⊗ₖ B)ᴴ) ⊗ₖ (R * Rᴴ)).submatrix (Equiv.prodAssoc P1 P0 Pr).symm
        (Equiv.prodAssoc P0 P1 Pr).symm).submatrix P' P := by
  rw [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, kron3_conj]

/-- `kron3_conj'` read through equivalences of the pins and of the tuples of three charts. -/
theorem kron3_sub' {P0 P1 Pr X0 X1 Y α β : Type*} [Fintype X0] [Fintype X1] [Fintype Y] [DecidableEq Y]
    [Fintype β] (A : Matrix P0 X0 ℂ) (B : Matrix P1 X1 ℂ) (R : Matrix Pr Y ℂ) (M : Matrix (X0 × X1) (X0 × X1) ℂ)
    (P : α ≃ P0 × (P1 × Pr)) (Q : β ≃ X0 × (X1 × Y)) :
    (A ⊗ₖ (B ⊗ₖ R)).submatrix P Q * ((M ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X0 X1 Y).symm
        (Equiv.prodAssoc X0 X1 Y).symm).submatrix Q Q * ((A ⊗ₖ (B ⊗ₖ R)).submatrix P Q)ᴴ =
      ((((A ⊗ₖ B) * M * (A ⊗ₖ B)ᴴ) ⊗ₖ (R * Rᴴ)).submatrix (Equiv.prodAssoc P0 P1 Pr).symm
        (Equiv.prodAssoc P0 P1 Pr).symm).submatrix P P := by
  rw [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, kron3_conj']

/-- A two-slot operator conjugated by two charts read through equivalences. -/
theorem kron2_sub {P0 P1 X0 X1 α β : Type*} [Fintype X0] [Fintype X1] [Fintype β]
    (A : Matrix P0 X0 ℂ) (B : Matrix P1 X1 ℂ) (M : Matrix (X0 × X1) (X0 × X1) ℂ) (P : α ≃ P0 × P1)
    (Q : β ≃ X0 × X1) :
    (A ⊗ₖ B).submatrix P Q * M.submatrix Q Q * ((A ⊗ₖ B).submatrix P Q)ᴴ =
      ((A ⊗ₖ B) * M * (A ⊗ₖ B)ᴴ).submatrix P P := by
  rw [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

namespace SlotPlacementData

variable (S : SlotPlacementData D F (Rp := Rp))

/-- **The chart of the frame on the slots of sorts `w`**: the ordered product of the code charts. -/
abbrev fCh {N : ℕ} (w : Fin (N + 1) → D.sorts) :
    Matrix (Fin (len (frameCableWord (fun i => S.codeWord (w i)))) → Fin qP ⊕ Fin qP) (F.Tup w) ℂ :=
  frameCableChart (fun i => S.codeWord (w i)) (fun i => S.codeChart (w i))

/-- **The native reading of a matrix of frames**: through the charts of the two frames. -/
abbrev fNat {N : ℕ} (w w' : Fin (N + 1) → D.sorts) (A : Matrix (F.Tup w') (F.Tup w) ℂ) :
    Matrix (Fin (len (frameCableWord (fun i => S.codeWord (w' i)))) → Fin qP ⊕ Fin qP)
      (Fin (len (frameCableWord (fun i => S.codeWord (w i)))) → Fin qP ⊕ Fin qP) ℂ :=
  S.fCh w' * A * (S.fCh w)ᴴ

/-- The native chart of a word of sorts is an isometry. -/
theorem fCh_iso {N : ℕ} (w : Fin (N + 1) → D.sorts) : (S.fCh w)ᴴ * S.fCh w = 1 :=
  frameCableChart_isometry _ _ fun i => S.codeIso (w i)

/-- The product of a matrix with its adjoint, read through an equivalence of the columns. -/
theorem submatrix_mul_conjTranspose_submatrix {m n m' n' : Type*} [Fintype n] [Fintype n'] (M : Matrix m n ℂ)
    (r : m' → m) (e : n' ≃ n) : M.submatrix r e * (M.submatrix r e)ᴴ = (M * Mᴴ).submatrix r r := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv e _ _ fun x => rfl

variable {T : IntermediateField ℚ ℂ}

/-- **The range projection of the chart of a frame is over `T`** when those of the code charts are. -/
theorem fCh_wire (hwire : ∀ s, InField T (S.codeChart s * (S.codeChart s)ᴴ)) :
    ∀ {N : ℕ} (w : Fin (N + 1) → D.sorts), InField T (S.fCh w * (S.fCh w)ᴴ)
  | 0, w => by
    have h := (hwire (w 0)).submatrix id id
    rw [← submatrix_mul_conjTranspose_submatrix (e := oneSlotEquiv (fun i => F.X (w i)))] at h
    exact h
  | N + 1, w => by
    have h := ((hwire (w 0)).kronecker (fCh_wire hwire (fun i => w i.succ))).submatrix
      (Fin.appendEquiv _ _).symm (Fin.appendEquiv _ _).symm
    rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker,
      ← submatrix_mul_conjTranspose_submatrix (e := (Fin.consEquiv (fun i => F.X (w i))).symm)] at h
    exact h

/-- The identity on the first slot tensored with an operator on the others, as a Kronecker product. -/
theorem headKron_eq {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) (A : Matrix (F.Tup (tailSort w)) (F.Tup (tailSort w)) ℂ) :
    F.headKron w A = ((1 : Matrix (F.X (w 0)) (F.X (w 0)) ℂ) ⊗ₖ A).submatrix
      (Fin.consEquiv (fun i => F.X (w i))).symm (Fin.consEquiv (fun i => F.X (w i))).symm := by
  ext x y
  simp only [headKron, Matrix.of_apply, Matrix.submatrix_apply]
  change (if x 0 = y 0 then A (Fin.tail x) (Fin.tail y) else 0) =
    (if x 0 = y 0 then (1 : ℂ) else 0) * A (Fin.tail x) (Fin.tail y)
  split_ifs <;> simp

/-- **The identity on the first slot tensored with an operator on the others reads over `T`** when the operator does and
the range projection of the first code chart is over `T`. -/
theorem fNat_headKron_inField (hwire : ∀ s, InField T (S.codeChart s * (S.codeChart s)ᴴ)) {n : ℕ}
    (w : Fin ((n + 1) + 2) → D.sorts) {A : Matrix (F.Tup (tailSort w)) (F.Tup (tailSort w)) ℂ}
    (hA : InField T (S.fNat (tailSort w) (tailSort w) A)) : InField T (S.fNat w w (F.headKron w A)) := by
  rw [headKron_eq]
  have h := ((hwire (w 0)).kronecker hA).submatrix (Fin.appendEquiv _ _).symm (Fin.appendEquiv _ _).symm
  have e : (S.codeChart (w 0) ⊗ₖ S.fCh (tailSort w)).submatrix (Fin.appendEquiv _ _).symm
        (Fin.consEquiv (fun i => F.X (w i))).symm *
      ((1 : Matrix (F.X (w 0)) (F.X (w 0)) ℂ) ⊗ₖ A).submatrix (Fin.consEquiv (fun i => F.X (w i))).symm
        (Fin.consEquiv (fun i => F.X (w i))).symm *
      ((S.codeChart (w 0) ⊗ₖ S.fCh (tailSort w)).submatrix (Fin.appendEquiv _ _).symm
        (Fin.consEquiv (fun i => F.X (w i))).symm)ᴴ =
      ((S.codeChart (w 0) * (S.codeChart (w 0))ᴴ) ⊗ₖ S.fNat (tailSort w) (tailSort w) A).submatrix
        (Fin.appendEquiv _ _).symm (Fin.appendEquiv _ _).symm := by
    rw [Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [← e] at h
  exact h

/-- **The pair test of two slots after the first** is the identity on the first slot tensored with their pair test, on
the sector. -/
theorem sector_fTest_succ {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) (i j : Fin (n + 2)) :
    (F.sectorMat w)ᴴ * F.fTest (n + 1) i.succ j.succ * F.sectorMat w =
      F.headKron w ((F.sectorMat (tailSort w))ᴴ * F.fTest n i j * F.sectorMat (tailSort w)) := by
  have h := physicalCopyPairTest_localize F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
    (Fin.succEmb (n + 2)) (succEmb_consecutive (n + 1)) i j
  rw [show F.fTest (n + 1) i.succ j.succ = localizeMatrix (Fin.succEmb (n + 2)) (F.fTest n i j) from h.symm]
  exact F.sectorMat_localize_succ w _

/-- **The exchange of the first two slots carries the pair test of the slots `0`, `a` to that of `1`, `a`**, on the
sectors. -/
theorem sector_fTest_transfer {m : ℕ} (w : Fin (m + 2) → D.sorts) {a : Fin (m + 2)} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (F.sectorMat w)ᴴ * F.fTest m 0 a * F.sectorMat w =
      (F.frontSwapMat w)ᴴ * ((F.sectorMat (frontSwap w))ᴴ * F.fTest m 1 a * F.sectorMat (frontSwap w)) *
        F.frontSwapMat w := by
  set ρ := F.fρ m (Equiv.swap 0 1) with hρ
  have cov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    (Equiv.swap (0 : Fin (m + 2)) 1) 0 a
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha0 ha1] at cov
  have hcov : ρ * F.fTest m 0 a * ρᴴ = F.fTest m 1 a := by
    rw [hρ, F.fρ_conjTranspose]
    exact cov
  have hΛ : ρᴴ * (F.sectorMat (frontSwap w) * (F.sectorMat (frontSwap w))ᴴ) * ρ = F.sortProjection w := by
    rw [F.sectorMat_range, Matrix.mul_assoc, ← F.fρ_swap_sortProjection, ← Matrix.mul_assoc, hρ,
      F.fρ_conjTranspose_mul, Matrix.one_mul]
  have hJΛ : (F.sectorMat w)ᴴ * F.sortProjection w = (F.sectorMat w)ᴴ := F.regularProjectionOn_sortProjection w
  have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
    rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
  rw [← hcov]
  unfold frontSwapMat
  rw [← hρ]
  calc (F.sectorMat w)ᴴ * F.fTest m 0 a * F.sectorMat w
      = (F.sectorMat w)ᴴ * F.sortProjection w * F.fTest m 0 a * (F.sortProjection w * F.sectorMat w) := by
        rw [hJΛ, hΛJ]
    _ = _ := by
        rw [← hΛ]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The pins of a frame of at least three slots, split into the first two slots and the others. -/
abbrev pins3 {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) :
    (Fin (len (frameCableWord (fun i => S.codeWord (w i)))) → Fin qP ⊕ Fin qP) ≃
      (Fin (len (S.codeWord (w 0))) → Fin qP ⊕ Fin qP) × ((Fin (len (S.codeWord (w 1))) → Fin qP ⊕ Fin qP) ×
        (Fin (len (frameCableWord (fun i : Fin (n + 1) => S.codeWord (w i.succ.succ)))) → Fin qP ⊕ Fin qP)) :=
  (Fin.appendEquiv _ _).symm.trans ((Equiv.refl _).prodCongr (Fin.appendEquiv _ _).symm)

/-- The tuples of a frame of at least three slots, split into the first two slots and the others. -/
abbrev tup3 {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) :
    F.Tup w ≃ F.X (w 0) × (F.X (w 1) × F.Tup (fun i : Fin (n + 1) => w i.succ.succ)) :=
  (Fin.consEquiv (fun i => F.X (w i))).symm.trans
    ((Equiv.refl _).prodCongr (Fin.consEquiv (fun i : Fin (n + 2) => F.X (w i.succ))).symm)

/-- **The exchange of the first two slots, in Kronecker form**: the crossing of the first two codes beside the
identity of the others. -/
theorem frontSwapMat_eq {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) :
    F.frontSwapMat w = ((F.cross (w 0) (w 1) ⊗ₖ (1 : Matrix (F.Tup (fun i : Fin (n + 1) => w i.succ.succ))
      (F.Tup (fun i : Fin (n + 1) => w i.succ.succ)) ℂ)).submatrix
        (Equiv.prodAssoc (F.X (w 1)) (F.X (w 0)) _).symm (Equiv.prodAssoc (F.X (w 0)) (F.X (w 1)) _).symm).submatrix
      (tup3 (frontSwap w)) (tup3 w) := by
  ext x y
  refine Fin.consCases (fun (x₁ : F.X (w 1)) (x' : ∀ i : Fin (n + 2), F.X (frontSwap w i.succ)) => ?_) x
  refine Fin.consCases (fun (x₀ : F.X (w 0)) (ρ' : F.Tup (fun i : Fin (n + 1) => w i.succ.succ)) => ?_) x'
  refine Fin.consCases (fun (z₀ : F.X (w 0)) (y' : ∀ i : Fin (n + 2), F.X (w i.succ)) => ?_) y
  refine Fin.consCases (fun (z₁ : F.X (w 1)) (ρ : F.Tup (fun i : Fin (n + 1) => w i.succ.succ)) => ?_) y'
  rw [F.frontSwapMat_cons w x₁ x₀ ρ' z₀ z₁ ρ, CodeFamily.fR_apply]
  show _ = F.cross (w 0) (w 1) (x₁, x₀) (z₀, z₁) * (1 : Matrix (F.Tup (fun i : Fin (n + 1) => w i.succ.succ))
    (F.Tup (fun i : Fin (n + 1) => w i.succ.succ)) ℂ) ρ' ρ
  rw [Matrix.one_apply, show (![⟨w 1, x₁⟩, ⟨w 0, x₀⟩] : Fin 2 → F.Pt) 0 = ⟨w 1, x₁⟩ from rfl,
    show (![⟨w 1, x₁⟩, ⟨w 0, x₀⟩] : Fin 2 → F.Pt) 1 = ⟨w 0, x₀⟩ from rfl,
    show (![⟨w 0, z₀⟩, ⟨w 1, z₁⟩] : Fin 2 → F.Pt) 0 = ⟨w 0, z₀⟩ from rfl,
    show (![⟨w 0, z₀⟩, ⟨w 1, z₁⟩] : Fin 2 → F.Pt) 1 = ⟨w 1, z₁⟩ from rfl, F.fusedCross_mk]
  split_ifs <;> simp

/-- **The exchange of the first two slots reads as a multiple of a matrix over `T`** when the crossing of the first
two codes does and the range projections of the code charts are over `T`. -/
theorem fNat_frontSwapMat (hwire : ∀ s, InField T (S.codeChart s * (S.codeChart s)ᴴ))
    (hcross : ∀ s t, ScaledIn T ((S.codeChart t ⊗ₖ S.codeChart s) * F.cross s t * (S.codeChart s ⊗ₖ S.codeChart t)ᴴ))
    {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) : ScaledIn T (S.fNat w (frontSwap w) (F.frontSwapMat w)) := by
  have e : S.fNat w (frontSwap w) (F.frontSwapMat w) =
      ((((S.codeChart (w 1) ⊗ₖ S.codeChart (w 0)) * F.cross (w 0) (w 1) *
          (S.codeChart (w 0) ⊗ₖ S.codeChart (w 1))ᴴ) ⊗ₖ
        (S.fCh (fun i : Fin (n + 1) => w i.succ.succ) * (S.fCh (fun i : Fin (n + 1) => w i.succ.succ))ᴴ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix (S.pins3 (frontSwap w)) (S.pins3 w) := by
    rw [frontSwapMat_eq w]
    exact kron3_sub (S.codeChart (w 0)) (S.codeChart (w 1)) (S.fCh (fun i : Fin (n + 1) => w i.succ.succ))
      (F.cross (w 0) (w 1)) (S.pins3 (frontSwap w)) (tup3 (frontSwap w)) (S.pins3 w) (tup3 w)
  rw [e]
  exact (((hcross (w 0) (w 1)).kronecker (S.fCh_wire hwire _).scaled_in).submatrix _ _).submatrix _ _

/-- The diagonal of an assignment, read on a sector, is the diagonal of the assignment at the sector embedding. -/
theorem sector_diagonal {N : ℕ} (w : Fin N → D.sorts) (d : (Fin N → F.Pt) → ℂ) :
    (F.sectorMat w)ᴴ * Matrix.diagonal d * F.sectorMat w = Matrix.diagonal (fun x => d (F.sectorEmb w x)) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (F.sectorEmb w y)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (F.sectorEmb w x)]
    · simp only [Matrix.conjTranspose_apply, sectorMat, Matrix.of_apply, ite_true, star_one, one_mul, mul_one,
        Matrix.diagonal_apply]
      by_cases h : x = y
      · subst h; simp
      · have h' : F.sectorEmb w x ≠ F.sectorEmb w y := fun e => h (F.sectorEmb_injective w e)
        simp [h, h']
    · intro v _ hv
      simp [Matrix.conjTranspose_apply, sectorMat, hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro v _ hv
    simp [sectorMat, hv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The COPY product of a finite set: `e_x ⊗ e_y ↦ [x = y] e_x`. -/
def copyMat (X : Type) [DecidableEq X] : Matrix X (X × X) ℂ :=
  fun z xy => if xy.1 = z ∧ xy.2 = z then 1 else 0

/-- **The equality of a point of one code with a point of another**, as a diagonal matrix of pairs. -/
def eqD (s t : D.sorts) : Matrix (F.X s × F.X t) (F.X s × F.X t) ℂ :=
  Matrix.diagonal fun p => if (⟨s, p.1⟩ : F.Pt) = ⟨t, p.2⟩ then 1 else 0

/-- **The equality of two points of one code is the COPY product followed by its adjoint.** -/
theorem eqD_self (s : D.sorts) : eqD (F := F) s s = (copyMat (F.X s))ᴴ * copyMat (F.X s) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [eqD, Matrix.diagonal_apply, Matrix.conjTranspose_apply, copyMat, Prod.mk.injEq, Sigma.mk.inj_iff,
      heq_eq_eq, true_and]
    split_ifs <;> aesop
  · intro z _ hz
    simp [Matrix.conjTranspose_apply, copyMat, Ne.symm hz]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The equality of the points of two codes reads as a multiple of a matrix over `T`** when the codes are equal and
the COPY product of the code does. -/
theorem eqD_native (hstar : StarClosed T) (hiso : ∀ s, (S.codeChart s)ᴴ * S.codeChart s = 1)
    (hcopy : ∀ s, ScaledIn T (S.codeChart s * copyMat (F.X s) * (S.codeChart s ⊗ₖ S.codeChart s)ᴴ))
    {s t : D.sorts} (h : s = t) :
    ScaledIn T ((S.codeChart s ⊗ₖ S.codeChart t) * eqD (F := F) s t * (S.codeChart s ⊗ₖ S.codeChart t)ᴴ) := by
  subst h
  rw [eqD_self]
  have e : (S.codeChart s ⊗ₖ S.codeChart s) * ((copyMat (F.X s))ᴴ * copyMat (F.X s)) *
      (S.codeChart s ⊗ₖ S.codeChart s)ᴴ =
      (S.codeChart s * copyMat (F.X s) * (S.codeChart s ⊗ₖ S.codeChart s)ᴴ)ᴴ *
        (S.codeChart s * copyMat (F.X s) * (S.codeChart s ⊗ₖ S.codeChart s)ᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S.codeChart s)ᴴ (S.codeChart s), hiso s, Matrix.one_mul]
  rw [e]
  exact ((hcopy s).conjTranspose hstar).mul (hcopy s)

/-- The pair test of the first two slots is the equality of their points. -/
theorem fTest_zero_one (m : ℕ) : F.fTest m 0 1 = coordinateEqualityProjection 0 1 :=
  physicalCopyPairTest_first F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix

/-- **The pair test of the first two slots on a sector** is the equality of the points of the two slots. -/
theorem sector_fTest_zero_one {m : ℕ} (w : Fin (m + 2) → D.sorts) :
    (F.sectorMat w)ᴴ * F.fTest m 0 1 * F.sectorMat w =
      Matrix.diagonal (fun x => if F.sectorEmb w x 0 = F.sectorEmb w x 1 then 1 else 0) := by
  rw [fTest_zero_one]
  exact sector_diagonal w _

/-- The pair test of the first two of at least three slots, in Kronecker form. -/
theorem sector_fTest_zero_one_three {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) :
    (F.sectorMat w)ᴴ * F.fTest (n + 1) 0 1 * F.sectorMat w =
      ((eqD (w 0) (w 1) ⊗ₖ (1 : Matrix (F.Tup (fun i : Fin (n + 1) => w i.succ.succ))
        (F.Tup (fun i : Fin (n + 1) => w i.succ.succ)) ℂ)).submatrix
          (Equiv.prodAssoc (F.X (w 0)) (F.X (w 1)) _).symm (Equiv.prodAssoc (F.X (w 0)) (F.X (w 1)) _).symm).submatrix
        (tup3 w) (tup3 w) := by
  rw [sector_fTest_zero_one, eqD, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    Matrix.submatrix_diagonal_equiv, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext x
  simp only [Function.comp_apply, mul_one]
  rfl

/-- The pair test of two slots, in the coordinates of their points. -/
theorem sector_fTest_zero_one_two (w : Fin (0 + 2) → D.sorts) :
    (F.sectorMat w)ᴴ * F.fTest 0 0 1 * F.sectorMat w =
      (eqD (w 0) (w 1)).submatrix ((Fin.consEquiv (fun i => F.X (w i))).symm.trans
          ((Equiv.refl _).prodCongr (oneSlotEquiv (fun i : Fin 1 => F.X (w i.succ)))))
        ((Fin.consEquiv (fun i => F.X (w i))).symm.trans
          ((Equiv.refl _).prodCongr (oneSlotEquiv (fun i : Fin 1 => F.X (w i.succ))))) := by
  rw [sector_fTest_zero_one, eqD, Matrix.submatrix_diagonal_equiv]
  rfl

/-- A pair test on a sector is idempotent. -/
theorem sector_fTest_idem {m : ℕ} (w : Fin (m + 2) → D.sorts) (i j : Fin (m + 2)) :
    (F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w * ((F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w) =
      (F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w := by
  have hJΛ : (F.sectorMat w)ᴴ * F.sortProjection w = (F.sectorMat w)ᴴ := F.regularProjectionOn_sortProjection w
  calc (F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w * ((F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w)
      = (F.sectorMat w)ᴴ * (F.fTest m i j * F.sortProjection w) * F.fTest m i j * F.sectorMat w := by
        rw [← F.sectorMat_range w]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * F.sortProjection w * (F.fTest m i j * F.fTest m i j) * F.sectorMat w := by
        rw [F.fTest_sortProjection]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hJΛ, physicalCopyPairTest_idempotent]

/-- The native reading of a product of operators on one frame is the product of the readings. -/
theorem fNat_mul {N : ℕ} (w : Fin (N + 1) → D.sorts) (A B : Matrix (F.Tup w) (F.Tup w) ℂ) :
    S.fNat w w (A * B) = S.fNat w w A * S.fNat w w B := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (S.fCh w)ᴴ (S.fCh w), S.fCh_iso w, Matrix.one_mul]

/-- The native reading of an operator conjugated by a matrix between two frames. -/
theorem fNat_conj {N : ℕ} (w w' : Fin (N + 1) → D.sorts) (U : Matrix (F.Tup w') (F.Tup w) ℂ)
    (A : Matrix (F.Tup w') (F.Tup w') ℂ) :
    S.fNat w w (Uᴴ * A * U) = (S.fNat w w' U)ᴴ * S.fNat w' w' A * S.fNat w w' U := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (S.fCh w')ᴴ (S.fCh w'), S.fCh_iso w', Matrix.one_mul,
    ← Matrix.mul_assoc (S.fCh w')ᴴ (S.fCh w'), S.fCh_iso w', Matrix.one_mul]

/-- The native reading of the identity of a frame is the range projection of its chart. -/
theorem fNat_one {N : ℕ} (w : Fin (N + 1) → D.sorts) : S.fNat w w 1 = S.fCh w * (S.fCh w)ᴴ := by
  change S.fCh w * 1 * (S.fCh w)ᴴ = _
  rw [Matrix.mul_one]

/-- An idempotent native reading of a pair test that is a multiple of a matrix over `T` is over `T`. -/
theorem fNat_fTest_of_scaled {m : ℕ} (w : Fin (m + 2) → D.sorts) (i j : Fin (m + 2))
    (h : ScaledIn T (S.fNat w w ((F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w))) :
    InField T (S.fNat w w ((F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w)) :=
  h.inField_of_idem (by rw [← S.fNat_mul, sector_fTest_idem])

variable (hstar : StarClosed T) (hwire : ∀ s, InField T (S.codeChart s * (S.codeChart s)ᴴ))
  (hcross : ∀ s t, ScaledIn T ((S.codeChart t ⊗ₖ S.codeChart s) * F.cross s t * (S.codeChart s ⊗ₖ S.codeChart t)ᴴ))
  (hcopy : ∀ s, ScaledIn T (S.codeChart s * copyMat (F.X s) * (S.codeChart s ⊗ₖ S.codeChart s)ᴴ))

include hstar hwire hcopy in
/-- **The pair test of the first two of at least three slots of one sort reads over `T`.** -/
theorem fNat_fTest_zero_one_three {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) (h : w 0 = w 1) :
    InField T (S.fNat w w ((F.sectorMat w)ᴴ * F.fTest (n + 1) 0 1 * F.sectorMat w)) := by
  refine S.fNat_fTest_of_scaled w 0 1 ?_
  have e : S.fNat w w ((F.sectorMat w)ᴴ * F.fTest (n + 1) 0 1 * F.sectorMat w) =
      ((((S.codeChart (w 0) ⊗ₖ S.codeChart (w 1)) * eqD (F := F) (w 0) (w 1) *
          (S.codeChart (w 0) ⊗ₖ S.codeChart (w 1))ᴴ) ⊗ₖ
        (S.fCh (fun i : Fin (n + 1) => w i.succ.succ) * (S.fCh (fun i : Fin (n + 1) => w i.succ.succ))ᴴ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix (S.pins3 w) (S.pins3 w) := by
    rw [sector_fTest_zero_one_three w]
    exact kron3_sub' (S.codeChart (w 0)) (S.codeChart (w 1)) (S.fCh (fun i : Fin (n + 1) => w i.succ.succ))
      (eqD (w 0) (w 1)) (S.pins3 w) (tup3 w)
  rw [e]
  exact (((S.eqD_native hstar S.codeIso hcopy h).kronecker (S.fCh_wire hwire _).scaled_in).submatrix _ _).submatrix _ _

include hstar hcopy in
/-- **The pair test of two slots of one sort reads over `T`.** -/
theorem fNat_fTest_zero_one_two (w : Fin (0 + 2) → D.sorts) (h : w 0 = w 1) :
    InField T (S.fNat w w ((F.sectorMat w)ᴴ * F.fTest 0 0 1 * F.sectorMat w)) := by
  refine S.fNat_fTest_of_scaled w 0 1 ?_
  have e : S.fNat w w ((F.sectorMat w)ᴴ * F.fTest 0 0 1 * F.sectorMat w) =
      ((S.codeChart (w 0) ⊗ₖ S.codeChart (w 1)) * eqD (F := F) (w 0) (w 1) *
        (S.codeChart (w 0) ⊗ₖ S.codeChart (w 1))ᴴ).submatrix (Fin.appendEquiv _ _).symm (Fin.appendEquiv _ _).symm := by
    rw [sector_fTest_zero_one_two w]
    exact kron2_sub (S.codeChart (w 0)) (S.codeChart (w 1)) (eqD (w 0) (w 1)) (Fin.appendEquiv _ _).symm
      ((Fin.consEquiv (fun i => F.X (w i))).symm.trans
        ((Equiv.refl _).prodCongr (oneSlotEquiv (fun i : Fin 1 => F.X (w i.succ)))))
  rw [e]
  exact (S.eqD_native hstar S.codeIso hcopy h).submatrix _ _

include hstar hwire hcross hcopy in
/-- **Every pair test between slots of one sort reads over `T`**: the pair test of the first two slots is the COPY test;
the others are moved there by the exchange of the first two slots and by the identity on the first slot. -/
theorem fNat_fTest : ∀ (m : ℕ) (w : Fin (m + 2) → D.sorts) (i j : Fin (m + 2)), w i = w j →
    InField T (S.fNat w w ((F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w)) := by
  have hsame : ∀ (m : ℕ) (w : Fin (m + 2) → D.sorts) (i : Fin (m + 2)),
      InField T (S.fNat w w ((F.sectorMat w)ᴴ * F.fTest m i i * F.sectorMat w)) := by
    intro m w i
    rw [show F.fTest m i i = 1 from physicalCopyPairTest_same F.fR F.fR_square F.fR_braid i, Matrix.mul_one,
      F.sectorMat_iso w, S.fNat_one]
    exact S.fCh_wire hwire w
  have hsymm : ∀ (m : ℕ) (i j : Fin (m + 2)), F.fTest m i j = F.fTest m j i := fun m i j =>
    physicalCopyPairTest_symm F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix i j
  intro m
  induction m with
  | zero =>
    intro w i j hij
    by_cases h : i = j
    · subst h
      exact hsame 0 w i
    · fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact S.fNat_fTest_zero_one_two hstar hcopy w hij
      · rw [hsymm]
        exact S.fNat_fTest_zero_one_two hstar hcopy w hij.symm
      · exact absurd rfl h
  | succ m ih =>
    intro w i j hij
    have key0 : ∀ j : Fin ((m + 1) + 2), w 0 = w j →
        InField T (S.fNat w w ((F.sectorMat w)ᴴ * F.fTest (m + 1) 0 j * F.sectorMat w)) := by
      intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact hsame _ w 0
      rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
      · exact S.fNat_fTest_zero_one_three hstar hwire hcopy w hj
      · refine S.fNat_fTest_of_scaled w 0 _ ?_
        have ha0 : (j''.succ.succ : Fin ((m + 1) + 2)) ≠ 0 := Fin.succ_ne_zero _
        have ha1 : (j''.succ.succ : Fin ((m + 1) + 2)) ≠ 1 := fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e)
        have hloc : (F.sectorMat (frontSwap w))ᴴ * F.fTest (m + 1) 1 j''.succ.succ * F.sectorMat (frontSwap w) =
            F.headKron (frontSwap w) ((F.sectorMat (tailSort (frontSwap w)))ᴴ * F.fTest m 0 j''.succ *
              F.sectorMat (tailSort (frontSwap w))) :=
          sector_fTest_succ (frontSwap w) 0 j''.succ
        rw [sector_fTest_transfer w ha0 ha1, S.fNat_conj w (frontSwap w), hloc]
        have hin := S.fNat_headKron_inField hwire (frontSwap w) (ih (tailSort (frontSwap w)) 0 j''.succ hj)
        exact (((S.fNat_frontSwapMat hwire hcross w).conjTranspose hstar).mul hin.scaled_in).mul
          (S.fNat_frontSwapMat hwire hcross w)
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact key0 j hij
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rw [hsymm]
      exact key0 _ hij.symm
    · rw [sector_fTest_succ w i' j']
      exact S.fNat_headKron_inField hwire w (ih (tailSort w) i' j' hij)

/-- The product of two operators commuting with the projection of a sector, read on the sector. -/
theorem sector_mul_of_comm {m : ℕ} (w : Fin (m + 2) → D.sorts) {A B : Matrix (Fin (m + 2) → F.Pt)
    (Fin (m + 2) → F.Pt) ℂ} (hA : A * F.sortProjection w = F.sortProjection w * A) :
    (F.sectorMat w)ᴴ * (A * B) * F.sectorMat w =
      (F.sectorMat w)ᴴ * A * F.sectorMat w * ((F.sectorMat w)ᴴ * B * F.sectorMat w) := by
  have hJΛ : (F.sectorMat w)ᴴ * F.sortProjection w = (F.sectorMat w)ᴴ := F.regularProjectionOn_sortProjection w
  calc (F.sectorMat w)ᴴ * (A * B) * F.sectorMat w = (F.sectorMat w)ᴴ * F.sortProjection w * A * B * F.sectorMat w := by
        rw [hJΛ]; simp only [Matrix.mul_assoc]
    _ = (F.sectorMat w)ᴴ * (A * F.sortProjection w) * B * F.sectorMat w := by
        rw [hA]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← F.sectorMat_range w]; simp only [Matrix.mul_assoc]

include hstar hwire hcross hcopy in
/-- **The regular projection of the frame on the slots of sorts `w` reads over `T`**: it is the product over the pairs
of distinct slots of the complements of their pair tests, each of which reads over `T` or vanishes on the sector. -/
theorem fNat_regularProjectionOn {m : ℕ} (w : Fin (m + 2) → D.sorts) :
    InField T (S.fNat w w (F.regularProjectionOn w)) := by
  let _ := F.eqRing m
  have key : ∀ t : Finset (Fin (m + 2) × Fin (m + 2)),
      ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
          F.sortProjection w =
        F.sortProjection w *
          ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) ∧
      InField T (S.fNat w w ((F.sectorMat w)ᴴ *
        ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
          F.sectorMat w)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      refine ⟨by rw [OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one], ?_⟩
      rw [OneMemClass.coe_one, Matrix.mul_one, F.sectorMat_iso w, S.fNat_one]
      exact S.fCh_wire hwire w
    | insert p t hp ih =>
      rw [Finset.prod_insert hp]
      change ((1 - F.eqE m p.1 p.2 : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
          ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
            F.sortProjection w = F.sortProjection w *
          (((1 - F.eqE m p.1 p.2 : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
            ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ)) ∧
        InField T (S.fNat w w ((F.sectorMat w)ᴴ *
          (((1 - F.eqE m p.1 p.2 : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
            ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ)) *
              F.sectorMat w))
      have hval : ((1 - F.eqE m p.1 p.2 : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) =
          1 - F.fTest m p.1 p.2 := rfl
      have hcomm : (1 - F.fTest m p.1 p.2) * F.sortProjection w = F.sortProjection w * (1 - F.fTest m p.1 p.2) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, F.fTest_sortProjection]
      rw [hval]
      refine ⟨by rw [Matrix.mul_assoc, ih.1, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc], ?_⟩
      rw [sector_mul_of_comm w hcomm, S.fNat_mul]
      refine InField.mul ?_ ih.2
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, F.sectorMat_iso w]
      have hsub : S.fNat w w (1 - (F.sectorMat w)ᴴ * F.fTest m p.1 p.2 * F.sectorMat w) =
          S.fNat w w 1 - S.fNat w w ((F.sectorMat w)ᴴ * F.fTest m p.1 p.2 * F.sectorMat w) := by
        change S.fCh w * (1 - (F.sectorMat w)ᴴ * F.fTest m p.1 p.2 * F.sectorMat w) * (S.fCh w)ᴴ =
          S.fCh w * 1 * (S.fCh w)ᴴ - S.fCh w * ((F.sectorMat w)ᴴ * F.fTest m p.1 p.2 * F.sectorMat w) * (S.fCh w)ᴴ
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub, S.fNat_one]
      refine (S.fCh_wire hwire w).sub ?_
      by_cases hw : w p.1 = w p.2
      · exact S.fNat_fTest hstar hwire hcross hcopy m w p.1 p.2 hw
      · have hz : (F.sectorMat w)ᴴ * F.fTest m p.1 p.2 * F.sectorMat w = 0 := by
          have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
            rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
          rw [Matrix.mul_assoc, ← hΛJ, ← Matrix.mul_assoc (F.fTest m p.1 p.2),
            F.fTest_sortProjection_eq_zero m w hw, Matrix.zero_mul, Matrix.mul_zero]
        rw [hz]
        change InField T (S.fCh w * 0 * (S.fCh w)ᴴ)
        rw [Matrix.mul_zero, Matrix.zero_mul]
        exact InField.zero
  have h := (key (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1 ≠ p.2)).2
  rw [← F.fQ_eq_prod m] at h
  exact h

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record

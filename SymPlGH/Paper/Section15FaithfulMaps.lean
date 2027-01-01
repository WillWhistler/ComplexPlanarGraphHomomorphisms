module

public import SymPlGH.Paper.Section15PiecePassageYB
public import SymPlGH.Paper.Section15FaithfulPrintedFull
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsAlg

/-!
# Tensoring with a cut piece is faithful on the maps of bimodules (Lemma 15.73, clause (T0b))

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, for the piece `Y` of a numbered label of `J` (the
range of its projection `G`), with its left end projection `sp′` and its right end projection `sp`, and for a map
`g : 𝒩 ⊗ U → 𝒩 ⊗ U′` of bimodules between two numbered carriers:

* `afterDoubledMap`: the map `g` placed after the doubled wire, `(c^* ⊗ 1)(1 ⊗ g)(c ⊗ 1)`;
* `pieceTensor_faithful_maps_right`: for a central projection `z′ ≤ sp`, `1_{Yz′} ⊗_𝒩 g = 0` implies `z′g = 0`;
* `pieceTensor_faithful_maps_left`: for a central projection `z ≤ sp′`, `g ⊗_𝒩 1_{zY} = 0` implies `gz = 0`;
* `lemma_15_73_printed_maps`: **Lemma 15.73** as printed, with (T0b) for the maps of bimodules between two
  bimodules `𝒩 ⊗ U` and `𝒩 ⊗ U′`.

Paper: Lemma 15.73 (T0), the clause (T0b).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Even.Record
open SymPlGH.Paper.Section15Steps.StrandPass
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The adjoint of an intertwiner intertwines back**: if `h A(a) = B(a) h` for every `a`, and both families are
closed under adjoints along the same map `σ` (`A(a)^* = A(σ a)`, `B(a)^* = B(σ a)`), then `h^* B(a) = A(a) h^*`. -/
theorem conjTranspose_intertwine_of_closed {ι m n : Type} [Fintype m] [Fintype n]
    (A : ι → Matrix n n ℂ) (B : ι → Matrix m m ℂ) (σ : ι → ι)
    (hA : ∀ a, (A a)ᴴ = A (σ a)) (hB : ∀ a, (B a)ᴴ = B (σ a))
    (h : Matrix m n ℂ) (hh : ∀ a, h * A a = B a * h) (a : ι) : hᴴ * B a = A a * hᴴ := by
  have hB' : B a = (B (σ a))ᴴ := by rw [← hB, Matrix.conjTranspose_conjTranspose]
  have hA' : A a = (A (σ a))ᴴ := by rw [← hA, Matrix.conjTranspose_conjTranspose]
  rw [hB', hA', ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hh]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "DW" => strType q [false, true]

section Maps

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cDW" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρ[" V "]" => SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V)

/-- **A map of bimodules `g : 𝒩 ⊗ T → 𝒩 ⊗ T′` placed after the doubled wire**: carried past `Vᵛ V` by the passage
`c` of `𝒩` through the doubled wire, `(c^* ⊗ 1)(1 ⊗ g)(c ⊗ 1)` from `(𝒩 ⊗ Vᵛ V) ⊗ T` to `(𝒩 ⊗ Vᵛ V) ⊗ T′`. -/
def afterDoubledMap {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (g : Matrix (Fin k × T') (Fin k × T) ℂ) :
    Matrix ((Fin k × DW) × T') ((Fin k × DW) × T) ℂ :=
  ((cDW)ᴴ ⊗ₖ (1 : Matrix T' T' ℂ)) *
    ((1 : Matrix DW DW ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
    (cDW ⊗ₖ (1 : Matrix T T ℂ))

theorem afterDoubledMap_self {T : Type} [Fintype T] [DecidableEq T] (g : Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterDoubledMap M xfer roots conj keep positive d lxfer hpc R g =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R g := rfl

theorem afterDoubledMap_mul {T₁ T₂ T₃ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
    [Fintype T₃] [DecidableEq T₃] (g' : Matrix (Fin k × T₃) (Fin k × T₂) ℂ)
    (g : Matrix (Fin k × T₂) (Fin k × T₁) ℂ) :
    afterDoubledMap M xfer roots conj keep positive d lxfer hpc R (g' * g) =
      afterDoubledMap M xfer roots conj keep positive d lxfer hpc R g' *
        afterDoubledMap M xfer roots conj keep positive d lxfer hpc R g := by
  have hu := (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).2
  have hcc : (cDW ⊗ₖ (1 : Matrix T₂ T₂ ℂ)) * ((cDW)ᴴ ⊗ₖ (1 : Matrix T₂ T₂ ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one]
  have hsub : ((1 : Matrix DW DW ℂ) ⊗ₖ (g' * g)).submatrix (Equiv.prodAssoc DW (Fin k) T₃)
      (Equiv.prodAssoc DW (Fin k) T₁) =
      ((1 : Matrix DW DW ℂ) ⊗ₖ g').submatrix (Equiv.prodAssoc DW (Fin k) T₃) (Equiv.prodAssoc DW (Fin k) T₂) *
        ((1 : Matrix DW DW ℂ) ⊗ₖ g).submatrix (Equiv.prodAssoc DW (Fin k) T₂) (Equiv.prodAssoc DW (Fin k) T₁) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold afterDoubledMap
  rw [hsub]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cDW ⊗ₖ (1 : Matrix T₂ T₂ ℂ)), hcc, Matrix.one_mul]

theorem afterDoubledMap_rightMulR {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (z : Fin k → ℂ) (g : Matrix (Fin k × T') (Fin k × T) ℂ) :
    afterDoubledMap M xfer roots conj keep positive d lxfer hpc R
        ((rightMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T' T' ℂ)) * g) =
      (numRight M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix T' T' ℂ)) *
        afterDoubledMap M xfer roots conj keep positive d lxfer hpc R g := by
  rw [afterDoubledMap_mul, afterDoubledMap_self]
  congr 1
  have h := numRight_afterDoubled M xfer roots conj keep positive d lxfer hpc R z
    (1 : Matrix (Fin k × T') (Fin k × T') ℂ)
  rw [afterDoubled_one, Matrix.mul_one, Matrix.mul_one] at h
  exact h.symm

/-- The left multiplications of `𝒩`, placed before a carrier, are closed under adjoints. -/
theorem leftMulR_kron_one_conjTranspose {U : Type} [Fintype U] [DecidableEq U] (a : Fin k → ℂ) :
    (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ))ᴴ =
      leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) a) ⊗ₖ (1 : Matrix U U ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj]

/-- The right action of `𝒩` on a numbered carrier is closed under adjoints: `ρ(a)^* = ρ(a^♯)`. -/
theorem numberedRightAct_conjTranspose {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U)
    (a : Fin k → ℂ) :
    (ρ[V] a)ᴴ = ρ[V] (rightStar (frobRegAlg R) a) := by
  rw [numberedRightAct_eq_passConj, numberedRightAct_eq_passConj, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, SignedCoordsAt.rightMulR_conjTranspose_rightStar]
  simp only [Matrix.mul_assoc]

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **`h h^*` is a map of bimodules** for a map `h : 𝒩 ⊗ U → 𝒩 ⊗ U′` of bimodules. -/
theorem mul_conjTranspose_bimodule {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
    (V : (Fp).Carrier U) (V' : (Fp).Carrier U') (h : Matrix (Fin k × U') (Fin k × U) ℂ)
    (hl : ∀ a, h * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) * h)
    (hr : ∀ a, h * ρ[V] a = ρ[V'] a * h) :
    (∀ a, h * hᴴ * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) * (h * hᴴ)) ∧
    (∀ a, h * hᴴ * ρ[V'] a = ρ[V'] a * (h * hᴴ)) := by
  have hl' := conjTranspose_intertwine_of_closed (fun a => leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ))
    (fun a => leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) (regAlgStar (frobRegAlg R))
    (fun a => leftMulR_kron_one_conjTranspose M xfer roots conj keep positive d lxfer hpc R a) (fun a => leftMulR_kron_one_conjTranspose M xfer roots conj keep positive d lxfer hpc R a) h hl
  have hr' := conjTranspose_intertwine_of_closed (fun a => ρ[V] a) (fun a => ρ[V'] a) (rightStar (frobRegAlg R))
    (fun a => numberedRightAct_conjTranspose M xfer roots conj keep positive d lxfer hpc R V a)
    (fun a => numberedRightAct_conjTranspose M xfer roots conj keep positive d lxfer hpc R V' a) h hr
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [Matrix.mul_assoc, hl' a, ← Matrix.mul_assoc, hl a, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hr' a, ← Matrix.mul_assoc, hr a, Matrix.mul_assoc]

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **(T0b) at the right end, for maps of bimodules** (Lemma 15.73): for the piece `Y` of a numbered label `x` of
`J` with its right end projection `sp`, a central projection `z′ ≤ sp` of `𝒩` and a map `g : 𝒩 ⊗ U → 𝒩 ⊗ U′` of
bimodules between two numbered carriers, `1_{Yz′} ⊗_𝒩 g = 0` (the cut piece placed before `g` carried past the doubled
wire) implies `z′g = 0`. -/
theorem pieceTensor_faithful_maps_right (x : Cs.X pieceSort) {U U' : Type} [Fintype U] [DecidableEq U]
    [Fintype U'] [DecidableEq U'] (V : (Fp).Carrier U) (V' : (Fp).Carrier U') {z : Fin k → ℂ}
    (hz : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z)
    (hzsp : regAlgProd (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) z = z)
    (g : Matrix (Fin k × U') (Fin k × U) ℂ)
    (hgl : ∀ a, g * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) * g)
    (hgr : ∀ a, g * ρ[V] a = ρ[V'] a * g)
    (h0 : (rightCut M xfer roots conj keep positive d lxfer hpc R z (GG x) ⊗ₖ (1 : Matrix U' U' ℂ)) *
      afterDoubledMap M xfer roots conj keep positive d lxfer hpc R g = 0) :
    (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix U' U' ℂ)) * g = 0 := by
  have hA := frobRegAlg_assoc R
  set h := (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix U' U' ℂ)) * g with hhdef
  have hLzz : ∀ {T : Type} [Fintype T] [DecidableEq T],
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) =
        leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ) := by
    intro T _ _
    rw [← kron_one_mul_gen, ← leftMulR_regAlgProd _ hA, hz.2.1]
  have hLcomm : ∀ a, leftMulR (frobRegAlg R) z * leftMulR (frobRegAlg R) a =
      leftMulR (frobRegAlg R) a * leftMulR (frobRegAlg R) z := by
    intro a
    rw [← leftMulR_regAlgProd _ hA, ← leftMulR_regAlgProd _ hA, regAlgProd_comm_of_central hz.1]
  have hhl : ∀ a, h * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) * h := by
    intro a
    rw [hhdef, Matrix.mul_assoc, hgl a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← kron_one_mul_gen,
      ← kron_one_mul_gen, hLcomm a]
  have hhr : ∀ a, h * ρ[V] a = ρ[V'] a * h := by
    intro a
    rw [hhdef, Matrix.mul_assoc, hgr a, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc R V' z a]
  obtain ⟨hfl, hfr⟩ := mul_conjTranspose_bimodule R V V' h hhl hhr
  have hfz : (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix U' U' ℂ)) * (h * hᴴ) = h * hᴴ := by
    rw [← Matrix.mul_assoc, hhdef, ← Matrix.mul_assoc, hLzz]
  have hcut : (rightCut M xfer roots conj keep positive d lxfer hpc R z (GG x) ⊗ₖ (1 : Matrix U' U' ℂ)) *
      (numRight M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix U' U' ℂ)) =
      rightCut M xfer roots conj keep positive d lxfer hpc R z (GG x) ⊗ₖ (1 : Matrix U' U' ℂ) := by
    rw [← kron_one_mul_gen, rightCut, Matrix.mul_assoc, ← numRight_prod, hz.2.1]
  have h0f : (rightCut M xfer roots conj keep positive d lxfer hpc R z (GG x) ⊗ₖ (1 : Matrix U' U' ℂ)) *
      afterDoubled M xfer roots conj keep positive d lxfer hpc R (h * hᴴ) = 0 := by
    rw [← afterDoubledMap_self, afterDoubledMap_mul, hhdef, hz.1, afterDoubledMap_rightMulR, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hcut, h0, Matrix.zero_mul]
  have hzsp' : regAlgProd (frobRegAlg R) z (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = z := by
    rw [regAlgProd_comm_of_central hz.1, hzsp]
  have hf := (piece_tensor_faithful_printed R x).1 hz hzsp' V' (h * hᴴ) hfl hfr hfz
    (by
      have := h0f
      unfold afterDoubled at this
      exact this)
  exact Matrix.self_mul_conjTranspose_eq_zero.1 hf

variable {M xfer roots conj keep positive d lxfer hpc} in
/-- **(T0b) at the left end, for maps of bimodules** (Lemma 15.73): for the piece `Y` of a numbered label `x` of `J`
with its left end projection `sp′`, a central projection `z ≤ sp′` of `𝒩` and a map `g : 𝒩 ⊗ U → 𝒩 ⊗ U′` of
bimodules between two numbered carriers, `g ⊗_𝒩 1_{zY} = 0` (the cut piece placed after the carrier of the target)
implies `gz = 0`. -/
theorem pieceTensor_faithful_maps_left (x : Cs.X pieceSort) {U U' : Type} [Fintype U] [DecidableEq U]
    [Fintype U'] [DecidableEq U'] (V : (Fp).Carrier U) (V' : (Fp).Carrier U') {z : Fin k → ℂ}
    (hz : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z)
    (hzsp : regAlgProd (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) z = z)
    (g : Matrix (Fin k × U') (Fin k × U) ℂ)
    (hgl : ∀ a, g * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) * g)
    (hgr : ∀ a, g * ρ[V] a = ρ[V'] a * g)
    (h0 : (((R.carrierPass V')ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((1 : Matrix U' U' ℂ) ⊗ₖ leftCut M xfer roots conj keep positive d lxfer hpc R z (GG x)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (R.carrierPass V' ⊗ₖ (1 : Matrix DW DW ℂ))) * (g ⊗ₖ (1 : Matrix DW DW ℂ)) = 0) :
    g * ρ[V] z = 0 := by
  have hA := frobRegAlg_assoc R
  set h := g * ρ[V] z with hhdef
  have hρzz : ρ[V] z * ρ[V] z = ρ[V] z := by
    rw [numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc R V, hz.2.1]
  have hρcomm : ∀ a, ρ[V] z * ρ[V] a = ρ[V] a * ρ[V] z := by
    intro a
    rw [numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc R V,
      numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc R V, regAlgProd_comm_of_central hz.1]
  have hhl : ∀ a, h * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) * h := by
    intro a
    rw [hhdef, Matrix.mul_assoc, ← leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc R V a z,
      ← Matrix.mul_assoc, hgl a, Matrix.mul_assoc]
  have hhr : ∀ a, h * ρ[V] a = ρ[V'] a * h := by
    intro a
    rw [hhdef, Matrix.mul_assoc, hρcomm a, ← Matrix.mul_assoc, hgr a, Matrix.mul_assoc]
  obtain ⟨hfl, hfr⟩ := mul_conjTranspose_bimodule R V V' h hhl hhr
  have hr' := conjTranspose_intertwine_of_closed (fun a => ρ[V] a) (fun a => ρ[V'] a) (rightStar (frobRegAlg R))
    (fun a => numberedRightAct_conjTranspose M xfer roots conj keep positive d lxfer hpc R V a)
    (fun a => numberedRightAct_conjTranspose M xfer roots conj keep positive d lxfer hpc R V' a) h hhr z
  have hfz : h * hᴴ * ρ[V'] z = h * hᴴ := by
    rw [Matrix.mul_assoc, hr', ← Matrix.mul_assoc, hhdef, Matrix.mul_assoc g, hρzz]
  have h0f : (((R.carrierPass V')ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((1 : Matrix U' U' ℂ) ⊗ₖ leftCut M xfer roots conj keep positive d lxfer hpc R z (GG x)).submatrix
          (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (R.carrierPass V' ⊗ₖ (1 : Matrix DW DW ℂ))) * ((h * hᴴ) ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 := by
    rw [kron_one_mul_gen, hhdef, kron_one_mul_gen, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, Matrix.zero_mul,
      Matrix.zero_mul]
  have hzsp' : regAlgProd (frobRegAlg R) z (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = z := by
    rw [regAlgProd_comm_of_central hz.1, hzsp]
  have hf := (piece_tensor_faithful_printed R x).2 hz hzsp' V' (h * hᴴ) hfl hfr hfz h0f
  exact Matrix.self_mul_conjTranspose_eq_zero.1 hf

end Maps

section Printed

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wC" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PW" U:max => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U

set_option quotPrecheck false in
set_option hygiene false in
local notation "PB" B:max => PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B

set_option quotPrecheck false in
set_option hygiene false in
local notation "TW" U:max => (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U).toTransportDatum

/-- **Lemma 15.73** ((T0) passing a piece), as printed, at the family of Lemma 15.67(a) with one numbering `𝒩`
adjoined and every resolution.
* For the lift of one object of grade zero (its bundle `B`) and every piece `Y`: (T0a) and (T0b) as in
  `lemma_15_73_full`; and the Yang–Baxter relation (15.liftyb) with the passages `c_{B,Z}` of the lifts through one
  another, `(R_{Z,Y} ⊗ 1)(1 ⊗_𝒩 R_{B,Y})(c_{B,Z} ⊗ 1) = (1_Y ⊗ c_{B,Z})(R_{B,Y} ⊗ 1)(1 ⊗_𝒩 R_{Z,Y})`.
* The same for the product over `𝒩` of the lifts of every word `U` of bundles, its passage `R_{U,Y}` through the
  piece being the composite of the passages of its factors (`R_{BU,Y} = (R_{B,Y} ⊗ 1)(1_B ⊗_𝒩 R_{U,Y})`): `R_{U,Y}` is a
  unitary from `U^♮ ⊗_𝒩 Y` onto `Y ⊗_𝒩 U^♮`, it commutes with the left and the right action of `𝒩`, with every map
  `1_𝒩 ⊗ T` of the lifts of words with `T` passed by the passages through the doubled wire and a map of carriers (the
  lifted maps among them), and it satisfies the Yang–Baxter relation with the passages `c_{U,V}` of the lifts of two
  words through one another.
* (T0b) for the maps of bimodules between two bimodules: for a map `g : 𝒩 ⊗ U → 𝒩 ⊗ U′` of bimodules between two
  numbered carriers, `1_{Yz′} ⊗_𝒩 g = 0` with `z′ ≤ sp` implies `z′g = 0`, and `g ⊗_𝒩 1_{zY} = 0` with `z ≤ sp′`
  implies `gz = 0`. -/
theorem lemma_15_73_printed_maps {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) :
    -- (T0a), (T0b) for the lift of one object
    (∀ (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
        (d := d) hpc) (x : Cs.X pieceSort),
      ((piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ * piecePass M xfer roots conj keep positive d lxfer hpc R B x = liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x ∧
        piecePass M xfer roots conj keep positive d lxfer hpc R B x * (piecePass M xfer roots conj keep positive d lxfer hpc R B x)ᴴ = pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (pieceLiftProj M xfer roots conj keep positive d lxfer hpc R B x * piecePass M xfer roots conj keep positive d lxfer hpc R B x = piecePass M xfer roots conj keep positive d lxfer hpc R B x ∧
        piecePass M xfer roots conj keep positive d lxfer hpc R B x * liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x = piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (∀ z : Fin k → ℂ, piecePass M xfer roots conj keep positive d lxfer hpc R B x * liftLeftAct M xfer roots conj keep positive d lxfer hpc R B z =
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      (∀ z : Fin k → ℂ, piecePass M xfer roots conj keep positive d lxfer hpc R B x * afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc R B) (numRight M xfer roots conj keep positive d lxfer hpc R z) =
        afterDoubled M xfer roots conj keep positive d lxfer hpc R (bundleRightAct M xfer roots conj keep positive d lxfer hpc R B z) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
      ∀ (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc) {f : Matrix B'.X.Xo B.X.Xo ℂ}, F0Map B.X B'.X f →
        ∀ (fl : Matrix B'.L B.L ℂ), IsLiftOf B.base B'.base f fl →
          piecePass M xfer roots conj keep positive d lxfer hpc R B' x *
              (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ fl) ⊗ₖ (1 : Matrix DW DW ℂ)) =
            (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ fl) * piecePass M xfer roots conj keep positive d lxfer hpc R B x) ∧
    (∀ (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U) (z : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) z = z →
      ∀ f : Matrix (Fin k × U) (Fin k × U) ℂ,
        (∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f) →
        (∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f) →
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix U U ℂ)) * f = f →
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix U U ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R f = 0 → f = 0) ∧
    (∀ (x : Cs.X pieceSort) {U : Type} [Fintype U] [DecidableEq U] (V : (Fp).Carrier U) (z : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) z = z →
      ∀ f : Matrix (Fin k × U) (Fin k × U) ℂ,
        (∀ a, f * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) * f) →
        (∀ a, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a * f) →
        f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z = f →
        (((R.carrierPass V)ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
            ((1 : Matrix U U ℂ) ⊗ₖ pieceProj M xfer roots conj keep positive d lxfer hpc R x).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
            (R.carrierPass V ⊗ₖ (1 : Matrix DW DW ℂ))) * (f ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 → f = 0) ∧
    -- (T0b) for the maps of bimodules `g : 𝒩 ⊗ U → 𝒩 ⊗ U′` between two bimodules
    (∀ (x : Cs.X pieceSort) {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
        (V : (Fp).Carrier U) (V' : (Fp).Carrier U') (z : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) z = z →
      ∀ g : Matrix (Fin k × U') (Fin k × U) ℂ,
        (∀ a, g * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) * g) →
        (∀ a, g * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V') a * g) →
        (rightCut M xfer roots conj keep positive d lxfer hpc R z (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ⊗ₖ (1 : Matrix U' U' ℂ)) *
          afterDoubledMap M xfer roots conj keep positive d lxfer hpc R g = 0 →
        (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix U' U' ℂ)) * g = 0) ∧
    (∀ (x : Cs.X pieceSort) {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
        (V : (Fp).Carrier U) (V' : (Fp).Carrier U') (z : Fin k → ℂ),
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z →
      regAlgProd (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) z = z →
      ∀ g : Matrix (Fin k × U') (Fin k × U) ℂ,
        (∀ a, g * (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U U ℂ)) =
          (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix U' U' ℂ)) * g) →
        (∀ a, g * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) a =
          SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V') a * g) →
        (((R.carrierPass V')ᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) *
            ((1 : Matrix U' U' ℂ) ⊗ₖ leftCut M xfer roots conj keep positive d lxfer hpc R z (pieceProj M xfer roots conj keep positive d lxfer hpc R x)).submatrix
              (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
            (R.carrierPass V' ⊗ₖ (1 : Matrix DW DW ℂ))) * (g ⊗ₖ (1 : Matrix DW DW ℂ)) = 0 →
        g * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) z = 0) ∧
    -- (15.liftyb) for the lifts of two objects and their passage through one another
    (∀ (B Z : LO) (x : Cs.X pieceSort),
      PieceYB (PB B) (PB Z) (bundleCross M xfer roots conj keep positive d B Z) x) ∧
    -- the products over `𝒩` of lifts: the passage is the composite of the passages of the factors
    (∀ (B : LO) (U : List LO) (x : Cs.X pieceSort),
      (datumPiecePass (PW (B :: U)) x).submatrix (Equiv.prodAssoc (Fin k × DW) B.L (WL U))
          (tensorSrcSplit (PB B) (PW U)) =
        pieceProdPass (PB B) (PW U) x) ∧
    -- (T0a) for the products over `𝒩` of lifts
    (∀ (U : List LO) (x : Cs.X pieceSort),
      ((datumPiecePass (PW U) x)ᴴ * datumPiecePass (PW U) x =
          afterCarrier (R.carrierPass (PW U).V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ∧
        datumPiecePass (PW U) x * (datumPiecePass (PW U) x)ᴴ =
          pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ∧
      ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) *
          datumPiecePass (PW U) x = datumPiecePass (PW U) x ∧
        datumPiecePass (PW U) x *
          afterCarrier (R.carrierPass (PW U).V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
          datumPiecePass (PW U) x) ∧
      (∀ z : Fin k → ℂ, datumPiecePass (PW U) x *
          ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
        (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) *
          datumPiecePass (PW U) x) ∧
      (∀ z : Fin k → ℂ, datumPiecePass (TW U).toPassDatum x *
          afterCarrier (R.carrierPass (TW U).V) (numRight M xfer roots conj keep positive d lxfer hpc R z) =
        afterDoubled M xfer roots conj keep positive d lxfer hpc R (datumRight (TW U) z) *
          datumPiecePass (TW U).toPassDatum x) ∧
      ∀ (U' : List LO) (T : Matrix (WL U') (WL U) ℂ),
        Passed (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) (hpc := hpc) U)
          (wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
            (positive := positive) (d := d) (hpc := hpc) U') T →
        FrobCodeFamily.Carrier.Hom (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
          (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U') T →
        datumPiecePass (PW U') x * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ T) ⊗ₖ (1 : Matrix DW DW ℂ)) =
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ T) * datumPiecePass (PW U) x) ∧
    -- (15.liftyb) for the products over `𝒩` of the lifts of two words and their passage through one another
    (∀ (U V : List LO) (x : Cs.X pieceSort), PieceYB (PW U) (PW V) (wC U V) x) := by
  obtain ⟨h1, h2, h3, rest⟩ := lemma_15_73_printed M xfer roots conj keep positive d lxfer hpc R
  refine ⟨h1, h2, h3, ?_, ?_, rest⟩
  · intro x U U' _ _ _ _ V V' z hz hzsp g hgl hgr h0
    exact pieceTensor_faithful_maps_right R x V V' hz hzsp g hgl hgr h0
  · intro x U U' _ _ _ _ V V' z hz hzsp g hgl hgr h0
    exact pieceTensor_faithful_maps_left R x V V' hz hzsp g hgl hgr h0

/-- **Lemma 15.73 ((T0) Passing a piece).** The printed statement: `lemma_15_73_printed_maps`. -/
alias lemma_15_73 := lemma_15_73_printed_maps

end Printed

end SymPlGH.Paper.Section15Steps

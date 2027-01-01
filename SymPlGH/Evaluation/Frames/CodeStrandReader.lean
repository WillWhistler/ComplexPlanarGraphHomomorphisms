module

public import SymPlGH.Evaluation.Frames.CodeWordCarrier
public import SymPlGH.Evaluation.Frames.IsometryCopyCoordinates
public import SymPlGH.Evaluation.Frames.CarrierCoupons
public import SymPlGH.Evaluation.Odd.Fine.Reader
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

/-!
# The reader of the code of the first opening on a word is natural for its passage

See Lemma 17.6 (the reader `ρ(vec X ⊗ v) = X v`), Theorem 13.16 (the reader is a dagger action),
Lemma 13.19 (a reader which is a natural dagger action of a code splits a strand into orthogonal bimodule
projections) and Section 17.

The crossing of the pair with the pair word followed by a word is the successive passage of the two
crossings (`cross_pair_tensor`, the forward hexagon). Compressing both code legs by the copy basis
gives the successive passage of the self-passage of `K` and its passage through the word
(`compress_successive`). The reader of `K` in copy coordinates, `ρι = ρ (ι ⊗ 1)`, is therefore
natural for the passage of `K` through the strand (`wordPass_reader`, from the naturality of the
crossing for the generated reader). For the code of the atoms Theorem 17.5, `ρι` reads the basis point
of the atom `a` as `P_a / √d` (`atomReader_eq`), so the atoms are a reader of the code family on the
strand carrier (`atomReader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

section ForwardHexagon

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- The entries of the crossing of `X` with `Y ⊗ Z`, by the forward hexagon: `X` passes `Y`, then `Z`. -/
theorem hex_forward_entry (c1 : Matrix (Y × X) (X × Y) ℂ) (c2 : Matrix (Z × X) (X × Z) ℂ)
    (cX : Matrix ((Y × Z) × X) (X × (Y × Z)) ℂ)
    (hex : ofEquiv (Equiv.prodAssoc Y Z X) * cX * ofEquiv (Equiv.prodAssoc X Y Z) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ c2) * ofEquiv (Equiv.prodAssoc Y X Z) * (c1 ⊗ₖ (1 : Matrix Z Z ℂ)))
    (y : Y) (z : Z) (x x0 : X) (y0 : Y) (z0 : Z) :
    cX ((y, z), x) (x0, (y0, z0)) = ∑ w, c1 (y, w) (x0, y0) * c2 (z, x) (w, z0) := by
  have h := congrFun (congrFun hex (y, (z, x))) ((x0, y0), z0)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ofEquiv] at h
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at h
  have h' : cX ((y, z), x) (x0, (y0, z0)) = ∑ w, c2 (z, x) (w, z0) * c1 (y, w) (x0, y0) := by
    simpa using h
  rw [h']
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

/-- The crossing of `X` with `Y ⊗ Z` is the successive passage. -/
theorem successiveCarrier_of_hexForward (c1 : Matrix (Y × X) (X × Y) ℂ) (c2 : Matrix (Z × X) (X × Z) ℂ)
    (cX : Matrix ((Y × Z) × X) (X × (Y × Z)) ℂ)
    (hex : ofEquiv (Equiv.prodAssoc Y Z X) * cX * ofEquiv (Equiv.prodAssoc X Y Z) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ c2) * ofEquiv (Equiv.prodAssoc Y X Z) * (c1 ⊗ₖ (1 : Matrix Z Z ℂ))) :
    cX = successiveCarrierPassage c1 c2 := by
  ext ⟨⟨y, z⟩, x⟩ ⟨x0, ⟨y0, z0⟩⟩
  rw [hex_forward_entry c1 c2 cX hex, successiveCarrierPassage_apply]

end ForwardHexagon

section CarrierLeg

variable {X X' Y U : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y]
  [DecidableEq Y] [Fintype U] [DecidableEq U]

end CarrierLeg

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

local notation "Ip" => Index F.dim pair
local notation "Is" => Index F.dim strand
local notation "Tc" => T.c pair pair

end CopyCoordinates

end CodeOpeningCoordinates

/-! ### The atoms as a reader of the code family on the strand -/

section Atoms

open CodeOpeningCoordinates CodeOpeningCoordinates.CopyCoordinates SymPlGH.Evaluation.Parity

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
  (T : Passage (codeAlphabet D (codePK C))) (laws : CodeSelfLaws D C T)

/-- **The copy coordinates of the code of the atoms**: the basis `e_a = vec P_a / √d` Theorem 17.5. -/
def atomCopyCoordinates : CopyCoordinates (codeOpeningInput_of D C T laws) :=
  ofIsometry (codeOpeningInput_of D C T laws) (U := codeIso C) (codeIso_isometry C) rfl rfl rfl

/-- The atom at a point of the copy coordinates. -/
def atomAt (j : Fin (atomCopyCoordinates D C T laws).k) : Matrix (Fin n) (Fin n) ℂ :=
  C.P ((Fintype.equivFin C.A).symm j)

end Atoms

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section CarrierLeg

variable {X X' Y U : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y]
  [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- Compressing the first carrier leg of a successive passage. -/
theorem successiveCarrier_compressLeft (l : Matrix (X × U) (U × X) ℂ) (r : Matrix (Y × U) (U × Y) ℂ)
    (J : Matrix X X' ℂ) :
    successiveCarrierPassage ((Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * l * ((1 : Matrix U U ℂ) ⊗ₖ J)) r =
      ((Jᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage l r *
        ((1 : Matrix U U ℂ) ⊗ₖ (J ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  ext ⟨⟨a, y1⟩, u1⟩ ⟨u0, ⟨b, y0⟩⟩
  simp only [successiveCarrierPassage_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [ite_mul, zero_mul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_eq_single u0 (fun x _ h => by simp [h]) (by simp)]
  have hL : ∀ x : U, (∑ x_1 : U, ∑ x_2 : X, if x_1 = u0 then
      ∑ i, star (J i a) * l (i, x) (x_1, x_2) * J x_2 b * r (y1, u1) (x, y0) else 0) =
      ∑ x_2 : X, ∑ i, star (J i a) * l (i, x) (u0, x_2) * J x_2 b * r (y1, u1) (x, y0) := by
    intro x
    rw [Finset.sum_eq_single u0 (fun x1 _ h => by simp [h]) (by simp)]
    simp
  simp only [hL, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

end CarrierLeg

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

local notation "Ip" => Index F.dim pair
local notation "Is" => Index F.dim strand
local notation "Tc" => T.c pair pair

/-- **The crossing of the pair with the pair followed by a word is the successive passage**
(forward hexagon). -/
theorem cross_pair_tensor (W : Word Unit) :
    T.c pair (.tensor pair W) = successiveCarrierPassage Tc (T.c pair W) :=
  successiveCarrier_of_hexForward _ _ _ (T.hexagon_forward pair pair W)

/-- The passage of `K` through the code `K` in copy coordinates. -/
def codeCarrierPass : Matrix (Fin B.k × Ip) (Ip × Fin B.k) ℂ :=
  (B.iotaᴴ ⊗ₖ (1 : Matrix Ip Ip ℂ)) * Tc * ((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iota)

theorem codeCarrierPass_natural : MatrixPassNatural B.selfPassage B.codeCarrierPass B.iota := by
  unfold MatrixPassNatural codeCarrierPass
  have e : ((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iota) * (B.iota ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) =
      B.iota ⊗ₖ B.iota := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : (B.iotaᴴ ⊗ₖ (1 : Matrix Ip Ip ℂ)) * (B.iota ⊗ₖ B.iota) =
      (1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ B.iota := by
    rw [← Matrix.mul_kronecker_mul, B.iota_isometry, Matrix.one_mul]
  rw [Matrix.mul_assoc, e, Matrix.mul_assoc, B.cross_iotaiota, ← Matrix.mul_assoc, e2]

/-- **Compressing both code legs of the successive passage through the pair and a word** gives the
successive passage of the self-passage of `K` and its passage through the word. -/
theorem compress_successive (W : Word Unit) :
    ((B.iotaᴴ ⊗ₖ (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ)) ⊗ₖ B.iotaᴴ) *
        successiveCarrierPassage Tc (T.c pair W) *
        (B.iota ⊗ₖ (B.iota ⊗ₖ (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ))) =
      successiveCarrierPassage B.selfPassage (B.wordPass W) := by
  have nat := MatrixPassNatural.successiveCarrier B.codeCarrierPass_natural (B.wordPass_natural W)
  unfold MatrixPassNatural at nat
  have leg := successiveCarrier_compressLeft Tc (T.c pair W) B.iota
  change successiveCarrierPassage B.codeCarrierPass (T.c pair W) = _ at leg
  rw [leg] at nat
  have iso1 : ((1 : Matrix (Fin B.k × Index F.dim W) (Fin B.k × Index F.dim W) ℂ) ⊗ₖ B.iotaᴴ) *
      ((1 : Matrix (Fin B.k × Index F.dim W) (Fin B.k × Index F.dim W) ℂ) ⊗ₖ B.iota) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, B.iota_isometry, Matrix.one_kronecker_one]
  have hA : ((B.iotaᴴ ⊗ₖ (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ)) ⊗ₖ B.iotaᴴ) =
      ((1 : Matrix (Fin B.k × Index F.dim W) (Fin B.k × Index F.dim W) ℂ) ⊗ₖ B.iotaᴴ) *
        ((B.iotaᴴ ⊗ₖ (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ)) ⊗ₖ (1 : Matrix Ip Ip ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hB : (B.iota ⊗ₖ (B.iota ⊗ₖ (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ))) =
      ((1 : Matrix Ip Ip ℂ) ⊗ₖ (B.iota ⊗ₖ (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ))) *
        (B.iota ⊗ₖ (1 : Matrix (Fin B.k × Index F.dim W) (Fin B.k × Index F.dim W) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hA, hB]
  calc _ = ((1 : Matrix (Fin B.k × Index F.dim W) (Fin B.k × Index F.dim W) ℂ) ⊗ₖ B.iotaᴴ) *
        (((B.iotaᴴ ⊗ₖ (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ)) ⊗ₖ (1 : Matrix Ip Ip ℂ)) *
          successiveCarrierPassage Tc (T.c pair W) *
          ((1 : Matrix Ip Ip ℂ) ⊗ₖ (B.iota ⊗ₖ (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ))) *
          (B.iota ⊗ₖ (1 : Matrix (Fin B.k × Index F.dim W) (Fin B.k × Index F.dim W) ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [nat, ← Matrix.mul_assoc, iso1, Matrix.one_mul]

/-- The reader of `K` in copy coordinates. -/
def readerCoord : Matrix Is (Fin B.k × Is) ℂ := Kin.reader * (B.iota ⊗ₖ (1 : Matrix Is Is ℂ))

/-- **The reader is natural for the passage of `K` through the strand**: passing `K` through the
action equals passing `K` through `K` and then through the strand, then acting. -/
theorem wordPass_reader :
    B.wordPass strand * ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ B.readerCoord) =
      (B.readerCoord ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) *
        successiveCarrierPassage B.selfPassage (B.wordPass strand) := by
  have nat := T.natural_right pair Kin.reader_mem
  rw [cross_pair_tensor (T := T) strand] at nat
  have sup : Kin.reader = Kin.reader * (Kin.code ⊗ₖ (1 : Matrix Is Is ℂ)) := Kin.reader_support.symm
  have split : Kin.code ⊗ₖ (1 : Matrix Is Is ℂ) =
      (B.iota ⊗ₖ (1 : Matrix Is Is ℂ)) * (B.iotaᴴ ⊗ₖ (1 : Matrix Is Is ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, B.iota_range, Matrix.one_mul]
  rw [← B.compress_successive strand]
  unfold wordPass readerCoord
  calc ((1 : Matrix Is Is ℂ) ⊗ₖ B.iotaᴴ) * T.c pair strand * (B.iota ⊗ₖ (1 : Matrix Is Is ℂ)) *
        ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ (Kin.reader * (B.iota ⊗ₖ (1 : Matrix Is Is ℂ))))
      = ((1 : Matrix Is Is ℂ) ⊗ₖ B.iotaᴴ) *
          (T.c pair strand * ((1 : Matrix Ip Ip ℂ) ⊗ₖ Kin.reader)) *
          (B.iota ⊗ₖ (B.iota ⊗ₖ (1 : Matrix Is Is ℂ))) := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul]
    _ = ((1 : Matrix Is Is ℂ) ⊗ₖ B.iotaᴴ) *
          ((Kin.reader ⊗ₖ (1 : Matrix Ip Ip ℂ)) * successiveCarrierPassage Tc (T.c pair strand)) *
          (B.iota ⊗ₖ (B.iota ⊗ₖ (1 : Matrix Is Is ℂ))) := by rw [nat]
    _ = ((Kin.reader * (B.iota ⊗ₖ (1 : Matrix Is Is ℂ))) ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) *
          (((B.iotaᴴ ⊗ₖ (1 : Matrix Is Is ℂ)) ⊗ₖ B.iotaᴴ) *
            successiveCarrierPassage Tc (T.c pair strand) *
            (B.iota ⊗ₖ (B.iota ⊗ₖ (1 : Matrix Is Is ℂ)))) := by
        simp only [← Matrix.mul_assoc]
        congr 2
        conv_lhs => rw [sup, split]
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]

end CopyCoordinates

end CodeOpeningCoordinates

/-! ### The atoms as a reader of the code family on the strand -/

section Atoms

open CodeOpeningCoordinates CodeOpeningCoordinates.CopyCoordinates SymPlGH.Evaluation.Parity

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
  (T : Passage (codeAlphabet D (codePK C))) (laws : CodeSelfLaws D C T)


/-- The reader on the basis of the atoms, entrywise: `ρ(e_a ⊗ e_y') = P_a e_y' / √d`. -/
theorem codeReader_iso_apply (y y' : Fin n) (a : C.A) :
    (codeReader C * (codeIso C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) y (a, y') =
      ((Real.sqrt C.d : ℂ))⁻¹ * C.P a y y' := by
  have hd := sqrt_d_ne_zero C
  have hb := congrFun (readerHat_basis C a (Pi.single y' 1)) y
  rw [readerHat, Matrix.smul_mulVec] at hb
  simp only [Pi.smul_apply, smul_eq_mul] at hb
  have hv : (codeReader C *ᵥ tensorVec (fun p => codeIso C p a) (Pi.single y' 1)) y =
      (codeReader C * (codeIso C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) y (a, y') := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, tensorVec, Matrix.one_apply, Pi.single_apply,
      Fintype.sum_prod_type]
  have hP : (C.P a *ᵥ Pi.single y' 1) y = C.P a y y' := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hv, hP] at hb
  rw [← hb, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- **The reader reads the basis point of an atom as the atom**: `ρ ι = P_a / √d`. -/
theorem atomReader_eq :
    (atomCopyCoordinates D C T laws).readerCoord = Matrix.of fun (y : Fin n)
      (xy : Fin (atomCopyCoordinates D C T laws).k × Fin n) =>
        ((Real.sqrt C.d : ℂ))⁻¹ * atomAt D C T laws xy.1 y xy.2 := by
  ext y ⟨j, y'⟩
  exact codeReader_iso_apply C y y' ((Fintype.equivFin C.A).symm j)

/-- **The atoms of the code are a reader of its code family on the strand**: Hermitian orthogonal projections summing to one, natural for the passage of the code. -/
def atomReader : (atomCopyCoordinates D C T laws).codeFamily.Reader
    (atomCopyCoordinates D C T laws).strandCarrier () where
  proj j := atomAt D C T laws j
  herm j := C.herm _
  orth j j' := by
    by_cases h : j = j'
    · subst h; simp only [↓reduceIte]; exact C.idem _
    · have h' : (Fintype.equivFin C.A).symm j ≠ (Fintype.equivFin C.A).symm j' :=
        fun e => h ((Fintype.equivFin C.A).symm.injective e)
      simp only [h, ↓reduceIte]; exact C.orth h'
  sum := by
    exact (Fintype.sum_equiv (Fintype.equivFin C.A).symm _ _ (fun _ => rfl)).trans C.total
  natural _ a c x := by
    have h := (atomCopyCoordinates D C T laws).wordPass_reader
    rw [atomReader_eq] at h
    exact SymPlGH.Evaluation.Odd.Fine.reader_blocks _ _ (atomAt D C T laws) _
      (inv_ne_zero (sqrt_d_ne_zero C)) h a c x

end Atoms

end SymPlGH.Evaluation.Frames

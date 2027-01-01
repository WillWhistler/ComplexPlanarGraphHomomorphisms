module

public import SymPlGH.Evaluation.Frames.CodeOpeningFamily
public import SymPlGH.Evaluation.Odd.Codes.MatrixCodeFamily

/-!
# Every word is a carrier of the code of the first opening

See Lemma 13.19 (the code `K` of the first opening and its self-passage, Lemma 13.9), Section 17 (the
code `K` is the range of the actual projection `P_K` on the pair `V V`, and the passage of the
structural alphabet is natural for it), (Section 43).

For a word `W` of the strand, the passage of `K` through `W` is the crossing of the pair word with
`W`, compressed by the isometry `ι` onto `K` on the passing side (`wordPass`). It is the restriction
of the crossing to `K` (`wordPass_natural`), unitary because the crossing commutes with `P_K`
(`wordPass_unitary`), natural for the coordinate COPY and the unit of `K` (`wordPass_mulNatural`,
`wordPass_unitNatural`, from the reverse hexagon and the naturality of the crossing for the product
and the unit), so its blocks form a magic array (`wordPass_magic`), and with the self-passage of `K`
it satisfies the half-braid (`wordPass_braid`, from the reverse hexagon of the three words
`V V`, `V V`, `W` and the naturality of the crossing for the crossing of the pair). So every word
is a carrier of the code family of `K` (`wordCarrier`); the strand `A = V` is the case of the
one-letter word (`strandCarrier`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

section MixedHexagon

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The entries of the crossing of a product of two words given by the reverse hexagon. -/
theorem CodeOpeningCoordinates.hexEntry_two {P₁ P₂ T : Type} [Fintype P₁] [DecidableEq P₁] [Fintype P₂]
    [DecidableEq P₂] [Fintype T] [DecidableEq T] (c₁ : Matrix (T × P₁) (P₁ × T) ℂ)
    (c₂ : Matrix (T × P₂) (P₂ × T) ℂ) (c : Matrix (T × (P₁ × P₂)) ((P₁ × P₂) × T) ℂ)
    (hex : ofEquiv (Equiv.prodAssoc T P₁ P₂).symm * c * ofEquiv (Equiv.prodAssoc P₁ P₂ T).symm =
      (c₁ ⊗ₖ (1 : Matrix P₂ P₂ ℂ)) * ofEquiv (Equiv.prodAssoc P₁ T P₂).symm * ((1 : Matrix P₁ P₁ ℂ) ⊗ₖ c₂))
    (z : T) (x x₀ : P₁) (y y₀ : P₂) (z₀ : T) :
    c (z, (x, y)) ((x₀, y₀), z₀) = ∑ w, c₁ (z, x) (x₀, w) * c₂ (w, y) (y₀, z₀) := by
  have h := congrFun (congrFun hex ((z, x), y)) (x₀, (y₀, z₀))
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
  rw [← h, Finset.sum_eq_single z (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The entries of the crossing of a pair word with a word `J`, by the reverse hexagon. -/
theorem hexEntry_mixed (c : Matrix (J × I) (I × J) ℂ) (cX : Matrix (J × (I × I)) ((I × I) × J) ℂ)
    (hex : ofEquiv (Equiv.prodAssoc J I I).symm * cX * ofEquiv (Equiv.prodAssoc I I J).symm =
      (c ⊗ₖ (1 : Matrix I I ℂ)) * ofEquiv (Equiv.prodAssoc I J I).symm * ((1 : Matrix I I ℂ) ⊗ₖ c))
    (z : J) (x y x0 y0 : I) (z0 : J) :
    cX (z, (x, y)) ((x0, y0), z0) = ∑ w, c (z, x) (x0, w) * c (w, y) (y0, z0) :=
  CodeOpeningCoordinates.hexEntry_two c c cX hex z x x0 y y0 z0

/-- The crossing of a pair word with `J` given by the reverse hexagon is the successive cabled
passage of the two crossings. -/
theorem successive_of_hexEntry_mixed (c : Matrix (J × I) (I × J) ℂ)
    (cX : Matrix (J × (I × I)) ((I × I) × J) ℂ)
    (hex : ∀ (z : J) (x y x0 y0 : I) (z0 : J),
      cX (z, (x, y)) ((x0, y0), z0) = ∑ w, c (z, x) (x0, w) * c (w, y) (y0, z0)) :
    cX = successiveCablePassage c c := by
  ext ⟨z, x, y⟩ ⟨⟨x0, y0⟩, z0⟩
  rw [hex]
  rfl

/-- **The mixed Yang–Baxter equation**: a crossing `c` of the pair with `J` whose doubled crossing
is given by the reverse hexagon and is natural for the self-crossing `d` of the pair satisfies the
half-braid with `d`. -/
theorem probeHalfBraid_of_hexagon_mixed (d : Matrix (I × I) (I × I) ℂ) (c : Matrix (J × I) (I × J) ℂ)
    (cX : Matrix (J × (I × I)) ((I × I) × J) ℂ)
    (hex : ∀ (z : J) (x y x0 y0 : I) (z0 : J),
      cX (z, (x, y)) ((x0, y0), z0) = ∑ w, c (z, x) (x0, w) * c (w, y) (y0, z0))
    (nat : cX * (d ⊗ₖ (1 : Matrix J J ℂ)) = ((1 : Matrix J J ℂ) ⊗ₖ d) * cX) :
    ProbeHalfBraid d c c := by
  intro p u q v
  ext x y
  have h := congrFun (congrFun nat (x, (v, u))) ((p, q), y)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hex] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock,
    Fintype.sum_prod_type]
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end MixedHexagon

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

local notation "Ip" => Index F.dim pair
local notation "Tc" => T.c pair pair

section Word

variable (W : Word Unit)

local notation "Iw" => Index F.dim W
local notation "oneW" => (1 : Matrix (Index F.dim W) (Index F.dim W) ℂ)

/-- **The passage of the code `K` through a word**: the crossing of the pair with the word,
compressed onto `K` on the passing side. -/
def wordPass : Matrix (Iw × Fin B.k) (Fin B.k × Iw) ℂ :=
  (oneW ⊗ₖ B.iotaᴴ) * T.c pair W * (B.iota ⊗ₖ oneW)

/-- The code projection tensored with an identity factors through the code inclusion. -/
theorem iota_split : (oneW ⊗ₖ Kin.code) = (oneW ⊗ₖ B.iota) * (oneW ⊗ₖ B.iotaᴴ) := by
  rw [← B.iota_range, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The crossing of the pair with the word restricts to `K`. -/
theorem wordPass_natural : MatrixPassNatural (B.wordPass W) (T.c pair W) B.iota := by
  unfold MatrixPassNatural wordPass
  have nat := T.natural_left Kin.code_mem W
  calc T.c pair W * (B.iota ⊗ₖ oneW)
      = T.c pair W * ((Kin.code ⊗ₖ oneW) * (B.iota ⊗ₖ oneW)) := by
        rw [← Matrix.mul_kronecker_mul, B.code_mul_iota, Matrix.one_mul]
    _ = (oneW ⊗ₖ Kin.code) * T.c pair W * (B.iota ⊗ₖ oneW) := by
        rw [← Matrix.mul_assoc, nat]
    _ = (oneW ⊗ₖ B.iota) * ((oneW ⊗ₖ B.iotaᴴ) * T.c pair W * (B.iota ⊗ₖ oneW)) := by
        rw [B.iota_split W]
        simp only [Matrix.mul_assoc]

/-- The passage of `K` through a word is unitary. -/
theorem wordPass_unitary :
    (B.wordPass W)ᴴ * B.wordPass W = 1 ∧ B.wordPass W * (B.wordPass W)ᴴ = 1 := by
  have nat := T.natural_left Kin.code_mem W
  have hc : Kin.codeᴴ = Kin.code := by rw [← B.iota_range, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have natA : (T.c pair W)ᴴ * (oneW ⊗ₖ Kin.code) = (Kin.code ⊗ₖ oneW) * (T.c pair W)ᴴ := by
    have e := congrArg Matrix.conjTranspose nat
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      hc] at e
    exact e.symm
  have isoK : (B.iota ⊗ₖ oneW)ᴴ * (B.iota ⊗ₖ oneW) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      B.iota_isometry, Matrix.one_mul, Matrix.one_kronecker_one]
  have isoK' : (oneW ⊗ₖ B.iotaᴴ) * (oneW ⊗ₖ B.iotaᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, B.iota_isometry, Matrix.one_mul, Matrix.one_kronecker_one]
  have rangeR : (oneW ⊗ₖ B.iotaᴴ)ᴴ * (oneW ⊗ₖ B.iotaᴴ) = oneW ⊗ₖ Kin.code := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, B.iota_range]
  have rangeL : (B.iota ⊗ₖ oneW) * (B.iota ⊗ₖ oneW)ᴴ = Kin.code ⊗ₖ oneW := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, B.iota_range]
  have fixL : (Kin.code ⊗ₖ oneW) * (B.iota ⊗ₖ oneW) = B.iota ⊗ₖ oneW := by
    rw [← Matrix.mul_kronecker_mul, B.code_mul_iota, Matrix.one_mul]
  have fixR : (oneW ⊗ₖ B.iotaᴴ) * (oneW ⊗ₖ Kin.code) = oneW ⊗ₖ B.iotaᴴ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← B.iota_range, ← Matrix.mul_assoc,
      B.iota_isometry, Matrix.one_mul]
  unfold wordPass
  constructor
  · simp only [Matrix.conjTranspose_mul]
    calc (B.iota ⊗ₖ oneW)ᴴ * ((T.c pair W)ᴴ * (oneW ⊗ₖ B.iotaᴴ)ᴴ) *
          ((oneW ⊗ₖ B.iotaᴴ) * T.c pair W * (B.iota ⊗ₖ oneW))
        = (B.iota ⊗ₖ oneW)ᴴ * ((T.c pair W)ᴴ * ((oneW ⊗ₖ B.iotaᴴ)ᴴ * (oneW ⊗ₖ B.iotaᴴ)) * T.c pair W) *
            (B.iota ⊗ₖ oneW) := by simp only [Matrix.mul_assoc]
      _ = (B.iota ⊗ₖ oneW)ᴴ * ((Kin.code ⊗ₖ oneW) * ((T.c pair W)ᴴ * T.c pair W)) *
            (B.iota ⊗ₖ oneW) := by rw [rangeR, natA]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [T.unitary_left, Matrix.mul_one, Matrix.mul_assoc, fixL, isoK]
  · simp only [Matrix.conjTranspose_mul]
    calc (oneW ⊗ₖ B.iotaᴴ) * T.c pair W * (B.iota ⊗ₖ oneW) *
          ((B.iota ⊗ₖ oneW)ᴴ * ((T.c pair W)ᴴ * (oneW ⊗ₖ B.iotaᴴ)ᴴ))
        = (oneW ⊗ₖ B.iotaᴴ) * (T.c pair W * ((B.iota ⊗ₖ oneW) * (B.iota ⊗ₖ oneW)ᴴ) * (T.c pair W)ᴴ) *
            (oneW ⊗ₖ B.iotaᴴ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (oneW ⊗ₖ B.iotaᴴ) * ((oneW ⊗ₖ Kin.code) * (T.c pair W * (T.c pair W)ᴴ)) *
            (oneW ⊗ₖ B.iotaᴴ)ᴴ := by rw [rangeL, nat]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [T.unitary_right, Matrix.mul_one, fixR, isoK']

/-- The doubled crossing of the pair with the word is the successive passage (reverse hexagon). -/
theorem cross_pair_word : T.c (.tensor pair pair) W = successiveCablePassage (T.c pair W) (T.c pair W) :=
  successive_of_hexEntry_mixed (T.c pair W) (T.c (.tensor pair pair) W)
    (hexEntry_mixed _ _ (T.hexagon_reverse pair pair W))

/-- The passage of `K` through a word is natural for the product of `K`. -/
theorem wordPass_mulNatural :
    MatrixPassNatural (successiveCablePassage (B.wordPass W) (B.wordPass W)) (B.wordPass W) B.coordMul := by
  have phys : MatrixPassNatural (successiveCablePassage (T.c pair W) (T.c pair W)) (T.c pair W)
      Kin.mul := by
    unfold MatrixPassNatural
    rw [← cross_pair_word (T := T) W]
    exact T.natural_left Kin.mul_mem W
  have comp := phys.mul ((B.wordPass_natural W).kronecker (B.wordPass_natural W))
  rw [B.mul_iota] at comp
  exact matrixPassNatural_cancel B.iota_isometry (B.wordPass_natural W) comp

/-- The passage of `K` through a word is natural for the unit of `K`. -/
theorem wordPass_unitNatural :
    MatrixPassNatural (unitCarrierPassage (H := Iw)) (B.wordPass W) B.coordUnit := by
  have empty : T.c .empty W = unitCarrierPassage (H := Iw) := by
    ext ⟨x, u⟩ ⟨v, x'⟩
    rw [Passage.c_empty_left]
    simp [unitCarrierPassage, Matrix.one_apply]
  have phys : MatrixPassNatural (unitCarrierPassage (H := Iw)) (T.c pair W) (B.iota * B.coordUnit) := by
    unfold MatrixPassNatural
    rw [← empty, ← B.unit_eq_iota]
    exact T.natural_left Kin.unit_mem W
  exact matrixPassNatural_cancel B.iota_isometry (B.wordPass_natural W) phys

/-- The blocks of the passage of `K` through a word form a magic array. -/
theorem wordPass_magic : CheckerboardBlockProjections (B.wordPass W) := by
  refine checkerboardBlockProjections_of_copyNatural (B.wordPass W) (B.wordPass_unitary W).1
    (B.wordPass_unitary W).2 ?_ fun a => passageBlock_rowSum_of_unitNatural _ (B.wordPass_unitNatural W) a
  rw [← B.coordMul_eq]
  exact B.wordPass_mulNatural W

/-- The crossing of the pair commutes with `ι ⊗ ι` into the self-passage of `K`. -/
theorem cross_iotaiota : Tc * (B.iota ⊗ₖ B.iota) = (B.iota ⊗ₖ B.iota) * B.selfPassage := by
  have range : (B.iota ⊗ₖ B.iota) * (B.iota ⊗ₖ B.iota)ᴴ = Kin.code ⊗ₖ Kin.code := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, B.iota_range]
  have fix : (Kin.code ⊗ₖ Kin.code) * (B.iota ⊗ₖ B.iota) = B.iota ⊗ₖ B.iota := by
    rw [← Matrix.mul_kronecker_mul, B.code_mul_iota]
  unfold selfPassage
  calc Tc * (B.iota ⊗ₖ B.iota) = Tc * ((Kin.code ⊗ₖ Kin.code) * (B.iota ⊗ₖ B.iota)) := by rw [fix]
    _ = (Kin.code ⊗ₖ Kin.code) * Tc * (B.iota ⊗ₖ B.iota) := by
        rw [← Matrix.mul_assoc, passage_commute_code]
    _ = _ := by rw [← range]; simp only [Matrix.mul_assoc]

/-- **The half-braid of the self-passage of `K` with its passages through a word.** -/
theorem wordPass_braid : ProbeHalfBraid B.selfPassage (B.wordPass W) (B.wordPass W) := by
  have hb : ProbeHalfBraid Tc (T.c pair W) (T.c pair W) :=
    probeHalfBraid_of_hexagon_mixed Tc (T.c pair W) (T.c (.tensor pair pair) W)
      (hexEntry_mixed _ _ (T.hexagon_reverse pair pair W)) (T.natural_left (T.mem pair pair) W)
  exact SymPlGH.Evaluation.Odd.Codes.probeHalfBraid_compressProbes hb B.iota B.iota B.iota_isometry
    B.iota_isometry (B.wordPass_natural W) (B.wordPass_natural W) (B.cross_iotaiota)

/-- **Every word of the strand is a carrier of the code of the first opening.** -/
def wordCarrier : B.codeFamily.Carrier Iw where
  pass _ := B.wordPass W
  unitary _ := B.wordPass_unitary W
  magic _ := B.wordPass_magic W
  braid _ _ := B.wordPass_braid W

end Word

/-- **The strand is a carrier of the code of the first opening.** -/
abbrev strandCarrier : B.codeFamily.Carrier (Index F.dim strand) := B.wordCarrier strand

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames

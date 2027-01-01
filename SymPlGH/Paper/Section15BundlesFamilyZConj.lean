module

public import SymPlGH.Paper.Section15BundlesCodeUnitaryIso
public import SymPlGH.Paper.Section15BundlesKeptPassages
public import SymPlGH.Evaluation.Odd.Fine.PairedCrossing
public import SymPlGH.Evaluation.Odd.Codes.FrobLetterMates
public import SymPlGH.Evaluation.Odd.Codes.FrobDiagAlgebraic
public import SymPlGH.Core.SquareBundlePassage

/-!
# Lemma 15.67: a family of codes conjugated by unitary isomorphisms of its codes

A family of codes of Section 13 (`FrobCodeFamily`) is carried to a family with other codes by unitary isomorphisms of
codes (`CodeUnitaryIso`) at every sort: the codes are replaced and every passage is conjugated by the unitaries of its
two strands.

* `CodeUnitaryIso.refl`, `CodeUnitaryIso.symm`: the identity and the inverse of a unitary isomorphism of codes;
* `codeConjPass`, `conjPassage`: a passage `T : Y ⊗ H → H ⊗ Y` conjugated by a unitary `B` of the code,
  `(1 ⊗ B) T (Bᴴ ⊗ 1)`, and also by a unitary `A` of the carrier, `(A ⊗ B) T (Bᴴ ⊗ Aᴴ)` (`conjPassage_eq`);
* `FrobPassLaws.codeConj`, `FrobPassLaws.isoConj`: the passage laws are carried by a unitary isomorphism of the code
  and a unitary of the carrier;
* `ProbeHalfBraid.conjPassages`: half-braids are kept when the three strands are conjugated by unitaries;
* `FrobCodeFamily.isoConj`: **the family conjugated by unitary isomorphisms of its codes**;
  `FrobCodeFamily.Carrier.isoConj`: a carrier of the family as a carrier of the conjugated family;
  `FrobMixedCrossing.isoConj`: mixed crossings with the conjugated family;
* `FrobCodeFamily.Carrier.isoConj_hom`, `FrobCodeFamily.Carrier.isoConj_mateOf`, `FrobCodeFamily.isoConj_algebraic`,
  `FrobCodeFamily.Carrier.isoConj_algebraic`, `FrobMixedCrossing.isoConj_algebraic`: maps of carriers, mates and
  algebraic entries are kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace CodeUnitaryIso

/-- **The identity isomorphism of a code.** -/
def refl (K : FrobCode) : CodeUnitaryIso K K where
  V := 1
  iso := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  coiso := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  alg := AlgEntries.one
  P := by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  m := by rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  η := Matrix.one_mul _

variable {K K' : FrobCode} (e : CodeUnitaryIso K K')

/-- The unitary carries the projection: `V P = P' V`. -/
theorem P_mul : e.V * K.P = K'.P * e.V := by
  rw [← e.P, Matrix.mul_assoc, Matrix.mul_assoc, e.iso, Matrix.mul_one]

/-- The unitary carries the product: `V m = m' (V ⊗ V)`. -/
theorem m_mul : e.V * K.m = K'.m * (e.V ⊗ₖ e.V) := by
  rw [← e.m, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, e.iso, Matrix.one_kronecker_one, Matrix.mul_one]

/-- **The inverse of a unitary isomorphism of codes**, by the adjoint of its unitary. -/
def symm : CodeUnitaryIso K' K where
  V := e.Vᴴ
  iso := by rw [Matrix.conjTranspose_conjTranspose]; exact e.coiso
  coiso := by rw [Matrix.conjTranspose_conjTranspose]; exact e.iso
  alg := AlgEntries.conjTranspose e.alg
  P := by
    rw [Matrix.conjTranspose_conjTranspose, ← e.P]
    simp only [← Matrix.mul_assoc]
    rw [e.iso, Matrix.one_mul, Matrix.mul_assoc, e.iso, Matrix.mul_one]
  m := by
    rw [Matrix.conjTranspose_conjTranspose, ← e.m]
    simp only [← Matrix.mul_assoc]
    rw [e.iso, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, e.iso, Matrix.one_kronecker_one,
      Matrix.mul_one]
  η := by rw [← e.η, ← Matrix.mul_assoc, e.iso, Matrix.one_mul]

/-- The unitary of the inverse is the adjoint. -/
theorem symm_V : e.symm.V = e.Vᴴ := rfl

end CodeUnitaryIso

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH SymPlGH.CopyPartition
open SymPlGH.Paper.Section15Steps (CodeUnitaryIso)
open scoped Matrix Kronecker

section Conj

variable {Y Y' U U' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype U] [DecidableEq U]
  [Fintype U'] [DecidableEq U']

/-- **A passage conjugated by a unitary of the code**: `(1 ⊗ B) T (Bᴴ ⊗ 1)`. -/
def codeConjPass (B : Matrix U' U ℂ) (T : Matrix (Y × U) (U × Y) ℂ) : Matrix (Y × U') (U' × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ B) * T * (Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ))

/-- **A passage conjugated by a unitary of the carrier and a unitary of the code**. -/
def conjPassage (A : Matrix Y' Y ℂ) (B : Matrix U' U ℂ) (T : Matrix (Y × U) (U × Y) ℂ) :
    Matrix (Y' × U') (U' × Y') ℂ :=
  transportCodePassage A (codeConjPass B T)

/-- The conjugated passage is `(A ⊗ B) T (Bᴴ ⊗ Aᴴ)`. -/
theorem conjPassage_eq (A : Matrix Y' Y ℂ) (B : Matrix U' U ℂ) (T : Matrix (Y × U) (U × Y) ℂ) :
    conjPassage A B T = (A ⊗ₖ B) * T * (Bᴴ ⊗ₖ Aᴴ) := by
  unfold conjPassage transportCodePassage codeConjPass
  have l : (A ⊗ₖ (1 : Matrix U' U' ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ B) = A ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have r : (Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix U' U' ℂ) ⊗ₖ Aᴴ) = Bᴴ ⊗ₖ Aᴴ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← l, ← r]
  simp only [Matrix.mul_assoc]

/-- The conjugation by identities is the identity. -/
theorem conjPassage_one_one (T : Matrix (Y × U) (U × Y) ℂ) :
    conjPassage (1 : Matrix Y Y ℂ) (1 : Matrix U U ℂ) T = T := by
  simp only [conjPassage_eq, Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- With the identity of the carrier, the conjugated passage is the conjugation of the code. -/
theorem conjPassage_one_left (B : Matrix U' U ℂ) (T : Matrix (Y × U) (U × Y) ℂ) :
    conjPassage (1 : Matrix Y Y ℂ) B T = codeConjPass B T :=
  transportCodePassage_one _

/-- With the identity of the code, the conjugated passage is the transport of the carrier. -/
theorem conjPassage_one_right (A : Matrix Y' Y ℂ) (T : Matrix (Y × U) (U × Y) ℂ) :
    conjPassage A (1 : Matrix U U ℂ) T = transportCodePassage A T := by
  unfold conjPassage codeConjPass
  simp only [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- **The adjoint of a conjugated passage** is the conjugated adjoint, the two unitaries exchanged. -/
theorem conjPassage_adj (A : Matrix Y' Y ℂ) (B : Matrix U' U ℂ) (T : Matrix (Y × U) (U × Y) ℂ) :
    (conjPassage A B T)ᴴ = conjPassage B A Tᴴ := by
  rw [conjPassage_eq, conjPassage_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

variable {B : Matrix U' U ℂ} (iso : Bᴴ * B = 1) (coiso : B * Bᴴ = 1)

include iso in
/-- The conjugated passage is carried from the passage by `B`. -/
theorem codeConjPass_natural (T : Matrix (Y × U) (U × Y) ℂ) : MatrixPassNatural T (codeConjPass B T) B := by
  unfold MatrixPassNatural codeConjPass
  rw [Matrix.mul_assoc _ (Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ)), ← Matrix.mul_kronecker_mul, iso, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.mul_one]

include iso in
/-- The passage is carried from the conjugated passage by `Bᴴ`. -/
theorem codeConjPass_natural_adj (T : Matrix (Y × U) (U × Y) ℂ) : MatrixPassNatural (codeConjPass B T) T Bᴴ := by
  unfold MatrixPassNatural codeConjPass
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, iso, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.one_mul]

include iso coiso in
/-- The conjugation of an isometric passage is isometric. -/
theorem codeConjPass_iso {T : Matrix (Y × U) (U × Y) ℂ} (h : Tᴴ * T = 1) :
    (codeConjPass B T)ᴴ * codeConjPass B T = 1 := by
  unfold codeConjPass
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  calc (B ⊗ₖ (1 : Matrix Y Y ℂ)) * (Tᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Bᴴ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ B * T *
        (Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (B ⊗ₖ (1 : Matrix Y Y ℂ)) * (Tᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ Bᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ B)) * T) *
        (Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [← Matrix.mul_kronecker_mul, iso, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one, h,
        Matrix.mul_one, ← Matrix.mul_kronecker_mul, coiso, Matrix.mul_one, Matrix.one_kronecker_one]

include iso coiso in
/-- The conjugation of a coisometric passage is coisometric. -/
theorem codeConjPass_coiso {T : Matrix (Y × U) (U × Y) ℂ} (h : T * Tᴴ = 1) :
    codeConjPass B T * (codeConjPass B T)ᴴ = 1 := by
  unfold codeConjPass
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  calc (1 : Matrix Y Y ℂ) ⊗ₖ B * T * (Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((B ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (Tᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ Bᴴ)))
      = (1 : Matrix Y Y ℂ) ⊗ₖ B * (T * ((Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (B ⊗ₖ (1 : Matrix Y Y ℂ))) * Tᴴ) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ Bᴴ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [← Matrix.mul_kronecker_mul, iso, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one, h,
        Matrix.mul_one, ← Matrix.mul_kronecker_mul, coiso, Matrix.mul_one, Matrix.one_kronecker_one]

include iso coiso in
/-- The blocks of a passage conjugated by a unitary of the code are the combinations of its blocks. -/
theorem passageBlock_conjPassage_one (T : Matrix (Y × U) (U × Y) ℂ) (b d : U') :
    passageBlock (conjPassage (1 : Matrix Y Y ℂ) B T) b d =
      ∑ b₀ : U, ∑ d₀ : U, (B b b₀ * starRingEnd ℂ (B d d₀)) • passageBlock T b₀ d₀ := by
  rw [conjPassage_one_left]
  have k := (matrixPassNatural_iff_block _ _ _).1 (codeConjPass_natural iso T)
  calc passageBlock (codeConjPass B T) b d
      = ∑ w : U', (B * Bᴴ) w d • passageBlock (codeConjPass B T) b w := by
        rw [coiso]; simp [Matrix.one_apply]
    _ = ∑ u : U, starRingEnd ℂ (B d u) • ∑ w : U', B w u • passageBlock (codeConjPass B T) b w := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_smul, Finset.smul_sum,
          smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    _ = ∑ u : U, starRingEnd ℂ (B d u) • ∑ w : U, B b w • passageBlock T w u := by simp_rw [k]
    _ = _ := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

include iso coiso in
/-- The entries of a passage conjugated by a unitary of the code. -/
theorem conjPassage_one_apply (T : Matrix (Y × U) (U × Y) ℂ) (y z : Y) (b d : U') :
    conjPassage (1 : Matrix Y Y ℂ) B T (y, b) (d, z) =
      ∑ b₀ : U, ∑ d₀ : U, B b b₀ * T (y, b₀) (d₀, z) * starRingEnd ℂ (B d d₀) := by
  have k := congrFun (congrFun (passageBlock_conjPassage_one iso coiso T b d) y) z
  simp only [passageBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at k
  rw [k]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Conj

/-- **The passage laws are carried by a unitary isomorphism of the code.** -/
theorem FrobPassLaws.codeConj {K K' : FrobCode} (e : CodeUnitaryIso K K') {Y : Type} [Fintype Y] [DecidableEq Y]
    {T : Matrix (Y × K.H) (K.H × Y) ℂ} (h : FrobPassLaws K T) : FrobPassLaws K' (codeConjPass e.V T) where
  iso := codeConjPass_iso e.iso e.coiso h.iso
  coiso := codeConjPass_coiso e.iso e.coiso h.coiso
  support := by
    have k := ((codeConjPass_natural e.iso T).mul h.support).mul (codeConjPass_natural_adj e.iso T)
    unfold MatrixPassNatural at k
    rwa [e.P] at k
  mul := by
    have k := ((codeConjPass_natural e.iso T).mul h.mul).mul
      ((codeConjPass_natural_adj e.iso T).kronecker (codeConjPass_natural_adj e.iso T))
    rwa [e.m] at k
  unit := by
    have k := (codeConjPass_natural e.iso T).mul h.unit
    rwa [e.η] at k

/-- **The passage laws are carried by a unitary isomorphism of the code and a unitary of the carrier.** -/
theorem FrobPassLaws.isoConj {K K' : FrobCode} (e : CodeUnitaryIso K K') {Y Y' : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] (A : Matrix Y' Y ℂ) (iso : Aᴴ * A = 1) (coiso : A * Aᴴ = 1)
    {T : Matrix (Y × K.H) (K.H × Y) ℂ} (h : FrobPassLaws K T) : FrobPassLaws K' (conjPassage A e.V T) :=
  (h.codeConj e).transport A iso coiso

section Braid

variable {P Q X P' Q' X' : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype X]
  [DecidableEq X] [Fintype P'] [DecidableEq P'] [Fintype Q'] [DecidableEq Q'] [Fintype X'] [DecidableEq X']

/-- **Half-braids are kept when the three strands are conjugated by unitaries.** -/
theorem _root_.SymPlGH.CopyPartition.ProbeHalfBraid.conjPassages {C : Matrix (Q × P) (P × Q) ℂ}
    {R : Matrix (X × P) (P × X) ℂ} {S : Matrix (X × Q) (Q × X) ℂ} (h : ProbeHalfBraid C R S)
    (BP : Matrix P' P ℂ) (isoP : BPᴴ * BP = 1) (coisoP : BP * BPᴴ = 1)
    (BQ : Matrix Q' Q ℂ) (isoQ : BQᴴ * BQ = 1) (coisoQ : BQ * BQᴴ = 1)
    (JX : Matrix X' X ℂ) (isoX : JXᴴ * JX = 1) (coisoX : JX * JXᴴ = 1) :
    ProbeHalfBraid (conjPassage BQ BP C) (conjPassage JX BP R) (conjPassage JX BQ S) := by
  have h₁ : ProbeHalfBraid (conjPassage BQ BP C) (codeConjPass BP R) (codeConjPass BQ S) := by
    refine Fine.ProbeHalfBraid.compress_probes h BPᴴ BQᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact coisoP)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact coisoQ) (codeConjPass_natural_adj isoP R)
      (codeConjPass_natural_adj isoQ S) ?_
    rw [conjPassage_eq]
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul, isoQ, isoP, Matrix.one_kronecker_one, Matrix.one_mul]
  exact h₁.transportCarrier JX isoX coisoX

end Braid

section Kron

variable {Y Y' U U' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype U] [DecidableEq U]
  [Fintype U'] [DecidableEq U'] {A : Matrix Y' Y ℂ} {B : Matrix U' U ℂ}

/-- A conjugated passage followed by conjugated maps is the conjugation of the passage followed by the maps. -/
theorem conjPassage_mul_kron (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (T : Matrix (Y × U) (U × Y) ℂ)
    (Z : Matrix U U ℂ) (W : Matrix Y Y ℂ) :
    conjPassage A B T * ((B * Z * Bᴴ) ⊗ₖ (A * W * Aᴴ)) = conjPassage A B (T * (Z ⊗ₖ W)) := by
  have h1 : Bᴴ * (B * Z * Bᴴ) = Z * Bᴴ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  have h2 : Aᴴ * (A * W * Aᴴ) = W * Aᴴ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  rw [conjPassage_eq, conjPassage_eq, Matrix.mul_assoc _ (Bᴴ ⊗ₖ Aᴴ), ← Matrix.mul_kronecker_mul, h1, h2,
    Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc]

/-- Conjugated maps followed by a conjugated passage are the conjugation of the maps followed by the passage. -/
theorem kron_mul_conjPassage (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (T : Matrix (Y × U) (U × Y) ℂ)
    (Z : Matrix Y Y ℂ) (W : Matrix U U ℂ) :
    ((A * Z * Aᴴ) ⊗ₖ (B * W * Bᴴ)) * conjPassage A B T = conjPassage A B ((Z ⊗ₖ W) * T) := by
  have h1 : A * Z * Aᴴ * A = A * Z := by rw [Matrix.mul_assoc, hA, Matrix.mul_one]
  have h2 : B * W * Bᴴ * B = B * W := by rw [Matrix.mul_assoc, hB, Matrix.mul_one]
  rw [conjPassage_eq, conjPassage_eq]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, h1, h2, Matrix.mul_kronecker_mul]

end Kron

/-! ### The conjugated family -/

namespace FrobCodeFamily

variable {τ : Type} [Fintype τ] [DecidableEq τ] (F : FrobCodeFamily τ) (C' : τ → FrobCode)
  (e : ∀ t, CodeUnitaryIso (F.code t) (C' t))

/-- **The family conjugated by unitary isomorphisms of its codes** (Lemma 15.67): the codes `C' t`, and the crossing of
`s` through `t` conjugated by the unitaries of `t` and `s`. -/
def isoConj : FrobCodeFamily τ where
  code := C'
  T s t := conjPassage (e t).V (e s).V (F.T s t)
  laws s t := (F.laws s t).isoConj (e s) (e t).V (e t).iso (e t).coiso
  carrier s t := by
    have k := congrArg (conjPassage (e t).V (e s).V) (F.carrier s t)
    rw [← conjPassage_mul_kron (e t).iso (e s).iso, ← kron_mul_conjPassage (e t).iso (e s).iso, (e t).P,
      Matrix.mul_one, (e s).coiso] at k
    exact k
  opposite s t := by
    have k := congrArg (conjPassage (e s).V (e t).V) (F.opposite s t)
    rw [← conjPassage_mul_kron (e s).iso (e t).iso, ← conjPassage_mul_kron (e s).iso (e t).iso, (e t).P, (e s).P,
      ← conjPassage_adj] at k
    exact k
  braid s t u := (F.braid s t u).conjPassages (e s).V (e s).iso (e s).coiso (e t).V (e t).iso (e t).coiso
    (e u).V (e u).iso (e u).coiso
  fixesCopy s := by
    rw [← (e s).m, conjPassage_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose]
    calc (e s).V ⊗ₖ (e s).V * F.T s s * ((e s).Vᴴ ⊗ₖ (e s).Vᴴ) * (((e s).V ⊗ₖ (e s).V) * ((F.code s).mᴴ * (e s).Vᴴ))
        = (e s).V ⊗ₖ (e s).V * F.T s s * (((e s).Vᴴ * (e s).V) ⊗ₖ ((e s).Vᴴ * (e s).V)) * (F.code s).mᴴ *
            (e s).Vᴴ := by
          rw [Matrix.mul_kronecker_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [(e s).iso, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_assoc _ (F.T s s), F.fixesCopy]
          simp only [Matrix.mul_assoc]

variable {F C' e}

/-- The codes of the conjugated family. -/
theorem isoConj_code (t : τ) : (F.isoConj C' e).code t = C' t := rfl

/-- The crossings of the conjugated family. -/
theorem isoConj_T (s t : τ) : (F.isoConj C' e).T s t = conjPassage (e t).V (e s).V (F.T s t) := rfl

variable (F C' e) in
/-- **A carrier of the family as a carrier of the conjugated family**: every code passes it by its passage conjugated
by the unitary of the code. -/
def Carrier.isoConj {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) : (F.isoConj C' e).Carrier Y where
  pass s := conjPassage (1 : Matrix Y Y ℂ) (e s).V (V.pass s)
  laws s := (V.laws s).isoConj (e s) 1 (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
  braid s t := (V.braid s t).conjPassages (e s).V (e s).iso (e s).coiso (e t).V (e t).iso (e t).coiso 1
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) (by rw [Matrix.conjTranspose_one, Matrix.one_mul])

/-- The passages of the conjugated carrier. -/
theorem Carrier.isoConj_pass {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (s : τ) :
    (V.isoConj F C' e).pass s = conjPassage (1 : Matrix Y Y ℂ) (e s).V (V.pass s) := rfl

/-- The blocks of the conjugated carrier are the combinations of the blocks of the carrier. -/
theorem Carrier.isoConj_block {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (s : τ) (b d : (C' s).H) :
    passageBlock ((V.isoConj F C' e).pass s) b d =
      ∑ b₀, ∑ d₀, ((e s).V b b₀ * starRingEnd ℂ ((e s).V d d₀)) • passageBlock (V.pass s) b₀ d₀ :=
  passageBlock_conjPassage_one (e s).iso (e s).coiso _ b d

/-- **Maps of carriers of the family are maps of the carriers of the conjugated family.** -/
theorem Carrier.isoConj_hom {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {V : F.Carrier Y} {V' : F.Carrier Y'} {M : Matrix Y' Y ℂ} (h : Carrier.Hom V V' M) :
    Carrier.Hom (V.isoConj F C' e) (V'.isoConj F C' e) M := fun s a b => by
  rw [Carrier.isoConj_block, Carrier.isoConj_block, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun d₀ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, h s b₀ d₀]

/-- **Mates are kept by the conjugation.** -/
theorem Carrier.isoConj_mateOf {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {V' : F.Carrier Y'} {V : F.Carrier Y} {eq : Y' ≃ Y} (hm : V'.MateOf V eq) :
    (V'.isoConj F C' e).MateOf (V.isoConj F C' e) eq := fun s y₂ h' h y => by
  rw [Carrier.isoConj_pass, Carrier.isoConj_pass, conjPassage_one_apply (e s).iso (e s).coiso,
    conjPassage_one_apply (e s).iso (e s).coiso, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun d₀ _ => ?_
  rw [hm s, map_mul, map_mul, Complex.conj_conj]
  ring

end FrobCodeFamily

/-! ### Mixed crossings with the conjugated family -/

namespace FrobMixedCrossing

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily σ}
  {G : FrobCodeFamily τ} (M : FrobMixedCrossing F G) (C' : τ → FrobCode) (e : ∀ t, CodeUnitaryIso (G.code t) (C' t))

theorem one_iso_one {Z : Type} [Fintype Z] [DecidableEq Z] : (1 : Matrix Z Z ℂ)ᴴ * 1 = 1 := by
  rw [Matrix.conjTranspose_one, Matrix.one_mul]

theorem one_coiso_one {Z : Type} [Fintype Z] [DecidableEq Z] : (1 : Matrix Z Z ℂ) * 1ᴴ = 1 := by
  rw [Matrix.conjTranspose_one, Matrix.one_mul]

/-- **The mixed crossings with the conjugated family**: the passage of an old code through the line of a new code
conjugated by the unitary of the new code. -/
def isoConj : FrobMixedCrossing F (G.isoConj C' e) where
  mix s t := conjPassage (e t).V (1 : Matrix (F.code s).H (F.code s).H ℂ) (M.mix s t)
  laws s t := (M.laws s t).isoConj (CodeUnitaryIso.refl _) (e t).V (e t).iso (e t).coiso
  laws_adj s t := by
    show FrobPassLaws (C' t) (conjPassage (e t).V (1 : Matrix (F.code s).H (F.code s).H ℂ) (M.mix s t))ᴴ
    rw [conjPassage_adj]
    exact (M.laws_adj s t).isoConj (e t) (1 : Matrix (F.code s).H (F.code s).H ℂ) one_iso_one one_coiso_one
  carrier s t := by
    have k := congrArg (conjPassage (e t).V (1 : Matrix (F.code s).H (F.code s).H ℂ)) (M.carrier s t)
    rw [← conjPassage_mul_kron (e t).iso one_iso_one, ← kron_mul_conjPassage (e t).iso one_iso_one] at k
    simp only [Matrix.mul_one, Matrix.conjTranspose_one, (e t).P] at k
    exact k
  carrier_adj s t := by
    have k := congrArg (conjPassage (1 : Matrix (F.code s).H (F.code s).H ℂ) (e t).V) (M.carrier_adj s t)
    rw [← conjPassage_mul_kron one_iso_one (e t).iso, ← kron_mul_conjPassage one_iso_one (e t).iso,
      ← conjPassage_adj] at k
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_one, (e t).coiso] at k
    exact k
  braid_oon s t u := by
    have k := (M.braid_oon s t u).conjPassages
      (1 : Matrix (F.code s).H (F.code s).H ℂ) one_iso_one one_coiso_one
      (1 : Matrix (F.code t).H (F.code t).H ℂ) one_iso_one one_coiso_one
      (e u).V (e u).iso (e u).coiso
    rwa [conjPassage_one_one] at k
  braid_ono s t u := by
    have k := (M.braid_ono s t u).conjPassages
      (1 : Matrix (F.code s).H (F.code s).H ℂ) one_iso_one one_coiso_one
      (e t).V (e t).iso (e t).coiso
      (1 : Matrix (F.code u).H (F.code u).H ℂ) one_iso_one one_coiso_one
    rwa [conjPassage_one_one, ← conjPassage_adj] at k
  braid_noo s t u := by
    have k := (M.braid_noo s t u).conjPassages
      (e s).V (e s).iso (e s).coiso
      (1 : Matrix (F.code t).H (F.code t).H ℂ) one_iso_one one_coiso_one
      (1 : Matrix (F.code u).H (F.code u).H ℂ) one_iso_one one_coiso_one
    rwa [conjPassage_one_one, ← conjPassage_adj, ← conjPassage_adj] at k
  braid_onn s t u := by
    have k := (M.braid_onn s t u).conjPassages
      (1 : Matrix (F.code s).H (F.code s).H ℂ) one_iso_one one_coiso_one
      (e t).V (e t).iso (e t).coiso
      (e u).V (e u).iso (e u).coiso
    exact k
  braid_non s t u := by
    have k := (M.braid_non s t u).conjPassages
      (e s).V (e s).iso (e s).coiso
      (1 : Matrix (F.code t).H (F.code t).H ℂ) one_iso_one one_coiso_one
      (e u).V (e u).iso (e u).coiso
    rwa [← conjPassage_adj] at k
  braid_nno s t u := by
    have k := (M.braid_nno s t u).conjPassages
      (e s).V (e s).iso (e s).coiso
      (e t).V (e t).iso (e t).coiso
      (1 : Matrix (F.code u).H (F.code u).H ℂ) one_iso_one one_coiso_one
    rwa [← conjPassage_adj, ← conjPassage_adj] at k

/-- The passages of the mixed crossings with the conjugated family. -/
theorem isoConj_mix (s : σ) (t : τ) :
    (M.isoConj C' e).mix s t = conjPassage (e t).V (1 : Matrix (F.code s).H (F.code s).H ℂ) (M.mix s t) := rfl

end FrobMixedCrossing

/-! ### Algebraic entries -/

section Algebraic

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {C' : τ → FrobCode}
  {e : ∀ t, CodeUnitaryIso (F.code t) (C' t)}

/-- A conjugated passage has algebraic entries when the passage and the unitaries have. -/
theorem conjPassage_algebraic {Y Y' U U' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {A : Matrix Y' Y ℂ} {B : Matrix U' U ℂ}
    {T : Matrix (Y × U) (U × Y) ℂ} (hA : ∀ i j, IsAlgebraic ℚ (A i j)) (hB : ∀ i j, IsAlgebraic ℚ (B i j))
    (hT : ∀ i j, IsAlgebraic ℚ (T i j)) : ∀ i j, IsAlgebraic ℚ (conjPassage A B T i j) := by
  rw [conjPassage_eq]
  exact AlgEntries.mul (AlgEntries.mul (AlgEntries.kronecker hA hB) hT)
    (AlgEntries.kronecker (AlgEntries.conjTranspose hB) (AlgEntries.conjTranspose hA))

/-- **The conjugated family has algebraic entries** when the family has. -/
theorem FrobCodeFamily.isoConj_algebraic (hF : F.Algebraic) : (F.isoConj C' e).Algebraic where
  P s := by
    show ∀ a b, IsAlgebraic ℚ ((C' s).P a b)
    rw [← (e s).P]
    exact AlgEntries.mul (AlgEntries.mul (e s).alg (hF.P s)) (AlgEntries.conjTranspose (e s).alg)
  m s := by
    show ∀ a p, IsAlgebraic ℚ ((C' s).m a p)
    rw [← (e s).m]
    exact AlgEntries.mul (AlgEntries.mul (e s).alg (hF.m s))
      (AlgEntries.kronecker (AlgEntries.conjTranspose (e s).alg) (AlgEntries.conjTranspose (e s).alg))
  η s := by
    show ∀ a u, IsAlgebraic ℚ ((C' s).η a u)
    rw [← (e s).η]
    exact AlgEntries.mul (e s).alg (hF.η s)
  T s t := conjPassage_algebraic (e t).alg (e s).alg (hF.T s t)

/-- **The conjugated carrier has algebraic passages** when the carrier has. -/
theorem FrobCodeFamily.Carrier.isoConj_algebraic {Y : Type} [Fintype Y] [DecidableEq Y] {V : F.Carrier Y}
    (hA : V.Algebraic) : (V.isoConj F C' e).Algebraic := fun s =>
  conjPassage_algebraic AlgEntries.one (e s).alg (hA s)

/-- **The conjugated mixed crossings have algebraic entries.** -/
theorem FrobMixedCrossing.isoConj_algebraic {σ : Type} [Fintype σ] [DecidableEq σ] {F₀ : FrobCodeFamily σ}
    {M : FrobMixedCrossing F₀ F} (hM : ∀ s t p p', IsAlgebraic ℚ (M.mix s t p p')) :
    ∀ s t p p', IsAlgebraic ℚ ((M.isoConj C' e).mix s t p p') :=
  fun s t => conjPassage_algebraic (e t).alg AlgEntries.one (hM s t)

end Algebraic

end SymPlGH.Evaluation.Odd.Codes

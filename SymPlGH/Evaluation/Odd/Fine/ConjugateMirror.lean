module

public import SymPlGH.Problem.Native.NativeNeutralProbeFamily
public import SymPlGH.Problem.Marked.MarkedRectangularConjugation
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.Placed.PlacedDoubleFineCycle
public import SymPlGH.Evaluation.Odd.Fine.CodeCross
public import SymPlGH.Evaluation.Odd.Fine.LiftProjections
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages

@[expose] public section

attribute [local simp] Function.swap

/-!
# The conjugate of a placed probe exchange (Lemma 15.16, Mirror 954)

Lemma 15.16 (the self-passage `R_R` of the mirror strand is the conjugate of the right fine
self-passage of the family; at the mirror shores the coordinates are conjugate),
Lemma 15.16 (the braid relations of the family, Section 13).

* `NativeProbeExchange.conj`: **the conjugate of a placed probe exchange between real charts is a placed probe
  exchange**, placed by the conjugate gadget (`MarkedRectangularOperator.conjugate`) at the scale conjugated by the
  field conjugation;
* `FineCodeData.conjFamily`, `FineCodeData.conjMirror`: **the fine datum of the conjugate mirror**: the fine family
  with the self-passage `R_R` of the mirror strand conjugated, whose half-braids are those of
  every family of Lemma 15.16 (`NativeNeutralProbeFamily.half_braid`), with the codes, expectations and vacua of `d`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

local notation "χ" => starRingEnd ℂ

section Laws

variable {U V Y : Type} [Fintype U] [Fintype V] [Fintype Y] [DecidableEq U] [DecidableEq V] [DecidableEq Y]

private theorem kronecker_map_star {α β γ δ : Type} (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    (A ⊗ₖ B).map χ = A.map χ ⊗ₖ B.map χ := by
  ext ⟨i, j⟩ ⟨k, m⟩
  simp [Matrix.kroneckerMap_apply, map_mul]

theorem ConjugateMirror.one_map_star {α : Type} [DecidableEq α] : (1 : Matrix α α ℂ).map χ = 1 :=
  Matrix.map_one χ (map_zero χ) (map_one χ)
open ConjugateMirror

/-- Conjugation keeps the naturality square of a passage. -/
theorem map_star_passNatural {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (h : MatrixPassNatural source target M) :
    MatrixPassNatural (source.map χ) (target.map χ) (M.map χ) := by
  unfold MatrixPassNatural at h ⊢
  have e := congrArg (fun N => N.map χ) h
  simp only [Matrix.map_mul, kronecker_map_star, one_map_star] at e
  exact e

theorem ConjugateMirror.successiveCablePassage_map_star {S : Type} [Fintype S] [DecidableEq S]
    (L : Matrix (Y × U) (U × Y) ℂ) (R : Matrix (Y × S) (S × Y) ℂ) :
    (successiveCablePassage L R).map χ = successiveCablePassage (L.map χ) (R.map χ) := by
  ext a b
  simp [successiveCablePassage, passageBlock, Matrix.mul_apply, map_sum, map_mul]

theorem secondProbeExchange_map_star (C : Matrix (U × V) (V × U) ℂ) :
    (secondProbeExchange C).map χ = secondProbeExchange (C.map χ) := rfl

theorem ConjugateMirror.coordinateCopy_map_star : (coordinateCopy (C := U)).map χ = coordinateCopy := by
  ext p a
  by_cases h : p = (a, a) <;> simp [coordinateCopy, h]

theorem ConjugateMirror.conjTranspose_map_star {α β : Type} (A : Matrix α β ℂ) : (A.map χ)ᴴ = Aᴴ.map χ :=
  (Matrix.conjTranspose_map χ (fun _ => rfl)).symm

/-- Conjugation keeps the unit flips of an exchange. -/
theorem probeExchangeUnits_map_star {C : Matrix (U × V) (V × U) ℂ} (h : ProbeExchangeUnits C) :
    ProbeExchangeUnits (C.map χ) where
  first u v b := by
    have e := congrArg χ (h.first u v b)
    rw [map_sum] at e
    simp only [Matrix.map_apply]
    rw [e]
    split <;> simp
  second u v a := by
    have e := congrArg χ (h.second u v a)
    rw [map_sum] at e
    simp only [Matrix.map_apply]
    rw [e]
    split <;> simp

theorem ConjugateMirror.orderedProductChart_map_star {α β : Type} {l r n m : ℕ}
    (J : Matrix (Fin n → Fin l ⊕ Fin r) α ℂ) (K : Matrix (Fin m → Fin l ⊕ Fin r) β ℂ) :
    (orderedProductChart J K).map χ = orderedProductChart (J.map χ) (K.map χ) := by
  ext a ⟨x, y⟩
  exact star_mul' _ _

/-- Conjugation keeps the magic Gram projections of a self-passage. -/
theorem checkerboardBlockProjections_map_star {T : Matrix (V × U) (U × V) ℂ}
    (blocks : CheckerboardBlockProjections T) : CheckerboardBlockProjections (T.map χ) := by
  apply checkerboardBlockProjections_of_unitary_blocks
  · rw [conjTranspose_map_star, ← Matrix.map_mul, blocks.unitary.1, one_map_star]
  · rw [conjTranspose_map_star, ← Matrix.map_mul, blocks.unitary.2, one_map_star]
  · intro a b
    change ((passageBlock T a b).map χ)ᴴ = (passageBlock T a b).map χ
    rw [conjTranspose_map_star, (blocks.hermitian a b).eq]
  · intro a b
    change (passageBlock T a b).map χ * (passageBlock T a b).map χ = (passageBlock T a b).map χ
    rw [← Matrix.map_mul, (blocks.idempotent a b).eq]

end Laws

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {s : Fin a → Bool} {t : Fin b → Bool} {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
  {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

local notation "emb" => P.field.complexEmbedding

/-- **The conjugate of a placed probe exchange between real charts** (Lemma 15.16): the entrywise conjugate exchange,
placed by the conjugate gadget at the conjugate scale. -/
def NativeProbeExchange.conj (F : NativeProbeExchange R emb s t J K) (M : MarkedMirrorPlacement R)
    (cj : P.field.K →+* P.field.K) (keep : ∀ x, emb (cj x) = star (emb x))
    (edge : ∀ x y, emb (P.block x y ^ (M.period - 1)) = star (emb (P.block x y)))
    (left : ∀ m x, emb (P.leftFields.get (M.leftLabel m) x) = star (emb (P.leftFields.get m x)))
    (right : ∀ m y, emb (P.rightFields.get (M.rightLabel m) y) = star (emb (P.rightFields.get m y)))
    (hJ : J.map χ = J) (hK : K.map χ = K) :
    NativeProbeExchange R emb s t J K where
  exchange := F.exchange.map χ
  iso := by rw [ConjugateMirror.conjTranspose_map_star, ← Matrix.map_mul, F.iso, ConjugateMirror.one_map_star]
  coiso := by rw [ConjugateMirror.conjTranspose_map_star, ← Matrix.map_mul, F.coiso, ConjugateMirror.one_map_star]
  copyLeft := by
    have h := map_star_passNatural F.copyLeft
    rwa [ConjugateMirror.successiveCablePassage_map_star, (ConjugateMirror.conjTranspose_map_star _).symm.trans
      (congrArg Matrix.conjTranspose ConjugateMirror.coordinateCopy_map_star)] at h
  copyRight := by
    have h := map_star_passNatural F.copyRight
    rwa [ConjugateMirror.successiveCablePassage_map_star, secondProbeExchange_map_star, (ConjugateMirror.conjTranspose_map_star _).symm.trans
      (congrArg Matrix.conjTranspose ConjugateMirror.coordinateCopy_map_star)] at h
  units := probeExchangeUnits_map_star F.units
  placement := (F.placement.conjugate M).castWordsAndCurrents rfl rfl neg_zero neg_zero
  scale := cj F.scale
  scaleLive := (map_ne_zero cj).mpr F.scaleLive
  read := by
    rw [table_castWordsAndCurrents, F.placement.table_conjugate M cj
      (fun x y => (RingHom.injective emb) ((edge x y).trans (keep _).symm))
      (fun m x => (RingHom.injective emb) ((left m x).trans (keep _).symm))
      (fun m y => (RingHom.injective emb) ((right m y).trans (keep _).symm))]
    have e : (F.placement.table.map emb).map χ = _ := congrArg (fun N => N.map χ) F.read
    have hk : (emb ∘ cj) = (χ ∘ emb) := funext fun x => (keep x).trans rfl
    rw [Matrix.map_map, hk, ← Matrix.map_map, e, Matrix.map_smulₛₗ χ χ _ (map_mul χ _), Matrix.map_mul,
      Matrix.map_mul, keep, ← ConjugateMirror.conjTranspose_map_star, ConjugateMirror.orderedProductChart_map_star, ConjugateMirror.orderedProductChart_map_star,
      hJ, hK]
    rfl

end SymPlGH.TwoSorted

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Classical Matrix Kronecker

local notation "χ" => starRingEnd ℂ

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- Each chart of the fine family is fixed by complex conjugation. -/
theorem chart_map_star (i : Bool) : (d.F.chart i).map χ = d.F.chart i := by
  ext x j
  exact d.real i x j

/-- The exchanges of the fine family with the self-passage of the mirror strand conjugated. -/
def conjExchange : ∀ i j : Bool, NativeProbeExchange X.palette X.presentation.field.complexEmbedding
    (fun _ : Fin 1 => (d.F.shore i : Bool)) (fun _ : Fin 1 => (d.F.shore j : Bool)) (d.F.chart i) (d.F.chart j)
  | true, true => (d.F.exchange true true).conj X.mirror X.conj X.keep X.edge X.left X.right
      (d.chart_map_star true) (d.chart_map_star true)
  | false, j => d.F.exchange false j
  | true, false => d.F.exchange true false

/-- **The fine family with the conjugate mirror self-passage** (Lemma 15.16): the self-passage `R_R` of the mirror
strand of the text, the conjugate of the right fine self-passage, with the same charts, the same self-passage of
`D_L` and the same mixed passages. -/
def conjFamily : NativeNeutralProbeFamily X.palette (FineProbeLabel S T) where
  shore := d.F.shore
  chart := d.F.chart
  isometry := d.F.isometry
  wire := d.F.wire
  copy := d.F.copy
  exchange := d.conjExchange

/-- **The fine datum of the conjugate mirror** (Lemma 15.16, Mirror 954): the fine family with the conjugate
mirror self-passage, whose half-braids are those of every family of Lemma 15.16 (Section 13), with the maximal codes,
expectations and vacua of `d`. -/
def conjMirror : FineCodeData X CR CL where
  F := d.conjFamily
  shore := d.shore
  chartL := d.chartL
  chartR := d.chartR
  real := d.real
  blocksL := d.blocksL
  blocksR := checkerboardBlockProjections_map_star d.blocksR
  twist := d.twist
  back := d.back
  braid i j k := by
    have : ∀ i, Nonempty (FineProbeLabel S T i) := d.nonempty
    exact d.conjFamily.half_braid i j k X.mirror X.edge X.left X.right X.conj X.keep X.finite
  E := d.E
  native := d.native
  common := d.common
  D := d.D
  one := d.one
  sizes := d.sizes
  code := d.code
  root := d.root
  line := d.line
  vacuum := d.vacuum
  vacuumState := d.vacuumState
  uniformState := d.uniformState

/-- The conjugate mirror has the same exchange from `false` to `true`. -/
theorem conjMirror_exch_ft : d.conjMirror.exch false true = d.exch false true := rfl

/-- The conjugate mirror has the same total-zero projections. -/
theorem conjMirror_totalZeroPair (i : Bool) : d.conjMirror.totalZeroPair i = d.totalZeroPair i := rfl

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine

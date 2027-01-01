module

public import SymPlGH.Even.Direct.Even.EvenRouteDatum
public import SymPlGH.Evaluation.Odd.Record.ProbeBankFull
public import SymPlGH.Evaluation.Frames.FrameOperationsBank

/-!
# The full-frame alphabet of the even datum and the compression of its tensors

Lemma 14.24 (the regular injective-tuple idempotent `O` is applied once at a fixed root reading of an actual frame
bundle and is not adjoined to the palette), Lemma 14.35, Theorem 13.16 (slot products, units, adjoints and permutations
on the full frame are actual), Lemma 13.19 (the opened readers), Lemma 13.28 (the restriction there is a single linear
map).

The tensors of the even datum live on the regular range `K = O A` of the frame, with coordinates `ι`. Their
full counterparts live on the whole frame `A`, on the tuples of the slots: the frame product, unit, slot
exchanges, the frame passages through the letters and the literal readers `Θ = Σ_x R(γ_j(e_x)) ⊗ ρ_x`
(`R(γ_j(e_x))` the right multiplication by the literal slot column of the point `x` at the slot `j`, `ρ`
the natural action of the code on the letter; `litReader`). The reader written with the slot images of the
regular range (`fullReader`) is the regular projection times the literal one and has the same
compression. The coupons, cups and caps carry no reference strand and are the same.

* `EvenDatumCore.fullDim`, `EvenDatumCore.fullKappa`: the letter dimensions of the full alphabet and the
  isometries compressing it (`ι` at the reference letter, read on numbered tuples).
* `EvenDatumCore.fullRead`: the full reading of the datum's generators.
* `EvenDatumCore.fullRead_gen`: every tensor of the datum is the compression of its full reading.
* `EvenDatumCore.fullRead_twoSided`, `EvenDatumCore.fullRead_rooted`: every full generator commutes with
  the regular projections (two-sided), the unit only absorbs them (rooted), since the regular projection is
  central in the frame and natural for the passages and slot exchanges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker


namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- The tuples of the frame numbered. -/
def tupEquiv : C.family.Tup C.sort ≃ Fin (Fintype.card (C.family.Tup C.sort)) := Fintype.equivFin _

/-- The coordinates `ι` of the regular range read on numbered tuples. -/
def iotaN : Matrix (Fin (Fintype.card (C.family.Tup C.sort))) (Fin C.rank) ℂ :=
  C.resolution.ι.submatrix C.tupEquiv.symm id

/-- The compression `iotaN` is an isometry. -/
theorem iotaN_iso : (C.iotaN)ᴴ * C.iotaN = 1 := by
  rw [iotaN, Matrix.conjTranspose_submatrix]
  change (C.resolution.ιᴴ).submatrix (Equiv.refl _) C.tupEquiv.symm *
    C.resolution.ι.submatrix C.tupEquiv.symm (Equiv.refl _) = 1
  rw [Matrix.submatrix_mul_equiv, C.resolution.iso, Matrix.submatrix_one_equiv]

/-- The slot image of the point `x` of the code `s` at its slot `i`, on the whole frame. -/
def fullSlotIdem (s : C.sorts) (i : Fin (C.family.slotCount C.sort s)) (x : C.family.X s) :
    C.family.Tup C.sort → ℂ :=
  fun t => ((C.family.sectorMat C.sort)ᴴ * C.family.fusedSlotPoint ⟨s, x⟩ (C.family.slotAt C.sort s i)) t ()

/-- **The opened reader on the whole frame** (Lemma 13.19): `Σ_x R_{s_x} ⊗ ρ_x`. -/
def fullReader (a : Fin (2 * names.length)) (i : Fin (C.family.slotCount C.sort (C.letterSort (nameOf a) (orientOf a)))) :
    Matrix (C.family.Tup C.sort × Fin (C.dim a)) (C.family.Tup C.sort × Fin (C.dim a)) ℂ :=
  ∑ x, rightMulM (C.family.frameMul C.sort) (C.fullSlotIdem _ i x) ⊗ₖ (C.letterReader a).proj x

/-- **The compressed reader is the compression of the full reader** (Section 13): the regular
projection is central in the frame. -/
theorem compress_fullReader (a : Fin (2 * names.length))
    (i : Fin (C.family.slotCount C.sort (C.letterSort (nameOf a) (orientOf a)))) :
    (C.resolution.ιᴴ ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) * C.fullReader a i *
        (C.resolution.ι ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) =
      openedActionReader C.resolution (2 * names.length) C.dim C.letterCarrier a (C.letterReader a) i := by
  unfold fullReader openedActionReader actionReader
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    compress_rightMulM _ _ C.resolution.iso (CodeFamily.SlotResolution.frameMul_regular_right C.resolution),
    ← C.resolution.compMulOf_eq]
  congr 2

/-- **The literal reader of a letter at a slot** (Lemma 13.19): `Σ_x R(γ_j(e_x)) ⊗ ρ_x`
with the literal slot column `γ_j` at the slot `j` of the `i`-th position of the sort of the letter. It is
the composite `(β_j ⊗ I)(I ⊗ δ)` of the slot merge and the coaction of the letter. -/
def litReader (a : Fin (2 * names.length))
    (i : Fin (C.family.slotCount C.sort (C.letterSort (nameOf a) (orientOf a)))) :
    Matrix (C.family.Tup C.sort × Fin (C.dim a)) (C.family.Tup C.sort × Fin (C.dim a)) ℂ :=
  C.family.literalSlotReader C.sort (C.family.slotAt C.sort _ i) _ (C.letterReader a).proj

/-- The full reader is the reader with the slot images of the regular range. -/
theorem fullReader_eq_regular (a : Fin (2 * names.length))
    (i : Fin (C.family.slotCount C.sort (C.letterSort (nameOf a) (orientOf a)))) :
    C.fullReader a i =
      C.family.regularSlotReader C.sort (C.family.slotAt C.sort _ i) _ (C.letterReader a).proj :=
  rfl

/-- **The compressed reader is the compression of the literal reader** (Section 13). -/
theorem compress_litReader (a : Fin (2 * names.length))
    (i : Fin (C.family.slotCount C.sort (C.letterSort (nameOf a) (orientOf a)))) :
    (C.resolution.ιᴴ ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) * C.litReader a i *
        (C.resolution.ι ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) =
      openedActionReader C.resolution (2 * names.length) C.dim C.letterCarrier a (C.letterReader a) i := by
  rw [litReader, ← CodeFamily.compress_regularSlotReader, ← fullReader_eq_regular, compress_fullReader]

/-- **The literal reader commutes with the regular projection** Theorem 13.16. -/
theorem litReader_regular (a : Fin (2 * names.length))
    (i : Fin (C.family.slotCount C.sort (C.letterSort (nameOf a) (orientOf a)))) :
    ((C.resolution.ι * C.resolution.ιᴴ) ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) * C.litReader a i =
      C.litReader a i * ((C.resolution.ι * C.resolution.ιᴴ) ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) :=
  CodeFamily.literalSlotReader_regular _ C.resolution _ _ _

variable {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- The letter dimensions of the full alphabet: the tuples of the frame at the reference letter. -/
def fullDim : Option (Fin (C.datum f conj).tensorsR.letters) → ℕ
  | none => Fintype.card (C.family.Tup C.sort)
  | some a => C.dim a

/-- The isometries compressing the full alphabet: `ι` at the reference letter, the identity at a letter. -/
def fullKappa : ∀ a : Option (Fin (C.datum f conj).tensorsR.letters),
    Matrix (Fin (C.fullDim f conj a)) (Fin ((C.datum f conj).tensorsR.dim a)) ℂ
  | none => C.iotaN
  | some a => (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)

/-- The full compression of every letter is an isometry. -/
theorem fullKappa_iso : ∀ a, (C.fullKappa f conj a)ᴴ * C.fullKappa f conj a = 1
  | none => C.iotaN_iso
  | some a => by
    have h : (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᴴ * 1 = 1 := by simp
    exact h

/-- The compression of a word of the full alphabet. -/
abbrev wC (X : (C.datum f conj).TWord) :=
  wordCompression (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) X

/-- **The full reading of the datum's generators**: the frame product, unit, slot exchanges, frame
passages and full readers on the numbered tuples; the coupons, cups and caps, which carry no reference
strand, read through the compressions of their words. -/
def fullRead : ∀ {X Y : (C.datum f conj).TWord}, (C.datum f conj).alph.Gen X Y → Word.Mat (C.fullDim f conj) X Y
  | _, _, .mul => (C.family.frameMul C.sort).submatrix C.tupEquiv.symm (C.tupEquiv.symm.prodCongr C.tupEquiv.symm)
  | _, _, .unit => (Matrix.of fun x (_ : Unit) => C.family.frameUnit C.sort x).submatrix C.tupEquiv.symm id
  | _, _, .slot g => (C.family.slotExchange C.sort g).submatrix C.tupEquiv.symm C.tupEquiv.symm
  | _, _, .passage a => (C.family.framePassage (C.letterCarrier a) C.sort).submatrix ((Equiv.refl _).prodCongr C.tupEquiv.symm)
      (C.tupEquiv.symm.prodCongr (Equiv.refl _))
  | _, _, .reader a i => (C.litReader a i).submatrix (C.tupEquiv.symm.prodCongr (Equiv.refl _)) (C.tupEquiv.symm.prodCongr (Equiv.refl _))
  | X, Y, g => conjByKappa (C.wC f conj X) (C.wC f conj Y) ((C.datum f conj).alph.read g)

/-! ## The compressions of the words of the generators -/

/-- The compression of the reference letter is the reindexed resolution isometry. -/
theorem wC_ref : C.wC f conj (.letter none) = C.resolution.ι.submatrix C.tupEquiv.symm id := rfl

/-- The compression of two reference letters is the reindexed Kronecker square of the resolution
isometry. -/
theorem wC_refref : C.wC f conj (.tensor (.letter none) (.letter none)) =
    (C.resolution.ι ⊗ₖ C.resolution.ι).submatrix (C.tupEquiv.symm.prodCongr C.tupEquiv.symm) id := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

/-- The compression of a reference letter followed by a letter is the reindexed Kronecker product. -/
theorem wC_refLet (a : Fin (C.datum f conj).tensorsR.letters) : C.wC f conj (.tensor (.letter none) (.letter (some a))) =
    (C.resolution.ι ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)).submatrix
      (C.tupEquiv.symm.prodCongr (Equiv.refl _)) id := by
  ext ⟨u, v⟩ ⟨c, d⟩; rfl

/-- The compression of a letter followed by a reference letter is the reindexed Kronecker product. -/
theorem wC_letRef (a : Fin (C.datum f conj).tensorsR.letters) : C.wC f conj (.tensor (.letter (some a)) (.letter none)) =
    ((1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ C.resolution.ι).submatrix
      ((Equiv.refl _).prodCongr C.tupEquiv.symm) id := by
  ext ⟨u, v⟩ ⟨c, d⟩; rfl

/-- The compression of the empty word is the identity. -/
theorem wC_empty : C.wC f conj .empty = (1 : Matrix Unit Unit ℂ) := rfl

/-- The full-frame projection of a word is the compression times its adjoint. -/
theorem projW_eq (X : (C.datum f conj).TWord) :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) X = C.wC f conj X * (C.wC f conj X)ᴴ :=
  rfl

/-! ## The compressed tensors are the compressions of the full ones -/

variable {f conj}

/-- **Every tensor of the datum is the compression of its full reading** Lemmas 13.28 and 14.24. -/
theorem fullRead_gen (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) :
    ∀ {X Y : (C.datum f conj).TWord} (g : (C.datum f conj).alph.Gen X Y),
      (C.datum f conj).alph.read g = (C.wC f conj Y)ᴴ * C.fullRead f conj g * C.wC f conj X
  | _, _, .mul => by
    have h : (C.datum f conj).alph.read DatumTensors.Gen.mul = C.family.compMulOf C.sort C.resolution.ι := by
      ext i p; exact hf _ (C.complexData.mul_mem i p)
    rw [h, C.resolution.compMulOf_eq, wC_ref, wC_refref]
    exact (compress_reindex _ _ _ _ _).symm
  | _, _, .unit => by
    have h : (C.datum f conj).alph.read DatumTensors.Gen.unit =
        C.resolution.ιᴴ * (Matrix.of fun (x : C.family.Tup C.sort) (_ : Unit) => C.family.frameUnit C.sort x) *
          (1 : Matrix Unit Unit ℂ) := by
      ext i u
      rw [Matrix.mul_one]
      refine (hf _ (C.complexData.unit_mem i)).trans ?_
      change (C.resolution.ιᴴ *ᵥ C.family.frameUnit C.sort) i = _
      rfl
    rw [h, wC_ref, wC_empty]
    exact (compress_reindex (Equiv.refl Unit) _ _ _ _).symm
  | _, _, .slot g => by
    have h : (C.datum f conj).alph.read (DatumTensors.Gen.slot g) =
        C.resolution.ιᴴ * C.family.slotExchange C.sort g * C.resolution.ι := by
      ext i j
      exact (hf _ (C.complexData.slotAction_mem g i j)).trans (congrFun (congrFun (C.resolution.α_def g) i) j)
    rw [h, wC_ref]
    exact (compress_reindex _ _ _ _ _).symm
  | _, _, .passage a => by
    have h : (C.datum f conj).alph.read (DatumTensors.Gen.passage a) =
        ((1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ C.resolution.ι)ᴴ *
          C.family.framePassage (C.letterCarrier a) C.sort *
          (C.resolution.ι ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      have e : C.complexData.passage a = C.family.compPass (C.letterCarrier a) C.sort C.resolution.ι :=
        ofOld_passage (2 * names.length) C.dim C.letterCarrier dualAt C.sort C.resolution.ι a
      ext p q
      refine (hf _ (C.complexData.passage_mem a p q)).trans ?_
      rw [e]
      rfl
    rw [h, wC_refLet, wC_letRef]
    exact (compress_reindex _ _ _ _ _).symm
  | _, _, .reader a i => by
    have h : (C.datum f conj).alph.read (DatumTensors.Gen.reader a i) =
        (C.resolution.ι ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ))ᴴ * C.litReader a i *
          (C.resolution.ι ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, C.compress_litReader a i]
      ext p q
      exact hf _ (C.complexData.reader_mem a i p q)
    rw [h, wC_refLet]
    exact (compress_reindex _ _ _ _ _).symm
  | _, _, .coupon k => (conjByKappa_compress _ _ (wordCompression_iso (C.fullKappa_iso f conj) _)
      (wordCompression_iso (C.fullKappa_iso f conj) _) _).symm
  | _, _, .cup a => (conjByKappa_compress _ _ (wordCompression_iso (C.fullKappa_iso f conj) _)
      (wordCompression_iso (C.fullKappa_iso f conj) _) _).symm
  | _, _, .cap a => (conjByKappa_compress _ _ (wordCompression_iso (C.fullKappa_iso f conj) _)
      (wordCompression_iso (C.fullKappa_iso f conj) _) _).symm

/-! ## The full generators commute with the regular projections -/

omit [Field K'] in
private theorem proj_submatrix {A A' K : Type} [Fintype K] (κ : Matrix A K ℂ) (r : A' → A) :
    κ.submatrix r id * (κ.submatrix r id)ᴴ = (κ * κᴴ).submatrix r r := by
  ext i j
  simp [Matrix.mul_apply]

/-- The regular projection of the frame. -/
abbrev regP : Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ := C.resolution.ι * C.resolution.ιᴴ

theorem kron_proj {A B K M : Type} [Fintype K] [Fintype M] (κ : Matrix A K ℂ) (ν : Matrix B M ℂ) :
    (κ ⊗ₖ ν) * (κ ⊗ₖ ν)ᴴ = (κ * κᴴ) ⊗ₖ (ν * νᴴ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]


theorem projW_ref :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) (C.datum f conj).tensorsR.ref =
      (C.resolution.ι * C.resolution.ιᴴ).submatrix C.tupEquiv.symm C.tupEquiv.symm :=
  proj_submatrix _ _

theorem projW_refref :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj)
        ((C.datum f conj).tensorsR.ref.tensor (C.datum f conj).tensorsR.ref) =
      ((C.resolution.ι ⊗ₖ C.resolution.ι) * (C.resolution.ι ⊗ₖ C.resolution.ι)ᴴ).submatrix
        (C.tupEquiv.symm.prodCongr C.tupEquiv.symm) (C.tupEquiv.symm.prodCongr C.tupEquiv.symm) := by
  show C.wC f conj (.tensor (.letter none) (.letter none)) *
    (C.wC f conj (.tensor (.letter none) (.letter none)))ᴴ = _
  rw [wC_refref]
  exact proj_submatrix _ _

private theorem projW_refLet (a : Fin (C.datum f conj).tensorsR.letters) :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj)
        ((C.datum f conj).tensorsR.ref.tensor ((C.datum f conj).tensorsR.let_ a)) =
      ((C.resolution.ι ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) *
          (C.resolution.ι ⊗ₖ (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ))ᴴ).submatrix
        (C.tupEquiv.symm.prodCongr (Equiv.refl _)) (C.tupEquiv.symm.prodCongr (Equiv.refl _)) := by
  show C.wC f conj (.tensor (.letter none) (.letter (some a))) *
    (C.wC f conj (.tensor (.letter none) (.letter (some a))))ᴴ = _
  rw [wC_refLet]
  exact proj_submatrix _ _

private theorem projW_letRef (a : Fin (C.datum f conj).tensorsR.letters) :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj)
        (((C.datum f conj).tensorsR.let_ a).tensor (C.datum f conj).tensorsR.ref) =
      (((1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ C.resolution.ι) *
          ((1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ C.resolution.ι)ᴴ).submatrix
        ((Equiv.refl _).prodCongr C.tupEquiv.symm) ((Equiv.refl _).prodCongr C.tupEquiv.symm) := by
  show C.wC f conj (.tensor (.letter (some a)) (.letter none)) *
    (C.wC f conj (.tensor (.letter (some a)) (.letter none)))ᴴ = _
  rw [wC_letRef]
  exact proj_submatrix _ _

/-- **Every full generator but the unit is two-sided** Theorem 13.16 and Lemmas 13.19 and 13.27: the regular projection
is central in the frame, natural for the passages, the slot exchanges and the readers. -/
theorem fullRead_twoSided :
    ∀ {X Y : (C.datum f conj).TWord} (g : (C.datum f conj).alph.Gen X Y), (C.datum f conj).twoGen g →
      projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) Y * C.fullRead f conj g =
        C.fullRead f conj g * projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) X
  | _, _, .mul, _ => by
    rw [projW_ref, projW_refref]
    refine commute_reindex _ _ _ _ _ ?_
    rw [kron_proj]
    have hL := CodeFamily.SlotResolution.frameMul_regular_left C.resolution
    have hR := CodeFamily.SlotResolution.frameMul_regular_right C.resolution
    have idem : C.resolution.ι * C.resolution.ιᴴ * (C.resolution.ι * C.resolution.ιᴴ) =
        C.resolution.ι * C.resolution.ιᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.resolution.ιᴴ, C.resolution.iso, Matrix.one_mul]
    have split : (C.resolution.ι * C.resolution.ιᴴ) ⊗ₖ (C.resolution.ι * C.resolution.ιᴴ) =
        ((C.resolution.ι * C.resolution.ιᴴ) ⊗ₖ (1 : Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ)) *
          ((1 : Matrix (C.family.Tup C.sort) (C.family.Tup C.sort) ℂ) ⊗ₖ (C.resolution.ι * C.resolution.ιᴴ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc C.resolution.ι * C.resolution.ιᴴ * C.family.frameMul C.sort
        = C.resolution.ι * C.resolution.ιᴴ * (C.resolution.ι * C.resolution.ιᴴ * C.family.frameMul C.sort) := by
          rw [← Matrix.mul_assoc, idem]
      _ = C.family.frameMul C.sort * ((C.resolution.ι * C.resolution.ιᴴ) ⊗ₖ (C.resolution.ι * C.resolution.ιᴴ)) := by
          rw [split, ← Matrix.mul_assoc (C.family.frameMul C.sort), hL,
            Matrix.mul_assoc (C.resolution.ι * C.resolution.ιᴴ) (C.family.frameMul C.sort), hR]
  | _, _, .unit, h => absurd h id
  | _, _, .slot g, _ => by
    rw [projW_ref]
    refine commute_reindex _ _ _ _ _ ?_
    rw [C.resolution.range]
    exact (C.family.slotExchange_regular C.sort g).symm
  | _, _, .passage a, _ => by
    rw [projW_refLet, projW_letRef]
    refine commute_reindex _ _ _ _ _ ?_
    rw [kron_proj, kron_proj]
    simp only [Matrix.conjTranspose_one, Matrix.mul_one]
    exact (C.resolution.comm (C.letterCarrier a)).symm
  | _, _, .reader a i, _ => by
    rw [projW_refLet]
    refine commute_reindex _ _ _ _ _ ?_
    rw [kron_proj]
    simp only [Matrix.conjTranspose_one, Matrix.mul_one]
    exact C.litReader_regular a i
  | _, _, .coupon k, _ => conjByKappa_twoSided _ _ (wordCompression_iso (C.fullKappa_iso f conj) _)
      (wordCompression_iso (C.fullKappa_iso f conj) _) _
  | _, _, .cup a, _ => conjByKappa_twoSided _ _ (wordCompression_iso (C.fullKappa_iso f conj) _)
      (wordCompression_iso (C.fullKappa_iso f conj) _) _
  | _, _, .cap a, _ => conjByKappa_twoSided _ _ (wordCompression_iso (C.fullKappa_iso f conj) _)
      (wordCompression_iso (C.fullKappa_iso f conj) _) _

private theorem projW_idem (W : (C.datum f conj).TWord) :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) W *
      projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) W =
      projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) W := by
  unfold projW
  have h := wordCompression_iso (C.fullKappa_iso f conj) W
  calc C.wC f conj W * (C.wC f conj W)ᴴ * (C.wC f conj W * (C.wC f conj W)ᴴ)
      = C.wC f conj W * ((C.wC f conj W)ᴴ * C.wC f conj W) * (C.wC f conj W)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = C.wC f conj W * (C.wC f conj W)ᴴ := by rw [h, Matrix.mul_one]

private theorem rooted_of_twoSided {A B : Type} [Fintype A] [Fintype B] (PA : Matrix A A ℂ)
    (PB : Matrix B B ℂ) (F : Matrix B A ℂ) (idem : PA * PA = PA) (h : PB * F = F * PA) :
    PB * F * PA = PB * F := by
  rw [h, Matrix.mul_assoc, idem]

/-- **Every full generator is rooted**: the two-sided ones, and the unit, whose input word is empty. -/
theorem fullRead_rooted :
    ∀ {X Y : (C.datum f conj).TWord} (g : (C.datum f conj).alph.Gen X Y),
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) Y * C.fullRead f conj g *
        projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) X =
      projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) Y * C.fullRead f conj g
  | _, _, .unit => by
    have h1 : projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) .empty = 1 := by
      rw [projW_eq]
      rw [wC_empty, Matrix.conjTranspose_one, Matrix.mul_one]
    rw [h1, Matrix.mul_one]
  | _, _, .mul => rooted_of_twoSided _ _ _ (C.projW_idem _) (C.fullRead_twoSided _ trivial)
  | _, _, .slot g => rooted_of_twoSided _ _ _ (C.projW_idem _) (C.fullRead_twoSided _ trivial)
  | _, _, .passage a => rooted_of_twoSided _ _ _ (C.projW_idem _) (C.fullRead_twoSided _ trivial)
  | _, _, .reader a i => rooted_of_twoSided _ _ _ (C.projW_idem _) (C.fullRead_twoSided _ trivial)
  | _, _, .coupon k => rooted_of_twoSided _ _ _ (C.projW_idem _) (C.fullRead_twoSided _ trivial)
  | _, _, .cup a => rooted_of_twoSided _ _ _ (C.projW_idem _) (C.fullRead_twoSided _ trivial)
  | _, _, .cap a => rooted_of_twoSided _ _ _ (C.projW_idem _) (C.fullRead_twoSided _ trivial)

end EvenDatumCore

end SymPlGH.Record.Direct

module

public import SymPlGH.Even.Direct.Even.EvenRouteFullFiniteType
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeFull

/-!
# The bank of the probe rows of the even datum from the full frame

Lemma 14.37 (with its finiteness argument), Lemma 14.24 (the projection is imposed once at the exterior), Lemma 14.35
(finite type of the native family), Theorem 13.16 (the regular part `K = O A` of the full frame; the multiplication by
a pattern indicator is a central projection), Lemma 13.28.

The tensors of the even datum are the compressions of their full readings on the whole frame (`fullRead`, `fullKappa`:
`ι` at the reference letter, the identity at the letters), every full generator rooted and all but the unit
two-sided (`fullRead_rooted`, `fullRead_twoSided`), and the frame product absorbs the regular projection on its left
factor (`EvenDatumCore.fullRead_mulAbsorb`, from the centrality of the regular projection). So the doubled probe rows of
the even datum lie on finitely many rays when its full alphabet has finite type
(`EvenDatumCore.probeDoubling_of_fullFiniteType`), and the probe rows at every bound of the input words lie in a finite
bank (`EvenDatumCore.probeRowBank_of_fullFiniteType`). The full alphabet has finite type when its generators are zero or
bank members on a palette of finite typed type (`EvenDatumCore.fullAlphabet_rays_finite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

omit [Field K'] in
private theorem submatrix_proj {A A' K : Type} [Fintype K] (κ : Matrix A K ℂ) (r : A' → A) :
    κ.submatrix r id * (κ.submatrix r id)ᴴ = (κ * κᴴ).submatrix r r := by
  ext i j
  simp [Matrix.mul_apply]

omit [Field K'] in
private theorem submatrix_kron_one {A A' : Type} [DecidableEq A] [DecidableEq A']
    (P : Matrix A A ℂ) (r : A' ≃ A) :
    P.submatrix r r ⊗ₖ (1 : Matrix A' A' ℂ) = (P ⊗ₖ (1 : Matrix A A ℂ)).submatrix (r.prodCongr r) (r.prodCongr r) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, r.injective.eq_iff]

/-- **The frame product absorbs the regular projection on its left factor** (Theorem 13.16: the regular part `K = O A`
is cut out by the multiplication with a central idempotent; `frameMul_regular_left`), read on the numbered tuples. -/
theorem fullRead_mulAbsorb :
    projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) (.letter none) *
        C.fullRead f conj (DatumTensors.Gen.mul (T := (C.datum f conj).tensorsR)) =
      C.fullRead f conj (DatumTensors.Gen.mul (T := (C.datum f conj).tensorsR)) *
        (projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) (.letter none) ⊗ₖ
          (1 : Matrix (Word.Index (C.fullDim f conj) (.letter none))
            (Word.Index (C.fullDim f conj) (.letter none)) ℂ)) := by
  have hP : projW (C.datum f conj).tensorsR.dim (C.fullDim f conj) (C.fullKappa f conj) (.letter none) =
      (C.resolution.ι * C.resolution.ιᴴ).submatrix C.tupEquiv.symm C.tupEquiv.symm :=
    submatrix_proj _ _
  have hm : C.fullRead f conj (DatumTensors.Gen.mul (T := (C.datum f conj).tensorsR)) =
      (C.family.frameMul C.sort).submatrix C.tupEquiv.symm (C.tupEquiv.symm.prodCongr C.tupEquiv.symm) := rfl
  rw [hP, hm]
  show (C.resolution.ι * C.resolution.ιᴴ).submatrix C.tupEquiv.symm C.tupEquiv.symm *
      (C.family.frameMul C.sort).submatrix C.tupEquiv.symm (C.tupEquiv.symm.prodCongr C.tupEquiv.symm) =
    (C.family.frameMul C.sort).submatrix C.tupEquiv.symm (C.tupEquiv.symm.prodCongr C.tupEquiv.symm) *
      ((C.resolution.ι * C.resolution.ιᴴ).submatrix C.tupEquiv.symm C.tupEquiv.symm ⊗ₖ
        (1 : Matrix (Fin (Fintype.card (C.family.Tup C.sort))) (Fin (Fintype.card (C.family.Tup C.sort))) ℂ))
  rw [submatrix_kron_one, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    CodeFamily.SlotResolution.frameMul_regular_left C.resolution]

/-- The isometries of the full alphabet are unitary at the letters: they are the identity there. -/
theorem fullKappa_letters (a : Fin (C.datum f conj).letters) :
    (C.fullKappa f conj (some a) * (C.fullKappa f conj (some a))ᴴ :
      Matrix (Fin (C.fullDim f conj (some a))) (Fin (C.fullDim f conj (some a))) ℂ) = 1 := by
  have h : (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) * (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᴴ = 1 := by
    simp
  exact h

/-- **The doubled probe rows of the even datum lie on finitely many rays** when its full alphabet has finite type
(Lemma 14.37 with its finiteness argument, Lemmas 13.28 and 14.24, Theorem 13.16). -/
theorem probeDoubling_of_fullFiniteType (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hFT : ∀ X Y : Decision.Spaces.Word (Option (Fin (C.datum f conj).tensorsR.letters)),
      (projectiveRay ℂ '' Set.range
        ((C.fullAlphabet f conj).read' : Diagram (C.fullAlphabet f conj).Gen X Y → _)).Finite)
    (laws : (C.datum f conj).Laws) {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize) (N : ℕ) : ProbeDoubling ML N :=
  RecordDatum.probeDoubling_of_compression laws ML (C.fullDim f conj) (C.fullKappa f conj) (C.fullKappa_iso f conj)
    C.fullKappa_letters (C.fullRead f conj) hFT (C.fullRead_gen hf) C.fullRead_rooted C.fullRead_twoSided
    C.fullRead_mulAbsorb N

/-- **The probe rows of the even datum lie in one finite bank at every bound of the input words** when its full
alphabet has finite type (Lemma 14.37; `exists_probeRowBank`). -/
theorem probeRowBank_of_fullFiniteType (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hFT : ∀ X Y : Decision.Spaces.Word (Option (Fin (C.datum f conj).tensorsR.letters)),
      (projectiveRay ℂ '' Set.range
        ((C.fullAlphabet f conj).read' : Diagram (C.fullAlphabet f conj).Gen X Y → _)).Finite)
    (laws : (C.datum f conj).Laws) {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize) (N : ℕ) : ProbeRowBank ML N :=
  exists_probeRowBank ML (C.probeDoubling_of_fullFiniteType hf hFT laws ML N)

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The full alphabet of the even datum has finite type** Theorems 13.16 and 15.22 and
Lemmas 13.19, 13.25, 13.27, 13.28 and 14.35: its letters are placed on a palette of finite typed
type, the frame product, unit, slot exchanges,
frame passages and literal readers are bank members from the placed codes, the passages of the codes through the
letters and the coactions of the letters, and the coupons are zero or bank members. -/
theorem fullAlphabet_rays_finite (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (typedFT : ∀ X Y : Decision.Spaces.Word (Typed.Letter R), (actualRays P.field.complexEmbedding X Y).Finite)
    (codePl : ∀ s, PortPlacement R (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement R (Fin (dimOf names[i])))
    (hd : ∀ i : Fin names.length, 0 < dimOf names[i])
    (codeMul : ∀ s, copyProduct (C.family.X s) ∈ R.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (shores (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word)) (currents (codePl s).word)
      (orderedProductChart (codePl s).wordChart (codePl s).wordChart) (codePl s).wordChart)
    (codeCross : ∀ s t, C.family.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl t).word))
      (Fin.append (shores (codePl t).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (codePl t).word))
      (Fin.append (currents (codePl t).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (codePl t).wordChart)
      (orderedProductChart (codePl t).wordChart (codePl s).wordChart))
    (codeUnit : ∀ s, unitColumn (C.family.X s) ∈ R.currentCodeMapBank
      (shores (.empty : Decision.Spaces.Word (Typed.Letter R))) (shores (codePl s).word)
      (currents (.empty : Decision.Spaces.Word (Typed.Letter R))) (currents (codePl s).word)
      (emptyChart q) (codePl s).wordChart)
    (codePass : ∀ a s, (C.letterCarrier a).pass s ∈ R.currentCodeMapBank
      (Fin.append (codePl s).shore (C.letterPlacement pl a).shore)
      (Fin.append (C.letterPlacement pl a).shore (codePl s).shore)
      (Fin.append (codePl s).current (C.letterPlacement pl a).current)
      (Fin.append (C.letterPlacement pl a).current (codePl s).current)
      (orderedProductChart (codePl s).chart (C.letterPlacement pl a).chart)
      (orderedProductChart (C.letterPlacement pl a).chart (codePl s).chart))
    (memCoaction : ∀ a : Fin (2 * names.length),
      SymPlGH.Evaluation.Frames.coactionMatrix (C.letterReader a).proj ∈ R.currentCodeMapBank
        (shores (C.letterPlacement pl a).word)
        (Fin.append (shores (codePl (C.letterSort (nameOf a) (orientOf a))).word)
          (shores (C.letterPlacement pl a).word))
        (currents (C.letterPlacement pl a).word)
        (Fin.append (currents (codePl (C.letterSort (nameOf a) (orientOf a))).word)
          (currents (C.letterPlacement pl a).word))
        (C.letterPlacement pl a).wordChart
        (orderedProductChart (codePl (C.letterSort (nameOf a) (orientOf a))).wordChart
          (C.letterPlacement pl a).wordChart))
    (memCoupon : ∀ k : Fin C.coupons,
      (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) ∈ R.currentCodeMapBank
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponIn k)) *
          C.wC f conj (listWord ((C.datum f conj).couponIn k)))
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponOut k)) *
          C.wC f conj (listWord ((C.datum f conj).couponOut k)))) :
    ∀ X Y : Decision.Spaces.Word (Option (Fin (C.datum f conj).tensorsR.letters)),
      (projectiveRay ℂ '' Set.range
        ((C.fullAlphabet f conj).read' : Diagram (C.fullAlphabet f conj).Gen X Y → _)).Finite :=
  fun X Y => (C.fullBankLetters f conj codePl pl).rays_finite_of_bank_or_zero
    (fun g => C.fullBankLetters_mem hf codePl pl hd codeMul codeCross codeUnit codePass
      (fun a i => C.litReader_mem codePl pl codeMul codeCross codeUnit a (memCoaction a) i) memCoupon g) typedFT X Y

end EvenDatumCore

end SymPlGH.Record.Direct

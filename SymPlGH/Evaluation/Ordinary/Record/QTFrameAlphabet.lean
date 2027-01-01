module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodeKernels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTestValues
public import SymPlGH.Evaluation.Ordinary.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The alphabet of the T-frame of a type Q record

See Lemma 17.27.

The plain letters of the T-frame are the labelled letters of the strand data (`TabLc`) and the inversion letter of the
cups (`jinvMat`); their twisted parts are the labelled letters of the strand data at a twist and the inversion
restricted to the columns of the sector of the twist (`cupTwS`) (`tfTab₀`, `tfTabS₀`). The letters of the T-frame are
the coded alphabet over them (`tfTab`, `tfTabS`), with the identity letter, the inversion letter, the labelled letters
placed by `tfLf` and the cells of the coupons read through `tfLf` (`tfTabL`). The adjoint and the conjugate of the
labelled letters and of the inversion letter are letters of the alphabet, so the letters, their twisted parts and the
cells are closed under the adjoint and the conjugate (`tfTab_adj`, `tfTab_conj`, `tfTabS_adj`, `tfTabS_conj`,
`tfTabL_adj`, `tfTabL_conj`: the hypotheses `hadj`, `hconj`, `hadjS`, `hconjS`, `hadjTab`, `hconjTab` of
`atomForm_codes`), and the cup letters have the forms of `qM₀C_cup` (`tfTab_idL`, `tfTab_jL`, `tfTabS_jL`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Alphabet

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frLt : Fin 2 → Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRLt : Fin 2 → Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (secV : Fin sd → Fin 2) (ι : Lp.K)

open scoped Notation.mL

/-- **The plain letters of the T-frame**: the labelled letters of the strand data, then the inversion letter. -/
def tfTab₀ : Fin (mL + 1) → Matrix (Fin sd) (Fin sd) Lp.K :=
  Fin.lastCases (jinvMat crd) (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)

/-- **The twisted parts of the plain letters**: the labelled letters at the twisted strand data, and the inversion
restricted to the columns of the sector of the twist. -/
def tfTabS₀ (ℓ : Fin (mL + 1)) (τ : Fin 2) : Matrix (Fin sd) (Fin sd) Lp.K :=
  Fin.lastCases (cupTwS crd secV τ) (TabLc tagTr lineR trXL eJ crd (frLt τ) (frRLt τ) frSh plainML σc) ℓ

/-- The adjoint plain letter: the adjoint labelled letter; the inversion letter is its own adjoint. -/
def tfAdj₀ : Fin (mL + 1) → Fin (mL + 1) :=
  Fin.lastCases (Fin.last _) fun ℓ => Fin.castSucc (adjLetterLc ℓ)

/-- The conjugate plain letter: the conjugate labelled letter; the inversion letter is its own conjugate. -/
def tfConj₀ : Fin (mL + 1) → Fin (mL + 1) :=
  Fin.lastCases (Fin.last _) fun ℓ => Fin.castSucc (conjLetterLc ℓ)

/-! ## The letters at the labelled letters and at the cups -/

/-! ## The adjoints and conjugates -/

variable (hσ : ∀ x, σc (σc x) = x) (hι : ι ^ 2 = -1) (hσι : σc ι = -ι) (hsec : ∀ v, secV (jinv crd v) = secV v)

include hσ in
/-- The table of the adjoint letter is the conjugate transpose of the table. -/
theorem tfTab₀_adj (a : Fin (mL + 1)) :
    tfTab₀ tagTr lineR trXL eJ crd frL frRL frSh plainML σc (tfAdj₀ a) =
      ((tfTab₀ tagTr lineR trXL eJ crd frL frRL frSh plainML σc a).map σc)ᵀ := by
  refine Fin.lastCases ?_ (fun ℓ => ?_) a
  · simp only [tfAdj₀, tfTab₀, Fin.lastCases_last]
    exact (adjM_jinvMat crd σc).symm
  · simp only [tfAdj₀, tfTab₀, Fin.lastCases_castSucc]
    exact TabLc_adjLetterLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ ℓ

include hσ in
/-- The table of the conjugate letter is the entrywise conjugate of the table. -/
theorem tfTab₀_conj (a : Fin (mL + 1)) :
    tfTab₀ tagTr lineR trXL eJ crd frL frRL frSh plainML σc (tfConj₀ a) =
      (tfTab₀ tagTr lineR trXL eJ crd frL frRL frSh plainML σc a).map σc := by
  refine Fin.lastCases ?_ (fun ℓ => ?_) a
  · simp only [tfConj₀, tfTab₀, Fin.lastCases_last]
    exact (conjM_jinvMat crd σc).symm
  · simp only [tfConj₀, tfTab₀, Fin.lastCases_castSucc]
    exact TabLc_conjLetterLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ ℓ

include hσ hsec in
/-- The signed table of the adjoint letter is the conjugate transpose of the signed table. -/
theorem tfTabS₀_adj (a : Fin (mL + 1)) (τ : Fin 2) :
    tfTabS₀ tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV (tfAdj₀ a) τ =
      ((tfTabS₀ tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV a τ).map σc)ᵀ := by
  refine Fin.lastCases ?_ (fun ℓ => ?_) a
  · simp only [tfAdj₀, tfTabS₀, Fin.lastCases_last]
    exact cupTwS_adj crd secV σc hsec τ
  · simp only [tfAdj₀, tfTabS₀, Fin.lastCases_castSucc]
    exact TabLc_adjLetterLc tagTr lineR trXL eJ crd (frLt τ) (frRLt τ) frSh plainML σc hσ ℓ

include hσ in
/-- The signed table of the conjugate letter is the entrywise conjugate of the signed table. -/
theorem tfTabS₀_conj (a : Fin (mL + 1)) (τ : Fin 2) :
    tfTabS₀ tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV (tfConj₀ a) τ =
      (tfTabS₀ tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV a τ).map σc := by
  refine Fin.lastCases ?_ (fun ℓ => ?_) a
  · simp only [tfConj₀, tfTabS₀, Fin.lastCases_last]
    exact cupTwS_conj crd secV σc τ
  · simp only [tfConj₀, tfTabS₀, Fin.lastCases_castSucc]
    exact TabLc_conjLetterLc tagTr lineR trXL eJ crd (frLt τ) (frRLt τ) frSh plainML σc hσ ℓ

/-- The adjoint of the zero letter is the zero letter. -/
theorem adjLetterLc_zeroLc : adjLetterLc (zeroLc (N := N) (T := T) (d := d) (nJ := nJ)) = zeroLc := by
  simp [adjLetterLc, zeroLc, mapOfL, constOfL]

/-- The conjugate of the zero letter is the zero letter. -/
theorem conjLetterLc_zeroLc : conjLetterLc (zeroLc (N := N) (T := T) (d := d) (nJ := nJ)) = zeroLc := by
  simp [conjLetterLc, zeroLc, mapOfL, constOfL]

end Alphabet

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

module

public import SymPlGH.Evaluation.Ordinary.Record.QTFrameAlphabet
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodesA
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCouponShifts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledEntryAt
public import SymPlGH.Evaluation.Ordinary.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The alphabet of the T-frame of a type Q record with the sectors of the cup of `A`

Lemma 17.27 (Clifford summands: the sector `ε` of a coordinate of `A`
at its labels), Lemma 17.27, Clifford summands.

The plain letters of the T-frame are those of `tfTab₀` and, for every sector `g` and labels `l`, `m`, the inversion
letter restricted to the columns of the sector `g` of `εA m l` (`jinvMatε`), with the twisted parts restricted further
to the sector of the twist (`cupTwSε`) (`tfTab₀A`, `tfTabS₀A`). The letters of the T-frame are the coded alphabet over
them (`tfTabA`, `tfTabSA`). The cell of the cup of `A` is the restricted inversion letter at the sector `gA` read off
the configuration and the outer labels, at the outer label and the label after the first leg (`tfCellAtA`); the other
cups have the zero letter and the coupons their labelled cells. The cells at an exterior label given as an argument are
a program (`tfTabLAProgramAt`, `tabOfProgramAt_tfTabLA_symm`). The restricted letters are their own adjoints and
conjugates when the inversion keeps the sectors (`hεj`), so the letters, their twisted parts and the cells are closed
under the adjoint and the conjugate (`tfTabA_adj`, …, `tfTabLAProgramAt_adj`, `tfTabLAProgramAt_conj`); the cells have
the shift zero at the slots of shift zero (`tfTabLA_shift`); and at a cup code of `A` with two label references the
letter read is the restricted inversion letter at the labels of the cup (`tfTabA_cupA`, the hypothesis `hLt` of
`qM₀C_cupA`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section AlphabetA

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frLt : Fin 2 → Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRLt : Fin 2 → Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (secV : Fin sd → Fin 2) (ι : Lp.K) (εA : J₀ → J₀ → Fin sd → Fin 2)
  (gA : Fin T.letters → Config d → J₀ → LabVal d (1 + 2 * N) → LabVal d (1 + 2 * N) → Fin 2)

open scoped Notation.mL

set_option hygiene false in
local notation "mA" => (mL + 1) + 2 * (nJ * nJ)

/-- The index of the restricted inversion letter at the sector `g` and the labels `l`, `m`. -/
def εIdx (g : Fin 2) (l m : J₀) : Fin (2 * (nJ * nJ)) := finProdFinEquiv (g, finProdFinEquiv (eJ l, eJ m))

/-- The sector of a restricted inversion letter. -/
def εSec (r : Fin (2 * (nJ * nJ))) : Fin 2 := (finProdFinEquiv.symm r).1

/-- The outer label of a restricted inversion letter. -/
def εLabL (r : Fin (2 * (nJ * nJ))) : J₀ := eJ.symm (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1

/-- The middle label of a restricted inversion letter. -/
def εLabM (r : Fin (2 * (nJ * nJ))) : J₀ := eJ.symm (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).2

/-- The sector of the sector index of `(g, l, m)` is `g`. -/
theorem εSec_εIdx (g : Fin 2) (l m : J₀) : εSec (εIdx eJ g l m) = g := by
  simp [εSec, εIdx]

/-- The left label of the sector index of `(g, l, m)` is `l`. -/
theorem εLabL_εIdx (g : Fin 2) (l m : J₀) : εLabL eJ (εIdx eJ g l m) = l := by
  simp [εLabL, εIdx]

/-- The right label of the sector index of `(g, l, m)` is `m`. -/
theorem εLabM_εIdx (g : Fin 2) (l m : J₀) : εLabM eJ (εIdx eJ g l m) = m := by
  simp [εLabM, εIdx]

/-- **The twisted parts of the restricted inversion letter**: the inversion restricted to the columns of the sector
`τ` of the twist and the sector `g` of `e`. -/
def cupTwSε (e : Fin sd → Fin 2) (g τ : Fin 2) : Matrix (Fin sd) (Fin sd) Lp.K :=
  Matrix.of fun u v => if u = jinv crd v ∧ secV v = τ ∧ e v = g then 1 else 0

/-- **The plain letters of the T-frame with the sectors of the cup of `A`.** -/
def tfTab₀A : Fin mA → Matrix (Fin sd) (Fin sd) Lp.K :=
  Fin.addCases (tfTab₀ tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
    fun r => jinvMatε crd (εA (εLabM eJ r) (εLabL eJ r)) (εSec r)

/-- **The twisted parts of the plain letters with the sectors of the cup of `A`.** -/
def tfTabS₀A (ℓ : Fin mA) (τ : Fin 2) : Matrix (Fin sd) (Fin sd) Lp.K :=
  Fin.addCases (fun a => tfTabS₀ tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV a τ)
    (fun r => cupTwSε crd secV (εA (εLabM eJ r) (εLabL eJ r)) (εSec r) τ) ℓ

/-- The adjoint plain letter: the restricted inversion letters are their own adjoints. -/
def tfAdj₀A : Fin mA → Fin mA :=
  Fin.addCases (fun a => Fin.castAdd _ (tfAdj₀ (N := N) (T := T) (d := d) (nJ := nJ) a)) fun r => Fin.natAdd _ r

/-- The conjugate plain letter: the restricted inversion letters are their own conjugates. -/
def tfConj₀A : Fin mA → Fin mA :=
  Fin.addCases (fun a => Fin.castAdd _ (tfConj₀ (N := N) (T := T) (d := d) (nJ := nJ) a)) fun r => Fin.natAdd _ r

/-- **The letters of the T-frame with the sectors of the cup of `A`**: the coded alphabet over the plain letters. -/
abbrev tfTabA : Fin (mA + mA * 4) → Matrix (Fin sd) (Fin sd) Lp.K :=
  codedTab ι (tfTab₀A tagTr lineR trXL eJ crd frL frRL frSh plainML σc εA)
    (tfTabS₀A tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA)

/-- **The twisted parts of the letters of the T-frame with the sectors of the cup of `A`.** -/
abbrev tfTabSA : Fin (mA + mA * 4) → Fin 2 → Matrix (Fin sd) (Fin sd) Lp.K :=
  codedTwist (tfTabS₀A tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA)

/-- The adjoint letter. -/
abbrev tfAdjA : Fin (mA + mA * 4) → Fin (mA + mA * 4) :=
  codedMap (tfAdj₀A (N := N) (T := T) (d := d) (nJ := nJ))

/-- The conjugate letter. -/
abbrev tfConjA : Fin (mA + mA * 4) → Fin (mA + mA * 4) :=
  codedMap (tfConj₀A (N := N) (T := T) (d := d) (nJ := nJ))

/-- **A labelled letter as a letter of the T-frame.** -/
def tfLfA (ℓ : Fin mL) : Fin (mA + mA * 4) := Fin.castAdd _ (Fin.castAdd _ (Fin.castSucc ℓ))

/-- The identity letter. -/
def tfIdLA : Fin (mA + mA * 4) := tfLfA (oneLc (N := N) (T := T) (d := d) (nJ := nJ))

/-- The inversion letter. -/
def tfJLA : Fin (mA + mA * 4) :=
  Fin.castAdd _ (Fin.castAdd (2 * (nJ * nJ)) (Fin.last (lettersOfL 2 (closedSlots N T) d nJ)))

/-- **The restricted inversion letter at the sector `g` and the labels `l`, `m`.** -/
def tfεL (g : Fin 2) (l m : J₀) : Fin (mA + mA * 4) :=
  Fin.castAdd _ (Fin.natAdd (lettersOfL 2 (closedSlots N T) d nJ + 1) (εIdx eJ g l m))

/-- **The finite cell of the T-frame with the sectors of the cup of `A`**: at a coupon the labelled cell read through
`tfLfA`, at the cup of `A` the restricted inversion letter at the sector `gA` and the labels of the cup, at the other
cups the zero letter. -/
def tfCellAtA (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin ((withReaders T.signature).coupons + T.letters)) (τ : Config d) (l : J₀) (v₀ v₁ : LabVal d (1 + 2 * N)) :
    Fin (mA + mA * 4) × ZMod 2 :=
  Fin.addCases (motive := fun _ => Fin (mA + mA * 4) × ZMod 2)
    (fun c => (tfLfA (cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc κ c τ l v₀ v₁).1,
      (cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc κ c τ l v₀ v₁).2))
    (fun a' => if a' = ρ.letter .even then
        (tfεL eJ (gA a' τ l v₀ v₁) l (labStep (tagSteps tagTr) (codeTrOf lineR) v₀ • l), 0)
      else (tfLfA (zeroLc (N := N) (T := T) (d := d) (nJ := nJ)), 0)) k

/-- **The cells of the T-frame with the sectors of the cup of `A`** at the exterior label `x₀`. -/
def tfTabLA (x₀ : J₀) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin ((withReaders T.signature).coupons + T.letters)) (τL : ConfigL d (1 + 2 * N)) :
    Fin (mA + mA * 4) × ZMod 2 :=
  tabLab (tagSteps tagTr) (codeTrOf lineR) x₀ (tfCellAtA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA)
    κ k τL

/-- **The cells of the T-frame at an exterior label given as an argument, as a program.** -/
def tfTabLAProgramAt :
    Program (Fin nJ × (Fin (closedSlots N T * posBound ρ roleOf (d := d)) ×
        Fin ((withReaders T.signature).coupons + T.letters) × ConfigL d (1 + 2 * N)))
      (Fin (mA + mA * 4) × ZMod 2)
      (cellLAtBits (closedSlots N T * posBound ρ roleOf (d := d)) ((withReaders T.signature).coupons + T.letters) d
        (1 + 2 * N) nJ)
      (prodBitEncoding (finBitEncoding (mA + mA * 4)) zBits) :=
  Strand.tabLabProgramAt eJ (tagSteps tagTr) (codeTrOf lineR)
    (tfCellAtA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA)

/-- The table read off the program at a label is the table of the T-frame with the sectors of the
    cup of `A`. -/
theorem tabOfProgramAt_tfTabLA (x : J₀) :
    tabOfProgramAt (tfTabLAProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA) (eJ x) =
      tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x := by
  funext κ k τ
  exact Strand.tabLabProgramAt_run eJ (tagSteps tagTr) (codeTrOf lineR) _ x κ k τ

/-- **The table of the program at an enumerated label `j` is the cells at the exterior label `eJ.symm j`.** -/
theorem tabOfProgramAt_tfTabLA_symm (j : Fin nJ) :
    tabOfProgramAt (tfTabLAProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA) j =
      tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA (eJ.symm j) := by
  have h := tabOfProgramAt_tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA (eJ.symm j)
  rwa [Equiv.apply_symm_apply] at h

/-! ## The letters at the labelled letters, the cups and the coupons -/

/-- On the line letters, the table with the sectors of `A` is the line table. -/
theorem tfTabA_lf (ℓ : Fin mL) :
    tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA (tfLfA ℓ) =
      TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc ℓ := by
  simp only [tfTabA, tfLfA, codedTab_castAdd, tfTab₀A, Fin.addCases_left, tfTab₀, Fin.lastCases_castSucc]

/-- On the line letters, the signed table with the sectors of `A` is the signed line table. -/
theorem tfTabSA_lf (ℓ : Fin mL) (τ : Fin 2) :
    tfTabSA tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA (tfLfA ℓ) τ =
      TabLc tagTr lineR trXL eJ crd (frLt τ) (frRLt τ) frSh plainML σc ℓ := by
  simp only [tfTabSA, tfLfA, codedTwist_castAdd, tfTabS₀A, Fin.addCases_left, tfTabS₀, Fin.lastCases_castSucc]

/-- **The identity letter** (the hypothesis `hid`). -/
theorem tfTabA_idL :
    tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA (tfIdLA (N := N) (T := T)) = 1 := by
  rw [tfIdLA, tfTabA_lf, TabLc_oneLc]

/-- **The inversion letter** (the hypothesis `hTab`). -/
theorem tfTabA_jL :
    tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA (tfJLA (N := N) (T := T) (d := d)
      (nJ := nJ)) = jinvMat crd := by
  simp only [tfTabA, tfJLA, codedTab_castAdd, tfTab₀A, Fin.addCases_left, tfTab₀, Fin.lastCases_last]

/-- **The twisted parts of the inversion letter** (the hypothesis `hTabS`). -/
theorem tfTabSA_jL (τ : Fin 2) :
    tfTabSA tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA (tfJLA (N := N) (T := T) (d := d)
      (nJ := nJ)) τ = cupTwS crd secV τ := by
  simp only [tfTabSA, tfJLA, codedTwist_castAdd, tfTabS₀A, Fin.addCases_left, tfTabS₀, Fin.lastCases_last]

/-- **The restricted inversion letter.** -/
theorem tfTabA_εL (g : Fin 2) (l m : J₀) :
    tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA
      (tfεL (N := N) (T := T) (d := d) eJ g l m) = jinvMatε crd (εA m l) g := by
  simp only [tfTabA, tfεL, codedTab_castAdd, tfTab₀A, Fin.addCases_right, εSec_εIdx, εLabL_εIdx, εLabM_εIdx]

/-- **The coded letters are the weighted sums of the twisted parts** (the hypothesis `hcode`). -/
theorem tfTabA_code (ℓ : Fin (mA + mA * 4)) (c : Fin 4) :
    tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA (codedLetter ℓ c) =
      ∑ τ, qWeight ι (c : ZMod 4) τ • tfTabSA tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA ℓ τ :=
  codedTab_codedLetter ι _ _ ℓ c

/-- On the coupons, the local table with the sectors of `A` is the coupon table. -/
theorem tfTabLA_coupon (x₀ : J₀) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N)) :
    tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ κ (Fin.castAdd T.letters c) τL =
      (tfLfA (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).1,
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc κ c τL).2) := by
  simp only [tfTabLA, tabLab, tfCellAtA, tabLabc, Fin.addCases_left]

/-- On the cups, the local table with the sectors of `A`. -/
theorem tfTabLA_cup (x₀ : J₀) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d))) (a' : Fin T.letters)
    (τL : ConfigL d (1 + 2 * N)) :
    tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ κ
        (Fin.natAdd (withReaders T.signature).coupons a') τL =
      if a' = ρ.letter .even then
        (tfεL eJ (gA a' τL.1 (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1) (τL.2.2.getD 0 labDflt)
            (τL.2.2.getD 1 labDflt)) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1)
          (labStep (tagSteps tagTr) (codeTrOf lineR) (τL.2.2.getD 0 labDflt) •
            wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ τL.2.1), 0)
      else (tfLfA (zeroLc (N := N) (T := T) (d := d) (nJ := nJ)), 0) := by
  simp only [tfTabLA, tabLab, tfCellAtA, Fin.addCases_right]

/-- **The cells have the shift zero at the slots of shift zero** (the hypothesis `htab0`). -/
theorem tfTabLA_shift (x₀ : J₀) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin ((withReaders T.signature).coupons + T.letters)) (τL : ConfigL d (1 + 2 * N)) :
    (tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL (fun _ _ _ => 0) plainML σc gA x₀ κ k τL).2 = 0 := by
  induction k using Fin.addCases with
  | left c =>
    rw [tfTabLA_coupon]
    exact tabLabc_shift ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL plainML σc κ c τL
  | right a' =>
    rw [tfTabLA_cup]
    split_ifs <;> rfl

/-! ## The adjoints and conjugates -/

variable (hσ : ∀ x, σc (σc x) = x) (hι : ι ^ 2 = -1) (hσι : σc ι = -ι) (hsec : ∀ v, secV (jinv crd v) = secV v)
  (hεj : ∀ m l v, εA m l (jinv crd v) = εA m l v)

/-- The signed inversion matrix is fixed by the field map `σc`. -/
theorem jinvMatε_map (e : Fin sd → Fin 2) (g : Fin 2) :
    (jinvMatε (K := Lp.K) crd e g).map σc = jinvMatε crd e g := by
  ext u v
  simp only [Matrix.map_apply, jinvMatε, Matrix.of_apply]
  split_ifs <;> simp

/-- The signed inversion matrix is symmetric. -/
theorem jinvMatε_transpose (e : Fin sd → Fin 2) (he : ∀ v, e (jinv crd v) = e v) (g : Fin 2) :
    (jinvMatε (K := Lp.K) crd e g)ᵀ = jinvMatε crd e g := by
  ext u v
  simp only [Matrix.transpose_apply, jinvMatε, Matrix.of_apply]
  have : (v = jinv crd u ∧ e u = g) ↔ (u = jinv crd v ∧ e v = g) := by
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨(jinv_jinv crd u).symm, by rw [he]; exact h⟩
    · rintro ⟨rfl, h⟩; exact ⟨(jinv_jinv crd v).symm, by rw [he]; exact h⟩
  simp only [this]

/-- The signed cup tables are fixed by the field map `σc`. -/
theorem cupTwSε_map (e : Fin sd → Fin 2) (g τ : Fin 2) :
    (cupTwSε crd secV e g τ).map σc = cupTwSε crd secV e g τ := by
  ext u v
  simp only [Matrix.map_apply, cupTwSε, Matrix.of_apply]
  split_ifs <;> simp

include hsec in
/-- The signed cup tables are symmetric. -/
theorem cupTwSε_transpose (e : Fin sd → Fin 2) (he : ∀ v, e (jinv crd v) = e v) (g τ : Fin 2) :
    (cupTwSε (Lp := Lp) crd secV e g τ)ᵀ = cupTwSε crd secV e g τ := by
  ext u v
  simp only [Matrix.transpose_apply, cupTwSε, Matrix.of_apply]
  have : (v = jinv crd u ∧ secV u = τ ∧ e u = g) ↔ (u = jinv crd v ∧ secV v = τ ∧ e v = g) := by
    constructor
    · rintro ⟨rfl, h1, h2⟩; exact ⟨(jinv_jinv crd u).symm, by rw [hsec]; exact h1, by rw [he]; exact h2⟩
    · rintro ⟨rfl, h1, h2⟩; exact ⟨(jinv_jinv crd v).symm, by rw [hsec]; exact h1, by rw [he]; exact h2⟩
  simp only [this]

include hσ hεj in
/-- The table of the adjoint letter is the conjugate transpose of the table. -/
theorem tfTab₀A_adj (a : Fin mA) :
    tfTab₀A tagTr lineR trXL eJ crd frL frRL frSh plainML σc εA (tfAdj₀A a) =
      ((tfTab₀A tagTr lineR trXL eJ crd frL frRL frSh plainML σc εA a).map σc)ᵀ := by
  refine Fin.addCases (fun a => ?_) (fun r => ?_) a
  · simp only [tfAdj₀A, tfTab₀A, Fin.addCases_left]
    exact tfTab₀_adj tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ a
  · simp only [tfAdj₀A, tfTab₀A, Fin.addCases_right]
    rw [jinvMatε_map, jinvMatε_transpose crd _ (hεj _ _)]

include hσ in
/-- The table of the conjugate letter is the entrywise conjugate of the table. -/
theorem tfTab₀A_conj (a : Fin mA) :
    tfTab₀A tagTr lineR trXL eJ crd frL frRL frSh plainML σc εA (tfConj₀A a) =
      (tfTab₀A tagTr lineR trXL eJ crd frL frRL frSh plainML σc εA a).map σc := by
  refine Fin.addCases (fun a => ?_) (fun r => ?_) a
  · simp only [tfConj₀A, tfTab₀A, Fin.addCases_left]
    exact tfTab₀_conj tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ a
  · simp only [tfConj₀A, tfTab₀A, Fin.addCases_right]
    rw [jinvMatε_map]

include hσ hsec hεj in
/-- The signed table of the adjoint letter is the conjugate transpose of the signed table. -/
theorem tfTabS₀A_adj (a : Fin mA) (τ : Fin 2) :
    tfTabS₀A tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA (tfAdj₀A a) τ =
      ((tfTabS₀A tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA a τ).map σc)ᵀ := by
  refine Fin.addCases (fun a => ?_) (fun r => ?_) a
  · simp only [tfAdj₀A, tfTabS₀A, Fin.addCases_left]
    exact tfTabS₀_adj tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV hσ hsec a τ
  · simp only [tfAdj₀A, tfTabS₀A, Fin.addCases_right]
    rw [cupTwSε_map, cupTwSε_transpose crd secV hsec _ (hεj _ _)]

include hσ in
/-- The signed table of the conjugate letter is the entrywise conjugate of the signed table. -/
theorem tfTabS₀A_conj (a : Fin mA) (τ : Fin 2) :
    tfTabS₀A tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA (tfConj₀A a) τ =
      (tfTabS₀A tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA a τ).map σc := by
  refine Fin.addCases (fun a => ?_) (fun r => ?_) a
  · simp only [tfConj₀A, tfTabS₀A, Fin.addCases_left]
    exact tfTabS₀_conj tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV hσ a τ
  · simp only [tfConj₀A, tfTabS₀A, Fin.addCases_right]
    rw [cupTwSε_map]

include hσ hι hσι hsec hεj in
/-- **`hadj` for the T-frame.** -/
theorem tfTabA_adj (a : Fin (mA + mA * 4)) :
    tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA (tfAdjA a) =
      ((tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA a).map σc)ᵀ :=
  codedTab_adj ι _ _ σc _ hι hσι (tfTab₀A_adj tagTr lineR trXL eJ crd frL frRL frSh plainML σc εA hσ hεj)
    (tfTabS₀A_adj tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA hσ hsec hεj) a

include hσ hι hσι in
/-- **`hconj` for the T-frame.** -/
theorem tfTabA_conj (a : Fin (mA + mA * 4)) :
    tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA (tfConjA a) =
      (tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA a).map σc :=
  codedTab_conj ι _ _ σc _ hι hσι (tfTab₀A_conj tagTr lineR trXL eJ crd frL frRL frSh plainML σc εA hσ)
    (tfTabS₀A_conj tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA hσ) a

include hσ hsec hεj in
/-- **`hadjS` for the T-frame.** -/
theorem tfTabSA_adj (a : Fin (mA + mA * 4)) (τ : Fin 2) :
    tfTabSA tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA (tfAdjA a) τ =
      ((tfTabSA tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA a τ).map σc)ᵀ :=
  codedTwist_adj _ σc _ (tfTabS₀A_adj tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA hσ hsec hεj) a τ

include hσ in
/-- **`hconjS` for the T-frame.** -/
theorem tfTabSA_conj (a : Fin (mA + mA * 4)) (τ : Fin 2) :
    tfTabSA tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA (tfConjA a) τ =
      (tfTabSA tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA a τ).map σc :=
  codedTwist_conj _ σc _ (tfTabS₀A_conj tagTr lineR trXL eJ crd frLt frRLt frSh plainML σc secV εA hσ) a τ

/-- The adjoint of a line letter is the adjoint line letter. -/
theorem tfAdjA_lf (ℓ : Fin mL) : tfAdjA (tfLfA ℓ) = tfLfA (adjLetterLc ℓ) := by
  simp only [tfAdjA, tfLfA, codedMap, Fin.addCases_left, tfAdj₀A, tfAdj₀, Fin.lastCases_castSucc]

/-- The conjugate of a line letter is the conjugate line letter. -/
theorem tfConjA_lf (ℓ : Fin mL) : tfConjA (tfLfA ℓ) = tfLfA (conjLetterLc ℓ) := by
  simp only [tfConjA, tfLfA, codedMap, Fin.addCases_left, tfConj₀A, tfConj₀, Fin.lastCases_castSucc]

/-- The adjoint of a sector letter is the same sector letter. -/
theorem tfAdjA_εL (g : Fin 2) (l m : J₀) :
    tfAdjA (tfεL (N := N) (T := T) (d := d) eJ g l m) = tfεL eJ g l m := by
  simp only [tfAdjA, tfεL, codedMap, Fin.addCases_left, tfAdj₀A, Fin.addCases_right]

/-- The conjugate of a sector letter is the same sector letter. -/
theorem tfConjA_εL (g : Fin 2) (l m : J₀) :
    tfConjA (tfεL (N := N) (T := T) (d := d) eJ g l m) = tfεL eJ g l m := by
  simp only [tfConjA, tfεL, codedMap, Fin.addCases_left, tfConj₀A, Fin.addCases_right]

include hσ in
/-- **`hadjTab` for the cells of the T-frame** (with `adjTab := adjTabLc`). -/
theorem tfTabLA_adj (x₀ : J₀) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin ((withReaders T.signature).coupons + T.letters)) (τL : ConfigL d (1 + 2 * N)) :
    tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ (adjTabLc ρ roleOf κ) k τL =
      (tfAdjA (tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ κ k τL).1,
        (tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ κ k τL).2) := by
  induction k using Fin.addCases with
  | left c =>
    rw [tfTabLA_coupon, tfTabLA_coupon,
      tabLabc_adjTabLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc hσ, tfAdjA_lf]
  | right a' =>
    rw [tfTabLA_cup, tfTabLA_cup]
    split_ifs
    · rw [tfAdjA_εL]
    · rw [tfAdjA_lf, adjLetterLc_zeroLc]

include hσ in
/-- **`hconjTab` for the cells of the T-frame** (with `conjTab := conjTabLc`). -/
theorem tfTabLA_conj (x₀ : J₀) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin ((withReaders T.signature).coupons + T.letters)) (τL : ConfigL d (1 + 2 * N)) :
    tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ (conjTabLc ρ roleOf κ) k τL =
      (tfConjA (tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ κ k τL).1,
        (tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ κ k τL).2) := by
  induction k using Fin.addCases with
  | left c =>
    rw [tfTabLA_coupon, tfTabLA_coupon,
      tabLabc_conjTabLc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc hσ, tfConjA_lf]
  | right a' =>
    rw [tfTabLA_cup, tfTabLA_cup]
    split_ifs
    · rw [tfConjA_εL]
    · rw [tfConjA_lf, conjLetterLc_zeroLc]

include hσ in
/-- **`hadjTab` for the program of the T-frame.** -/
theorem tfTabLAProgramAt_adj (j : Fin nJ) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin ((withReaders T.signature).coupons + T.letters)) (τ : ConfigL d (1 + 2 * N)) :
    tabOfProgramAt (tfTabLAProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA) j
        (adjTabLc ρ roleOf κ) k τ =
      (tfAdjA (tabOfProgramAt (tfTabLAProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA) j κ k
          τ).1,
        (tabOfProgramAt (tfTabLAProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA) j κ k
          τ).2) := by
  rw [tabOfProgramAt_tfTabLA_symm]
  exact tfTabLA_adj ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA hσ (eJ.symm j) κ k τ

include hσ in
/-- **`hconjTab` for the program of the T-frame.** -/
theorem tfTabLAProgramAt_conj (j : Fin nJ) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (k : Fin ((withReaders T.signature).coupons + T.letters)) (τ : ConfigL d (1 + 2 * N)) :
    tabOfProgramAt (tfTabLAProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA) j
        (conjTabLc ρ roleOf κ) k τ =
      (tfConjA (tabOfProgramAt (tfTabLAProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA) j κ k
          τ).1,
        (tabOfProgramAt (tfTabLAProgramAt ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA) j κ k
          τ).2) := by
  rw [tabOfProgramAt_tfTabLA_symm]
  exact tfTabLA_conj ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA hσ (eJ.symm j) κ k τ

/-! ## The letter read at a cup code of `A` -/

/-- **At a cup code of `A` with two label references the letter read is the restricted inversion letter at the labels
of the cup** (the hypothesis `hLt` of `qM₀C_cupA`), at the sector `gA` read off its configuration. -/
theorem tfTabA_cupA (x₀ : J₀) (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (z : List (Fin d) × List (Fin d)) (rs : TagRefsL (1 + 2 * N)) (hrs : rs.2.2 ≠ []) :
    tfTabA tagTr lineR trXL eJ crd frL frRL frLt frRLt frSh plainML σc secV ι εA
        (tfTabLA ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc gA x₀ κ
          (Fin.natAdd (withReaders T.signature).coupons (ρ.letter .even)) (refConfigL z rs)).1 =
      jinvMatε crd (εA (wiresLabel (tagSteps tagTr) (codeTrOf lineR)
          (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (rs.2.1.map (refLab z))) ((rs.2.2.map (refLab z)).take 1))
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (rs.2.1.map (refLab z))))
        (gA (ρ.letter .even) (refConfigL z rs).1
          (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x₀ (refConfigL z rs).2.1)
          ((refConfigL z rs).2.2.getD 0 labDflt) ((refConfigL z rs).2.2.getD 1 labDflt)) := by
  rw [tfTabLA_cup, ite_eq_left_of_eq_true _ _ (eq_true rfl), tfTabA_εL]
  obtain ⟨t, ctx, labs⟩ := rs
  obtain ⟨r, labs', h⟩ := List.exists_cons_of_ne_nil hrs
  simp only at h
  subst h
  simp [refConfigL]

end AlphabetA

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

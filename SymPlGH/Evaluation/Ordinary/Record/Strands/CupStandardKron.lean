module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupKron
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCups

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cups of the letters from standard cups

The pair of mutually dual fibre bases is identified by the standard pairing, and the dual basis can be taken as
the basis on a reversed wire (Lemmas 17.16 and 17.27). The block of the cup of a letter `x` between the
coordinates of `x*` at `(l, m)` and those of `x` at `(m, l)` is the component of the cup at the outer label `l` and the
middle label `m`, read on the letter `x` through the identification of the one-letter word with its letter
(`cupKB_eq_cupComp`, with `oneIso`). So a standard cup (`CupStandard`: unitary components) has unitary blocks
(`cupKB_unitary_of_cupStandard`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

namespace Ribbon

section Standard

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) {σ' : Fin T.letters → ι}
  (B : LetterBends ρ F σ')

omit [NeZero N] in
/-- **The block of the cup of a letter is its component on the letter** (Lemma 17.27): between the coordinates of `x*`
at `(l, m)` and those of `x` at `(m, l)` it is the component of the cup at `(l, m)`, read on `x` through the
identification of the one-letter word with its letter. -/
theorem cupKB_eq_cupComp (x : CompiledLetter N) (l m : J₀) :
    cupKB ρ P.fibre σ' B x l m =
      cupComp R ⟨B.cupF x, (B.cupF_real x).mem⟩ l m * (oneIso P.fibre (someL σ') (ρ.letter x) m l).map star := by
  classical
  ext i' i
  -- the unit coordinate of the empty word at `l`
  have hcol : ∀ (M : Matrix (P.fibre.Idx (ofList (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) l l)
      (P.fibre.Idx (ofList (someL σ') ([] : List (Fin T.letters))) l l) ℂ) z,
      (M * (kronAt P.fibre (someL σ') [] l l)ᴴ) z () = (M *ᵥ Pi.single (R.unitPt l) 1) z := by
    intro M z
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : y = R.unitPt l := (unit_subsingleton P.fibre l l).elim y _
    subst hy
    simp [kronAt, kron]
  show (kronAt P.fibre (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x] l l *
      cupFamily ρ P.fibre σ' B x l l * (kronAt P.fibre (someL σ') [] l l)ᴴ)
      (totEquiv P.fibre (someL σ') _ ⟨(l, m), i'⟩, (totEquiv P.fibre (someL σ') _ ⟨(m, l), i⟩, ())) () = _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hcol]
  rw [kronAt_cons]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  -- the relative tensor coordinates of the cup vector
  set ω : F.homSpan .empty (.tensor (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x))))
    (ofList (someL σ') [ρ.letter x])) := ⟨B.cupF x, (B.cupF_real x).mem⟩ with hω
  have hswap : ∀ (kr : RelIdx P.fibre (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x))))
      (ofList (someL σ') [ρ.letter x]) l l → ℂ),
      (∑ x₁, (∑ j, kr j * star (R.J (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x))))
        (ofList (someL σ') [ρ.letter x]) l l x₁ j)) * (cupFamily ρ P.fibre σ' B x l l *ᵥ Pi.single (R.unitPt l) 1) x₁) =
        ∑ j, kr j * cupVec R ω l j := by
    intro kr
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1
  rw [hswap, Fintype.sum_sigma, Finset.sum_eq_single m]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i']
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.map_apply, cupComp_apply]
      simp only [kronRel, Matrix.of_apply, letterCol, ↓reduceIte, one_mul]
      show kronAt P.fibre (someL σ') [ρ.letter x] m l (totEquiv P.fibre (someL σ') _ ⟨(m, l), i⟩, ()) j *
        cupVec R ω l ⟨m, (i', j)⟩ = cupVec R ω l ⟨m, (i', j)⟩ * star (oneIso P.fibre (someL σ') (ρ.letter x) m l j i)
      rw [kronAt_one_apply, Matrix.mul_apply, mul_comm]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [letterCol, Matrix.conjTranspose_apply]
      · intro k _ hk
        simp only [letterCol, Matrix.conjTranspose_apply]
        rw [ite_eq_right fun h => hk (eq_of_heq (Sigma.mk.inj_iff.mp
          ((totEquiv P.fibre (someL σ') _).injective h)).2).symm, zero_mul]
      · simp
    · intro i₁ _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [kronRel, Matrix.of_apply, letterCol]
      rw [ite_eq_right fun h => hi ?_, zero_mul, zero_mul]
      have e := (totEquiv P.fibre (someL σ') _).injective h
      exact (eq_of_heq (Sigma.mk.inj_iff.mp e).2).symm
    · simp
  · intro m' _ hm
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [kronRel, Matrix.of_apply, letterCol]
    rw [ite_eq_right fun h => hm ?_, zero_mul, zero_mul]
    have e := (totEquiv P.fibre (someL σ') _).injective h
    exact (Prod.mk.inj (Sigma.mk.inj_iff.mp e).1).2.symm
  · simp

omit [NeZero N] in
/-- **A standard cup has unitary blocks** Lemmas 17.27 and 17.16: when the components of the cup of a letter are unitary
(`CupStandard`), so are its blocks in the coordinates of the letters. -/
theorem cupKB_unitary_of_cupStandard (x : CompiledLetter N)
    (h : CupStandard R ⟨B.cupF x, (B.cupF_real x).mem⟩) (l m : J₀) :
    (cupKB ρ P.fibre σ' B x l m)ᴴ * cupKB ρ P.fibre σ' B x l m = 1 ∧
      cupKB ρ P.fibre σ' B x l m * (cupKB ρ P.fibre σ' B x l m)ᴴ = 1 := by
  rw [cupKB_eq_cupComp]
  obtain ⟨h1, h2⟩ := h l m
  have hI := oneIso_conjTranspose_mul P.fibre (someL σ') (ρ.letter x) m l
  have hI' := oneIso_mul_conjTranspose P.fibre (someL σ') (ρ.letter x) m l
  have e : (oneIso P.fibre (someL σ') (ρ.letter x) m l).map star =
      ((oneIso P.fibre (someL σ') (ρ.letter x) m l)ᴴ)ᵀ := by
    ext i j
    simp
  have hO := transpose_unitary _ ⟨by rw [conjTranspose_conjTranspose]; exact hI', by
    rw [conjTranspose_conjTranspose]; exact hI⟩
  rw [e]
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (cupComp R ⟨B.cupF x, (B.cupF_real x).mem⟩ l m)ᴴ, h2, Matrix.one_mul, hO.1]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((oneIso P.fibre (someL σ') (ρ.letter x) m l)ᴴ)ᵀ,
      hO.2, Matrix.one_mul, h1]

end Standard

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

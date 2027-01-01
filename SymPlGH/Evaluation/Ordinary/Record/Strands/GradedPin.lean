module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupStandardKron
public import SymPlGH.Evaluation.Ordinary.FibreStarAction

/-!
# Gradings with the empty word even

When the grading of a regular fibre is zero on the empty word and the tensor structure multiplies the signs, the
grading of a one-letter word is the grading of its letter beside the unit point, and the component of an even cup
pairs coordinates of equal parity. The cup of a letter in its block coordinates is then even for the gradings of the
letter and of its dual.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)

namespace Ribbon

section Pin

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader)
  (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparJ : ∀ (X Y : Word L) (a c b : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  (hE : ∀ a b s, par .empty a b s = 0)

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

include hE in
/-- The grading of the empty word is the identity. -/
theorem gradingOp_empty_of_pin (a b : J₀) : gradingOp (par .empty a b) = 1 := by
  rw [show par .empty a b = fun _ => 0 from funext (hE a b)]
  exact SymPlGH.Algebra.SuperStar.gradingOp_zero

include P hparJ in
/-- **The grading of a tensor word read through the tensor structure is the product of the signs of the factors.** -/
theorem J_conj_gradingOp (X Y : Word L) (a c : J₀) :
    (R.J X Y a c)ᴴ * gradingOp (par (.tensor X Y) a c) * R.J X Y a c =
      diagonal fun p : (Σ b : J₀, R.Idx X a b × R.Idx Y b c) =>
        sgn (par X a p.1 p.2.1) * sgn (par Y p.1 c p.2.2) := by
  refine Matrix.ext_of_mulVec_single fun p => ?_
  obtain ⟨b, i, j⟩ := p
  have hs := relTensorVec_single P.fibre (X := X) (Y := Y) (a := a) (c := c) b i j
  rw [diagonal_mulVec_single, ← mulVec_mulVec, ← mulVec_mulVec]
  change (R.J X Y a c)ᴴ *ᵥ (gradingOp (par (.tensor X Y) a c) *ᵥ
    (R.J X Y a c *ᵥ Pi.single (⟨b, (i, j)⟩ : Σ b : J₀, R.Idx X a b × R.Idx Y b c) 1)) = _
  rw [← hs, hparJ X Y a c b _ _ _ _ (RegularFibre.gradingOp_mulVec_single _ i)
    (RegularFibre.gradingOp_mulVec_single _ j), mulVec_smul, mulVec_mulVec, (R.j_unitary X Y a c).1, one_mulVec]
  change _ • relTensorVec (I₁ := fun m => P.fibre.Idx X a m) (I₂ := fun m => P.fibre.Idx Y m c) b
    (Pi.single i 1) (Pi.single j 1) = _
  rw [hs]
  funext q
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

include P hparJ hE in
/-- **The component of an even cup pairs coordinates of equal parity**: at every middle label its entries vanish
unless the signs of the two coordinates agree. -/
theorem cupComp_sign {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l : J₀)
    (hω : R.map ω l l * gradingOp (par .empty l l) = gradingOp (par (.tensor X Y) l l) * R.map ω l l)
    (m : J₀) (i : R.Idx X l m) (j : R.Idx Y m l) :
    sgn (par X l m i) * sgn (par Y m l j) * cupComp R ω l m i j = cupComp R ω l m i j := by
  set v := R.map ω l l *ᵥ Pi.single (R.unitPt l) 1 with hvdef
  have hv : gradingOp (par (.tensor X Y) l l) *ᵥ v = v := by
    have e := congrArg (· *ᵥ Pi.single (R.unitPt l) 1) hω
    rw [gradingOp_empty_of_pin par hE, Matrix.mul_one, ← mulVec_mulVec] at e
    exact e.symm
  have hw : (R.J X Y l l)ᴴ *ᵥ v =
      (diagonal fun p : (Σ b : J₀, R.Idx X l b × R.Idx Y b l) =>
        sgn (par X l p.1 p.2.1) * sgn (par Y p.1 l p.2.2)) *ᵥ ((R.J X Y l l)ᴴ *ᵥ v) := by
    rw [← J_conj_gradingOp P par hparJ X Y l l, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec (M := R.J X Y l l),
      (R.j_unitary X Y l l).2, one_mulVec, hv]
  have h := congrFun hw ⟨m, (i, j)⟩
  rw [mulVec_diagonal] at h
  exact h.symm

include hparJ hE in
/-- **The identification of a one-letter word with its letter keeps the grading.** -/
theorem oneIso_sign {n : ℕ} (σ : Fin n → L) (x : Fin n) (a c : J₀) (j : R.Idx (ofList σ [x]) a c)
    (i : R.Idx (.letter (σ x)) a c) :
    sgn (par (ofList σ [x]) a c j) * oneIso P.fibre σ x a c j i =
      sgn (par (.letter (σ x)) a c i) * oneIso P.fibre σ x a c j i := by
  have hcol : oneRel P.fibre σ x a c *ᵥ Pi.single i 1 =
      relTensorVec (I₁ := fun m => P.fibre.Idx (.letter (σ x)) a m) (I₂ := fun m => P.fibre.Idx .empty m c) c
        (Pi.single i 1) (Pi.single (R.unitPt c) 1) := by
    rw [relTensorVec_single P.fibre c i (R.unitPt c)]
    funext ⟨b, i₀, e⟩
    rw [mulVec_single_one]
    show oneRel P.fibre σ x a c ⟨b, i₀, e⟩ i = _
    rw [oneRel_apply]
    by_cases hb : b = c
    · subst hb
      have he : e = R.unitPt b := (unit_subsingleton P.fibre b b).elim _ _
      subst he
      by_cases hi : i₀ = i
      · subst hi
        simp
      · simp [hi]
    · simp [hb]
  have hcolG : gradingOp (par (ofList σ [x]) a c) *ᵥ (oneIso P.fibre σ x a c *ᵥ Pi.single i 1) =
      sgn (par (.letter (σ x)) a c i) • (oneIso P.fibre σ x a c *ᵥ Pi.single i 1) := by
    simp only [oneIso, ← mulVec_mulVec, hcol]
    change gradingOp (par (.tensor (.letter (σ x)) .empty) a c) *ᵥ (R.J (.letter (σ x)) .empty a c *ᵥ _) = _
    rw [hparJ _ _ a c c _ _ _ _ (RegularFibre.gradingOp_mulVec_single _ i)
      (RegularFibre.gradingOp_mulVec_single _ (R.unitPt c)), hE, SymPlGH.Algebra.Super.sgn_zero, mul_one]
  have h := congrFun hcolG j
  rw [SymPlGH.Algebra.Super.gradingOp, mulVec_diagonal, mulVec_single_one, Pi.smul_apply, smul_eq_mul] at h
  exact h

include hparJ hE in
/-- **The grading of a one-letter word is the grading of its letter at the head of the word.** -/
theorem gradingOp_ofList_one {n : ℕ} (σ : Fin n → L) (x : Fin n) (a c : J₀) :
    gradingOp (par (ofList σ [x]) a c) =
      shapeAt P.fibre σ (fun y a b => gradingOp fun s : R.Idx (.letter (σ y)) a b => (1 : ZMod 2) * par _ a b s)
        [x] 0 a c := by
  have hK : gradingOp (par (ofList σ [x]) a c) * R.J (.letter (σ x)) .empty a c =
      R.J (.letter (σ x)) .empty a c * relKron P.fibre
        (fun a b => gradingOp fun s : R.Idx (.letter (σ x)) a b => (1 : ZMod 2) * par _ a b s)
        (fun a b => (1 : Matrix (R.Idx (ofList σ []) a b) (R.Idx (ofList σ []) a b) ℂ)) a c := by
    refine Matrix.ext_of_mulVec_single fun p => ?_
    obtain ⟨b, i, e⟩ := p
    have hs := relTensorVec_single P.fibre (X := .letter (σ x)) (Y := .empty) (a := a) (c := c) b i e
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hs, relKron_mulVec_relTensorVec, one_mulVec,
      RegularFibre.gradingOp_mulVec_single, one_mul]
    change gradingOp (par (.tensor (.letter (σ x)) .empty) a c) *ᵥ (R.J (.letter (σ x)) .empty a c *ᵥ _) = _
    rw [hparJ _ _ a c b _ _ _ _ (RegularFibre.gradingOp_mulVec_single _ i)
      (RegularFibre.gradingOp_mulVec_single _ e), hE, SymPlGH.Algebra.Super.sgn_zero, mul_one,
      RegularFermionFibre.relTensorVec_smul_left, mulVec_smul]
  show _ = R.J (.letter (σ x)) .empty a c * _ * (R.J (.letter (σ x)) .empty a c)ᴴ
  rw [← hK, Matrix.mul_assoc, (R.j_unitary _ _ a c).2, Matrix.mul_one]

end Pin

section Cup

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) {σ' : Fin T.letters → ι}
  (B : LetterBends ρ F σ') (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparJ : ∀ (X Y : Word (Option ι)) (a c b : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  (hE : ∀ a b s, par .empty a b s = 0)

include hparJ hE in
/-- **The block of an even cup is even**: conjugated by the gradings of the dual letter and of the letter it is
unchanged. -/
theorem cupKB_par (x : CompiledLetter N) (l m : J₀)
    (hω : R.map ⟨B.cupF x, (B.cupF_real x).mem⟩ l l * gradingOp (par .empty l l) =
      gradingOp (par (ofList (someL σ') [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) l l) *
        R.map ⟨B.cupF x, (B.cupF_real x).mem⟩ l l) :
    gradingOp (par (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) l m) * cupKB ρ P.fibre σ' B x l m *
        gradingOp (par (.letter (someL σ' (ρ.letter x))) m l) = cupKB ρ P.fibre σ' B x l m := by
  rw [cupKB_eq_cupComp ρ P B x l m]
  ext i' i
  simp only [SymPlGH.Algebra.Super.gradingOp]
  rw [mul_diagonal, diagonal_mul]
  simp only [Matrix.mul_apply, map_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := cupComp_sign P par hparJ hE ⟨B.cupF x, (B.cupF_real x).mem⟩ l hω m i' j
  have h2 := congrArg star (oneIso_sign P par hparJ hE (someL σ') (ρ.letter x) m l j i)
  simp only [star_mul', SymPlGH.Algebra.Super.star_sgn] at h2
  linear_combination star (oneIso P.fibre (someL σ') (ρ.letter x) m l j i) * h1 -
    sgn (par _ l m i') * cupComp R ⟨B.cupF x, (B.cupF_real x).mem⟩ l m i' j * h2

end Cup

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

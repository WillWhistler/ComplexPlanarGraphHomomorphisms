module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairFields
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupStandardKron
public import SymPlGH.Evaluation.Ordinary.FermionPairCup

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of the cups of the letters on the fibre over the pairs

Lemma 17.27 (a pure cup at a pair of mate labels has entry `[J(a) = rev c]`), Lemma 17.16.

The identification of a one-letter word with its letter is the fibre of the inverse right unitor, a generated map, so
on the fibre over the pairs it is the one of the regular fibre read block by block (`pair_oneIso`). The block of the
cup of a letter is the component of its cup composed with that identification (`cupKB_eq_cupComp`). So a cup block
intertwining two families on the regular fibre, the family on the letter commuting with the move, intertwines them
read block by block on the fibre over the pairs (`pair_cupKB_intertwine`): the identification turns the family on
the letter into one on the one-letter word, still commuting with the move, and the cups intertwine those
(`pairCup_intertwine`). Families commuting with the move compose (`moveEquivariant_mul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section MoveMul

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **Families commuting with the move compose.** -/
theorem moveEquivariant_mul {X Y Z : Word L} {H : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y a c) ℂ}
    {K : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ} (hH : R.MoveEquivariant H)
    (hK : R.MoveEquivariant K) : R.MoveEquivariant (fun a c => H a c * K a c) := fun a c => by
  show H _ _ * K _ _ * R.move X a c = R.move Z a c * (H a c * K a c)
  rw [Matrix.mul_assoc, hK a c, ← Matrix.mul_assoc, hH a c, Matrix.mul_assoc]

end MoveMul

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (P₀ : PlainPalette R.pairFibre line neutral evenSort reader)
  (Pr : PlainPalette R.toRegularFibre line neutral evenSort reader) {σ' : Fin T.letters → ι}
  (B : LetterBends ρ F σ')

/-- **The identification of a one-letter word with its letter on the fibre over the pairs is the one of the regular
fibre, block by block.** -/
theorem pair_oneIso (x : Fin T.letters) (a c : J₀) :
    oneIso P₀.fibre (someL σ') x a c = R.liftPair (fun a c => oneIso Pr.fibre (someL σ') x a c) a c := by
  rw [← map_unitR_symm_eq_oneIso P₀.fibre]
  show blockDiagonal' (fun s => Pr.fibre.map _ (a, false) (c, s)) =
    blockDiagonal' (fun s => oneIso Pr.fibre (someL σ') x (a, false) (c, s))
  congr 1
  funext s
  exact map_unitR_symm_eq_oneIso Pr.fibre (someL σ') x _ _

/-- The identification of a one-letter word with its letter commutes with the move. -/
theorem oneIso_moveEquivariant (x : Fin T.letters) :
    R.MoveEquivariant (fun a c => oneIso Pr.fibre (someL σ') x a c) := fun a c => by
  show oneIso Pr.fibre (someL σ') x _ _ * _ = _ * oneIso Pr.fibre (someL σ') x a c
  rw [← map_unitR_symm_eq_oneIso, ← map_unitR_symm_eq_oneIso]
  exact R.move_natural _ a c

/-- The adjoint of the identification of a one-letter word with its letter commutes with the move. -/
theorem oneIso_adj_moveEquivariant (x : Fin T.letters) :
    R.MoveEquivariant (fun a c => (oneIso Pr.fibre (someL σ') x a c)ᴴ) := fun a c => by
  show (oneIso Pr.fibre (someL σ') x _ _)ᴴ * _ = _ * (oneIso Pr.fibre (someL σ') x a c)ᴴ
  rw [← map_unitR_eq_oneIso, ← map_unitR_eq_oneIso]
  exact R.move_natural _ a c

/-- The one-letter isomorphism is unitary in the conjugate sense. -/
theorem map_star_mul_transpose_oneIso {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader}
    (x : Fin T.letters) (a c : J₀) :
    (oneIso Φ (someL σ') x a c).map star * (oneIso Φ (someL σ') x a c)ᵀ = 1 := by
  have h := congrArg Matrix.transpose (oneIso_mul_conjTranspose Φ (someL σ') x a c)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h
  rwa [Matrix.conjTranspose, Matrix.transpose_map] at h

/-- The one-letter isomorphism is unitary in the transposed sense. -/
theorem transpose_mul_map_star_oneIso {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader}
    (x : Fin T.letters) (a c : J₀) :
    (oneIso Φ (someL σ') x a c)ᵀ * (oneIso Φ (someL σ') x a c).map star = 1 := by
  have h := congrArg Matrix.transpose (oneIso_conjTranspose_mul Φ (someL σ') x a c)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at h
  rwa [Matrix.conjTranspose, Matrix.transpose_map, Matrix.transpose_transpose] at h

omit [DecidableEq J₀] in
/-- Conjugating an intertwining by a unitary. -/
theorem intertwine_conj {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (H₁ : Matrix α α ℂ) (C : Matrix α β ℂ)
    (O : Matrix β γ ℂ) (H₂ : Matrix γ γ ℂ) (hO : O.map star * Oᵀ = 1)
    (h : H₁ * (C * O.map star) = C * O.map star * H₂ᵀ) : H₁ * C = C * (O * H₂ * Oᴴ)ᵀ := by
  calc H₁ * C = H₁ * (C * (O.map star * Oᵀ)) := by rw [hO, Matrix.mul_one]
    _ = H₁ * (C * O.map star) * Oᵀ := by simp only [Matrix.mul_assoc]
    _ = C * O.map star * H₂ᵀ * Oᵀ := by rw [h]
    _ = C * (O * H₂ * Oᴴ)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.conjTranspose, Matrix.transpose_map, Matrix.transpose_transpose,
        Matrix.mul_assoc]

omit [DecidableEq J₀] in
/-- Removing a unitary conjugation from an intertwining. -/
theorem intertwine_unconj {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (H₁ : Matrix α α ℂ) (C : Matrix α β ℂ)
    (O : Matrix β γ ℂ) (H₂ : Matrix γ γ ℂ) (hO : Oᵀ * O.map star = 1)
    (h : H₁ * C = C * (O * H₂ * Oᴴ)ᵀ) : H₁ * (C * O.map star) = C * O.map star * H₂ᵀ := by
  rw [← Matrix.mul_assoc, h]
  simp only [Matrix.transpose_mul, Matrix.conjTranspose, Matrix.transpose_map, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  rw [hO, Matrix.mul_one]

/-- **A cup block intertwining two families on the regular fibre intertwines them on the fibre over the pairs**,
read block by block, when the family on the letter commutes with the move. -/
theorem pair_cupKB_intertwine (x : CompiledLetter N)
    (H₁ : ∀ a c : J₀ × Bool, Matrix (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) a c)
      (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL x)))) a c) ℂ)
    (H₂ : ∀ a c : J₀ × Bool, Matrix (R.Idx (.letter (someL σ' (ρ.letter x))) a c)
      (R.Idx (.letter (someL σ' (ρ.letter x))) a c) ℂ) (hH₂ : R.MoveEquivariant H₂)
    (h : ∀ l m, H₁ l m * cupKB ρ Pr.fibre σ' B x l m = cupKB ρ Pr.fibre σ' B x l m * (H₂ m l)ᵀ) (l m : J₀) :
    R.liftPair H₁ l m * cupKB ρ P₀.fibre σ' B x l m = cupKB ρ P₀.fibre σ' B x l m * (R.liftPair H₂ m l)ᵀ := by
  have hH₂' : R.MoveEquivariant (fun a c => oneIso Pr.fibre (someL σ') (ρ.letter x) a c * H₂ a c *
      (oneIso Pr.fibre (someL σ') (ρ.letter x) a c)ᴴ) :=
    moveEquivariant_mul R (moveEquivariant_mul R (oneIso_moveEquivariant R Pr _) hH₂)
      (oneIso_adj_moveEquivariant R Pr _)
  have hreg : ∀ l m, H₁ l m * cupComp R.toRegularFibre ⟨B.cupF x, (B.cupF_real x).mem⟩ l m =
      cupComp R.toRegularFibre ⟨B.cupF x, (B.cupF_real x).mem⟩ l m *
        (oneIso Pr.fibre (someL σ') (ρ.letter x) m l * H₂ m l * (oneIso Pr.fibre (someL σ') (ρ.letter x) m l)ᴴ)ᵀ :=
    fun l m => by
      have e := h l m
      rw [cupKB_eq_cupComp ρ Pr B] at e
      exact intertwine_conj _ _ _ _ (map_star_mul_transpose_oneIso _ m l) e
  have hpair := RegularFermionFibre.pairCup_intertwine R ⟨B.cupF x, (B.cupF_real x).mem⟩ H₁ _ hH₂' hreg l m
  rw [cupKB_eq_cupComp ρ P₀ B, pair_oneIso R P₀ Pr _ m l]
  refine intertwine_unconj _ _ _ _ ?_ ?_
  · rw [← pair_oneIso R P₀ Pr _ m l]
    exact transpose_mul_map_star_oneIso _ m l
  · rw [hpair]
    congr 2
    simp only [RegularFermionFibre.liftPair, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

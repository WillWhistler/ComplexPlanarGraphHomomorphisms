module

public import SymPlGH.Paper.Section15RefinedWords

/-!
# The refined word carriers on the old coordinates: tensors, letters and the empty word

The refined word carrier of a tensor word read on the old coordinates is the tensor of the refined word carriers
(`refinedWordCar_tensor`); on a letter it is the refined letter, and on the empty word the unit carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {F : CodeFamily σ} {G : CodeFamily τ} {C : MixedCrossing F G}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {n' : ℕ} {sort' : Fin (n' + 2) → σ ⊕ τ} {k' : ℕ} (R' : (F.sum G C).SlotResolution sort' k') {r' : ℕ}
  {V' : Matrix (Fin k') (Fin r') ℂ} (hV' : CornerData R'.refAlg V') (hp' : V' * V'ᴴ ∈ R'.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (P : ∀ a, F.Carrier (Y a)) (Q : ∀ a, G.Carrier (Y a))
  (bon : ∀ a s t, ProbeHalfBraid (C.mix s t) ((P a).pass s) ((Q a).pass t))
  (bno : ∀ a s t, ProbeHalfBraid (C.mix s t)ᴴ ((Q a).pass t) ((P a).pass s))
  (pass : ∀ a, CPass R V (P a)) (pass' : ∀ a, CPass R' V' (Carrier.sum C (P a) (Q a) (bon a) (bno a)))

set_option hygiene false in
local notation "wP" => wordPassed R hV hp P pass

set_option hygiene false in
local notation "wP'" => wordPassed R' hV' hp' (fun a => Carrier.sum C (P a) (Q a) (bon a) (bno a)) pass'

/-- The coordinates of a tensor word are read pairwise. -/
theorem wordEquiv_tensor (u v : Word L) :
    wordEquiv R hV hp R' hV' hp' P Q bon bno pass pass' (.tensor u v) =
      (wordEquiv R hV hp R' hV' hp' P Q bon bno pass pass' u).prodCongr
        (wordEquiv R hV hp R' hV' hp' P Q bon bno pass pass' v) := by
  exact Equiv.ext fun x => cast_prod_mk _ _ _ x

/-- **The refined word carrier of a tensor word is the tensor of the refined word carriers.** -/
theorem refinedWordCar_tensor (u v : Word L) :
    refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass' (.tensor u v) =
      (refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass' u).tensor
        (refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass' v) := by
  unfold refinedWordCar
  rw [Carrier.ofEquiv_tensor, ← wordEquiv_tensor]
  rfl

/-- The refined word carrier of a letter is the refined letter. -/
theorem refinedWordCar_letter (a : L) :
    refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass' (.letter a) = Carrier.sum C (P a) (Q a) (bon a) (bno a) :=
  Carrier.ext_pass (funext fun _ => Matrix.submatrix_id_id _)

/-- The refined word carrier of the empty word is the unit carrier. -/
theorem refinedWordCar_empty :
    refinedWordCar R hV hp R' hV' hp' P Q bon bno pass pass' .empty = Carrier.unitC (F.sum G C) :=
  Carrier.ext_pass (funext fun _ => Matrix.submatrix_id_id _)

end SymPlGH.Paper.Section15

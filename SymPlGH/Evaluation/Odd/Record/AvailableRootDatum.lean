module

public import SymPlGH.Evaluation.Odd.Record.FrameRoot

/-!
# The record datum on old letters rooted at a minimal available projection

See Section 15.

On a slot resolution of a code family with an actuality predicate on its compressed frame algebra (the unit actual,
products actual or zero, nonzero multiples actual, finitely many rays, each actual element a nonzero multiple of an
algebraic one), the record datum on old letters is rooted at a minimal nonzero available projection `h` and read at
a minimal central idempotent `e` under `h` (`exists_availableRootDatum`): both are algebraic, `h e = e`, the datum
satisfies its laws, and every positive actual central element acts on the root by its reading. The pair is a root of
the regular reference (`exists_frameRootAt`), chosen without the letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
  (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters) (hdim : ∀ a, oldDim (dual a) = oldDim a)
  (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
  (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))

/-- The product of the old-frame datum is the compressed product. -/
theorem prod_oldFrame (h e a b : Fin k → ℂ) :
    (oldFrameDatumAt R letters oldDim carrier dual I rd h e).prod a b = compProd (R := R) a b := rfl

end SymPlGH.Evaluation.Odd.Record

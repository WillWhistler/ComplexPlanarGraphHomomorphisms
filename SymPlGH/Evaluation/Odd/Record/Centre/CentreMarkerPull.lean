module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSelector

/-!
# The markers of the old junction pull through the old readers (Lemma 15.17)

Lemma 15.17 (A) (the raw matrix of a junction `ρ_J(x) B^R(p_R) B^L(p_L)`), Lemma 15.17.

For two codes `O`, `L` acting on a space by place actions, with reader factors `D_O = Σ_a B^O_a ⊗ (ρ_O(a))ᴴ` and
`D_L` fixing a projection `D` (`D_O D = D`, `D_L D = D`), a marker `Q_p = ρ_O(p_O) ρ_L(p_L)` (the junction block of
the two old points) pulls through `D` as the right multiplier of the two old slots:
`(1 ⊗ Q_pᴴ) D = (Bm(p) ⊗ 1) D`, `Bm(p) = B^O(d(e_(p_O))) B^L(d(e_(p_L)))` (`marker_pull`), with
`B(d(e_x)) = Σ_b (starVec e_x)_b B_b` the right multiplication by the copairing column (`oldMult`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Record.CentreSelector

variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]

/-- The unit column at a point of a code. -/
def slotPointCol (K : FrobCode) (x : K.H) : Matrix K.H Unit ℂ := Matrix.of fun b _ => if b = x then 1 else 0

/-- **The right multiplier of a slot at a point**: `Σ_b (starVec e_x)_b B_b`. -/
def oldMult (K : FrobCode) (B : K.H → Matrix V V ℂ) (x : K.H) : Matrix V V ℂ :=
  ∑ b, K.starVec (slotPointCol K x) b () • B b

omit [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y] in
/-- The slot point column at `x` combines the slices of a place action to the slice at `x`. -/
theorem sum_slotPointCol_slice (K : FrobCode) (ρ : Matrix Y (K.H × Y) ℂ) (x : K.H) :
    ∑ b, slotPointCol K x b () • placeSlice ρ b = placeSlice ρ x := by
  simp only [slotPointCol, Matrix.of_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **One old slice pulls through a projection fixed by its reader.** -/
theorem slice_pull (K : FrobCode) (ρ : Matrix Y (K.H × Y) ℂ) (B : K.H → Matrix V V ℂ) (hρ : K.PlaceAction ρ)
    (hB : ∀ b k, B b * B k = ∑ a, K.m a (k, b) • B a) (D : Matrix (V × Y) (V × Y) ℂ)
    (hs : (∑ a, B a ⊗ₖ (placeSlice ρ a)ᴴ) * D = D) (x : K.H) :
    ((1 : Matrix V V ℂ) ⊗ₖ (placeSlice ρ x)ᴴ) * D = (oldMult K B x ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
  have h := pull_sub K ρ B hρ hB D hs (slotPointCol K x)
  rw [sum_slotPointCol_slice] at h
  exact h

/-- **The marker of the old junction pulls through the old readers** (Lemma 15.17):
`(1 ⊗ Q_pᴴ) D = (Bm(p) ⊗ 1) D` for `Q_p = ρ_O(p_O) ρ_L(p_L)` and `Bm(p) = B^O(p_O) B^L(p_L)`. -/
theorem marker_pull (KO KL : FrobCode) (ρO : Matrix Y (KO.H × Y) ℂ) (ρL : Matrix Y (KL.H × Y) ℂ)
    (BO : KO.H → Matrix V V ℂ) (BL : KL.H → Matrix V V ℂ) (hρO : KO.PlaceAction ρO) (hρL : KL.PlaceAction ρL)
    (hBO : ∀ b k, BO b * BO k = ∑ a, KO.m a (k, b) • BO a)
    (hBL : ∀ b k, BL b * BL k = ∑ a, KL.m a (k, b) • BL a) (D : Matrix (V × Y) (V × Y) ℂ)
    (hsO : (∑ a, BO a ⊗ₖ (placeSlice ρO a)ᴴ) * D = D) (hsL : (∑ a, BL a ⊗ₖ (placeSlice ρL a)ᴴ) * D = D)
    {P : Type} (pt : P → KO.H × KL.H) (Q : P → Matrix Y Y ℂ)
    (hQ : ∀ p, Q p = placeSlice ρO (pt p).1 * placeSlice ρL (pt p).2) (p : P) :
    ((1 : Matrix V V ℂ) ⊗ₖ (Q p)ᴴ) * D =
      ((oldMult KO BO (pt p).1 * oldMult KL BL (pt p).2) ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
  rw [hQ p]
  exact pull_prod D _ _ _ _ (slice_pull KO ρO BO hρO hBO D hsO (pt p).1)
    (slice_pull KL ρL BL hρL hBL D hsL (pt p).2)

end SymPlGH.Evaluation.Odd.Record.CentreSelector

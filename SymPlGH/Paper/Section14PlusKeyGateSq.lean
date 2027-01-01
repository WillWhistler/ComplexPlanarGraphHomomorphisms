module

public import SymPlGH.Evaluation.Odd.Record.LiftedTensorCoherence

/-! # Interchange of the lifted maps of a crossing gate

The equalities here are at a fixed labelling. The common middle word in a composition
carries the same lift on both sides of the cut. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (laws : R.Laws)
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

set_option quotPrecheck false
set_option hygiene false
local notation "𝕄" u:arg v:arg => Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K
local notation "𝐫" u:arg v:arg "atL" ρ:arg => T.relL laws u v (leftLift T.σ (u ++ v) ρ)
local notation "𝐔" => T.unitL laws mat A readers hreaders

variable {u v w u' v' w' : List (Fin n)}

/-- The two-arm tensor equation at a fixed right lift. -/
def GateSq (ρ : H) (F : 𝕄 u v) (G : 𝕄 u' v') (P : 𝕄 (u ++ u') (v ++ v')) : Prop :=
  ∀ x y, P *ᵥ (𝐫 u u' atL ρ) x y = (𝐫 v v' atL ρ) (F *ᵥ x) (G *ᵥ y)

variable {T laws} {ρ : H}

section
variable {F : 𝕄 u v} {G : 𝕄 u' v'} {P : 𝕄 (u ++ u') (v ++ v')}
  {J : 𝕄 v w} {K : 𝕄 v' w'} {Q : 𝕄 (v ++ v') (w ++ w')}

theorem GateSq.unique {P' : 𝕄 (u ++ u') (v ++ v')}
    (h : GateSq T laws ρ F G P) (h' : GateSq T laws ρ F G P') : P = P' := by
  apply T.matrix_eq_of_relL laws (leftLift T.σ (u ++ u') ρ)
  intro p i j
  rw [h _ _, h' _ _]

theorem GateSq.mul (h : GateSq T laws ρ F G P) (h' : GateSq T laws ρ J K Q) :
    GateSq T laws ρ (J * F) (K * G) (Q * P) := by
  intro x y
  rw [← Matrix.mulVec_mulVec, h _ _, h' _ _, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Full interchange of two layers, including projections in either arm. -/
theorem GateSq.interchange {Y : 𝕄 (u ++ u') (w ++ w')}
    (h : GateSq T laws ρ F G P) (h' : GateSq T laws ρ J K Q)
    (hY : GateSq T laws ρ (J * F) (K * G) Y) : Q * P = Y :=
  (h.mul h').unique hY

/-- Change the order of two maps on disjoint blocks of the same word. -/
theorem GateSq.slide {U : 𝕄 (u ++ u') (v ++ u')} {V : 𝕄 (v ++ u') (v ++ v')}
    {Y : 𝕄 (u ++ u') (u ++ v')} {Z : 𝕄 (u ++ v') (v ++ v')}
    (hU : GateSq T laws ρ F 1 U) (hV : GateSq T laws ρ 1 G V)
    (hY : GateSq T laws ρ 1 G Y) (hZ : GateSq T laws ρ F 1 Z) : V * U = Z * Y := by
  have hs := hU.mul hV
  have ht := hY.mul hZ
  rw [Matrix.one_mul, Matrix.mul_one] at hs
  rw [Matrix.one_mul, Matrix.mul_one] at ht
  exact hs.unique ht

end

/-- For neutral right arms, the fixed labelled tensor acts componentwise on relative products.
There is no condition on the top label of the left arm. -/
theorem gateSq_unitL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (f : Expr S u v) (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (hg : Expr.top g ℓ.2.2 = 1) (ht : nodeTwist T.σ u' v' ρ = 1) :
    GateSq T laws ρ ((𝐔) (leftLift T.σ v' ρ) f ℓ.2.1) ((𝐔) ρ g ℓ.2.2) ((𝐔) ρ (Expr.tensor f g) ℓ) := by
  intro x y
  rw [T.unitL_tensor_relL laws hA hT ρ f g ℓ hc, hg, ht]
  simp only [storedList, laws.slotAction_one, hA.one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mulVec]

end SymPlGH.Paper.StepsDiscs

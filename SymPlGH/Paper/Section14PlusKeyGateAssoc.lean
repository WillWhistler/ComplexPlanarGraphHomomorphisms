module

public import SymPlGH.Paper.Section14PlusKeyGateSq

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

variable {T laws} {ρ : H}

/-- Reassociate a relative product at its own right lift. -/
theorem gateRel_assoc (T : LiftedLetters R n H) (laws : R.Laws) (ρ : H)
    (u v w : List (Fin n)) (x : R.Reg × WordIdx T.dim u → L.K)
    (y : R.Reg × WordIdx T.dim v → L.K) (z : R.Reg × WordIdx T.dim w → L.K) :
    T.castVec (List.append_assoc u v w)
        ((𝐫 (u ++ v) w atL ρ) ((𝐫 u v atL (leftLift T.σ w ρ)) x y) z) =
      (𝐫 u (v ++ w) atL ρ) x ((𝐫 v w atL ρ) y z) := by
  have he : leftLift T.σ (u ++ v) (leftLift T.σ w ρ) = leftLift T.σ ((u ++ v) ++ w) ρ :=
    (leftLift_append _ _ _ _).symm
  rw [he, T.relL_assoc'' laws u v w (leftLift T.σ (u ++ (v ++ w)) ρ)
    (leftLift T.σ (v ++ w) ρ) (wordPerm_mul_leftLift_append _ _ _ _).symm,
    congrArg (fun s => leftLift T.σ s ρ) (List.append_assoc u v w)]

/-- Reassociation of two neutral tensor layers at a fixed labelling and lift. -/
theorem GateSq.assoc
    {F : 𝕄 u u'} {G : 𝕄 v v'} {K : 𝕄 w w'}
    {FG : 𝕄 (u ++ v) (u' ++ v')} {GK : 𝕄 (v ++ w) (v' ++ w')}
    {P : 𝕄 ((u ++ v) ++ w) ((u' ++ v') ++ w')} {Q : 𝕄 (u ++ (v ++ w)) (u' ++ (v' ++ w'))}
    (hFG : GateSq T laws (leftLift T.σ w' ρ) F G FG)
    (hP : GateSq T laws ρ FG K P)
    (hGK : GateSq T laws ρ G K GK)
    (hQ : GateSq T laws ρ F GK Q)
    (ht : wordPerm T.σ w = wordPerm T.σ w') : HEq P Q := by
  have hw : leftLift T.σ w' ρ = leftLift T.σ w ρ := by rw [leftLift, ← ht]; rfl
  refine T.heq_of_relL laws (List.append_assoc u v w) (List.append_assoc u' v' w')
    (leftLift T.σ ((u ++ v) ++ w) ρ) P Q (fun p i j => ?_)
  rw [T.single_split laws u v (leftLift T.σ (u ++ v) (leftLift T.σ w' ρ)) p i,
    hP _ _, hFG _ _, gateRel_assoc T laws ρ u' v' w', hw, gateRel_assoc T laws ρ u v w,
    hQ _ _, hGK _ _]

theorem GateSq.id (T : LiftedLetters R n H) (laws : R.Laws) (ρ : H) (u v : List (Fin n)) :
    GateSq T laws ρ (1 : 𝕄 u u) (1 : 𝕄 v v) 1 := by
  intro x y
  rw [Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]

end SymPlGH.Paper.StepsDiscs

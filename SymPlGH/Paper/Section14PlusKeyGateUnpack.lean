module

public import SymPlGH.Paper.Section14PlusKeyGateLab

/-!
# Splitting a wrap into its gate and the wrapped expression

Read the two casts at the interfaces of the three factors, group the first
two, and replace the two trees of identities around the third by the
identities of their whole words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {wP wP' l r Cw up vd : List (Fin n)} {eP : Expr S wP wP'} {cupE : Expr S [] Cw}
  {chiE : Expr S (wP' ++ l) (l ++ up)} {ed : Expr S up vd}
  {h₁ : (wP' ++ l) ++ r = wP' ++ Cw}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐘" => wrapYE eP cupE (idsE l) (idsE r) chiE ed h₁
local notation "𝐆" => wrapYGate eP cupE (idsE r) chiE h₁
local notation "𝐐" => bandCastOut (List.append_assoc l up r) 𝐆

variable {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

local notation "𝐂" => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
local notation "𝐕" => T.unitL laws mat A readers hreaders

section Three

variable {a b b' c c' d : List (Fin n)} (ρ : H) (h : b = b') (k : c = c')
  (f : Expr S a b') (g : Expr S b c) (W : Expr S c' d)
  (μ : Expr.Labels R.Perms readers (.comp f (castSource h (.comp g (castSource k.symm W)))))

local notation "𝐠" => bandCastOut k (.comp f (castSource h g))
local notation "𝐠ℓ" => bandCastOutLab k _ (compLab T act ρ f (castSource h g)
  μ.2.1 (castSourceLab h g (castSourceLabInv h _ μ.2.2).2.1))
local notation "𝐰ℓ" => castSourceLabInv k.symm W (castSourceLabInv h _ μ.2.2).2.2

private theorem unpackGate_consistent
    (hc : 𝐂 ρ (.comp f (castSource h (.comp g (castSource k.symm W)))) μ) :
    𝐂 ρ 𝐠 𝐠ℓ ∧ 𝐂 ρ W 𝐰ℓ := by
  subst h k
  exact ⟨compLab_consistent _ f g μ.2.1 μ.2.2.2.1 hc.1 hc.2.1.1, hc.2.1.2.1⟩

private theorem unitL_unpackGate (hA : TwistLaws R A act)
    (hc : 𝐂 ρ (.comp f (castSource h (.comp g (castSource k.symm W)))) μ) :
    𝐕 ρ (.comp f (castSource h (.comp g (castSource k.symm W)))) μ = 𝐕 ρ W 𝐰ℓ * 𝐕 ρ 𝐠 𝐠ℓ := by
  subst h k
  change 𝐕 ρ (.comp f (.comp g W)) μ =
    𝐕 ρ W μ.2.2.2.2 * 𝐕 ρ (.comp f g) (compLab T act ρ f g μ.2.1 μ.2.2.2.1)
  erw [T.unitL_comp hA ρ f (.comp g W) μ hc, T.unitL_comp hA ρ g W μ.2.2 hc.2.1,
    T.unitL_comp hA ρ f g _ (compLab_consistent _ _ _ _ _ hc.1 hc.2.1.1), Matrix.mul_assoc]
  rfl

end Three

local notation "𝐖" => Expr.tensor (idsE l) (Expr.tensor ed (idsE r))
local notation "𝐛" => Expr.tensor (Expr.id l) (Expr.tensor ed (Expr.id r))
local notation "𝐬" => LiftedLetters.sandLab l r ed

/-- Identity trees carry the same value here as word identities even at
arbitrary consistent labels of the two tensor nodes. -/
theorem unitL_idsE_sandwich (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (ℓ : Expr.Labels R.Perms readers 𝐖) (hc : 𝐂 ρ 𝐖 ℓ) :
    𝐕 ρ 𝐖 ℓ = 𝐕 ρ 𝐛 (𝐬 ℓ.2.2.2.1) := by
  have hs := T.sandLab_consistent laws hA ρ l r ed _ hc.2.1.1
  have nL : NatOne (laws := laws) T mat A (idsE (S := S) l) := natOne_idsE l
  have nR : NatOne (laws := laws) T mat A (idsE (S := S) r) := natOne_idsE r
  refine unitL_tensor_congr hA hT ρ _ _ _ _ ℓ _ hc hs ?_ ?_ ?_
  · rw [nL.unitL_eq_one hA hT _ _ hc.1]
    exact (unitL_id_one hA _ _).symm
  · refine unitL_tensor_congr hA hT ρ _ _ _ _ ℓ.2.2 _ hc.2.1 hs.2.1 rfl ?_ ?_
    · rw [nR.unitL_eq_one hA hT _ _ hc.2.1.2.1]
      exact (unitL_id_one hA _ _).symm
    · rw [nR.top_eq_one hA _ _ hc.2.1.2.1]
      rfl
  · change ℓ.2.2.1 = Expr.top ed ℓ.2.2.2.1
    rw [hc.2.1.2.2, nR.top_eq_one hA _ _ hc.2.1.2.1, RecordDatum.act_one_right laws hA, mul_one]

theorem wrapYGateOutLab_consistent {ρ : H} {μ : Expr.Labels R.Perms readers 𝐘}
    (hc : 𝐂 ρ 𝐘 μ) : 𝐂 ρ 𝐐 (wrapYGateOutLab T act ρ μ) :=
  (unpackGate_consistent ρ h₁ (List.append_assoc l up r) (.tensor eP cupE) (.tensor chiE (idsE r)) 𝐖 μ hc).1

theorem wrapYInner_consistent {ρ : H} {μ : Expr.Labels R.Perms readers 𝐘}
    (hc : 𝐂 ρ 𝐘 μ) : 𝐂 (leftLift T.σ r ρ) ed (wrapYInner μ) :=
  (unpackGate_consistent ρ h₁ (List.append_assoc l up r) (.tensor eP cupE) (.tensor chiE (idsE r)) 𝐖 μ hc).2.2.1.1

theorem wrapYE_unpack_consistent (hA : TwistLaws R A act) {ρ : H} {μ : Expr.Labels R.Perms readers 𝐘}
    (hc : 𝐂 ρ 𝐘 μ) :
    𝐂 ρ (.comp 𝐐 𝐛) (compLab T act ρ 𝐐 𝐛 (wrapYGateOutLab T act ρ μ) (𝐬 (wrapYInner μ))) :=
  compLab_consistent _ _ _ _ _ (wrapYGateOutLab_consistent hc)
    (T.sandLab_consistent laws hA ρ l r ed _ (wrapYInner_consistent hc))

/-- The lifted value of a wrap is the composite of the gate and the
identity sandwich at the original inner labels. -/
theorem unitL_wrapYE_unpack (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (μ : Expr.Labels R.Perms readers 𝐘) (hc : 𝐂 ρ 𝐘 μ) :
    𝐕 ρ 𝐘 μ =
      𝐕 ρ (.comp 𝐐 𝐛) (compLab T act ρ 𝐐 𝐛 (wrapYGateOutLab T act ρ μ) (𝐬 (wrapYInner μ))) := by
  have h := unpackGate_consistent ρ h₁ (List.append_assoc l up r) (.tensor eP cupE) (.tensor chiE (idsE r)) 𝐖 μ hc
  refine (unitL_unpackGate ρ h₁ (List.append_assoc l up r) (.tensor eP cupE) (.tensor chiE (idsE r)) 𝐖 μ hA hc).trans ?_
  rw [T.unitL_comp hA ρ 𝐐 𝐛 _ (wrapYE_unpack_consistent hA hc), unitL_idsE_sandwich hA hT ρ _ h.2]
  rfl

end SymPlGH.Paper.StepsDiscs

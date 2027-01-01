module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalStateTr
public import SymPlGH.Even.Direct.Typed.TypedWordKeeps

/-!
# The typed transport reads of an indexed transport family keep the selected parts (Section 14.10; Lemma 14.37)

For a family of transport coupons `tIdx x m` of an untyped datum with the words of the transports, the typed image of
the transport read of a current is the transport read of its state (`typedImage_readI`). When the coupon outputs swap
at the letter transports of the states (`hswap`) and the typed transports keep the selected parts away from their new
current (`skipT`), the typed transport reads keep the selected parts (`keepsSelS_typedImage_readI`): the transport keeps them away from the running current, and the bounded read at the new
current reads its position afresh.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Keeps

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (tIdx : Letter → ℕ → Fin C₀.coupons)
  (htw : ∀ x m, C₀.couponWords (tIdx x m) =
    ([canonLetter κ.names x, (canonName κ.names m, false)], [(routeTr κ x m, false), canonLetter κ.names x]))
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)

/-- **The bounded output ports of the letter transports at the states** of the family: their new current. -/
noncomputable def stateBoundedI (k : Fin (TD.datum f conj).signature.coupons) : Option ℕ :=
  open Classical in if ∃ x M, k = stateTpI TD tIdx s hTC f conj cur m₀ x M then some 0 else none

variable {laws : (TD.datum f conj).Laws}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)}
  (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
    (couponOut k g su).letters = (TD.datum f conj).signature.output k)

include htw hcs hct hm₀ hI couponLetters in
/-- **The typed transport reads of the family keep the selected parts**, when the coupon outputs swap at the letter transports of the states (`hswap`) and every typed transport keeps
the selected parts away from its new current, its bounded port (`skipT`). -/
theorem keepsSelS_typedImage_readI (sm : Fin (TD.datum f conj).letters → Bool)
    (counts : CurrentCounts (R := TD.datum f conj) (stateCl TD s cur m₀) (stateTr κ s cur m₀))
    (hswap : ∀ x M g su, couponOut (stateTpI TD tIdx s hTC f conj cur m₀ x M) g su =
      swapSel (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M)) su)
    (skipT : ∀ (x : Letter) (M : ℕ) (ρ : Equiv.Perm V), CouponSwapSkipAt laws
      (TD.tableCoupon f conj (hTC.num (.inl (tIdx x M, ρ))))
      (TD.lo (typedLetter s (canonLetter κ.names (routeTr κ x M, false)) ((s (canonLetter κ.names x))⁻¹ * ρ))) 0)
    (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ (trReadI tIdx htw f conj X N)) :
    KeepsSelS laws sm couponOut (LiftedLetters.typedImage I ρ (trReadI tIdx htw f conj X N) hU) := by
  have keeps : TransportKeepsS couponOut (stateLo TD s) (stateCl TD s cur m₀)
      (stateTpI TD tIdx s hTC f conj cur m₀) := by
    intro x M g s₀ s₁ _ h₁
    have h : s₁.2.val < (TD.datum f conj).readerCount (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M)) :=
      lt_of_lt_of_eq s₁.2.isLt ((congrArg (TD.datum f conj).readerCount h₁).trans (counts x M).symm)
    exact ⟨⟨_, ⟨s₁.2.val, h⟩⟩, (hswap x M g _).trans (by simp [swapSel, h])⟩
  have skip : CouponSelSkip laws couponOut (stateBoundedI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀)) := by
    intro k j hb g su hsu hcn
    unfold stateBoundedI at hb
    split_ifs at hb with hex
    obtain ⟨x, M, rfl⟩ := hex
    cases hb
    rw [hswap x M g su, stateCl_stateTr TD hct hm₀ x M]
    exact skipT x (stateCur cur m₀ M) (stateLift V M) g su hsu hcn
  have hbound : ∀ x M, stateBoundedI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀)
      (stateTpI TD tIdx s hTC f conj cur m₀ x M) = some 0 :=
    fun x M => ite_eq_left ⟨x, M, rfl⟩
  have key := keepsSel_transportReadS (tr := stateTr κ s cur m₀)
    (tin := stateTpI_input TD tIdx htw s hTC f conj hcs hm₀)
    (tout := stateTpI_output TD tIdx htw s hTC f conj hcs hct hm₀) couponLetters keeps skip hbound X (typedName V N ρ)
  have hh := typedImage_readI TD tIdx htw s hTC f conj hcs hct hm₀ I hI X N hN ρ hU
  exact keepsSelS_of_heq (word_routeFoldIn TD s f conj hcs hct (m₀ := m₀) X N hN ρ)
    (word_routeFoldOut TD s f conj hcs hct (m₀ := m₀) X N hN ρ) hh (keepsSelS_of_keepsSel key)

end Keeps

end SymPlGH.Paper.Section14Record

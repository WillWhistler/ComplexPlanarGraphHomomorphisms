module

public import SymPlGH.Even.Direct.Route.RouteIslandForced

/-!
# Transports of currents forced by a law at the currents, and the untwisted coupons of the route

For Lemmas 14.13 and 14.37: the transport of a current through a whole old carrier; with Lemma 14.24: a current has
permutation one, a coupon `f : Y → V` is tested by `d_f = s(V) s(Y)⁻¹`, and the transport
`x M → N x` has `d_f = 1` for currents `M`, `N`.

A transport through an old word `X` of a current `M` reads the letter transports `tp x N` at the running currents
`N = trW tr Y₂ M` of the suffixes `Y₂` of `X`. When these running currents lie in a class `P`, the transport fold and
the transport read are forced by every law that the letter transports through the old letters satisfy at the members
of `P` (`forcedBy_transportFold_cur`, `forcedRBy_transportRead_cur`).

A coupon of the route whose two words consist of letters that do not move the lifts is untwisted
(`routeUntwisted_of_words`); so is the letter transport of a current whose transported current does not move the lifts
either (`routeUntwisted_tp`), and a key of the catalogue all of whose letters do not move the lifts
(`routeUntwisted_idx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The transport folds at a class of currents -/

section Folds

variable {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop}
  {lo : Letter → Fin n} {cl : ℕ → Fin n} {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin S.coupons}
  {tin : ∀ x M, S.input (tp x M) = [lo x, cl M]} {tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x]}
  {Q : Letter → Prop} {P : ℕ → Prop}

/-- **The transport fold through letters of a class is forced by a law at the running currents**
(Lemmas 14.13 and 14.34):
when the running current through every suffix of the word lies in the class `P` and the letter transports
through the letters of the class `Q` satisfy the law at the members of `P`. -/
theorem forcedBy_transportFold_cur (natural : ∀ x, Q x → ∀ M, P M → good (tp x M)) :
    ∀ (X : Word) (M : ℕ), (∀ x ∈ X, Q x) → (∀ Y₁ Y₂, X = Y₁ ++ Y₂ → P (trW tr Y₂ M)) →
      ForcedBy good (transportFold lo cl tr tp tin tout X M)
  | [], _, _, _ => trivial
  | x :: X, M, hX, hP =>
      ⟨⟨trivial, forcedBy_transportFold_cur natural X M (fun y hy => hX y (List.mem_cons_of_mem x hy))
          fun Y₁ Y₂ h => hP (x :: Y₁) Y₂ (by rw [h]; rfl)⟩,
        (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr
          (natural x (hX x List.mem_cons_self) _ (hP [x] X rfl))),
        trivial⟩

/-- **The transport read through letters of a class is forced by a law at the running currents up to its read
layer** (Lemma 14.37). -/
theorem forcedRBy_transportRead_cur (natural : ∀ x, Q x → ∀ M, P M → good (tp x M)) (X : Word) (M : ℕ)
    (hX : ∀ x ∈ X, Q x) (hP : ∀ Y₁ Y₂, X = Y₁ ++ Y₂ → P (trW tr Y₂ M)) :
    ForcedRBy good (transportRead lo cl tr tp tin tout X M) :=
  Or.inl ⟨forcedRBy_of_forcedBy _ (forcedBy_transportFold_cur natural X M hX hP),
    Or.inr (Or.inl ⟨trivial, trivial⟩), trivial⟩

end Folds

/-! ## Untwisted coupons of the route -/

section Untwisted

variable {n : ℕ} {H : Type} [Group H] {σ : Fin n → H}

/-- A word of letters that do not move the lifts has permutation one. -/
theorem wordPerm_eq_one_of {w : List (Fin n)} (hw : ∀ a ∈ w, σ a = 1) : wordPerm σ w = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [wordPerm_cons, ih fun b hb => hw b (List.mem_cons_of_mem a hb), hw a List.mem_cons_self, one_mul]

end Untwisted

section Route

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V}

omit [StarRing L.K] in
/-- **A coupon whose words consist of letters that do not move the lifts is untwisted** (Lemma 14.24: `d_f = 1`). -/
theorem routeUntwisted_of_words (k : Fin (C.datum f conj).signature.coupons)
    (hin : ∀ a ∈ (C.datum f conj).signature.input k, (routeLifted TD f conj s).σ a = 1)
    (hout : ∀ a ∈ (C.datum f conj).signature.output k, (routeLifted TD f conj s).σ a = 1) :
    RouteUntwisted TD C f conj s k := by
  unfold RouteUntwisted
  exact (wordPerm_eq_one_of hin).trans (wordPerm_eq_one_of hout).symm

variable (H : RouteCoupons κ (T := T) C)

/-- **The letter transport of a current is untwisted** (Lemma 14.24: `s(x) s(N) s(x)⁻¹ s(M)⁻¹ = 1` for currents
`M`, `N`) when the current and the transported current do not move the lifts. -/
theorem routeUntwisted_tp {x : Letter} {M : ℕ} (hM : (routeLifted TD f conj s).σ (C.lo (M, false)) = 1)
    (hN : (routeLifted TD f conj s).σ (C.lo (routeTr κ x M, false)) = 1) :
    RouteUntwisted TD C f conj s (H.tp f conj x M) := by
  unfold RouteUntwisted
  rw [H.tp_input f conj, H.tp_output f conj]
  simp only [wordPerm_cons, wordPerm_nil, hM, hN, one_mul, mul_one]

/-- **A key of the catalogue whose letters do not move the lifts is untwisted** (Lemma 14.24). -/
theorem routeUntwisted_idx {key : CouponKey} (h : key ∈ κ.keys (T := T))
    (hin : ∀ a ∈ (κ.words (T := T) key).1, (routeLifted TD f conj s).σ (C.lo a) = 1)
    (hout : ∀ a ∈ (κ.words (T := T) key).2, (routeLifted TD f conj s).σ (C.lo a) = 1) :
    RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx key h)) := by
  refine routeUntwisted_of_words _ ?_ ?_
  · rw [H.idx_input (f := f) (conj := conj) key h]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hin b hb
  · rw [H.idx_output (f := f) (conj := conj) key h]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hout b hb

end Route

end SymPlGH.Record.Direct

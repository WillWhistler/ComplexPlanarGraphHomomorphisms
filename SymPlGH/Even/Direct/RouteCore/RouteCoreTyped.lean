module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreFlows
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripsLift
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# The typed entries of the island cores

Section 14 (the rectangular completion with a prescribed right end; the twist of a node is trivial when
`d_f = s(V) s(Y)⁻¹ = 1`), Lemmas 14.34 and 14.37.

The entries of the island cores are untwisted: every coupon in them has two words with the same permutation of the
lifts. The genuine cups and caps are untwisted by the mate law (`routeUntwisted_cup`, `routeUntwisted_cap`), the passage
of a rail through a letter and the COPY coupons of the rail letters because a rail letter does not move the lifts
(`s A = 1`, `routeUntwisted_rail`, `routeUntwisted_one`, `routeUntwisted_dup`); a read layer has no coupon. So every
expression forced by the law up to its read layers is untwisted (`untwisted_of_forcedRBy`), and so is every entry of
the island cores, the unit and the split of the enlarged COPY, the strip and the leaf, and the closure when its coupon
is untwisted (`coreAt_forcedRBy`, `coreAt_untwisted`).

At every right lift the typed entry of a core coupon is the typed image of its entry over the typed datum
(`routeCoreTyped`, `routeCoreTyped_of_some`); at a leaf it is the typed image of the leaf of the left rail
(`routeCoreTyped_dl`), and it is forced up to its read layers when the coupons of the route are natural at the typed
datum (`routeCoreTyped_forcedR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Untwisted expressions from a law of their coupons -/

section Untwisted

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H}

theorem untwisted_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    Expr.Untwisted σ (castSource h e) ↔ Expr.Untwisted σ e := by
  subst h
  exact Iff.rfl

theorem untwisted_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    Expr.Untwisted σ (castTarget h e) ↔ Expr.Untwisted σ e := by
  subst h
  exact Iff.rfl

/-- A read layer has no coupon: it is untwisted. -/
theorem untwisted_of_isReadLayer :
    ∀ {u v : List (Fin n)} (e : OExpr S u v), Expr.IsReadLayer e → Expr.Untwisted σ e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp _ _, h => h.elim
  | _, _, .tensor f g, h => ⟨untwisted_of_isReadLayer f h.1, untwisted_of_isReadLayer g h.2⟩

variable {good : Fin S.coupons → Prop} (hgood : ∀ k, good k → wordPerm σ (S.input k) = wordPerm σ (S.output k))
include hgood

/-- **An expression forced by a law of untwisted coupons is untwisted.** -/
theorem untwisted_of_forcedBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedBy good e → Expr.Untwisted σ e
  | _, _, .coupon k, h => hgood k h
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ⟨untwisted_of_forcedBy f h.1, untwisted_of_forcedBy g h.2⟩
  | _, _, .tensor f g, h => ⟨untwisted_of_forcedBy f h.1, untwisted_of_forcedBy g h.2⟩

/-- **An expression forced by a law of untwisted coupons up to its read layers is untwisted.** -/
theorem untwisted_of_forcedRBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedRBy good e → Expr.Untwisted σ e
  | _, _, .coupon k, h => hgood k h
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by
      rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩ | ⟨hf, hg⟩
      · exact ⟨untwisted_of_forcedRBy f hf, untwisted_of_forcedRBy g hg⟩
      · exact ⟨untwisted_of_forcedBy hgood f hf, untwisted_of_isReadLayer g hg⟩
      · exact ⟨untwisted_of_isReadLayer f hf, untwisted_of_forcedBy hgood g hg⟩
  | _, _, .tensor f g, h => ⟨untwisted_of_forcedRBy f h.1, untwisted_of_forcedRBy g h.2⟩

end Untwisted

/-! ## The coupons of the island cores are untwisted -/

section Route

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V}

variable (TD C f conj s) in
/-- **An untwisted coupon of the route** (Section 14, `d_f = s(V) s(Y)⁻¹ = 1`): its two words have the same
permutation of the lifts. -/
def RouteUntwisted (k : Fin (C.datum f conj).signature.coupons) : Prop :=
  wordPerm (routeLifted TD f conj s).σ ((C.datum f conj).signature.input k) =
    wordPerm (routeLifted TD f conj s).σ ((C.datum f conj).signature.output k)

omit [StarRing L.K] in
/-- The permutation of the datum letter of a letter of the names is the permutation of the letter. -/
theorem routeLifted_σ_lo {a : Letter} (ha : a.1 ∈ κ.names) : (routeLifted TD f conj s).σ (C.lo a) = s a := by
  change s (untypedLetter (C.lo a)) = s a
  rw [untypedLetter_lo C ha]

omit [StarRing L.K] in
/-- **The genuine cups are untwisted** under the mate law: the permutations of a letter and of its dual cancel. -/
theorem routeUntwisted_cup (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (C.datum f conj).letters) :
    RouteUntwisted TD C f conj s (datumCup (C.datum f conj) b) := by
  have h := routeLifted_σ_mul_dual (TD := TD) (f := f) (conj := conj) mate b
  unfold RouteUntwisted
  rw [datumCup_input, datumCup_output]
  show (1 : Equiv.Perm V) = 1 * (routeLifted TD f conj s).σ (dualAt b) * (routeLifted TD f conj s).σ b
  rw [one_mul, eq_inv_of_mul_eq_one_right h, inv_mul_cancel]

omit [StarRing L.K] in
/-- **The genuine caps are untwisted** under the mate law. -/
theorem routeUntwisted_cap (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (C.datum f conj).letters) :
    RouteUntwisted TD C f conj s (datumCap (C.datum f conj) b) := by
  have h := routeLifted_σ_mul_dual (TD := TD) (f := f) (conj := conj) mate b
  unfold RouteUntwisted
  rw [datumCap_input, datumCap_output]
  show 1 * (routeLifted TD f conj s).σ b * (routeLifted TD f conj s).σ (dualAt b) = (1 : Equiv.Perm V)
  rw [one_mul]
  exact h

/-- **The passage of a rail through a letter is untwisted** when the rail letter does not move the lifts. -/
theorem routeUntwisted_rail {T : ReplayTable L.K} {sh : Bool} {rotIdx : Letter → Fin C.coupons}
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
    (hA : (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1) (z : Letter) :
    RouteUntwisted TD C f conj s (C.tableCoupon f conj (rotIdx z)) := by
  unfold RouteUntwisted
  rw [EvenDatumCore.tableCoupon_input, EvenDatumCore.tableCoupon_output, rotIn, rotOut]
  simp only [wordPerm_cons, wordPerm_nil, one_mul, hA, mul_one]

variable {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (nodup : κ.names.Nodup)

include nodup in
/-- **The unit state of COPY at a rail letter is untwisted** when the rail letters do not move the lifts. -/
theorem routeUntwisted_one (hrail : ∀ x ∈ κ.railLetters, s x = 1) (j : Fin (2 * κ.names.length))
    (hj : RouteCoupons.IsRail (κ := κ) j) :
    RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.oneIdx j hj)) := by
  have hσ : (routeLifted TD f conj s).σ j = 1 := hrail _ hj
  unfold RouteUntwisted
  rw [H.oneIdx_input, H.oneIdx_output nodup]
  show (1 : Equiv.Perm V) = 1 * (routeLifted TD f conj s).σ j
  rw [hσ, one_mul]

include nodup in
/-- **The duplication of COPY at rail letters is untwisted** when the rail letters do not move the lifts. -/
theorem routeUntwisted_dup (hrail : ∀ x ∈ κ.railLetters, s x = 1) (j j' : Fin (2 * κ.names.length))
    (hj : RouteCoupons.IsRail (κ := κ) j) (hj' : RouteCoupons.IsRail (κ := κ) j')
    (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1) :
    RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) := by
  have hσ : (routeLifted TD f conj s).σ j = 1 := hrail _ hj
  have hσ' : (routeLifted TD f conj s).σ j' = 1 := hrail _ hj'
  unfold RouteUntwisted
  rw [H.dupIdx_input nodup, H.dupIdx_output nodup]
  simp only [wordPerm_cons, wordPerm_nil, one_mul, hσ, hσ']

/-! ## The entries of the island cores are forced by a law and untwisted -/

variable {good : Fin (C.datum f conj).signature.coupons → Prop}

/-- **The unit of the enlarged COPY is forced by a law** that the unit states of COPY at the rail letters satisfy. -/
theorem forcedBy_cuEntry
    (hone : ∀ j (hj : RouteCoupons.IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (A : ℕ) (hj : RouteCoupons.IsRailOn (κ := κ) A (C.lo (A, true))) :
    ForcedBy good (H.cuEntry f conj nodup A hj) := by
  refine ⟨trivial, ?_, trivial⟩
  unfold RouteCoupons.legOne
  exact (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr (hone _ hj.1))

/-- **The split of an enlarged leg is forced by a law** that the duplications of COPY at the rail letters and the
genuine cups satisfy. -/
theorem forcedBy_dpEntry
    (hdup : ∀ j j' (hj : RouteCoupons.IsRail (κ := κ) j) (hj' : RouteCoupons.IsRail (κ := κ) j')
      (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (hcup : ∀ b, good (datumCup (C.datum f conj) b)) (A : ℕ) (hj : RouteCoupons.IsRailOn (κ := κ) A (C.lo (A, true))) :
    ForcedBy good (H.dpEntry f conj nodup A hj) := by
  refine ⟨trivial, ⟨?_, trivial, ?_, trivial⟩, trivial⟩
  · unfold RouteCoupons.legDup
    exact (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr (hdup _ _ hj.1 hj.1 rfl))
  · unfold letterCupOf
    exact (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr (hcup _))

variable {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} {lab : IslandShape → ℕ}

/-- **Every entry of the island cores is forced by a law up to its read layers** (Lemmas 14.34 and 14.37) that the
rail coupons, the COPY coupons of the rail letters, the genuine cups and caps and the closure coupons satisfy: the
unit and the split of the enlarged COPY, the strip, the leaf and the closure. -/
theorem coreAt_forcedRBy (hcup : ∀ b, good (datumCup (C.datum f conj) b))
    (hcap : ∀ b, good (datumCap (C.datum f conj) b)) (hrot : ∀ sh z, good (C.tableCoupon f conj (rotIdx sh z)))
    (hone : ∀ j (hj : RouteCoupons.IsRail (κ := κ) j), good (C.tableCoupon f conj (H.oneIdx j hj)))
    (hdup : ∀ j j' (hj : RouteCoupons.IsRail (κ := κ) j) (hj' : RouteCoupons.IsRail (κ := κ) j')
      (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1),
      good (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)))
    (hcl : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      good (C.tableCoupon f conj (H.idx _ h))) :
    ∀ (k : CoreKind) (us vs : Word) (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)),
      H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k us vs = some e → ForcedRBy good e := by
  intro k us vs e he
  cases k with
  | cl sh ch =>
      simp only [RouteCoupons.coreAt] at he
      unfold RouteCoupons.clAtOf at he
      split_ifs at he with h
      cases he
      exact (forcedRBy_castTarget _ _).mpr ((forcedRBy_castSource _ _).mpr (hcl sh ch us vs h.1))
  | cu sh =>
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h hj
      cases he
      rw [forcedRBy_castSource, forcedRBy_castTarget]
      exact forcedRBy_of_forcedBy _ (forcedBy_cuEntry H nodup hone _ hj)
  | dp sh =>
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h hj
      cases he
      rw [forcedRBy_castSource, forcedRBy_castTarget]
      exact forcedRBy_of_forcedBy _ (forcedBy_dpEntry H nodup hdup hcup _ hj)
  | sl sh =>
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
      rw [forcedRBy_castSource, forcedRBy_castTarget]
      exact slAtOf_forcedRBy hcup hcap hrot sh _ e' he'
  | dl sh =>
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
      rw [forcedRBy_castSource]
      exact dlAtOf_forcedRBy hcup hcap hrot sh _ e' he'

/-- **Every entry of the island cores is untwisted** (Section 14): under the mate law, when the rail letters do not
move the lifts and the closure coupons are untwisted. -/
theorem coreAt_untwisted (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hrail : ∀ x ∈ κ.railLetters, s x = 1)
    (hA : ∀ sh, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1)
    (clU : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx _ h))) :
    ∀ (k : CoreKind) (us vs : Word) (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)),
      H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k us vs = some e →
      Expr.Untwisted (routeLifted TD f conj s).σ e := fun k us vs e he =>
  untwisted_of_forcedRBy (good := RouteUntwisted TD C f conj s) (fun _ h => h) e
    (coreAt_forcedRBy H nodup (routeUntwisted_cup mate) (routeUntwisted_cap mate)
      (fun sh z => routeUntwisted_rail (rotIn sh) (rotOut sh) (hA sh) z) (routeUntwisted_one H nodup hrail)
      (routeUntwisted_dup H nodup hrail) clU k us vs e he)

/-! ## The typed entries -/

variable (rotIdx rotIn rotOut line ℓ₀ lab) (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hrail : ∀ x ∈ κ.railLetters, s x = 1)
  (hA : ∀ sh, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1)
  (clU : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
    RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx _ h)))

/-- **The typed entry of an island core coupon at a right lift** (Section 14): the typed image over the typed datum
of the entry of the coupon, which is untwisted. -/
def routeCoreTyped (ρ : Equiv.Perm V) (k : CoreKind) (us vs : Word) :
    Option (OExpr (TD.datum f conj).signature
      ((routeLifted TD f conj s).word (us.map C.lo) (leftLift (routeLifted TD f conj s).σ (us.map C.lo) ρ))
      ((routeLifted TD f conj s).word (vs.map C.lo) (leftLift (routeLifted TD f conj s).σ (vs.map C.lo) ρ))) :=
  match h : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k us vs with
  | none => none
  | some e => some (LiftedLetters.typedImage I ρ e (coreAt_untwisted H nodup mate hrail hA clU k us vs e h))

variable {rotIdx rotIn rotOut line ℓ₀ lab I mate hrail hA clU}

/-- The typed entry of a core coupon with an entry is the typed image of the entry. -/
theorem routeCoreTyped_of_some {ρ : Equiv.Perm V} {k : CoreKind} {us vs : Word}
    {e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k us vs = some e) :
    routeCoreTyped H nodup rotIdx rotIn rotOut line ℓ₀ lab I mate hrail hA clU ρ k us vs =
      some (LiftedLetters.typedImage I ρ e (coreAt_untwisted H nodup mate hrail hA clU k us vs e he)) := by
  unfold routeCoreTyped
  split
  · rename_i h
    rw [h] at he
    cases he
  · rename_i e' h
    rw [h] at he
    cases he
    rfl

/-- **The typed entry of a leaf** (Lemma 14.37): at a leaf of the island cores the typed entry is the typed image of
the leaf of the left rail of its shore with read cups and caps, retyped along its input word. -/
theorem routeCoreTyped_dl {ρ : Equiv.Perm V} {sh : Bool} {us vs : Word}
    {e' : OExpr (TD.datum f conj).signature
      ((routeLifted TD f conj s).word (us.map C.lo) (leftLift (routeLifted TD f conj s).σ (us.map C.lo) ρ))
      ((routeLifted TD f conj s).word (vs.map C.lo) (leftLift (routeLifted TD f conj s).σ (vs.map C.lo) ρ))}
    (h : routeCoreTyped H nodup rotIdx rotIn rotOut line ℓ₀ lab I mate hrail hA clU ρ (.dl sh) us vs = some e') :
    ∃ (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
      (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) (.dl sh) us vs = some e)
      (hu : [loD C f conj (T.L.strand sh, true)] ++ (vs.map (loD C f conj) ++ [loD C f conj (T.L.strand sh, false)]) =
        us.map (loD C f conj)),
      e = castSource hu (leafFold (loD C f conj) (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
        (cupLR C f conj) (capLR C f conj) (capL C f conj (T.L.strand sh, false)) vs) ∧
      e' = LiftedLetters.typedImage I ρ e (coreAt_untwisted H nodup mate hrail hA clU (.dl sh) us vs e he) := by
  unfold routeCoreTyped at h
  split at h
  · cases h
  · rename_i e h₁
    cases h
    have h₂ := h₁
    simp only [RouteCoupons.coreAt] at h₂
    split_ifs at h₂ with hh
    obtain ⟨e₀, he₀, he⟩ := Option.map_eq_some_iff.mp h₂
    obtain ⟨-, rfl⟩ := dlAtOf_eq he₀
    refine ⟨e, h₁, by rw [hh]; simp, ?_, rfl⟩
    rw [← he]
    exact castSource_castSource' _ _ _

end Route

end SymPlGH.Record.Direct

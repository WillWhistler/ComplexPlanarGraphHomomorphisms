module

public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Typed.TypedWordNodes
public import SymPlGH.Even.Direct.Route.RouteTable
public import SymPlGH.Even.Direct.Route.RouteMemoHandle

/-!
# The typed table of the route

Lemma 14.24 (the typed images of the untwisted entries at the typed datum), (Lemma 14.34) at
the typed datum (Section 12).

The table of the route at the typed datum reads, at the typed words of an entry at a right lift, the typed image of
the entry (`routeTypedTable`). A typed word of the route determines the datum word of its word, and its lift when it is
not empty (`typedWordAt_route_inj`). So when the entries at words of equal datum words agree and the entries on the
empty words are identities, the typed table reads one typed image at every typed word: the typed image of every entry
the table keeps, at every right lift (`routeTypedTable_typed`, in the form of `expandVars_typedCExpr`).

The transports agree at words of equal datum words: the transport fold through a word reads only the coupons of its
letters at the running currents, and the letter transports of letters and currents of equal datum letters are one
coupon (`sigma_transportRead_congr`; at the route, `RouteCoupons.sigma_trRead_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation}

/-! ## The typed words of the route -/

section Words

variable (C : EvenDatumCore K' e names dimOf) (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V)

/-- The datum letters of a typed word of the route are the typed word of its datum letters. -/
theorem map_typedWordAt_route (w : Word) (l : Equiv.Perm V) :
    (typedWordAt (routeLifted TD f conj s) C.lo (routeTypedLetter names s) w l).map TD.lo =
      (routeLifted TD f conj s).word (w.map C.lo) l :=
  map_typedWordAt (routeLifted TD f conj s) C.lo (routeTypedLetter names s) TD.lo (lo_routeTypedLetter TD f conj s C)
    w l

variable {C} in
/-- **A typed letter of the route determines the datum letter of its letter and its lift.** -/
theorem routeTypedLetter_inj {x x' : Letter} {l l' : Equiv.Perm V}
    (h : routeTypedLetter names s x l = routeTypedLetter names s x' l') : C.lo x = C.lo x' ∧ l = l' := by
  unfold routeTypedLetter typedLetter at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨hn, hl⟩ := typedName_injective V h₁
  have hc : canonLetter names x = canonLetter names x' := Prod.ext hn h₂
  refine ⟨by rw [← C.lo_canonLetter x, ← C.lo_canonLetter x', hc], ?_⟩
  rw [hc] at hl
  split_ifs at hl
  · exact mul_left_cancel hl
  · exact hl

variable {C} in
/-- **A typed word of the route determines the datum word of its word**, and its lift when it is not empty. -/
theorem typedWordAt_route_inj : ∀ (w w' : Word) (l l' : Equiv.Perm V),
    typedWordAt (routeLifted TD f conj s) C.lo (routeTypedLetter names s) w l =
      typedWordAt (routeLifted TD f conj s) C.lo (routeTypedLetter names s) w' l' →
    w.map C.lo = w'.map C.lo ∧ (w ≠ [] → l = l')
  | [], [], _, _, _ => ⟨rfl, fun h => absurd rfl h⟩
  | [], _ :: _, _, _, h => by simp [typedWordAt] at h
  | _ :: _, [], _, _, h => by simp [typedWordAt] at h
  | x :: w, x' :: w', l, l', h => by
      rw [typedWordAt_cons, typedWordAt_cons, List.cons.injEq] at h
      obtain ⟨hx, hl⟩ := routeTypedLetter_inj (C := C) s h.1
      rw [hx, hl] at h
      refine ⟨by rw [List.map_cons, List.map_cons, hx, (typedWordAt_route_inj w w' _ _ h.2).1], fun _ => hl⟩

/-- **The typed word of a word at a right lift**: its typed word from the left lift of its datum word. -/
def routeTypedWord (w : Word) (ρ : Equiv.Perm V) : Word :=
  typedWordAt (routeLifted TD f conj s) C.lo (routeTypedLetter names s) w
    (leftLift (routeLifted TD f conj s).σ (w.map C.lo) ρ)

variable {C TD f conj s} in
/-- **The typed words of a word at two right lifts determine its datum word**, and the right lift when the word is not
empty. -/
theorem routeTypedWord_inj {w w' : Word} {ρ ρ' : Equiv.Perm V}
    (h : routeTypedWord C TD f conj s w ρ = routeTypedWord C TD f conj s w' ρ') :
    w.map C.lo = w'.map C.lo ∧ (w ≠ [] → ρ = ρ') := by
  obtain ⟨hw, hl⟩ := typedWordAt_route_inj TD f conj s w w' _ _ h
  refine ⟨hw, fun hne => ?_⟩
  have := hl hne
  rw [leftLift, leftLift, hw] at this
  exact mul_left_cancel this

end Words

/-! ## The typed table -/

section Table

variable (C : EvenDatumCore K' e names dimOf) (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (f : ℂ → L.K) (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e')
  (keep : ℕ → Word → Word → Prop)

/-- **A typed entry of the table**: a kept entry at a right lift whose typed words are the given words. -/
def TypedEntryAt (l : ℕ) (u' v' : Word) (x : Word × Word × Equiv.Perm V) : Prop :=
  ∃ e', table l x.1 x.2.1 = some e' ∧ keep l x.1 x.2.1 ∧ routeTypedWord C TD f conj s x.1 x.2.2 = u' ∧
    routeTypedWord C TD f conj s x.2.1 x.2.2 = v'

/-- The typed image of an entry at a right lift, on the typed words of its words. -/
def typedEntry {us vs : Word} (ρ : Equiv.Perm V) (e' : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
    (h : Expr.Untwisted (routeLifted TD f conj s).σ e') :
    OExpr (TD.datum f conj).signature ((routeTypedWord C TD f conj s us ρ).map TD.lo)
      ((routeTypedWord C TD f conj s vs ρ).map TD.lo) :=
  castSource (map_typedWordAt_route C TD f conj s us _).symm
    (castTarget (map_typedWordAt_route C TD f conj s vs _).symm (LiftedLetters.typedImage I ρ e' h))

open Classical in
/-- **The typed table of the route** (Lemmas 14.24 and 14.34 at the typed datum): at the typed words of a kept entry
at a right lift, the typed image of the entry; `none` at other words. -/
def routeTypedTable (l : ℕ) (u' v' : Word) :
    Option (OExpr (TD.datum f conj).signature (u'.map TD.lo) (v'.map TD.lo)) :=
  if h : ∃ x, TypedEntryAt C TD f conj s table keep l u' v' x then
    some (castSource (congrArg (List.map TD.lo) h.choose_spec.choose_spec.2.2.1)
      (castTarget (congrArg (List.map TD.lo) h.choose_spec.choose_spec.2.2.2)
        (typedEntry C TD f conj s I h.choose.2.2 h.choose_spec.choose (hU _ _ _ _ h.choose_spec.choose_spec.1))))
  else none

variable {C TD f conj s I table hU keep}

/-- The typed image of an entry at a right lift, with its words. -/
theorem sigma_typedEntry {us vs : Word} (ρ : Equiv.Perm V)
    (e' : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
    (h : Expr.Untwisted (routeLifted TD f conj s).σ e') :
    (⟨_, _, typedEntry C TD f conj s I ρ e' h⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e' h⟩ :=
  (sigma_castSource _ _).trans (sigma_castTarget _ _)

/-- **The typed table reads the typed image of every kept entry at every right lift** (Lemma 13.25), when the
entries at words of equal datum words agree and the entries on the empty words are identities: the form of the
typed tables in `expandVars_typedCExpr`. -/
theorem routeTypedTable_typed
    (datumWords : ∀ l us vs us₂ vs₂ e₁ e₂, table l us vs = some e₁ → table l us₂ vs₂ = some e₂ →
      us.map C.lo = us₂.map C.lo → vs.map C.lo = vs₂.map C.lo →
        (⟨_, _, e₁⟩ : Σ u v, OExpr (C.datum f conj).signature u v) = ⟨_, _, e₂⟩)
    (closed : ∀ l e', table l [] [] = some e' → e' = SymPlGH.Evaluation.Odd.Record.Expr.id [])
    (ρ : Equiv.Perm V) (l : ℕ) (us vs : Word) (e' : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
    (he : table l us vs = some e') (hk : keep l us vs) (hU' : Expr.Untwisted (routeLifted TD f conj s).σ e') :
    (routeTypedTable C TD f conj s I table hU keep l
        (typedWordAt (routeLifted TD f conj s) C.lo (routeTypedLetter names s) us
          (leftLift (routeLifted TD f conj s).σ (us.map C.lo) ρ))
        (typedWordAt (routeLifted TD f conj s) C.lo (routeTypedLetter names s) vs
          (leftLift (routeLifted TD f conj s).σ (vs.map C.lo) ρ))).map
      (fun e'' => ((⟨_, _, e''⟩ : Σ u v, OExpr (TD.datum f conj).signature u v), ([] : List ℕ))) =
      some (⟨_, _, LiftedLetters.typedImage I ρ e' hU'⟩, []) := by
  have hex : ∃ x, TypedEntryAt C TD f conj s table keep l (routeTypedWord C TD f conj s us ρ)
      (routeTypedWord C TD f conj s vs ρ) x := ⟨(us, vs, ρ), e', he, hk, rfl, rfl⟩
  change (routeTypedTable C TD f conj s I table hU keep l (routeTypedWord C TD f conj s us ρ)
    (routeTypedWord C TD f conj s vs ρ)).map _ = _
  rw [routeTypedTable, dite_eq_left hex]
  refine congrArg some (Prod.ext ?_ rfl)
  have key : ∀ (x : Word × Word × Equiv.Perm V) (hx : TypedEntryAt C TD f conj s table keep l
      (routeTypedWord C TD f conj s us ρ) (routeTypedWord C TD f conj s vs ρ) x),
      (⟨_, _, castSource (congrArg (List.map TD.lo) hx.choose_spec.2.2.1)
        (castTarget (congrArg (List.map TD.lo) hx.choose_spec.2.2.2)
          (typedEntry C TD f conj s I x.2.2 hx.choose (hU _ _ _ _ hx.choose_spec.1)))⟩ :
          Σ u v, OExpr (TD.datum f conj).signature u v) = ⟨_, _, LiftedLetters.typedImage I ρ e' hU'⟩ := by
    rintro ⟨us₀, vs₀, ρ₀⟩ hx
    suffices H₀ : ∀ (e₀ : OExpr (C.datum f conj).signature (us₀.map C.lo) (vs₀.map C.lo))
        (P : Expr.Untwisted (routeLifted TD f conj s).σ e₀), table l us₀ vs₀ = some e₀ →
        (⟨_, _, LiftedLetters.typedImage I ρ₀ e₀ P⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
          ⟨_, _, LiftedLetters.typedImage I ρ e' hU'⟩ from
      (sigma_castSource _ _).trans ((sigma_castTarget _ _).trans ((sigma_typedEntry _ _ _).trans
        (H₀ _ _ hx.choose_spec.1)))
    intro e₀ P he₀
    have hw₁ : routeTypedWord C TD f conj s us₀ ρ₀ = routeTypedWord C TD f conj s us ρ := hx.choose_spec.2.2.1
    have hw₂ : routeTypedWord C TD f conj s vs₀ ρ₀ = routeTypedWord C TD f conj s vs ρ := hx.choose_spec.2.2.2
    obtain ⟨hus, hρu⟩ := routeTypedWord_inj hw₁
    obtain ⟨hvs, hρv⟩ := routeTypedWord_inj hw₂
    by_cases hne : us₀ = [] ∧ vs₀ = []
    · obtain ⟨rfl, rfl⟩ := hne
      obtain rfl : us = [] := List.map_eq_nil_iff.mp hus.symm
      obtain rfl : vs = [] := List.map_eq_nil_iff.mp hvs.symm
      obtain rfl := closed l e₀ he₀
      obtain rfl := closed l e' he
      rfl
    · have hρ : ρ₀ = ρ := by
        by_cases hu : us₀ = []
        · exact hρv fun hv => hne ⟨hu, hv⟩
        · exact hρu hu
      subst hρ
      exact sigma_typedImage_congr I _ (datumWords l us₀ vs₀ us vs e₀ e' he₀ he hus hvs) P hU'
  exact key hex.choose hex.choose_spec

end Table

/-! ## The transports at words of equal datum words -/

section Transports

variable {n : ℕ} {S : CouponSignature n} {lo : Letter → Fin n} {cl : ℕ → Fin n} {tr : Letter → ℕ → ℕ}

/-- The running currents through words of equal datum words from currents of equal datum letters have equal datum
letters, when the new currents of letters and currents of equal datum letters do. -/
theorem cl_trW_congr (hcl : ∀ x x' N N', lo x = lo x' → cl N = cl N' → cl (tr x N) = cl (tr x' N')) :
    ∀ (X X' : Word) (M M' : ℕ), X.map lo = X'.map lo → cl M = cl M' → cl (trW tr X M) = cl (trW tr X' M')
  | [], [], _, _, _, hM => hM
  | [], _ :: _, _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h, _ => absurd h (by simp)
  | x :: X, x' :: X', M, M', h, hM => by
      simp only [List.map_cons, List.cons.injEq] at h
      exact hcl x x' _ _ h.1 (cl_trW_congr hcl X X' M M' h.2 hM)

variable {tp : Letter → ℕ → Fin S.coupons}

/-- The new currents of two letter transports of one coupon have one datum letter. -/
theorem cl_tr_of_tp (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x]) {x x' : Letter} {N N' : ℕ}
    (h : tp x N = tp x' N') : cl (tr x N) = cl (tr x' N') :=
  (List.cons.inj ((tout x N).symm.trans ((congrArg S.output h).trans (tout x' N')))).1

variable (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])

/-- A letter transport is its coupon, with its words. -/
theorem sigma_transportLeaf (x : Letter) (M : ℕ) :
    (⟨_, _, transportLeaf lo cl tr tp tin tout x M⟩ : Σ u v, OExpr S u v) =
      ⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)⟩ :=
  (sigma_castTarget (tout x M) (castSource (tin x M) (SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)))).trans
    (sigma_castSource (tin x M) _)

/-- **The transport folds through words of equal datum words from currents of equal datum letters agree**, with their
words, when the letter transports of letters and currents of equal datum letters are one coupon. -/
theorem sigma_transportFold_congr (htp : ∀ x x' N N', lo x = lo x' → cl N = cl N' → tp x N = tp x' N') :
    ∀ (X X' : Word) (M M' : ℕ), X.map lo = X'.map lo → cl M = cl M' →
      (⟨_, _, transportFold lo cl tr tp tin tout X M⟩ : Σ u v, OExpr S u v) =
        ⟨_, _, transportFold lo cl tr tp tin tout X' M'⟩
  | [], [], M, M', _, hM => by
      show (⟨[cl M], [cl M], SymPlGH.Evaluation.Odd.Record.Expr.id [cl M]⟩ : Σ u v, OExpr S u v) =
        ⟨[cl M'], [cl M'], SymPlGH.Evaluation.Odd.Record.Expr.id [cl M']⟩
      rw [hM]
  | [], _ :: _, _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h, _ => absurd h (by simp)
  | x :: X, x' :: X', M, M', h, hM => by
      simp only [List.map_cons, List.cons.injEq] at h
      have hN : cl (trW tr X M) = cl (trW tr X' M') :=
        cl_trW_congr (fun y y' N N' hy hN => cl_tr_of_tp tout (htp y y' N N' hy hN)) X X' M M' h.2 hM
      have hleaf : (⟨_, _, transportLeaf lo cl tr tp tin tout x (trW tr X M)⟩ : Σ u v, OExpr S u v) =
          ⟨_, _, transportLeaf lo cl tr tp tin tout x' (trW tr X' M')⟩ := by
        rw [sigma_transportLeaf tin tout, sigma_transportLeaf tin tout, htp x x' _ _ h.1 hN]
      exact sigma_comp (sigma_tensor (sigma_id (congrArg (fun c => [c]) h.1))
          (sigma_transportFold_congr htp X X' M M' h.2 hM))
        (sigma_tensor hleaf (sigma_id h.2))

/-- The bounded reads of one letter agree. -/
theorem sigma_boundedRead {a a' : Fin n} (h : a = a') :
    (⟨[a], [a], boundedRead (S := S) a⟩ : Σ u v, OExpr S u v) = ⟨[a'], [a'], boundedRead (S := S) a'⟩ := by
  subst h
  rfl

/-- **The transport reads through words of equal datum words from currents of equal datum letters agree**, with their
words, when the letter transports of letters and currents of equal datum letters are one coupon. -/
theorem sigma_transportRead_congr (htp : ∀ x x' N N', lo x = lo x' → cl N = cl N' → tp x N = tp x' N')
    {X X' : Word} {M M' : ℕ} (hX : X.map lo = X'.map lo) (hM : cl M = cl M') :
    (⟨_, _, transportRead lo cl tr tp tin tout X M⟩ : Σ u v, OExpr S u v) =
      ⟨_, _, transportRead lo cl tr tp tin tout X' M'⟩ :=
  sigma_comp (sigma_transportFold_congr tin tout htp X X' M M' hX hM)
    (sigma_tensor (sigma_boundedRead (cl_trW_congr (fun y y' N N' hy hN => cl_tr_of_tp tout (htp y y' N N' hy hN))
      X X' M M' hX hM)) (sigma_id hX))

end Transports

section RouteTransports

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The letter transports of the route at letters and currents of equal datum letters are one coupon**: the coupon
of their canonical letter and name. -/
theorem RouteCoupons.tp_congr {x x' : Letter} {N N' : ℕ} (hx : C.lo x = C.lo x')
    (hN : C.lo (N, false) = C.lo (N', false)) : H.tp f conj x N = H.tp f conj x' N' := by
  have h₁ : canonLetter κ.names x = canonLetter κ.names x' := by
    rw [← untypedLetter_lo_canon C x, ← untypedLetter_lo_canon C x', hx]
  have h₂ : canonName κ.names N = canonName κ.names N' :=
    congrArg Prod.fst ((untypedLetter_lo_canon C (N, false)).symm.trans
      ((congrArg untypedLetter hN).trans (untypedLetter_lo_canon C (N', false))))
  rw [H.tp_canon f conj x N, H.tp_canon f conj x' N', h₁, h₂]

/-- **The transport reads of the route at words of equal datum words agree**, with their words (the transport entries
of the route are determined by their datum words). -/
theorem RouteCoupons.sigma_trRead_congr {X X' : Word} {M M' : ℕ}
    (h : (X ++ [(M, false)]).map C.lo = (X' ++ [(M', false)]).map C.lo) :
    (⟨_, _, H.trRead f conj X M⟩ : Σ u v, OExpr (C.datum f conj).signature u v) = ⟨_, _, H.trRead f conj X' M'⟩ := by
  rw [List.map_append, List.map_append] at h
  obtain ⟨hX, hM⟩ := List.append_inj' h rfl
  exact sigma_transportRead_congr (H.tp_input f conj) (H.tp_output f conj)
    (fun _ _ _ _ hx hN => H.tp_congr f conj hx hN) hX (List.cons.inj hM).1

end RouteTransports

end SymPlGH.Record.Direct

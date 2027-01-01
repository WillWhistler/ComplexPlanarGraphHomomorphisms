module

public import SymPlGH.Even.Direct.Route.RouteRailSel
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# The output selected words and the carrying coupons of the typed datum

Lemmas 14.34 and 14.37;
Lemma 14.24 (the coupons of the typed datum are the untyped coupons at every right lift and the
retypings).

The coupons of the typed datum output their selected words by the kind of their words (`typedCouponOut`,
`kindOutSel`):

* a passage `[a, b] → [c, a]` whose new letter has as many slots as the old one (the passage of a rail through a letter,
  the transport of a letter) outputs `swapSel c`: the passed letter keeps its slot and the new letter takes the slot of
  the old one, as the reader of the letter passes the gate and the current moves to the new current
  (Lemma 14.34);
* a retyping `[x] → [c]` keeps the slot of its letter;
* every other coupon outputs the first slots of its output word (`firstSlotSel`).

So every coupon outputs its output letters (`typedCouponOut_letters`). The typed copies of a letter have as many slots
at every lift (`readerCount_typedLetter`), so a typed passage of a rail through a letter outputs `swapSel` of the typed
output rail (`typedCouponOut_railSwap`) and the letter keeps its position (`typedCouponOut_railPass`).

The coupons carrying positions (`typedCarries`, `typedCarries_table`) are the typed passages of the dual rails, the
typed COPY coupons of the rail letters, the genuine cups of the rail letters and the genuine caps. The typed
occurrences carry none; nor do the typed letter transports, whose current ends are separate bounded
ends (Lemmas 14.24, 14.34 and 14.37: independent selections at `M` and `N`), the typed passages of
the rails from the left and the
retypings, which no entry of the typed table contains, and the genuine cups of the letters that are not rail letters;
in particular the genuine cups of the line letters of a leaf are occurrences (`typedCarries_routeCupAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Output selected words by kind -/

section Selections

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hpos : ∀ a, 0 < R.readerCount a)

/-- **The first slots of a word**: every letter at its first slot. -/
def firstSlotSel : List (Fin R.letters) → SelWord R
  | [] => []
  | a :: w => ⟨a, ⟨0, hpos a⟩⟩ :: firstSlotSel w

/-- The letters of the first-slot selection are the word. -/
theorem letters_firstSlotSel : ∀ w : List (Fin R.letters), (firstSlotSel R hpos w).letters = w
  | [] => rfl
  | a :: w => by
      change a :: (firstSlotSel R hpos w).letters = a :: w
      rw [letters_firstSlotSel w]

/-- **The output selected word of a coupon by the kind of its words** (Lemma 14.34): a passage `[a, b] → [c, a]`
whose new letter has as many slots as the old one outputs `swapSel c`, a retyping `[x] → [c]` keeps the slot of its
letter where it fits, any other coupon outputs the first slots of its output word. -/
def kindOutSel : List (Fin R.letters) → List (Fin R.letters) → SelWord R → SelWord R
  | [a, b], [c, a'], su =>
      if a' = a ∧ R.readerCount c = R.readerCount b then swapSel c su else firstSlotSel R hpos [c, a']
  | [_], [c], [s₀] => if h : s₀.2.val < R.readerCount c then [⟨c, ⟨s₀.2.val, h⟩⟩] else firstSlotSel R hpos [c]
  | _, v, _ => firstSlotSel R hpos v

/-- A selected word with one letter is a single. -/
theorem eq_single_of_letters {su : SelWord R} {a : Fin R.letters} (h : su.letters = [a]) :
    ∃ s₀, su = [s₀] ∧ s₀.1 = a := by
  match su, h with
  | [s₀], h =>
      simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      exact ⟨s₀, rfl, h⟩

/-- **Every coupon outputs its output letters** by kind. -/
theorem letters_kindOutSel : ∀ (u v : List (Fin R.letters)) (su : SelWord R), su.letters = u →
    (kindOutSel R hpos u v su).letters = v
  | [a, b], [c, a'], su, hsu => by
      change SelWord.letters (if a' = a ∧ R.readerCount c = R.readerCount b then swapSel c su
        else firstSlotSel R hpos [c, a']) = _
      split_ifs with h
      · rw [swapSel_letters h.2 su hsu, h.1]
      · exact letters_firstSlotSel R hpos _
  | [x], [c], su, hsu => by
      obtain ⟨s₀, rfl, -⟩ := eq_single_of_letters R hsu
      change SelWord.letters
        (if h : s₀.2.val < R.readerCount c then [⟨c, ⟨s₀.2.val, h⟩⟩] else firstSlotSel R hpos [c]) = _
      split_ifs
      · rfl
      · exact letters_firstSlotSel R hpos _
  | [], v, _, _ => letters_firstSlotSel R hpos v
  | [_], [], _, _ => letters_firstSlotSel R hpos _
  | [_], _ :: _ :: _, _, _ => letters_firstSlotSel R hpos _
  | [_, _], [], _, _ => letters_firstSlotSel R hpos _
  | [_, _], [_], _, _ => letters_firstSlotSel R hpos _
  | [_, _], _ :: _ :: _ :: _, _, _ => letters_firstSlotSel R hpos _
  | _ :: _ :: _ :: _, v, _, _ => letters_firstSlotSel R hpos v

/-- **A passage outputs `swapSel`** (Lemma 14.34): a passage `[a, b] → [c, a]` whose new letter has as many slots as
the old one outputs `swapSel c`. -/
theorem kindOutSel_pass {a b c : Fin R.letters} (hcount : R.readerCount c = R.readerCount b) (su : SelWord R) :
    kindOutSel R hpos [a, b] [c, a] su = swapSel c su := by
  change (if a = a ∧ R.readerCount c = R.readerCount b then swapSel c su else firstSlotSel R hpos [c, a]) = _
  rw [ite_eq_left ⟨rfl, hcount⟩]

end Selections

/-! ## The table side of the typed datum -/

section Typed

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (s : Letter → Equiv.Perm V)

/-- **The output selected words of the coupons of the typed datum**, by kind (`kindOutSel`). -/
def typedCouponOut (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) (k : Fin (TD.datum f conj).signature.coupons)
    (_g : (TD.datum f conj).Perms) (su : SelWord (TD.datum f conj)) : SelWord (TD.datum f conj) :=
  kindOutSel (TD.datum f conj) hpos ((TD.datum f conj).signature.input k) ((TD.datum f conj).signature.output k) su

omit [StarRing L.K] in
/-- **The coupons of the typed datum output their output letters.** -/
theorem typedCouponOut_letters (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) :
    ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (typedCouponOut TD f conj hpos k g su).letters = (TD.datum f conj).signature.output k :=
  fun _ _ su hsu => letters_kindOutSel _ hpos _ _ su hsu

omit [StarRing L.K] in
/-- **The typed copies of a letter have as many slots at every lift** (Lemma 13.23): the reader
count of a typed letter is
that of its lifted letter. -/
theorem readerCount_typedLetter (readers : Fin (2 * κ.names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    {x : Letter} (hx : x.1 ∈ κ.names) (l : Equiv.Perm V) :
    (TD.datum f conj).readerCount (TD.lo (typedLetter s x l)) = readers (C.lo x) := by
  rw [← hreaders l (C.lo x)]
  change _ = (TD.datum f conj).readerCount (TD.lo (typedLetter s (untypedLetter (C.lo x)) l))
  rw [untypedLetter_lo C hx]

variable {C s}

/-- **A typed passage of a rail through a letter outputs `swapSel` of the typed output rail** (Lemmas 14.34 and 14.37):
the typed copies of the rail letter have as many slots at all lifts. -/
theorem typedCouponOut_railSwap (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {T : ReplayTable L.K}
    (hTC : TypedCouponsOf TD s C) {rotIdx : Bool → Letter → Fin C.coupons}
    (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
    (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
    (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
    (readers : Fin (2 * κ.names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a) :
    ∀ sh z (ρ : Equiv.Perm V) g (su : SelWord (TD.datum f conj)),
      typedCouponOut TD f conj hpos (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) g su =
        swapSel (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))) su := by
  intro sh z ρ g su
  unfold typedCouponOut
  rw [railSwap_input (f := f) (conj := conj) hTC (hA sh) (hrail sh) (rotIn sh) (rotOut sh) z ρ,
    railSwap_output (f := f) (conj := conj) hTC (hA sh) (hrail sh) (rotIn sh) (rotOut sh) z ρ]
  exact kindOutSel_pass _ hpos
    ((readerCount_typedLetter TD C f conj s readers hreaders (x := (T.L.strand sh, true)) (hA sh) _).trans
      (readerCount_typedLetter TD C f conj s readers hreaders (x := (T.L.strand sh, true)) (hA sh) ρ).symm) su

/-- **At a typed passage of a rail through a letter the letter keeps its position** (Lemmas 14.34 and 14.37): the typed
coupon of the passage, at a consistent label, outputs the passed letter at the position of its input. -/
theorem typedCouponOut_railPass (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {T : ReplayTable L.K}
    (hTC : TypedCouponsOf TD s C) {rotIdx : Bool → Letter → Fin C.coupons}
    (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
    (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
    (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
    (readers : Fin (2 * κ.names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    {laws : (TD.datum f conj).Laws} :
    ∀ sh z (ρ : Equiv.Perm V) g (su : SelWord (TD.datum f conj)),
      su.letters = (TD.datum f conj).signature.input (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ)))) →
      (TD.datum f conj).ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon
        (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))) g →
      (TD.datum f conj).posOf (typedCouponOut TD f conj hpos (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))
        g su) 1 = (TD.datum f conj).posOf su 0 := by
  intro sh z ρ g su hsu _
  rw [typedCouponOut_railSwap TD f conj hpos hTC rotIn rotOut hA hrail readers hreaders sh z ρ g su]
  rw [railSwap_input (f := f) (conj := conj) hTC (hA sh) (hrail sh) (rotIn sh) (rotOut sh) z ρ] at hsu
  exact (posOf_swapSel
    ((readerCount_typedLetter TD C f conj s readers hreaders (x := (T.L.strand sh, true)) (hA sh) _).trans
      (readerCount_typedLetter TD C f conj s readers hreaders (x := (T.L.strand sh, true)) (hA sh) ρ).symm) su hsu).2

/-- **The untyped letter of a letter of the typed datum**: the name of its typed name, in its orientation. -/
def untypedOfTyped (b : Fin (2 * (typedNames V κ.names).length)) : Letter :=
  ((Nat.unpair (untypedLetter b).1).1, (untypedLetter b).2)

omit [StarRing L.K] in
/-- The untyped letter of the typed letter of a letter of the names is the letter. -/
theorem untypedOfTyped_lo {x : Letter} (hx : x.1 ∈ κ.names) (s : Letter → Equiv.Perm V) (l : Equiv.Perm V) :
    untypedOfTyped (V := V) (κ := κ) (TD.lo (typedLetter s x l)) = x := by
  unfold untypedOfTyped
  rw [untypedLetter_lo TD (typedName_mem V hx _)]
  simp [typedLetter]

variable {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C)

/-- **The key of a coupon of the route**: the key of the catalogue at its index. -/
def RouteCoupons.idxKey (k : Fin C.coupons) : CouponKey :=
  (routeCatalogue κ (T := T)).keys[Fin.cast H.coupons.symm k]

/-- The key of the index of a key is the key. -/
theorem RouteCoupons.idxKey_idx (key : CouponKey) (h : key ∈ κ.keys (T := T)) : H.idxKey (H.idx key h) = key := by
  unfold RouteCoupons.idxKey RouteCoupons.idx
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  exact Catalogue.key_index _ key h

/-- An occurrence key: a coupon of the replay table at a label and two words. -/
def CouponKey.IsOcc : CouponKey → Bool
  | .occ _ _ _ => true
  | _ => false

/-- **The keys of the coupons carrying positions at the typed datum** (Lemmas 14.34, 14.36 and 14.37): the passages of
the dual rails and the two COPY coupons of the rail letters. An occurrence, a letter transport (whose two current ends
are separate bounded ends) and a passage of a rail from the left carry none. -/
def CouponKey.IsCarrying : CouponKey → Bool
  | .rot _ _ => true
  | .one _ => true
  | .dup _ _ => true
  | _ => false

variable (hTC : TypedCouponsOf TD s C)

/-- **The typed coupon of a coupon of the typed datum**: the untyped coupon and its right lift, or the retyping. -/
def typedCouponOf (c : Fin TD.coupons) : TypedCoupon V C.coupons κ.names :=
  typedCouponNumbering V C.coupons κ.names (Fin.cast hTC.coupons.symm c)

omit [StarRing L.K] in
/-- The typed coupon of the number of a coupon is the coupon. -/
theorem typedCouponOf_num (c : TypedCoupon V C.coupons κ.names) : typedCouponOf TD hTC (hTC.num c) = c := by
  unfold typedCouponOf TypedCouponsOf.num
  simp

/-- **The carrying coupons of the typed datum** (Lemmas 14.24, 14.34, 14.36 and 14.37): the typed passages of
the dual rails, the typed COPY coupons of the rail letters, the genuine cups of the rail letters and the genuine caps
carry positions. The typed occurrences, the typed letter transports (their current ends are separate bounded ends with
independent selections), the typed passages of the rails from the left, the retypings and the genuine cups of the
letters that are not rail letters carry none. -/
def typedCarries (k : Fin (TD.datum f conj).signature.coupons) : Bool :=
  if h₁ : k.val < TD.coupons then
    match typedCouponOf TD hTC ⟨k.val, h₁⟩ with
    | .inl (k₀, _) => (H.idxKey k₀).IsCarrying
    | .inr _ => false
  else if h₂ : k.val < TD.coupons + 2 * (typedNames V κ.names).length then
    decide (untypedOfTyped (V := V) (κ := κ) ⟨k.val - TD.coupons, by omega⟩ ∈ κ.railLetters)
  else true

/-- **A typed coupon of a coupon of the route carries positions exactly when its key carries them**: a passage of a dual
rail or a COPY coupon. -/
theorem typedCarries_table (k₀ : Fin C.coupons) (ρ : Equiv.Perm V) :
    typedCarries TD f conj H hTC (TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ)))) = (H.idxKey k₀).IsCarrying := by
  have h₁ : ((TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ)))) : ℕ) < TD.coupons := (hTC.num (.inl (k₀, ρ))).isLt
  unfold typedCarries
  rw [dite_eq_left h₁]
  have hc : (⟨((TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ)))) : ℕ), h₁⟩ : Fin TD.coupons) = hTC.num (.inl (k₀, ρ)) :=
    rfl
  rw [hc, typedCouponOf_num]

/-- **The genuine cups of the letters of a leaf are occurrences at the typed datum** (Lemma 14.37): at every right lift,
the genuine cup of the typed letter of a letter that is not a rail letter carries no position. -/
theorem typedCarries_routeCupAt {Z : Word} (hZ : ∀ y ∈ Z, canonLetter κ.names y ∉ κ.railLetters) :
    ∀ y ∈ Z, ∀ ρ' : Equiv.Perm V, typedCarries TD f conj H hTC (routeCupAt TD f conj s ρ' (C.lo y)) = false := by
  intro y hy ρ'
  have hb : ((routeCupAt TD f conj s ρ' (C.lo y)) : ℕ) = TD.coupons +
      ((routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [C.lo y, dualAt (C.lo y)] ρ') (C.lo y) : ℕ) :=
    rfl
  have h₁ : ¬ ((routeCupAt TD f conj s ρ' (C.lo y)) : ℕ) < TD.coupons := by omega
  have h₂ : ((routeCupAt TD f conj s ρ' (C.lo y)) : ℕ) < TD.coupons + 2 * (typedNames V κ.names).length := by
    rw [hb]
    have hlt : ((routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [C.lo y, dualAt (C.lo y)] ρ')
        (C.lo y) : ℕ) < 2 * (typedNames V κ.names).length :=
      ((routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [C.lo y, dualAt (C.lo y)] ρ') (C.lo y)).isLt
    omega
  unfold typedCarries
  rw [dite_eq_right h₁, dite_eq_left h₂]
  have he : (⟨((routeCupAt TD f conj s ρ' (C.lo y)) : ℕ) - TD.coupons, by omega⟩ :
      Fin (2 * (typedNames V κ.names).length)) =
      TD.lo (typedLetter s (canonLetter κ.names y)
        (leftLift (routeLifted TD f conj s).σ [C.lo y, dualAt (C.lo y)] ρ')) := by
    apply Fin.ext
    show ((routeCupAt TD f conj s ρ' (C.lo y)) : ℕ) - TD.coupons = _
    rw [hb, Nat.add_sub_cancel_left]
    change ((TD.lo (typedLetter s (untypedLetter (C.lo y)) _)) : ℕ) = _
    rw [untypedLetter_lo_canon C y]
  rw [he, untypedOfTyped_lo TD (canonName_mem C.names_pos y.1) s]
  exact decide_eq_false (hZ y hy)

end Typed

end SymPlGH.Record.Direct

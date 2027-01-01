module

public import SymPlGH.Even.Direct.StateTransport
public import SymPlGH.Even.Direct.Route.RouteTable

/-!
# The typed transports of the route

Section 14 (the transport of a current through a whole old carrier), Lemma 14.37 (the transport read),
Lemma 14.24 (every letter of a word typed at its own left lift) and Lemma 14.34 (the transports `x M → N x` of
currents are untwisted: the currents have the identity permutation).

At the typed datum the current carries the lift. A state is the typed name `typedName V m l` of a current `m` at the
lift `l` on its left (a name that is not a current is read as the given current `m₀`, `stateCur`). The letter before
a state is the typed letter at the lift before the letter (`stateLo`), the current is the typed current
(`stateCl`), the transition passes to the transported current at the lift before the letter (`stateTr`), and the
letter transport is the typed coupon of the untyped transport at the lift of the state (`stateTp`). When the
currents have the identity permutation, their transitions are currents and `m₀` is a current, these are the data of
a transport whose letters are read relative to the current (`stateTp_input`, `stateTp_output`).

The typed image at the right lift `ρ` of the transport of a current `N` through a word `X` of the route is the
transport of the state `typedName V N ρ` through `X` (`typedImage_routeFold`), and likewise for the transport read
(`typedImage_routeRead`): the running state after a part of the word is the running current at the left lift of the
part (`trW_state`), and the word before the state is the typed word (`foldWord_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section States

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (cur : ℕ → Prop) (m₀ : ℕ)

variable (V) in
/-- The lift of a state. -/
def stateLift (M : ℕ) : Equiv.Perm V := typedLift V (Nat.unpair M).2

open Classical in
/-- **The current of a state**: its name if that is a current, the given current `m₀` otherwise. -/
def stateCur (M : ℕ) : ℕ := if cur (Nat.unpair M).1 then (Nat.unpair M).1 else m₀

/-- **The letter before a state** (Lemma 13.25): the typed letter of the canonical letter at the lift before the
letter. -/
def stateLo (M : ℕ) (x : Letter) : Fin (2 * (typedNames V κ.names).length) :=
  TD.lo (typedLetter s (canonLetter κ.names x) ((s (canonLetter κ.names x))⁻¹ * stateLift V M))

/-- **The current of a state** as a letter of the typed datum: the typed current at the lift of the state. -/
def stateCl (M : ℕ) : Fin (2 * (typedNames V κ.names).length) :=
  TD.lo (typedLetter s (canonLetter κ.names (stateCur cur m₀ M, false)) (stateLift V M))

variable (κ) in
/-- **The transition of a state through a letter**: the transported current at the lift before the letter. -/
def stateTr (x : Letter) (M : ℕ) : ℕ :=
  typedName V (routeTr κ x (stateCur cur m₀ M)) ((s (canonLetter κ.names x))⁻¹ * stateLift V M)

/-- **The letter transport at a state**: the typed coupon of the untyped transport of its current at its lift. -/
def stateTp (x : Letter) (M : ℕ) : Fin (TD.datum f conj).signature.coupons :=
  TD.tableCoupon f conj (hTC.num (.inl (H.transIdx x (stateCur cur m₀ M), stateLift V M)))

variable {cur m₀}

/-- The lift of a typed name is its lift. -/
theorem stateLift_typedName (m : ℕ) (l : Equiv.Perm V) : stateLift V (typedName V m l) = l := by
  simp [stateLift]

/-- The current of a typed name of a current is that current. -/
theorem stateCur_typedName {m : ℕ} (hm : cur m) (l : Equiv.Perm V) : stateCur cur m₀ (typedName V m l) = m := by
  simp [stateCur, hm]

/-- The current of a typed name is a current. -/
theorem cur_stateCur (hm₀ : cur m₀) (M : ℕ) : cur (stateCur cur m₀ M) := by
  unfold stateCur
  split_ifs with h
  · exact h
  · exact hm₀

/-- The words of the transport coupon of the route. -/
theorem couponWords_transIdx (x : Letter) (m : ℕ) :
    C₀.couponWords (H.transIdx x m) =
      ([canonLetter κ.names x, (canonName κ.names m, false)], [(routeTr κ x m, false), canonLetter κ.names x]) := by
  rw [RouteCoupons.transIdx, H.idx_words]
  rfl

/-- **The input of the letter transport at a state** is the letter before the state and the current of the state,
when the currents have the identity permutation. -/
theorem stateTp_input (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1) (hm₀ : cur m₀) (x : Letter)
    (M : ℕ) :
    (TD.datum f conj).signature.input (stateTp TD H s hTC f conj cur m₀ x M) =
      [stateLo TD s M x, stateCl TD s cur m₀ M] := by
  have h1 : s (canonName κ.names (stateCur cur m₀ M), false) = 1 := hcs _ (cur_stateCur hm₀ M)
  have hx : canonLetter κ.names (canonLetter κ.names x) = canonLetter κ.names x := canonLetter_idem C₀.names_pos x
  have hm : canonLetter κ.names (canonName κ.names (stateCur cur m₀ M), false) =
      (canonName κ.names (stateCur cur m₀ M), false) := by
    simp [canonLetter, canonName_idem C₀.names_pos]
  rw [stateTp, EvenDatumCore.tableCoupon_input, (hTC.num_spec _).1]
  simp only [typedCouponWords, couponWords_transIdx H, List.map_cons, List.map_nil, hx, hm, LiftedCodes.walk, h1,
    one_mul, mul_one, typedWord, mul_inv_cancel_left]
  rfl

/-- **The output of the letter transport at a state** is the current of the transition, then the letter before the
state, when the currents have the identity permutation and their transitions are currents. -/
theorem stateTp_output (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
    (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (x : Letter) (M : ℕ) :
    (TD.datum f conj).signature.output (stateTp TD H s hTC f conj cur m₀ x M) =
      [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x] := by
  have hc := cur_stateCur hm₀ M
  have hc' := hct x _ hc
  have h1 : s (canonName κ.names (routeTr κ x (stateCur cur m₀ M)), false) = 1 := hcs _ hc'
  have hx : canonLetter κ.names (canonLetter κ.names x) = canonLetter κ.names x := canonLetter_idem C₀.names_pos x
  have hn : canonLetter κ.names (routeTr κ x (stateCur cur m₀ M), false) =
      (canonName κ.names (routeTr κ x (stateCur cur m₀ M)), false) := rfl
  rw [stateTp, EvenDatumCore.tableCoupon_output, (hTC.num_spec _).1]
  simp only [typedCouponWords, couponWords_transIdx H, List.map_cons, List.map_nil, hx, hn, LiftedCodes.walk, h1,
    one_mul, mul_one, typedWord, stateCl, stateTr, stateCur_typedName hc', stateLift_typedName]
  rfl

end States

/-! ## The typed images of the transports of the route -/

section Images

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  (s : Letter → Equiv.Perm V) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m))

/-- The left lift of a word with a first letter: the inverse of the letter after the left lift of the rest. -/
theorem leftLift_cons {n : ℕ} {H' : Type} [Group H'] (σ' : Fin n → H') (a : Fin n) (w : List (Fin n)) (ρ : H') :
    leftLift σ' (a :: w) ρ = (σ' a)⁻¹ * leftLift σ' w ρ := by
  simp [leftLift, mul_assoc]

/-- The typed word of a word with a first letter. -/
theorem liftedWord_cons {R : RecordDatum L} {n : ℕ} {H' : Type} [Group H'] (T' : LiftedLetters R n H') (a : Fin n)
    (w : List (Fin n)) (l : H') : T'.word (a :: w) l = T'.lo l a :: T'.word w (T'.σ a * l) := rfl

include hcs in
/-- The currents do not move the lifts. -/
theorem routeLifted_σ_cur {m : ℕ} (hm : cur m) :
    (routeLifted TD f conj s).σ (C₀.lo (m, false)) = 1 := by
  rw [routeLifted_σ_lo_canon TD f conj s C₀]
  exact hcs m hm

/-- The lifted datum letter of a current is the state closure of its typed name. -/
theorem routeLifted_lo_cur {m : ℕ} (hm : cur m) (l : Equiv.Perm V) :
    (routeLifted TD f conj s).lo l (C₀.lo (m, false)) = stateCl TD s cur m₀ (typedName V m l) := by
  rw [← lo_routeTypedLetter TD f conj s C₀]
  unfold stateCl routeTypedLetter
  rw [stateCur_typedName hm, stateLift_typedName]

/-- The lifted datum letter of a letter is the state letter of its typed name. -/
theorem routeLifted_lo_letter (x : Letter) (m : ℕ) (l : Equiv.Perm V) :
    (routeLifted TD f conj s).lo ((s (canonLetter κ.names x))⁻¹ * l) (C₀.lo x) =
      stateLo TD s (typedName V m l) x := by
  rw [← lo_routeTypedLetter TD f conj s C₀]
  unfold stateLo routeTypedLetter
  rw [stateLift_typedName]

include hct in
/-- **The running state after a word is the running current at the left lift of the word.** -/
theorem trW_state : ∀ (X : Word) (N : ℕ), cur N → ∀ ρ : Equiv.Perm V,
    trW (stateTr κ s cur m₀) X (typedName V N ρ) =
        typedName V (trW (routeTr κ) X N) (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ) ∧
      cur (trW (routeTr κ) X N)
  | [], N, hN, ρ => ⟨by simp [trW], hN⟩
  | x :: X, N, hN, ρ => by
      obtain ⟨h1, h2⟩ := trW_state X N hN ρ
      refine ⟨?_, hct x _ h2⟩
      change stateTr κ s cur m₀ x (trW (stateTr κ s cur m₀) X (typedName V N ρ)) = _
      rw [h1]
      unfold stateTr
      rw [stateCur_typedName h2, stateLift_typedName, List.map_cons, leftLift_cons,
        routeLifted_σ_lo_canon TD f conj s C₀]
      rfl

include hct in
/-- **The word before a state is the typed word** of the untyped word at its left lift. -/
theorem foldWord_state : ∀ (X : Word) (N : ℕ), cur N → ∀ ρ : Equiv.Perm V,
    foldWord (stateLo TD s) (stateTr κ s cur m₀) X (typedName V N ρ) =
      (routeLifted TD f conj s).word (X.map C₀.lo) (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ)
  | [], _, _, _ => rfl
  | x :: X, N, hN, ρ => by
      rw [foldWord_cons, (trW_state TD s f conj hct (C₀ := C₀) X N hN ρ).1, foldWord_state X N hN ρ,
        List.map_cons, leftLift_cons, liftedWord_cons, mul_inv_cancel_left, routeLifted_σ_lo_canon TD f conj s C₀,
        routeLifted_lo_letter TD s f conj (C₀ := C₀) x (trW (routeTr κ) X N)]
      rfl

include hcs hct in
/-- **The typed input word of the transport of a current** is the word before the state, then its current. -/
theorem word_routeFoldIn (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word (X.map C₀.lo ++ [C₀.lo (N, false)])
        (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo ++ [C₀.lo (N, false)]) ρ) =
      foldWord (stateLo TD s) (stateTr κ s cur m₀) X (typedName V N ρ) ++
        [stateCl TD s cur m₀ (typedName V N ρ)] := by
  have hl : leftLift (routeLifted TD f conj s).σ [C₀.lo (N, false)] ρ = ρ := by
    rw [leftLift_cons, routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) hN, inv_one, one_mul, leftLift_nil]
  rw [LiftedLetters.word_append, leftLift_append, hl, wordPerm_mul_leftLift,
    foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ]
  congr 1
  change [(routeLifted TD f conj s).lo ρ (C₀.lo (N, false))] = _
  rw [routeLifted_lo_cur TD s f conj (m₀ := m₀) hN]
  rfl

include hcs hct in
/-- **The typed output word of the transport of a current** is the current of the running state, then the word
before the state. -/
theorem word_routeFoldOut (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word (C₀.lo (trW (routeTr κ) X N, false) :: X.map C₀.lo)
        (leftLift (routeLifted TD f conj s).σ (C₀.lo (trW (routeTr κ) X N, false) :: X.map C₀.lo) ρ) =
      stateCl TD s cur m₀ (trW (stateTr κ s cur m₀) X (typedName V N ρ)) ::
        foldWord (stateLo TD s) (stateTr κ s cur m₀) X (typedName V N ρ) := by
  obtain ⟨h1, h2⟩ := trW_state TD s f conj hct (C₀ := C₀) X N hN ρ
  have hσ := routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) h2
  rw [leftLift_cons, hσ, inv_one, one_mul, liftedWord_cons, hσ, one_mul, h1,
    foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ, routeLifted_lo_cur TD s f conj (m₀ := m₀) h2]
  rfl

include hcs hct in
/-- **The typed word between the two factors of the transport through a letter**: the letter, the running current
and the rest. -/
theorem word_routeFoldMid (x : Letter) (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word (C₀.lo x :: C₀.lo (trW (routeTr κ) X N, false) :: X.map C₀.lo)
        (leftLift (routeLifted TD f conj s).σ (C₀.lo x :: C₀.lo (trW (routeTr κ) X N, false) :: X.map C₀.lo) ρ) =
      stateLo TD s (trW (stateTr κ s cur m₀) X (typedName V N ρ)) x ::
        stateCl TD s cur m₀ (trW (stateTr κ s cur m₀) X (typedName V N ρ)) ::
          foldWord (stateLo TD s) (stateTr κ s cur m₀) X (typedName V N ρ) := by
  obtain ⟨h1, h2⟩ := trW_state TD s f conj hct (C₀ := C₀) X N hN ρ
  have hW : leftLift (routeLifted TD f conj s).σ (C₀.lo (trW (routeTr κ) X N, false) :: X.map C₀.lo) ρ =
      leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ := by
    rw [leftLift_cons, routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) h2, inv_one, one_mul]
  rw [leftLift_cons, liftedWord_cons, mul_inv_cancel_left, word_routeFoldOut TD s f conj hcs hct X N hN ρ, h1, hW,
    routeLifted_σ_lo_canon TD f conj s C₀, routeLifted_lo_letter TD s f conj (C₀ := C₀) x (trW (routeTr κ) X N)]
  rfl

include hcs hct in
/-- The typed letter of the first factor of the transport through a letter: the letter before the running state. -/
theorem word_routeLetter (x : Letter) (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word [C₀.lo x] (leftLift (routeLifted TD f conj s).σ [C₀.lo x]
        (leftLift (routeLifted TD f conj s).σ (C₀.lo (trW (routeTr κ) X N, false) :: X.map C₀.lo) ρ)) =
      [stateLo TD s (trW (stateTr κ s cur m₀) X (typedName V N ρ)) x] := by
  obtain ⟨h1, h2⟩ := trW_state TD s f conj hct (C₀ := C₀) X N hN ρ
  rw [leftLift_cons, leftLift_nil, leftLift_cons, routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) h2, inv_one,
    one_mul, h1, routeLifted_σ_lo_canon TD f conj s C₀]
  change [(routeLifted TD f conj s).lo _ (C₀.lo x)] = _
  rw [routeLifted_lo_letter TD s f conj (C₀ := C₀) x (trW (routeTr κ) X N)]
  rfl

include hcs hct in
/-- The typed input word of the letter transport of the transport through a letter. -/
theorem word_routeLeafIn (x : Letter) (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word [C₀.lo x, C₀.lo (trW (routeTr κ) X N, false)]
        (leftLift (routeLifted TD f conj s).σ [C₀.lo x, C₀.lo (trW (routeTr κ) X N, false)]
          (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ)) =
      [stateLo TD s (trW (stateTr κ s cur m₀) X (typedName V N ρ)) x,
        stateCl TD s cur m₀ (trW (stateTr κ s cur m₀) X (typedName V N ρ))] := by
  obtain ⟨h1, h2⟩ := trW_state TD s f conj hct (C₀ := C₀) X N hN ρ
  have hσ := routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) h2
  rw [leftLift_cons, leftLift_cons, hσ, inv_one, one_mul, leftLift_nil, liftedWord_cons, liftedWord_cons,
    mul_inv_cancel_left, h1, routeLifted_σ_lo_canon TD f conj s C₀,
    routeLifted_lo_letter TD s f conj (C₀ := C₀) x (trW (routeTr κ) X N),
    routeLifted_lo_cur TD s f conj (m₀ := m₀) h2]
  rfl

include hcs hct in
/-- The typed output word of the letter transport of the transport through a letter. -/
theorem word_routeLeafOut (x : Letter) (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).word [C₀.lo (routeTr κ x (trW (routeTr κ) X N), false), C₀.lo x]
        (leftLift (routeLifted TD f conj s).σ [C₀.lo (routeTr κ x (trW (routeTr κ) X N), false), C₀.lo x]
          (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ)) =
      [stateCl TD s cur m₀ (stateTr κ s cur m₀ x (trW (stateTr κ s cur m₀) X (typedName V N ρ))),
        stateLo TD s (trW (stateTr κ s cur m₀) X (typedName V N ρ)) x] := by
  obtain ⟨h1, h2⟩ := trW_state TD s f conj hct (C₀ := C₀) X N hN ρ
  have hσ := routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) (hct x _ h2)
  rw [leftLift_cons, leftLift_cons, leftLift_nil, liftedWord_cons, liftedWord_cons, hσ, inv_one, one_mul, one_mul,
    h1, routeLifted_σ_lo_canon TD f conj s C₀,
    routeLifted_lo_letter TD s f conj (C₀ := C₀) x (trW (routeTr κ) X N),
    routeLifted_lo_cur TD s f conj (m₀ := m₀) (hct x _ h2)]
  unfold stateTr
  rw [stateCur_typedName h2, stateLift_typedName]
  rfl

end Images

/-! ## The typed image of the transport -/

section Fold

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)

include hcs hct hI in
/-- **The typed image of the letter transport of the route at a state is the letter transport at the state.** -/
theorem typedImage_routeLeaf (x : Letter) (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (transportLeaf C₀.lo (fun M => C₀.lo (M, false)) (routeTr κ)
      (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) x (trW (routeTr κ) X N))) :
    HEq (LiftedLetters.typedImage I (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ)
        (transportLeaf C₀.lo (fun M => C₀.lo (M, false)) (routeTr κ) (H.tp f conj) (H.tp_input f conj)
          (H.tp_output f conj) x (trW (routeTr κ) X N)) h)
      (transportLeafS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀) (stateTp TD H s hTC f conj cur m₀)
        (stateTp_input TD H s hTC f conj hcs hm₀) (stateTp_output TD H s hTC f conj hcs hct hm₀) x
        (trW (stateTr κ s cur m₀) X (typedName V N ρ))) := by
  obtain ⟨h1, h2⟩ := trW_state TD s f conj hct (C₀ := C₀) X N hN ρ
  have hk : I.coupon (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ) (H.tp f conj x (trW (routeTr κ) X N)) =
      stateTp TD H s hTC f conj cur m₀ x (trW (stateTr κ s cur m₀) X (typedName V N ρ)) := by
    rw [hI, h1, stateTp, stateCur_typedName h2, stateLift_typedName]
    exact routeTypedCoupon_table hTC _ _
  refine (heq_of_eq (typedImage_eq_of_eq I _ (transportLeaf_eq C₀.lo (fun M => C₀.lo (M, false)) (routeTr κ)
    (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) x (trW (routeTr κ) X N)) h)).trans ?_
  refine (heq_of_eq (typedImage_castTarget I _ _ _ _)).trans ?_
  refine (heq_castTarget _ _).trans ?_
  refine (heq_of_eq (typedImage_castSource I _ _ _ _)).trans ?_
  refine (heq_castSource _ _).trans ?_
  refine (heq_bendCastExpr _ _ _).trans ?_
  refine HEq.trans ?_ ((heq_castTarget _ _).trans (heq_castSource _ _)).symm
  rw [hk]
  exact HEq.rfl

include hcs hct hI in
/-- **The typed image at the right lift `ρ` of the transport of a current `N` through a word of the route is the
transport of the state `typedName V N ρ` through the word** (Lemma 13.25). -/
theorem typedImage_routeFold : ∀ (X : Word) (N : ℕ), cur N → ∀ (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ (H.fold f conj X N)),
    HEq (LiftedLetters.typedImage I ρ (H.fold f conj X N) hU)
      (transportFoldS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀) (stateTp TD H s hTC f conj cur m₀)
        (stateTp_input TD H s hTC f conj hcs hm₀) (stateTp_output TD H s hTC f conj hcs hct hm₀) X
        (typedName V N ρ))
  | [], N, hN, ρ, _ => heq_id_of_eq (word_routeFoldIn TD s f conj hcs hct [] N hN ρ)
  | x :: X, N, hN, ρ, hU => by
      refine heq_comp_of_heq ?_ ?_ ?_ ?_ ?_
      · exact word_routeFoldIn TD s f conj hcs hct (x :: X) N hN ρ
      · exact word_routeFoldMid TD s f conj hcs hct x X N hN ρ
      · exact word_routeFoldOut TD s f conj hcs hct (x :: X) N hN ρ
      · refine (heq_bendCastExpr _ _ _).trans ?_
        refine heq_tensor_of_heq ?_ ?_ ?_ ?_ ?_ (typedImage_routeFold X N hN ρ _)
        · exact word_routeLetter TD s f conj hcs hct x X N hN ρ
        · exact word_routeLetter TD s f conj hcs hct x X N hN ρ
        · exact word_routeFoldIn TD s f conj hcs hct X N hN ρ
        · exact word_routeFoldOut TD s f conj hcs hct X N hN ρ
        · exact heq_id_of_eq (word_routeLetter TD s f conj hcs hct x X N hN ρ)
      · refine (heq_bendCastExpr _ _ _).trans ?_
        refine heq_tensor_of_heq ?_ ?_ ?_ ?_ (typedImage_routeLeaf TD H s hTC f conj hcs hct hm₀ I hI x X N hN ρ _) ?_
        · exact word_routeLeafIn TD s f conj hcs hct x X N hN ρ
        · exact word_routeLeafOut TD s f conj hcs hct x X N hN ρ
        · exact (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm
        · exact (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm
        · exact heq_id_of_eq (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm

/-- Reads at equal letters are heterogeneously equal. -/
theorem heq_read_of_eq {n : ℕ} {S : CouponSignature n} {a a' : Fin n} (h : a = a') :
    HEq (SymPlGH.Evaluation.Odd.Record.Expr.read (S := S) a) (SymPlGH.Evaluation.Odd.Record.Expr.read (S := S) a') := by
  subst h
  rfl

include hcs hct hI in
/-- **The typed image at the right lift `ρ` of the transport read of a current `N` through a word of the route is the
transport read of the state `typedName V N ρ`** (Lemmas 14.24 and 14.37). -/
theorem typedImage_routeRead (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ (H.trRead f conj X N)) :
    HEq (LiftedLetters.typedImage I ρ (H.trRead f conj X N) hU)
      (transportReadS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀) (stateTp TD H s hTC f conj cur m₀)
        (stateTp_input TD H s hTC f conj hcs hm₀) (stateTp_output TD H s hTC f conj hcs hct hm₀) X
        (typedName V N ρ)) := by
  obtain ⟨h1, h2⟩ := trW_state TD s f conj hct (C₀ := C₀) X N hN ρ
  have hσ := routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) h2
  have hlo : (routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [C₀.lo (trW (routeTr κ) X N, false)]
        (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ)) (C₀.lo (trW (routeTr κ) X N, false)) =
      stateCl TD s cur m₀ (trW (stateTr κ s cur m₀) X (typedName V N ρ)) := by
    rw [leftLift_cons, leftLift_nil, hσ, inv_one, one_mul, h1, routeLifted_lo_cur TD s f conj (m₀ := m₀) h2]
  have hcl : (routeLifted TD f conj s).word [C₀.lo (trW (routeTr κ) X N, false)]
        (leftLift (routeLifted TD f conj s).σ [C₀.lo (trW (routeTr κ) X N, false)]
          (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ)) =
      [stateCl TD s cur m₀ (trW (stateTr κ s cur m₀) X (typedName V N ρ))] := by
    rw [liftedWord_cons, hlo]
    rfl
  refine heq_comp_of_heq ?_ ?_ ?_ (typedImage_routeFold TD H s hTC f conj hcs hct hm₀ I hI X N hN ρ _) ?_
  · exact word_routeFoldIn TD s f conj hcs hct X N hN ρ
  · exact word_routeFoldOut TD s f conj hcs hct X N hN ρ
  · exact word_routeFoldOut TD s f conj hcs hct X N hN ρ
  · refine (heq_bendCastExpr _ _ _).trans ?_
    refine heq_tensor_of_heq hcl hcl ?_ ?_ ?_
      (heq_id_of_eq (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm)
    · exact (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm
    · exact (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm
    · exact heq_comp_of_heq hcl hcl hcl (heq_id_of_eq hcl) (heq_read_of_eq hlo)

end Fold

end SymPlGH.Record.Direct

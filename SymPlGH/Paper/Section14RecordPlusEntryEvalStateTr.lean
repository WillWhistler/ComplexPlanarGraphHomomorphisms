module

public import SymPlGH.Even.Direct.Route.RouteMemoHandle

/-!
# The transports of the states at an indexed family of transport coupons

The transports of the states at the typed datum (`stateTp`, `typedImage_routeRead`, `transportNodeT_route`) are read
off a family of coupons of the untyped datum indexed by a letter and a current, the transports `x M → M' x` of the
key data at the canonical pair. They are stated here at any such family (`tIdx`, with the words of the transports,
`htw`, read at the canonical letter, `htc`), so that they apply to a datum carrying the coupons of the route among
others: the letter transport at a state (`stateTpI`, `stateTpI_input`, `stateTpI_output`), the typed image of the
transport read at a right lift (`typedImage_readI`), and every transport entry a transport node at the typed datum
(`transportNodeTI`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section States

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (tIdx : Letter → ℕ → Fin C₀.coupons)
  (htw : ∀ x m, C₀.couponWords (tIdx x m) =
    ([canonLetter κ.names x, (canonName κ.names m, false)], [(routeTr κ x m, false), canonLetter κ.names x]))
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (cur : ℕ → Prop) (m₀ : ℕ)

/-- **The letter transports of the family** as coupons of the signature. -/
def tpI (x : Letter) (M : ℕ) : Fin (C₀.datum f conj).signature.coupons := C₀.tableCoupon f conj (tIdx x M)

include htw in
theorem tpI_input (x : Letter) (M : ℕ) :
    (C₀.datum f conj).signature.input (tpI tIdx f conj x M) = [C₀.lo x, C₀.lo (M, false)] := by
  rw [tpI, C₀.tableCoupon_input, htw]
  have hM : C₀.lo (canonName κ.names M, false) = C₀.lo (M, false) := C₀.lo_canonLetter (M, false)
  simp [C₀.lo_canonLetter, hM]
  rfl

include htw in
theorem tpI_output (x : Letter) (M : ℕ) :
    (C₀.datum f conj).signature.output (tpI tIdx f conj x M) = [C₀.lo (routeTr κ x M, false), C₀.lo x] := by
  rw [tpI, C₀.tableCoupon_output, htw]
  simp [C₀.lo_canonLetter]
  rfl

/-- The transport fold of the family. -/
abbrev foldI (X : Word) (M : ℕ) :=
  transportFold C₀.lo (fun M => C₀.lo (M, false)) (routeTr κ) (tpI tIdx f conj) (tpI_input tIdx htw f conj)
    (tpI_output tIdx htw f conj) X M

/-- The transport read of the family: the fold, then the bounded read of the new current. -/
abbrev trReadI (X : Word) (M : ℕ) :=
  transportRead C₀.lo (fun M => C₀.lo (M, false)) (routeTr κ) (tpI tIdx f conj) (tpI_input tIdx htw f conj)
    (tpI_output tIdx htw f conj) X M

/-- **The letter transport at a state**: the typed coupon of the transport of its current at its lift. -/
def stateTpI (x : Letter) (M : ℕ) : Fin (TD.datum f conj).signature.coupons :=
  TD.tableCoupon f conj (hTC.num (.inl (tIdx x (stateCur cur m₀ M), stateLift V M)))

variable {cur m₀}

include htw in
theorem stateTpI_input (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1) (hm₀ : cur m₀) (x : Letter)
    (M : ℕ) :
    (TD.datum f conj).signature.input (stateTpI TD tIdx s hTC f conj cur m₀ x M) =
      [stateLo TD s M x, stateCl TD s cur m₀ M] := by
  have h1 : s (canonName κ.names (stateCur cur m₀ M), false) = 1 := hcs _ (cur_stateCur hm₀ M)
  have hx : canonLetter κ.names (canonLetter κ.names x) = canonLetter κ.names x := canonLetter_idem C₀.names_pos x
  have hm : canonLetter κ.names (canonName κ.names (stateCur cur m₀ M), false) =
      (canonName κ.names (stateCur cur m₀ M), false) := by
    simp [canonLetter, canonName_idem C₀.names_pos]
  rw [stateTpI, EvenDatumCore.tableCoupon_input, (hTC.num_spec _).1]
  simp only [typedCouponWords, htw, List.map_cons, List.map_nil, hx, hm, LiftedCodes.walk, h1,
    one_mul, mul_one, typedWord, mul_inv_cancel_left]
  rfl

include htw in
theorem stateTpI_output (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
    (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (x : Letter) (M : ℕ) :
    (TD.datum f conj).signature.output (stateTpI TD tIdx s hTC f conj cur m₀ x M) =
      [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x] := by
  have hc := cur_stateCur hm₀ M
  have hc' := hct x _ hc
  have h1 : s (canonName κ.names (routeTr κ x (stateCur cur m₀ M)), false) = 1 := hcs _ hc'
  have hx : canonLetter κ.names (canonLetter κ.names x) = canonLetter κ.names x := canonLetter_idem C₀.names_pos x
  have hn : canonLetter κ.names (routeTr κ x (stateCur cur m₀ M), false) =
      (canonName κ.names (routeTr κ x (stateCur cur m₀ M)), false) := rfl
  rw [stateTpI, EvenDatumCore.tableCoupon_output, (hTC.num_spec _).1]
  simp only [typedCouponWords, htw, List.map_cons, List.map_nil, hx, hn, LiftedCodes.walk, h1,
    one_mul, mul_one, typedWord, stateCl, stateTr, stateCur_typedName hc', stateLift_typedName]
  rfl

/-- **The letter transport at a state of a typed letter**: that of its untyped letter. -/
def stateTpTI (y : Letter) (M : ℕ) : Fin (TD.datum f conj).signature.coupons :=
  stateTpI TD tIdx s hTC f conj cur m₀ (untypeL y) M

include htw in
theorem stateTpTI_input (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1) (hm₀ : cur m₀) (y : Letter)
    (M : ℕ) :
    (TD.datum f conj).signature.input (stateTpTI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀) y M) =
      [stateLoT TD s M y, stateCl TD s cur m₀ M] :=
  stateTpI_input TD tIdx htw s hTC f conj hcs hm₀ (untypeL y) M

include htw in
theorem stateTpTI_output (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
    (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (y : Letter) (M : ℕ) :
    (TD.datum f conj).signature.output (stateTpTI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀) y M) =
      [stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M), stateLoT TD s M y] :=
  stateTpI_output TD tIdx htw s hTC f conj hcs hct hm₀ (untypeL y) M

/-- The letter transport at a state of a canonical letter is that of the letter. -/
theorem stateTpI_canon (htc : ∀ x m, tIdx (canonLetter κ.names x) m = tIdx x m) (x : Letter) (M : ℕ) :
    stateTpI TD tIdx s hTC f conj cur m₀ (canonLetter κ.names x) M = stateTpI TD tIdx s hTC f conj cur m₀ x M := by
  simp only [stateTpI, htc]

/-- **The transports of the states at typed letters are natural** at every typed letter whose untyped letter is the
canonical letter of a letter of `Q`, when the transports of the states are natural at the letters of `Q`. -/
theorem natural_stateTpTI (htc : ∀ x m, tIdx (canonLetter κ.names x) m = tIdx x m) {laws : (TD.datum f conj).Laws}
    {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTpI TD tIdx s hTC f conj cur m₀ x M)) :
    ∀ y, (∃ x, Q x ∧ untypeL y = canonLetter κ.names x) → ∀ M,
      (TD.datum f conj).NaturalCoupon laws (stateTpTI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀) y M) := by
  rintro y ⟨x, hx, hxy⟩ M
  unfold stateTpTI
  rw [hxy, stateTpI_canon TD tIdx s hTC f conj htc x M]
  exact natural x hx M

end States

/-! ## The typed image of the transport -/

section Fold

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (tIdx : Letter → ℕ → Fin C₀.coupons)
  (htw : ∀ x m, C₀.couponWords (tIdx x m) =
    ([canonLetter κ.names x, (canonName κ.names m, false)], [(routeTr κ x m, false), canonLetter κ.names x]))
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)

include hcs hct hI in
/-- **The typed image of the letter transport at a state is the letter transport at the state.** -/
theorem typedImage_leafI (x : Letter) (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (transportLeaf C₀.lo (fun M => C₀.lo (M, false)) (routeTr κ)
      (tpI tIdx f conj) (tpI_input tIdx htw f conj) (tpI_output tIdx htw f conj) x (trW (routeTr κ) X N))) :
    HEq (LiftedLetters.typedImage I (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ)
        (transportLeaf C₀.lo (fun M => C₀.lo (M, false)) (routeTr κ) (tpI tIdx f conj) (tpI_input tIdx htw f conj)
          (tpI_output tIdx htw f conj) x (trW (routeTr κ) X N)) h)
      (transportLeafS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
        (stateTpI TD tIdx s hTC f conj cur m₀) (stateTpI_input TD tIdx htw s hTC f conj hcs hm₀)
        (stateTpI_output TD tIdx htw s hTC f conj hcs hct hm₀) x (trW (stateTr κ s cur m₀) X (typedName V N ρ))) := by
  obtain ⟨h1, h2⟩ := trW_state TD s f conj hct (C₀ := C₀) X N hN ρ
  have hk : I.coupon (leftLift (routeLifted TD f conj s).σ (X.map C₀.lo) ρ) (tpI tIdx f conj x (trW (routeTr κ) X N)) =
      stateTpI TD tIdx s hTC f conj cur m₀ x (trW (stateTr κ s cur m₀) X (typedName V N ρ)) := by
    rw [hI, h1, stateTpI, stateCur_typedName h2, stateLift_typedName]
    exact routeTypedCoupon_table hTC _ _
  refine (heq_of_eq (typedImage_eq_of_eq I _ (transportLeaf_eq C₀.lo (fun M => C₀.lo (M, false)) (routeTr κ)
    (tpI tIdx f conj) (tpI_input tIdx htw f conj) (tpI_output tIdx htw f conj) x (trW (routeTr κ) X N)) h)).trans ?_
  refine (heq_of_eq (typedImage_castTarget I _ _ _ _)).trans ?_
  refine (heq_castTarget _ _).trans ?_
  refine (heq_of_eq (typedImage_castSource I _ _ _ _)).trans ?_
  refine (heq_castSource _ _).trans ?_
  refine (heq_bendCastExpr _ _ _).trans ?_
  refine HEq.trans ?_ ((heq_castTarget _ _).trans (heq_castSource _ _)).symm
  rw [hk]
  exact HEq.rfl

include hcs hct hI in
/-- **The typed image at the right lift `ρ` of the transport of a current `N` through a word is the transport of the
state `typedName V N ρ` through the word**. -/
theorem typedImage_foldI : ∀ (X : Word) (N : ℕ), cur N → ∀ (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ (foldI tIdx htw f conj X N)),
    HEq (LiftedLetters.typedImage I ρ (foldI tIdx htw f conj X N) hU)
      (transportFoldS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
        (stateTpI TD tIdx s hTC f conj cur m₀) (stateTpI_input TD tIdx htw s hTC f conj hcs hm₀)
        (stateTpI_output TD tIdx htw s hTC f conj hcs hct hm₀) X (typedName V N ρ))
  | [], N, hN, ρ, _ => heq_id_of_eq (word_routeFoldIn TD s f conj hcs hct [] N hN ρ)
  | x :: X, N, hN, ρ, hU => by
      refine heq_comp_of_heq ?_ ?_ ?_ ?_ ?_
      · exact word_routeFoldIn TD s f conj hcs hct (x :: X) N hN ρ
      · exact word_routeFoldMid TD s f conj hcs hct x X N hN ρ
      · exact word_routeFoldOut TD s f conj hcs hct (x :: X) N hN ρ
      · refine (heq_bendCastExpr _ _ _).trans ?_
        refine heq_tensor_of_heq ?_ ?_ ?_ ?_ ?_ (typedImage_foldI X N hN ρ _)
        · exact word_routeLetter TD s f conj hcs hct x X N hN ρ
        · exact word_routeLetter TD s f conj hcs hct x X N hN ρ
        · exact word_routeFoldIn TD s f conj hcs hct X N hN ρ
        · exact word_routeFoldOut TD s f conj hcs hct X N hN ρ
        · exact heq_id_of_eq (word_routeLetter TD s f conj hcs hct x X N hN ρ)
      · refine (heq_bendCastExpr _ _ _).trans ?_
        refine heq_tensor_of_heq ?_ ?_ ?_ ?_
          (typedImage_leafI TD tIdx htw s hTC f conj hcs hct hm₀ I hI x X N hN ρ _) ?_
        · exact word_routeLeafIn TD s f conj hcs hct x X N hN ρ
        · exact word_routeLeafOut TD s f conj hcs hct x X N hN ρ
        · exact (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm
        · exact (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm
        · exact heq_id_of_eq (foldWord_state TD s f conj hct (C₀ := C₀) X N hN ρ).symm

include hcs hct hI in
/-- **The typed image at the right lift `ρ` of the transport read of a current `N` through a word is the transport
read of the state `typedName V N ρ`**. -/
theorem typedImage_readI (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ (trReadI tIdx htw f conj X N)) :
    HEq (LiftedLetters.typedImage I ρ (trReadI tIdx htw f conj X N) hU)
      (transportReadS (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
        (stateTpI TD tIdx s hTC f conj cur m₀) (stateTpI_input TD tIdx htw s hTC f conj hcs hm₀)
        (stateTpI_output TD tIdx htw s hTC f conj hcs hct hm₀) X (typedName V N ρ)) := by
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
  refine heq_comp_of_heq ?_ ?_ ?_ (typedImage_foldI TD tIdx htw s hTC f conj hcs hct hm₀ I hI X N hN ρ _) ?_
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

/-! ## The transport entries at the typed datum -/

section Transport

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (tIdx : Letter → ℕ → Fin C₀.coupons)
  (htw : ∀ x m, C₀.couponWords (tIdx x m) =
    ([canonLetter κ.names x, (canonName κ.names m, false)], [(routeTr κ x m, false), canonLetter κ.names x]))
  (htc : ∀ x m, tIdx (canonLetter κ.names x) m = tIdx x m)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (hcanon : ∀ m, cur m → canonName κ.names m = m)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)
  {trLabel : ℕ}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  (htable : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧
      v = (trW (routeTr κ) Y N, false) :: Y ∧ HEq e (trReadI tIdx htw f conj Y N))
  (hcurT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N)

include htc hcs hct hm₀ hcanon hI htable hcurT in
/-- **At a transport entry, the transport read of the states on typed letters is the typed image of the entry**: at a key whose port word is the typed source port word `Y N` at its left lift, the
last letter is the current `N` at the right lift `ρ`, so the transport read of the states on the typed word of `Y`
from the state `typedName V N ρ` is that on `Y` itself, the typed image of the transport read of the entry. -/
theorem sigma_transportReadI (ws : WordProgram) (P' : DecoProgram) (p q : ℕ × Bool)
    (e : OExpr (C₀.datum f conj).signature ((portWordAt ws p).map C₀.lo) ((portWordAt ws q).map C₀.lo))
    (he : table₀ trLabel (portWordAt ws p) (portWordAt ws q) = some e) (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ e) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (portWordAt ws p) (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)) :
    (⟨_, _, transportReadS (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
        (stateTpTI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀)) (stateTpTI_input TD tIdx htw s hTC f conj hcs hm₀)
        (stateTpTI_output TD tIdx htw s hTC f conj hcs hct hm₀) (pw (eraseDecorated P') i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P') i (!fb)))⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ := by
  obtain ⟨Y, N, hp, hq, hee⟩ := htable _ _ e he
  have hN : cur N := hcurT _ _ e he Y N hp
  have hσN : (routeLifted TD f conj s).σ (C₀.lo (N, false)) = 1 := routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) hN
  have hpw' : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo
      (routeTypedLetter κ.names s) (Y ++ [(N, false)])
        (leftLift (routeLifted TD f conj s).σ ((Y ++ [(N, false)]).map C₀.lo) ρ) := by
    rw [hpw, hp]
  have hlN : wordPerm (routeLifted TD f conj s).σ (Y.map C₀.lo) *
      leftLift (routeLifted TD f conj s).σ ((Y ++ [(N, false)]).map C₀.lo) ρ = ρ := by
    rw [List.map_append, wordPerm_mul_leftLift_append, List.map_singleton, leftLift_cons, hσN, inv_one, one_mul,
      leftLift_nil]
  have hsplit : pw (eraseDecorated P') i (!fb) =
      typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) Y
          (leftLift (routeLifted TD f conj s).σ ((Y ++ [(N, false)]).map C₀.lo) ρ) ++
        [routeTypedLetter κ.names s (N, false) ρ] := by
    rw [hpw', typedWordAt_append, hlN]
    rfl
  have hlast : lastCur (pw (eraseDecorated P') i (!fb)) = typedName V N ρ := by
    rw [hsplit]
    simp [lastCur, routeTypedLetter, typedLetter, canonLetter, hcanon N hN]
  rw [hlast, hsplit, List.dropLast_concat]
  refine (sigma_transportReadS_map untypeL (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
    (stateTpI TD tIdx s hTC f conj cur m₀) (stateTpI_input TD tIdx htw s hTC f conj hcs hm₀)
    (stateTpI_output TD tIdx htw s hTC f conj hcs hct hm₀) _ _).trans ?_
  rw [map_untypeL_typedWordAt]
  refine (sigma_transportReadS_map (canonLetter κ.names) (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
    (stateTpI TD tIdx s hTC f conj cur m₀) (stateTpI_input TD tIdx htw s hTC f conj hcs hm₀)
    (stateTpI_output TD tIdx htw s hTC f conj hcs hct hm₀) Y _).symm.trans ?_
  refine (sigma_transportReadS_congr (tin' := stateTpI_input TD tIdx htw s hTC f conj hcs hm₀)
    (tout' := stateTpI_output TD tIdx htw s hTC f conj hcs hct hm₀)
    (funext fun M => funext fun x => stateLo_canon TD s C₀.names_pos M x)
    (funext fun x => funext fun M => stateTr_canon κ s cur m₀ C₀.names_pos x M)
    (funext fun x => funext fun M => stateTpI_canon TD tIdx s hTC f conj htc x M) Y _).trans ?_
  have hsE : (⟨_, _, e⟩ : Σ u v, OExpr (C₀.datum f conj).signature u v) = ⟨_, _, trReadI tIdx htw f conj Y N⟩ :=
    sigma_of_heq (by rw [hp]; exact List.map_append ..) (by rw [hq]; rfl) hee
  have hU' : Expr.Untwisted (routeLifted TD f conj s).σ (trReadI tIdx htw f conj Y N) := untwisted_of_sigma hsE hU
  refine (sigma_of_heq (word_routeFoldIn TD s f conj hcs hct (m₀ := m₀) Y N hN ρ)
    (word_routeFoldOut TD s f conj hcs hct (m₀ := m₀) Y N hN ρ)
    (typedImage_readI TD tIdx htw s hTC f conj hcs hct hm₀ I hI Y N hN ρ hU')).symm.trans ?_
  exact sigma_typedImage_congr I ρ hsE.symm hU' hU

include htc hcs hct hm₀ hcanon hI htable hcurT in
/-- **A transport entry is a transport node at the typed datum**: at a
key whose port word is the typed source port word `Y N` at its left lift, the port word is the typed word of `Y`
followed by the current `N` at the right lift `ρ`, its letters are the typed letters of the letters of `Y`, of the
class `Q` of the travelling letters of the transport entries (`hQT`), the transport read of the states on it is the
typed image of the entry, and its cap against its dual word is the genuine cap of its dual word. -/
theorem transportNodeTI (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) {Q : Letter → Prop}
    (hQT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
      table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → ∀ y ∈ Y, Q y)
    (ws : WordProgram) (P' : DecoProgram) (p q : ℕ × Bool)
    (e : OExpr (C₀.datum f conj).signature ((portWordAt ws p).map C₀.lo) ((portWordAt ws q).map C₀.lo))
    (he : table₀ trLabel (portWordAt ws p) (portWordAt ws q) = some e) (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ e) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (portWordAt ws p) (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)) :
    TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpTI TD tIdx s hTC f conj (cur := cur) (m₀ := m₀))
      (stateTpTI_input TD tIdx htw s hTC f conj hcs hm₀) (stateTpTI_output TD tIdx htw s hTC f conj hcs hct hm₀)
      (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate)
      (fun y => ∃ x, Q x ∧ untypeL y = canonLetter κ.names x) i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ := by
  obtain ⟨Y, N, hp, hq, hee⟩ := htable _ _ e he
  have hN : cur N := hcurT _ _ e he Y N hp
  have hσN : (routeLifted TD f conj s).σ (C₀.lo (N, false)) = 1 := routeLifted_σ_cur TD s f conj hcs (C₀ := C₀) hN
  have hlN : wordPerm (routeLifted TD f conj s).σ (Y.map C₀.lo) *
      leftLift (routeLifted TD f conj s).σ ((Y ++ [(N, false)]).map C₀.lo) ρ = ρ := by
    rw [List.map_append, wordPerm_mul_leftLift_append, List.map_singleton, leftLift_cons, hσN, inv_one, one_mul,
      leftLift_nil]
  have hlastL : routeTypedLetter κ.names s (N, false) ρ = (typedName V N ρ, false) := by
    simp [routeTypedLetter, typedLetter, canonLetter, hcanon N hN]
  have hsplit : pw (eraseDecorated P') i (!fb) =
      typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) Y
          (leftLift (routeLifted TD f conj s).σ ((Y ++ [(N, false)]).map C₀.lo) ρ) ++ [(typedName V N ρ, false)] := by
    rw [hpw, hp, typedWordAt_append, hlN, ← hlastL]
    rfl
  refine ⟨_, _, hsplit, ?_, ?_, ?_⟩
  · intro y hy
    have hm := List.mem_map_of_mem (f := untypeL) hy
    rw [map_untypeL_typedWordAt] at hm
    obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hm
    exact ⟨x, hQT _ _ e he Y N hp x hx, hxy.symm⟩
  · have h := sigma_transportReadI TD tIdx htw htc s hTC f conj hcs hct hm₀ hcanon I hI htable hcurT ws P' p q e he ρ
      hU i fb hpw
    rwa [hsplit, List.dropLast_concat, lastCur_snoc] at h
  · exact sigma_unbendCap_typed (stateLoT TD s) (stateTrT κ s cur m₀) TD.lo (stateLetT κ s) (stateLoT_eq TD s)
      (stateLoT_far TD s mate) (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)))
      (typedLetR_typedWordAt TD s f conj _ Y (typedName V N ρ) (by rw [stateLift_typedName, hlN]))

end Transport

end SymPlGH.Paper.Section14Record

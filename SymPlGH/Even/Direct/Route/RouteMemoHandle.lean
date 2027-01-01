module

public import SymPlGH.Evaluation.Odd.Record.TypedMemoHandle
public import SymPlGH.Evaluation.Odd.Record.StateTransportCaps
public import SymPlGH.Even.Direct.Typed.TypedDecoProgram

/-!
# The word handle at the typed datum of the route

Section 13 and Lemma 14.37.

The word handle at the typed datum (`memoHOS` of `TypedMemoHandle`) at the route. Its decorated word program is a
program of typed letters, such as the typed decorated program of the route, whose port words are the typed words of the
port words (`pw_typedDecoProgram`); its transports are those of the states read on the typed letters through their
untyped letters (`untypeL`; `stateLoT`, `stateTrT`, `stateTpT`).

* A transport read is unchanged when its letter maps are read through a map of the letters and its word is mapped
  (`sigma_transportReadS_map`); the transports of the states are unchanged on canonical letters (`stateLo_canon`,
  `stateTr_canon`, `stateTp_canon`); a typed word of the route read through `untypeL` is its canonical word
  (`map_untypeL_typedWordAt`).
* The letter before a state of a typed letter is the letter of its typed letter before the state (`stateLetT`,
  `stateLoT_eq`), and the dual of the letter at the state after it is the dual of that typed letter (`stateLoT_far`).
  A typed word of the route is its own typed letters at the states along it (`typedLetR_typedWordAt`). The caps and cups
  of the transports at the states are the genuine caps and cups of the duals of the typed letters (`stateCapG`,
  `stateCupG`).
* At a transport entry of the route, the port word of a key whose port word is the typed source port word is the typed
  travelling word followed by the current at the right lift; the transport read of the states on it is the typed image
  of the entry (`sigma_routeTransportRead`), and its cap against its dual word is the genuine cap of the typed dual word
  (`transportNodeT_route`).
* `memoHOS_rep_route`, `memoHoutS_spec_route`: the word handle at the typed datum of the route represents the typed
  images of the word nodes and gives their output selections, under the tables of the gates and the laws of the
  letters of the typed datum; `memoHOS_rep_route_out` asks the leaves only at their output words on line letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Expressions with their words -/

section Sigma

variable {n : ℕ} {S : CouponSignature n}

/-- An equality of expressions with their words from equalities of the words and of the expressions. -/
theorem sigma_of_heq {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') {e : OExpr S u v} {e' : OExpr S u' v'}
    (he : HEq e e') : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩ := by
  subst hu hv
  cases he
  rfl

/-- Bounded reads at equal letters are heterogeneously equal. -/
theorem heq_boundedRead_of_eq {a a' : Fin n} (h : a = a') :
    HEq (boundedRead (S := S) a) (boundedRead (S := S) a') := by
  subst h
  rfl

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R n H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}

/-- Untwisted expressions equal with their words. -/
theorem untwisted_of_sigma {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    (h : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) (hU : Expr.Untwisted T.σ e) : Expr.Untwisted T.σ e' := by
  cases h
  exact hU

/-- **The typed images of expressions equal with their words are equal with their words.** -/
theorem sigma_typedImage_congr (I : T.CouponImage mat) (ρ : H) {u v u' v' : List (Fin n)} {e : OExpr S u v}
    {e' : OExpr S u' v'} (h : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) (hU : Expr.Untwisted T.σ e)
    (hU' : Expr.Untwisted T.σ e') :
    (⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e' hU'⟩ := by
  cases h
  rfl

end Sigma

/-! ## Transports through a map of the letters -/

section Map

variable {n : ℕ} {S : CouponSignature n} (φ : Letter → Letter)

/-- Transporting a mapped word is transporting the word with the transport composed with the map. -/
theorem trW_map (tr : Letter → ℕ → ℕ) : ∀ (X : Word) (M : ℕ), trW (fun y => tr (φ y)) X M = trW tr (X.map φ) M
  | [], _ => rfl
  | x :: X, M => by
      show tr (φ x) (trW (fun y => tr (φ y)) X M) = tr (φ x) (trW tr (X.map φ) M)
      rw [trW_map tr X M]

/-- Folding a mapped word is folding the word with the letter and transport maps composed with the
    map. -/
theorem foldWord_map (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ) : ∀ (X : Word) (M : ℕ),
    foldWord (fun M y => lo M (φ y)) (fun y => tr (φ y)) X M = foldWord lo tr (X.map φ) M
  | [], _ => rfl
  | x :: X, M => by
      simp only [foldWord_cons, List.map_cons, foldWord_map lo tr X M, trW_map φ tr X M]

variable (lo : ℕ → Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo M x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo M x])

/-- Transport leaves at equal currents are heterogeneously equal. -/
theorem heq_transportLeafS_of_eq (x : Letter) {M M' : ℕ} (h : M = M') :
    HEq (transportLeafS lo cl tr tp tin tout x M) (transportLeafS lo cl tr tp tin tout x M') := by
  subst h
  rfl

/-- **The transport through a word, its letter maps read through a map of the letters, is the transport through the
mapped word.** -/
theorem heq_transportFoldS_map : ∀ (X : Word) (M : ℕ),
    HEq (transportFoldS (S := S) (fun M y => lo M (φ y)) cl (fun y => tr (φ y)) (fun y => tp (φ y))
        (fun y M => tin (φ y) M) (fun y M => tout (φ y) M) X M)
      (transportFoldS lo cl tr tp tin tout (X.map φ) M)
  | [], _ => HEq.rfl
  | x :: X, M => by
      have hw := foldWord_map φ lo tr X M
      have ht := trW_map φ tr X M
      have hl : [lo (trW (fun y => tr (φ y)) X M) (φ x)] = [lo (trW tr (X.map φ) M) (φ x)] := by rw [ht]
      refine heq_comp_of_heq ?_ ?_ ?_ ?_ ?_
      · simp only [hw, ht]
      · simp only [hw, ht]
      · simp only [hw, ht]
      · refine heq_tensor_of_heq hl hl ?_ ?_ (heq_id_of_eq hl) (heq_transportFoldS_map X M)
        · simp only [hw]
        · simp only [hw, ht]
      · refine heq_tensor_of_heq ?_ ?_ hw hw ?_ (heq_id_of_eq hw)
        · simp only [ht]
        · simp only [ht]
        · exact heq_transportLeafS_of_eq lo cl tr tp tin tout (φ x) ht

/-- **The transport read, its letter maps read through a map of the letters, is the transport read of the mapped
word.** -/
theorem heq_transportReadS_map (X : Word) (M : ℕ) :
    HEq (transportReadS (S := S) (fun M y => lo M (φ y)) cl (fun y => tr (φ y)) (fun y => tp (φ y))
        (fun y M => tin (φ y) M) (fun y M => tout (φ y) M) X M)
      (transportReadS lo cl tr tp tin tout (X.map φ) M) := by
  have hw := foldWord_map φ lo tr X M
  have ht := trW_map φ tr X M
  have hc : cl (trW (fun y => tr (φ y)) X M) = cl (trW tr (X.map φ) M) := by rw [ht]
  refine heq_comp_of_heq ?_ ?_ ?_ (heq_transportFoldS_map φ lo cl tr tp tin tout X M) ?_
  · simp only [hw]
  · simp only [hw, ht]
  · simp only [hw, ht]
  · refine heq_tensor_of_heq ?_ ?_ hw hw (heq_boundedRead_of_eq hc) (heq_id_of_eq hw)
    · simp only [ht]
    · simp only [ht]

/-- The transport read at mapped letters is the transport read of the mapped word. -/
theorem sigma_transportReadS_map (X : Word) (M : ℕ) :
    (⟨_, _, transportReadS (S := S) (fun M y => lo M (φ y)) cl (fun y => tr (φ y)) (fun y => tp (φ y))
        (fun y M => tin (φ y) M) (fun y M => tout (φ y) M) X M⟩ : Σ u v, OExpr S u v) =
      ⟨_, _, transportReadS lo cl tr tp tin tout (X.map φ) M⟩ :=
  sigma_of_heq (by rw [foldWord_map]) (by rw [foldWord_map, trW_map])
    (heq_transportReadS_map φ lo cl tr tp tin tout X M)

variable {lo cl tr tp tin tout}

/-- The transport read is determined by its letter maps, transitions and coupons. -/
theorem sigma_transportReadS_congr {lo' : ℕ → Letter → Fin n} {tr' : Letter → ℕ → ℕ}
    {tp' : Letter → ℕ → Fin S.coupons} {tin' : ∀ x M, S.input (tp' x M) = [lo' M x, cl M]}
    {tout' : ∀ x M, S.output (tp' x M) = [cl (tr' x M), lo' M x]} (hlo : lo = lo') (htr : tr = tr') (htp : tp = tp')
    (X : Word) (M : ℕ) :
    (⟨_, _, transportReadS lo cl tr tp tin tout X M⟩ : Σ u v, OExpr S u v) =
      ⟨_, _, transportReadS lo' cl tr' tp' tin' tout' X M⟩ := by
  subst hlo htr htp
  rfl

end Map

/-! ## The port words of the typed decorated program -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R n H} {lo : Letter → Fin n} {tl : Letter → H → Letter}

/-- **The port words of the typed decorated program are the typed words of the port words** (Lemma 13.25): the
port `(i, b)` of the erased program, typed at the left lift `l` (the decorated port in the opposite orientation). -/
theorem pw_typedDecoProgram (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (i : ℕ) (b : Bool)
    (l : H) :
    pw (eraseDecorated (typedDecoProgram T lo tl P)) (typedDecoPort T lo P (i, !b) l).1 b =
      typedWordAt T lo tl (pw (eraseDecorated P) i b) l := by
  have h := decoWordAt_typedDecoProgram (T := T) (lo := lo) (tl := tl) P i (!b) l
  rw [pw_erase, pw_erase]
  change ((decoWordAt (typedDecoProgram T lo tl P) (typedDecoPort T lo P (i, !b) l).1
    (typedDecoPort T lo P (i, !b) l).2).map Prod.fst) = _
  rw [h, map_fst_typedDecoPortWord hmate hdual]

end Ports

/-! ## The transports of the states on typed letters -/

section States

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (cur : ℕ → Prop) (m₀ : ℕ)

/-- **The untyped letter of a letter of the typed datum**: the name of its typed name, in its orientation. -/
def untypeL (y : Letter) : Letter := ((Nat.unpair y.1).1, y.2)

omit [StarRing L.K] in
/-- The untyped letter of a typed letter of the route is its canonical letter. -/
theorem untypeL_routeTypedLetter (x : Letter) (l : Equiv.Perm V) :
    untypeL (routeTypedLetter κ.names s x l) = canonLetter κ.names x := by
  simp [untypeL, routeTypedLetter, typedLetter, canonLetter]

omit [StarRing L.K] in
/-- **A typed word of the route read through its untyped letters is its canonical word.** -/
theorem map_untypeL_typedWordAt : ∀ (w : Word) (l : Equiv.Perm V),
    (typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) w l).map untypeL =
      w.map (canonLetter κ.names)
  | [], _ => rfl
  | x :: w, l => by
      rw [typedWordAt_cons, List.map_cons, map_untypeL_typedWordAt w, untypeL_routeTypedLetter, List.map_cons]

omit [StarRing L.K] in
/-- The letter before a state of a canonical letter is that of the letter. -/
theorem stateLo_canon (hn : 0 < κ.names.length) (M : ℕ) (x : Letter) :
    stateLo TD s M (canonLetter κ.names x) = stateLo TD s M x := by
  unfold stateLo
  rw [canonLetter_idem hn]

omit [StarRing L.K] in
variable (κ) in
/-- The transition of a state through a canonical letter is that through the letter. -/
theorem stateTr_canon (hn : 0 < κ.names.length) (x : Letter) (M : ℕ) :
    stateTr κ s cur m₀ (canonLetter κ.names x) M = stateTr κ s cur m₀ x M := by
  unfold stateTr routeTr
  rw [canonLetter_idem hn]

/-- The letter transport at a state of a canonical letter is that of the letter. -/
theorem stateTp_canon (hn : 0 < κ.names.length) (x : Letter) (M : ℕ) :
    stateTp TD H s hTC f conj cur m₀ (canonLetter κ.names x) M = stateTp TD H s hTC f conj cur m₀ x M := by
  simp only [stateTp, RouteCoupons.transIdx, canonLetter_idem hn]

/-- **The letter before a state of a typed letter**: that of its untyped letter. -/
def stateLoT (M : ℕ) (y : Letter) : Fin (2 * (typedNames V κ.names).length) := stateLo TD s M (untypeL y)

variable (κ) in
/-- **The transition of a state through a typed letter**: that through its untyped letter. -/
def stateTrT (y : Letter) (M : ℕ) : ℕ := stateTr κ s cur m₀ (untypeL y) M

/-- **The letter transport at a state of a typed letter**: that of its untyped letter. -/
def stateTpT (y : Letter) (M : ℕ) : Fin (TD.datum f conj).signature.coupons :=
  stateTp TD H s hTC f conj cur m₀ (untypeL y) M

variable {cur m₀}

/-- The inputs of the state transport coupon are the state letter of `M` at `y` followed by the
    closing letter. -/
theorem stateTpT_input (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1) (hm₀ : cur m₀) (y : Letter)
    (M : ℕ) :
    (TD.datum f conj).signature.input (stateTpT TD H s hTC f conj cur m₀ y M) =
      [stateLoT TD s M y, stateCl TD s cur m₀ M] :=
  stateTp_input TD H s hTC f conj hcs hm₀ (untypeL y) M

/-- The outputs of the state transport coupon are the closing letter of the transported state
    followed by the state letter of `M` at `y`. -/
theorem stateTpT_output (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
    (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (y : Letter) (M : ℕ) :
    (TD.datum f conj).signature.output (stateTpT TD H s hTC f conj cur m₀ y M) =
      [stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M), stateLoT TD s M y] :=
  stateTp_output TD H s hTC f conj hcs hct hm₀ (untypeL y) M

/-- **The transports of the states at typed letters are natural** at every typed letter whose untyped letter is the
canonical letter of a letter of `Q`, when the transports of the states are natural at the letters of `Q`. -/
theorem natural_stateTpT {laws : (TD.datum f conj).Laws} {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M)) :
    ∀ y, (∃ x, Q x ∧ untypeL y = canonLetter κ.names x) → ∀ M,
      (TD.datum f conj).NaturalCoupon laws (stateTpT TD H s hTC f conj cur m₀ y M) := by
  rintro y ⟨x, hx, hxy⟩ M
  unfold stateTpT
  rw [hxy, stateTp_canon TD H s hTC f conj cur m₀ C₀.names_pos x M]
  exact natural x hx M

variable (κ) in
/-- **The typed letter of a typed letter before a state** (Lemma 13.25): the typed letter of its untyped letter at
the lift before the letter. -/
def stateLetT (M : ℕ) (y : Letter) : Letter :=
  typedLetter s (canonLetter κ.names (untypeL y)) ((s (canonLetter κ.names (untypeL y)))⁻¹ * stateLift V M)

omit [StarRing L.K] in
/-- **The letter before a state of a typed letter** is the letter of its typed letter before the state. -/
theorem stateLoT_eq (M : ℕ) (y : Letter) : stateLoT TD s M y = TD.lo (stateLetT κ s M y) := rfl

omit [StarRing L.K] in
/-- **The dual of a typed letter at the state after it is the dual of its typed letter before the state**: the state
after the letter has the lift before the letter. -/
theorem stateLoT_far (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (M : ℕ) (y : Letter) :
    stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y) = TD.lo (dualLetter (stateLetT κ s M y)) := by
  have hdc : canonLetter κ.names (untypeL (dualLetter y)) = dualLetter (canonLetter κ.names (untypeL y)) := rfl
  unfold stateLoT stateTrT stateLetT stateLo stateTr
  rw [stateLift_typedName, hdc]
  generalize canonLetter κ.names (untypeL y) = c
  generalize stateLift V M = l
  obtain ⟨n, o⟩ := c
  have h2 : s (n, false) = (s (n, true))⁻¹ := mate (n, true)
  cases o
  · simp [typedLetter, dualLetter]
  · simp [typedLetter, dualLetter, h2]

omit [StarRing L.K] in
/-- **A typed word of the route is its own typed letters at the states along it** (Lemma 13.25): read from its
right end from a state whose lift is the lift after the word, every letter is the typed letter of its untyped letter
before the running state. -/
theorem typedLetR_typedWordAt (l : Equiv.Perm V) : ∀ (W : Word) (N : ℕ),
    stateLift V N = wordPerm (routeLifted TD f conj s).σ (W.map C₀.lo) * l →
      typedLetR (stateTrT κ s cur m₀) (stateLetT κ s)
          (typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) W l).reverse N =
        (typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) W l).reverse := by
  intro W
  induction W using List.reverseRecOn with
  | nil => intro N _; rfl
  | append_singleton W z ih =>
      intro N hN
      have hμ : stateLift V N = s (canonLetter κ.names z) *
          (wordPerm (routeLifted TD f conj s).σ (W.map C₀.lo) * l) := by
        rw [hN]
        simp only [List.map_append, wordPerm_append, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil,
          one_mul, routeLifted_σ_lo_canon TD f conj s C₀, mul_assoc]
      rw [typedWordAt_append, List.reverse_append, typedWordAt_cons, typedWordAt_nil, List.reverse_singleton,
        List.singleton_append, typedLetR_cons]
      have h1 : stateLetT κ s N
          (routeTypedLetter κ.names s z (wordPerm (routeLifted TD f conj s).σ (W.map C₀.lo) * l)) =
          routeTypedLetter κ.names s z (wordPerm (routeLifted TD f conj s).σ (W.map C₀.lo) * l) := by
        unfold stateLetT
        rw [untypeL_routeTypedLetter, canonLetter_idem C₀.names_pos, hμ, inv_mul_cancel_left]
        rfl
      have h2 : stateLift V (stateTrT κ s cur m₀
          (routeTypedLetter κ.names s z (wordPerm (routeLifted TD f conj s).σ (W.map C₀.lo) * l)) N) =
          wordPerm (routeLifted TD f conj s).σ (W.map C₀.lo) * l := by
        unfold stateTrT stateTr
        rw [stateLift_typedName, untypeL_routeTypedLetter, canonLetter_idem C₀.names_pos, hμ, inv_mul_cancel_left]
      rw [h1, ih _ h2]

/-- **The cap of a typed letter against its dual at a state** (Sections 13 and 14): the genuine cap of the dual
of its typed letter before the state. -/
def stateCapG (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (M : ℕ) (y : Letter) :
    OExpr (TD.datum f conj).signature [stateLoT TD s M y, stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y)] [] :=
  capAtCur (stateLoT TD s) (stateTrT κ s cur m₀) TD.lo (stateLetT κ s) (stateLoT_eq TD s) (stateLoT_far TD s mate)
    (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) M y

/-- **The cup of a gate of a typed letter at a state** (Section 13 and Lemma 14.37): the genuine cup of the dual of
its typed letter before the state. -/
def stateCupG (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (M : ℕ) (y : Letter) :
    OExpr (TD.datum f conj).signature [] [stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y), stateLoT TD s M y] :=
  cupAtCur (stateLoT TD s) (stateTrT κ s cur m₀) TD.lo (stateLetT κ s) (stateLoT_eq TD s) (stateLoT_far TD s mate)
    (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) M y

end States

/-! ## The transport entries at the typed datum -/

section Transport

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (hcanon : ∀ m, cur m → canonName κ.names m = m)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)

include hcs hct hm₀ hcanon hI in
/-- **At a transport entry of the route, the transport read of the states on typed letters is the typed image of the
entry** (Section 13 and Lemma 14.37): at a key whose port word is the typed source port word `Y N` at its left
lift, the last letter is the current `N` at the right lift `ρ` (its sort is trivial), so the transport read of the
states on the typed word of `Y` from the state `typedName V N ρ` is that on `Y` itself, the typed image of the
transport read of the entry (`typedImage_routeRead`). -/
theorem sigma_routeTransportRead {trLabel : ℕ} {rail : Letter → Bool}
    {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
    (htable : TransportTableRead (C₀.routeExpansion f conj rail table₀) (fun N => C₀.lo (N, false)) (routeTr κ)
      (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) trLabel)
    (hcurT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
      table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N)
    (ws : WordProgram) (P' : DecoProgram) (p q : ℕ × Bool)
    (e : OExpr (C₀.datum f conj).signature ((portWordAt ws p).map C₀.lo) ((portWordAt ws q).map C₀.lo))
    (he : table₀ trLabel (portWordAt ws p) (portWordAt ws q) = some e) (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ e) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (portWordAt ws p) (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)) :
    (⟨_, _, transportReadS (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
        (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
        (stateTpT_output TD H s hTC f conj hcs hct hm₀) (pw (eraseDecorated P') i (!fb)).dropLast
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
    (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
    (stateTp_output TD H s hTC f conj hcs hct hm₀) _ _).trans ?_
  rw [map_untypeL_typedWordAt]
  refine (sigma_transportReadS_map (canonLetter κ.names) (stateLo TD s) (stateCl TD s cur m₀) (stateTr κ s cur m₀)
    (stateTp TD H s hTC f conj cur m₀) (stateTp_input TD H s hTC f conj hcs hm₀)
    (stateTp_output TD H s hTC f conj hcs hct hm₀) Y _).symm.trans ?_
  refine (sigma_transportReadS_congr (tin' := stateTp_input TD H s hTC f conj hcs hm₀)
    (tout' := stateTp_output TD H s hTC f conj hcs hct hm₀)
    (funext fun M => funext fun x => stateLo_canon TD s C₀.names_pos M x)
    (funext fun x => funext fun M => stateTr_canon κ s cur m₀ C₀.names_pos x M)
    (funext fun x => funext fun M => stateTp_canon TD H s hTC f conj cur m₀ C₀.names_pos x M) Y _).trans ?_
  have hsE : (⟨_, _, e⟩ : Σ u v, OExpr (C₀.datum f conj).signature u v) = ⟨_, _, H.trRead f conj Y N⟩ :=
    sigma_of_heq (by rw [hp]; exact List.map_append ..) (by rw [hq]; rfl) hee
  have hU' : Expr.Untwisted (routeLifted TD f conj s).σ (H.trRead f conj Y N) := untwisted_of_sigma hsE hU
  refine (sigma_of_heq (word_routeFoldIn TD s f conj hcs hct (m₀ := m₀) Y N hN ρ)
    (word_routeFoldOut TD s f conj hcs hct (m₀ := m₀) Y N hN ρ)
    (typedImage_routeRead TD H s hTC f conj hcs hct hm₀ I hI Y N hN ρ hU')).symm.trans ?_
  exact sigma_typedImage_congr I ρ hsE.symm hU' hU

include hcs hct hm₀ hcanon hI in
/-- **A transport entry of the route is a transport node at the typed datum** (Section 13 and Lemma 14.37): at a key
whose port word is the typed source port word `Y N` at its left lift, the port word is the typed word of `Y` followed
by the current `N` at the right lift `ρ`, its letters are the typed letters of the letters of `Y`, of the class `Q` of
the travelling letters of the transport entries (`hQT`), the transport read of the states on it is the typed image of
the entry (`sigma_routeTransportRead`), and, the typed word being its own typed letters at the states along it, the
cap of it against its dual word is the genuine cap of its dual word. -/
theorem transportNodeT_route (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) {trLabel : ℕ} {rail : Letter → Bool}
    {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
    (htable : TransportTableRead (C₀.routeExpansion f conj rail table₀) (fun N => C₀.lo (N, false)) (routeTr κ)
      (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) trLabel)
    (hcurT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
      table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N)
    {Q : Letter → Prop}
    (hQT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
      table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → ∀ y ∈ Y, Q y)
    (ws : WordProgram) (P' : DecoProgram) (p q : ℕ × Bool)
    (e : OExpr (C₀.datum f conj).signature ((portWordAt ws p).map C₀.lo) ((portWordAt ws q).map C₀.lo))
    (he : table₀ trLabel (portWordAt ws p) (portWordAt ws q) = some e) (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ e) (i : ℕ) (fb : Bool)
    (hpw : pw (eraseDecorated P') i (!fb) = typedWordAt (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s)
      (portWordAt ws p) (leftLift (routeLifted TD f conj s).σ ((portWordAt ws p).map C₀.lo) ρ)) :
    TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate)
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
  · have h := sigma_routeTransportRead TD H s hTC f conj hcs hct hm₀ hcanon I hI htable hcurT ws P' p q e he ρ hU i fb
      hpw
    rwa [hsplit, List.dropLast_concat, lastCur_snoc] at h
  · exact sigma_unbendCap_typed (stateLoT TD s) (stateTrT κ s cur m₀) TD.lo (stateLetT κ s) (stateLoT_eq TD s)
      (stateLoT_far TD s mate) (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)))
      (typedLetR_typedWordAt TD s f conj _ Y (typedName V N ρ) (by rw [stateLift_typedName, hlN]))

end Transport

/-! ## The word handle at the typed datum of the route -/

section Handle

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (hcanon : ∀ m, cur m → canonName κ.names m = m)
  (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C₀ f conj)) (hI : I.coupon = routeTypedCoupon hTC)
  {trLabel : ℕ} {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo))}
  (htable : TransportTableRead (C₀.routeExpansion f conj rail table₀) (fun N => C₀.lo (N, false)) (routeTr κ)
    (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) trLabel)
  (hcurT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → cur N)
  {Q : Letter → Prop}
  (hQT : ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)),
    table₀ trLabel u v = some e → ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → ∀ y ∈ Y, Q y)
  (ws : WordProgram) {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
  {hsize : ∀ b, 0 < Mo.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P' : DecoProgram}
  {D' : DecoReading (TD.datum f conj)} {ET : EvenTables Mo hsize Λ val}
  {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
    SelWord (TD.datum f conj)}
  {carries : Fin (TD.datum f conj).signature.coupons → Bool} {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
  (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d)

include hcs hct hm₀ hcanon mate hI htable hcurT hQT in
/-- **The word handle at the typed datum of the route represents the typed images of the word nodes** (Section 13 and
Lemma 14.37): `memoHOS_rep` at the lifted letters of the route, with the transports of the
states on typed letters, their gates on the cups `stateCupG` and their caps the caps `stateCapG` of the duals of the
typed letters, the transport entries as transport nodes by `transportNodeT_route`. It holds under the tables of the
gates (`hgateE`, `hidE`, `hreadT`, `hSB`), the laws of the letters of the typed datum (their forced cups and caps with
their values, the diagonal law of the caps `hletterT`, the cups and caps of the duals of line letters line expressions),
the naturality of the transports of the states at the letters of the class `Q` of the travelling letters of the
transport entries (`hQT`), when the reading `D'` reads the typed letters (`hDlo`, `hDs`), and when the leaves represent
their full rows at their output words on line letters. The gate entries are asked only at the typed letters of the
letters of `Q`, the letters the transports travel through. -/
theorem memoHOS_rep_route_out_on
    {hF' : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a)}
    {leaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v),
      Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e → (TD.datum f conj).Perms →
        SelWord (TD.datum f conj) → Fin Mo.blocks → ET.Entry}
    {letterH : Letter → (TD.datum f conj).Perms → (decoAlg P' D').Sel → Fin Mo.blocks → ET.Entry} (W : WordLines Mo)
    (ML : MultLines Mo hsize)
    (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOut k g su).letters = (TD.datum f conj).signature.output k)
    (couponSel : CouponSelL laws couponOut carries Mo.isLine)
    (hFcup : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (cups : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (cupRep 1))
    (hsel : ∀ a, Expr.SelNodes carries
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (caps : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (capRep 1))
    (hbank : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e) (h : (TD.datum f conj).Perms)
      (su sv : SelWord (TD.datum f conj)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin Mo.blocks),
      (TD.datum f conj).ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr Mo e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines ET.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin (TD.datum f conj).letters)} (e : OExpr (TD.datum f conj).signature u v)
      (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e) (h : (TD.datum f conj).Perms)
      (su sv : SelWord (TD.datum f conj)) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin Mo.blocks),
      e.IsLeaf carries → (TD.datum f conj).ConsistentNode laws e ℓ → LineExpr Mo e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      ET.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hletter : ∀ a, ReadCupRep (laws := laws) (hsize := hsize) TD.lo
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) (decoAlg P' D') ET
      couponOut (letterH a) W [a])
    (isStrip : ℕ → Bool)
    (forcedT : ∀ l, l ≠ trLabel → isStrip l = false →
      ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)), table₀ l u v = some e →
        ∀ (ρ : Equiv.Perm V) (hU : Expr.Untwisted (routeLifted TD f conj s).σ e),
          ForcedR (TD.datum f conj) laws (LiftedLetters.typedImage I ρ e hU))
    (selT : ∀ l, l ≠ trLabel → isStrip l = false →
      ∀ (u v : Word) (e : OExpr (C₀.datum f conj).signature (u.map C₀.lo) (v.map C₀.lo)), table₀ l u v = some e →
        ∀ (ρ : Equiv.Perm V) (hU : Expr.Untwisted (routeLifted TD f conj s).σ e),
          Expr.SelNodes carries (LiftedLetters.typedImage I ρ e hU))
    (natural : ∀ x, Q x → ∀ M, (TD.datum f conj).NaturalCoupon laws (stateTp TD H s hTC f conj cur m₀ x M))
    (keeps : TransportKeepsS couponOut (stateLo TD s) (stateCl TD s cur m₀) (stateTp TD H s hTC f conj cur m₀))
    (hletterT : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 → readCapT laws TD.lo
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hF' [a] p = 0)
    (hcupL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    (hcapL : ∀ a : Letter, Mo.isLine (TD.lo a) →
      LineExpr Mo (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) (dualLetter a)))
    {Pt : ProbeTables Mo hsize Λ val} {Rd : ReadTables Pt ET}
    {gateE : Letter → ℕ → (TD.datum f conj).Perms → Pt.LEntry}
    {idE : (Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) → (TD.datum f conj).Perms →
      Fin Mo.blocks → Pt.Entry}
    (hgateE : ∀ (y : Letter), (∃ x, Q x ∧ untypeL y = canonLetter κ.names x) → ∀ (M' : ℕ)
      (h : (TD.datum f conj).Perms)
      (ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M')),
      (TD.datum f conj).ConsistentNode laws
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj mate) y M') ℓg →
      Pt.LRepresents (gateE y M' h)
        ([stateLoT TD s (stateTrT κ s cur m₀ y M') (dualLetter y)] ++
          ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M')] ++ [stateLoT TD s M' y]))
        (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
          (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
          (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj mate) y M') ℓg h))
    (hidE : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
      (t : (TD.datum f conj).Perms) (c : Fin Mo.blocks),
      Pt.Represents (idE x t c) (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c))
    (hreadT : ∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c' : Fin Mo.blocks)
      (r : Fin Pt.n), InLines ET.rep (Mo.readRow hsize [x] rfl c' (Pt.rep r)))
    (hSB : ∀ (Y : Word) (N : ℕ), PortNest.StripBank (fun y M => stateLoT TD s (stateTrT κ s cur m₀ y M) (dualLetter y))
      (fun y M => stateLoT TD s M y) (stateTrT κ s cur m₀) (portW := fun M => [stateCl TD s cur m₀ M])
      (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
        (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
        (stateCupG TD s f conj mate)) ML Pt Y.reverse N
      (SymPlGH.Evaluation.Odd.Record.Expr.id [stateCl TD s cur m₀ (innerPort (stateTrT κ s cur m₀) Y.reverse N)]) 1)
    (hDs : ∀ (g : (TD.datum f conj).Perms) (t : DecoLetter),
      ((D'.selOf g (DecoLetter.dual t)).2 : ℕ) = (D'.selOf g t).2)
    (hDlo : ∀ x, D'.lo x = TD.lo x)
    (Or Ir : ℕ → DecoSel (TD.datum f conj) (TD.datum f conj).Perms) :
    TypedHandleRepOn (R₀ := C₀.datum f conj) laws (routeLifted TD f conj s) I C₀.lo
      (C₀.lo_dual_datum (f := f) (conj := conj)) table₀ ws P' D' ET couponOut hr code W Or
      (fun c ρ off => TurnLettersT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo
          (routeTypedLetter κ.names s) ws TD.lo P' D' c ρ (Or off) ∧
        OracleShapeT (R₀ := C₀.datum f conj) (routeLifted TD f conj s) C₀.lo (routeTypedLetter κ.names s) ws P'
          trLabel isStrip Ir c ρ off (Or off))
      (fun c _ off h σ => InputCT (R₀ := C₀.datum f conj) P' D' trLabel Or Ir c off h σ)
      (memoHOS (R₀ := C₀.datum f conj) laws (routeLifted TD f conj s) I C₀.lo table₀ ws TD.lo
        (TD.lo_dual_datum (f := f) (conj := conj)) hF' P' D' ET couponOut carries leaf letterH (stateCl TD s cur m₀)
        (stateTrT κ s cur m₀) trLabel hr Pt Rd gateE idE Or Ir) :=
  memoHOS_rep_out_on (cupG := stateCupG TD s f conj mate) (capG := stateCapG TD s f conj mate) code hr W ML
    (lo_routeTypedLetter TD f conj s C₀) (routeLifted_σ_lo_dual TD f conj s C₀ mate)
    (routeTypedLetter_dual TD f conj s C₀ mate) (fun ρ a => by rw [hI]; exact routeTypedCoupon_cup_lo hTC mate ρ a)
    (fun ρ a => by rw [hI]; exact routeTypedCoupon_cap_lo hTC mate ρ a) couponLetters couponSel hFcup cups hsel caps
    hbank hleaf hletter isStrip forcedT selT (natural_stateTpT TD H s hTC f conj natural)
    (fun y N g s₀ s₁ h₀ h₁ => keeps (untypeL y) N g s₀ s₁ h₀ h₁)
    (forced_cupAtCur (stateLoT_eq TD s) (stateLoT_far TD s mate) hFcup)
    (forced_capAtCur (stateLoT_eq TD s) (stateLoT_far TD s mate) hF')
    (mapRep_cupAtCur (stateLoT_eq TD s) (stateLoT_far TD s mate) cups)
    (mapRep_capAtCur (stateLoT_eq TD s) (stateLoT_far TD s mate) caps)
    (pieceCapT_capAtCur (stateLoT_eq TD s) (stateLoT_far TD s mate) hF' caps hletterT)
    (fun y N => by
      rw [stateLoT_far TD s mate, stateLoT_eq TD s, TD.datum_letterDim, TD.datum_letterDim, TD.lo_dual, TD.dim_dual])
    (fun p hp => (lineExpr_castTarget _ _).mpr (hcupL (stateLetT κ s p.1 p.2) hp))
    hcapL hgateE hidE hreadT hSB hDs hDlo
    (fun p q e he ρ hU i fb hpw =>
      transportNodeT_route TD H s hTC f conj hcs hct hm₀ hcanon I hI mate htable hcurT hQT ws P' p q e he ρ hU i fb
        hpw)
    Or Ir

end Handle

end SymPlGH.Record.Direct

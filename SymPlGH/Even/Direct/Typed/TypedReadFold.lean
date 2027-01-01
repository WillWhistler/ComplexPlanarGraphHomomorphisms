module

public import SymPlGH.Even.Direct.Typed.TypedWordNodes
public import SymPlGH.Even.Direct.RouteCore.RouteCoreProbe

/-!
# The typed read gates of the strips

Lemma 14.37 (a word subdivision is the read gate of its letters on one gate family)
and Lemma 14.37, at the lifts of the letters.

A gate family of the untyped datum keeps its leg ports and has untwisted gates. At the typed datum a typed port of a leg
is the typed word of a leg port at a left lift; a typed letter of a good letter at the same lift meets it at a
*matched* pair (`Matched`). The typed gate family (`typedGate`) is the typed image of the untyped gate at a matched pair
and the cup extension elsewhere. At a matched pair it passes the typed port of the leg to the typed port of the leg at
the lift after the letter (`typedNext`). Its far letters are those of a line test of the typed datum, its dual letters
their duals (`TypedGateLaws`).

The gates of a typed read gate meet their letters at matched pairs only, so the typed image of the gate of a word of
good letters at a leg port is the gate of the typed word on the typed family (`sigma_typedImage_gateFold`), and so is
the typed image of the read gate (`sigma_typedImage_readFold`). The equalities are of expressions with their words, so
the words agree at the leaves of the expressions only (`sigma_comp`, `sigma_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typed gate family -/

section Family

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R R₀.letters H)
  (leg : List (Fin R₀.letters) → Prop) (good : Fin R₀.letters → Prop)

/-- **A matched typed letter and typed port** (Lemma 14.37 at the lifts): the port is the typed word of a leg port at a
left
lift, the letter the typed letter of a good letter at that lift. -/
def Matched (a' : Fin R.letters) (Q' : List (Fin R.letters)) : Prop :=
  ∃ x : List (Fin R₀.letters) × H × Fin R₀.letters, leg x.1 ∧ good x.2.2 ∧ Q' = T.word x.1 x.2.1 ∧
    a' = T.lo x.2.1 x.2.2

variable (lineT : Fin R.letters → Bool) (ℓ₀T : Fin R.letters)

open Classical in
/-- **The port after a typed gate**: at a matched pair the typed port of the leg at the lift after the letter, at any
other pair the cup extension of the port. -/
def typedNext (a' : Fin R.letters) (Q' : List (Fin R.letters)) : List (Fin R.letters) :=
  if h : Matched T leg good a' Q' then T.word h.choose.1 (T.σ h.choose.2.2 * h.choose.2.1)
  else dualOf R lineT ℓ₀T a' :: (Q' ++ [farOf lineT ℓ₀T a'])

variable (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- **The laws of a gate family at the lifts** (Lemma 14.37): the gates keep the leg ports and are untwisted, a
good letter is its own far letter, the leg ports and a good letter with its dual letter do not move the lifts, the
typed letters of the good letters pass the line test of the typed datum, the dual of a typed good letter is the typed
dual letter at the lift after it, and a typed letter determines its letter and its lift. -/
structure TypedGateLaws : Prop where
  fix : ∀ a P, leg P → nextPort a P = P
  far_good : ∀ a, good a → far a = a
  perm_leg : ∀ P, leg P → wordPerm T.σ P = 1
  perm_dual : ∀ a, good a → T.σ (dualL a) = (T.σ a)⁻¹
  line_good : ∀ l a, good a → lineT (T.lo l a) = true
  dual_good : ∀ l a, good a → R.dual (T.lo l a) = T.lo (T.σ a * l) (dualL a)
  inj : ∀ l l' a a', T.lo l a = T.lo l' a' → l = l' ∧ a = a'
  untwisted : ∀ a Q, Expr.Untwisted T.σ (gate a Q)

variable {T leg good lineT ℓ₀T far dualL nextPort gate}

/-- A leg port does not move its right lift. -/
theorem TypedGateLaws.leftLift_leg (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {P : List (Fin R₀.letters)} (hP : leg P) (l : H) : leftLift T.σ P l = l := by
  rw [leftLift, laws.perm_leg P hP, inv_one, one_mul]

/-- The dual letter of a good letter reads its right lift at the lift after the letter. -/
theorem TypedGateLaws.leftLift_dual (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {a : Fin R₀.letters} (ha : good a) (l : H) : leftLift T.σ [dualL a] l = T.σ a * l := by
  rw [leftLift, wordPerm_cons, wordPerm_nil, one_mul, laws.perm_dual a ha, inv_inv]

/-- A typed good letter is its own far letter. -/
theorem TypedGateLaws.farOf_lo (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) {a : Fin R₀.letters}
    (ha : good a) (l : H) : farOf lineT ℓ₀T (T.lo l a) = T.lo l a :=
  farOf_of_line (laws.line_good l a ha)

/-- The dual letter of a typed good letter is the typed dual letter at the lift after it. -/
theorem TypedGateLaws.dualOf_lo (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) {a : Fin R₀.letters}
    (ha : good a) (l : H) : dualOf R lineT ℓ₀T (T.lo l a) = T.lo (T.σ a * l) (dualL a) := by
  rw [dualOf, laws.farOf_lo ha, laws.dual_good l a ha]

/-- **The typed words of the typing determine their words.** -/
theorem TypedGateLaws.word_inj (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) :
    ∀ (w w' : List (Fin R₀.letters)) (l : H), T.word w l = T.word w' l → w = w'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [LiftedLetters.word] at h
  | _ :: _, [], _, h => by simp [LiftedLetters.word] at h
  | a :: w, a' :: w', l, h => by
      simp only [LiftedLetters.word, List.cons.injEq] at h
      obtain ⟨-, rfl⟩ := laws.inj _ _ _ _ h.1
      rw [laws.word_inj w w' _ h.2]

/-- The data of a matched pair of a typed good letter and a typed port of a leg are its letter, its leg port and its
lift. -/
theorem TypedGateLaws.choose_matched (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {P : List (Fin R₀.letters)} {l : H} {a : Fin R₀.letters} (h : Matched T leg good (T.lo l a) (T.word P l)) :
    h.choose = (P, l, a) := by
  have hs := h.choose_spec
  generalize h.choose = x at hs ⊢
  obtain ⟨P', l', a'⟩ := x
  obtain ⟨-, -, hQ, hl⟩ := hs
  obtain ⟨rfl, rfl⟩ := laws.inj _ _ _ _ hl
  rw [laws.word_inj P P' l hQ]

/-- **The port after a typed gate at a matched pair** is the typed port of the leg at the lift after the letter. -/
theorem TypedGateLaws.typedNext_matched (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {P : List (Fin R₀.letters)} (hP : leg P) {a : Fin R₀.letters} (ha : good a) (l : H) :
    typedNext T leg good lineT ℓ₀T (T.lo l a) (T.word P l) = T.word P (T.σ a * l) := by
  have h : Matched T leg good (T.lo l a) (T.word P l) := ⟨(P, l, a), hP, ha, rfl, rfl⟩
  rw [typedNext, dite_eq_left h, laws.choose_matched h]

/-- The source word of the typed image of a gate at a leg port is the typed port of the leg. -/
theorem TypedGateLaws.typedGate_source (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {P : List (Fin R₀.letters)} (hP : leg P) {l : H} {Q' : List (Fin R.letters)} (hQ : Q' = T.word P l) :
    T.word P (leftLift T.σ P l) = Q' := by
  rw [laws.leftLift_leg hP, hQ]

/-- **The target word of the typed image of a gate at a matched pair** is the far letter, the typed port of the leg at
the lift after the letter and the dual letter. -/
theorem TypedGateLaws.typedGate_target (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {P : List (Fin R₀.letters)} (hP : leg P) {a : Fin R₀.letters} (ha : good a) {l : H} {a' : Fin R.letters}
    (ha' : a' = T.lo l a) :
    T.word ([far a] ++ (nextPort a P ++ [dualL a])) (leftLift T.σ ([far a] ++ (nextPort a P ++ [dualL a])) l) =
      [farOf lineT ℓ₀T a'] ++ (T.word P (T.σ a * l) ++ [dualOf R lineT ℓ₀T a']) := by
  subst ha'
  rw [← leftLift_eq_of_untwisted (laws.untwisted a P) l, laws.leftLift_leg hP, laws.fix a P hP, laws.far_good a ha,
    laws.farOf_lo ha, laws.dualOf_lo ha, List.singleton_append, LiftedLetters.word, LiftedLetters.word_append,
    laws.perm_leg P hP, one_mul]
  rfl

variable (T leg good lineT ℓ₀T far dualL nextPort gate)

open Classical in
/-- **The typed gate family** (Lemma 14.37 at the lifts): at a matched pair the typed image of the gate of the
letter at the leg port, read at the lift of the pair; at any other pair the cup extension of the port. -/
def typedGate (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) {mat : ∀ k, Matrix
    (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K} (I : T.CouponImage mat)
    (a' : Fin R.letters) (Q' : List (Fin R.letters)) :
    OExpr R.signature Q'
      ([farOf lineT ℓ₀T a'] ++ (typedNext T leg good lineT ℓ₀T a' Q' ++ [dualOf R lineT ℓ₀T a'])) :=
  if h : Matched T leg good a' Q' then
    castSource (laws.typedGate_source h.choose_spec.1 h.choose_spec.2.2.1)
      (castTarget (by
          rw [typedNext, dite_eq_left h]
          exact laws.typedGate_target h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2.2)
        (LiftedLetters.typedImage I h.choose.2.1 (gate h.choose.2.2 h.choose.1) (laws.untwisted _ _)))
  else castTarget (by rw [typedNext, dite_eq_right h]) (cupGate R lineT ℓ₀T a' Q')

variable {T leg good lineT ℓ₀T far dualL nextPort gate}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat)

/-- **The typed gate at a matched pair is the typed image of the gate**, with their words. -/
theorem TypedGateLaws.sigma_typedGate_matched (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {P : List (Fin R₀.letters)} (hP : leg P) {a : Fin R₀.letters} (ha : good a) (l : H) :
    (⟨_, _, typedGate T leg good lineT ℓ₀T far dualL nextPort gate laws I (T.lo l a) (T.word P l)⟩ :
        Σ u v, OExpr R.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I l (gate a P) (laws.untwisted a P)⟩ := by
  have h : Matched T leg good (T.lo l a) (T.word P l) := ⟨(P, l, a), hP, ha, rfl, rfl⟩
  rw [typedGate, dite_eq_left h]
  refine (sigma_castSource _ _).trans ((sigma_castTarget _ _).trans ?_)
  have key : ∀ (x : List (Fin R₀.letters) × H × Fin R₀.letters), x = (P, l, a) →
      ∀ hU : Expr.Untwisted T.σ (gate x.2.2 x.1),
        (⟨_, _, LiftedLetters.typedImage I x.2.1 (gate x.2.2 x.1) hU⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I l (gate a P) (laws.untwisted a P)⟩ := by
    rintro x rfl hU
    rfl
  exact key _ (laws.choose_matched h) _

/-! ## The typed words of a word of good letters -/

/-- A word of good letters is its own far word. -/
theorem TypedGateLaws.map_far_good (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {W : List (Fin R₀.letters)} (hW : ∀ a ∈ W, good a) : W.map far = W :=
  (List.map_congr_left fun a ha => laws.far_good a (hW a ha)).trans (List.map_id W)

/-- The typed word of a word of good letters is its own far word at the typed datum. -/
theorem TypedGateLaws.map_farOf_word (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) :
    ∀ (W : List (Fin R₀.letters)), (∀ a ∈ W, good a) → ∀ l : H,
      (T.word W l).map (farOf lineT ℓ₀T) = T.word W l
  | [], _, _ => rfl
  | a :: W, hW, l => by
      have hW' : ∀ b ∈ W, good b := fun b hb => hW b (List.mem_cons_of_mem a hb)
      change farOf lineT ℓ₀T (T.lo l a) :: (T.word W (T.σ a * l)).map (farOf lineT ℓ₀T) =
        T.lo l a :: T.word W (T.σ a * l)
      rw [laws.farOf_lo (hW a List.mem_cons_self), TypedGateLaws.map_farOf_word laws W hW' (T.σ a * l)]

/-- **The inner port of a typed word of good letters at a typed port of a leg** is the typed port of the leg at the
lift after the word. -/
theorem TypedGateLaws.innerPort_typed (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) :
    ∀ (W : List (Fin R₀.letters)), (∀ a ∈ W, good a) → ∀ (P : List (Fin R₀.letters)), leg P → ∀ l : H,
      innerPort (typedNext T leg good lineT ℓ₀T) (T.word W l) (T.word P l) = T.word P (wordPerm T.σ W * l)
  | [], _, _, _, l => by rw [wordPerm_nil, one_mul]; rfl
  | a :: W, hW, P, hP, l => by
      have hW' : ∀ b ∈ W, good b := fun b hb => hW b (List.mem_cons_of_mem a hb)
      change innerPort (typedNext T leg good lineT ℓ₀T) (T.word W (T.σ a * l))
        (typedNext T leg good lineT ℓ₀T (T.lo l a) (T.word P l)) = _
      rw [laws.typedNext_matched hP (hW a List.mem_cons_self) l,
        TypedGateLaws.innerPort_typed laws W hW' P hP (T.σ a * l), wordPerm_cons, mul_assoc]

/-- The reversed dual word of a word of good letters has the inverse permutation. -/
theorem TypedGateLaws.wordPerm_dualRev (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) :
    ∀ (W : List (Fin R₀.letters)), (∀ a ∈ W, good a) →
      wordPerm T.σ ((W.map dualL).reverse) = (wordPerm T.σ W)⁻¹
  | [], _ => by simp
  | a :: W, hW => by
      have hW' : ∀ b ∈ W, good b := fun b hb => hW b (List.mem_cons_of_mem a hb)
      rw [List.map_cons, List.reverse_cons, wordPerm_append, wordPerm_cons, wordPerm_nil, one_mul,
        TypedGateLaws.wordPerm_dualRev laws W hW', wordPerm_cons, laws.perm_dual a (hW a List.mem_cons_self),
        mul_inv_rev]

/-- The reversed dual word of a word of good letters reads its right lift at the lift after the word. -/
theorem TypedGateLaws.leftLift_dualRev (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {W : List (Fin R₀.letters)} (hW : ∀ a ∈ W, good a) (l : H) :
    leftLift T.σ ((W.map dualL).reverse) l = wordPerm T.σ W * l := by
  rw [leftLift, laws.wordPerm_dualRev W hW, inv_inv]

/-- **The typed reversed dual word of a word of good letters** is the reversed word of the duals of its typed
letters. -/
theorem TypedGateLaws.word_dualRev (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) :
    ∀ (W : List (Fin R₀.letters)), (∀ a ∈ W, good a) → ∀ l : H,
      T.word ((W.map dualL).reverse) (wordPerm T.σ W * l) = ((T.word W l).map (dualOf R lineT ℓ₀T)).reverse
  | [], _, _ => rfl
  | a :: W, hW, l => by
      have hW' : ∀ b ∈ W, good b := fun b hb => hW b (List.mem_cons_of_mem a hb)
      rw [List.map_cons, List.reverse_cons, LiftedLetters.word_append, wordPerm_cons, mul_assoc,
        TypedGateLaws.word_dualRev laws W hW' (T.σ a * l), laws.wordPerm_dualRev W hW', inv_mul_cancel_left]
      change _ ++ [T.lo (T.σ a * l) (dualL a)] =
        ((dualOf R lineT ℓ₀T (T.lo l a)) :: (T.word W (T.σ a * l)).map (dualOf R lineT ℓ₀T)).reverse
      rw [List.reverse_cons, laws.dualOf_lo (hW a List.mem_cons_self)]

/-! ## The typed read gates -/

/-- **The typed image of the gate of a word of good letters at a leg port** (Lemma 14.37 at the lifts): it is the gate
of
the typed word at the typed port of the leg on the typed gate family, with their words. -/
theorem TypedGateLaws.sigma_typedImage_gateFold (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) :
    ∀ (W : List (Fin R₀.letters)), (∀ a ∈ W, good a) → ∀ (P : List (Fin R₀.letters)), leg P → ∀ (l : H)
      (hU : Expr.Untwisted T.σ (gateFold far dualL nextPort gate W P)),
      (⟨_, _, LiftedLetters.typedImage I l (gateFold far dualL nextPort gate W P) hU⟩ :
          Σ u v, OExpr R.signature u v) =
        ⟨_, _, gateFold (farOf lineT ℓ₀T) (dualOf R lineT ℓ₀T) (typedNext T leg good lineT ℓ₀T)
          (typedGate T leg good lineT ℓ₀T far dualL nextPort gate laws I) (T.word W l) (T.word P l)⟩
  | [], _, _, hP, l, _ => sigma_id (by rw [laws.leftLift_leg hP])
  | a :: W, hW, P, hP, l, hU => by
      have ha : good a := hW a List.mem_cons_self
      have hW' : ∀ b ∈ W, good b := fun b hb => hW b (List.mem_cons_of_mem a hb)
      have hP₁ : leg (nextPort a P) := by rw [laws.fix a P hP]; exact hP
      refine sigma_comp (laws.sigma_typedGate_matched I hP ha l).symm ?_
      refine (sigma_bendCastExpr _ _ _).trans (sigma_tensor (sigma_id ?_)
        ((sigma_bendCastExpr _ _ _).trans (sigma_tensor ?_ (sigma_id ?_))))
      · have h1 : leftLift T.σ ([far a] ++ (nextPort a P ++ [dualL a])) l = l := by
          rw [laws.fix a P hP, laws.far_good a ha, leftLift_append, leftLift_append, laws.leftLift_dual ha,
            laws.leftLift_leg hP, leftLift, wordPerm_cons, wordPerm_nil, one_mul, inv_mul_cancel_left]
        have h2 := (leftLift_eq_of_untwisted hU.2 l).symm.trans h1
        rw [← leftLift_append]
        erw [h2]
        rw [laws.far_good a ha, laws.farOf_lo ha]
        rfl
      · rw [laws.leftLift_dual ha]
        have hX : T.word (nextPort a P) (T.σ a * l) = typedNext T leg good lineT ℓ₀T (T.lo l a) (T.word P l) := by
          rw [laws.fix a P hP, laws.typedNext_matched hP ha l]
        exact (TypedGateLaws.sigma_typedImage_gateFold laws W hW' (nextPort a P) hP₁ (T.σ a * l) _).trans
          (congrArg (fun X => (⟨_, _, gateFold (farOf lineT ℓ₀T) (dualOf R lineT ℓ₀T) (typedNext T leg good lineT ℓ₀T)
            (typedGate T leg good lineT ℓ₀T far dualL nextPort gate laws I) (T.word W (T.σ a * l)) X⟩ :
              Σ u v, OExpr R.signature u v)) hX)
      · rw [laws.leftLift_dual ha, laws.dualOf_lo ha]
        rfl

/-- **The typed image of the read gate of a word of good letters at a leg port** (Lemma 14.37 at the lifts): it
is the read gate of the typed word at the typed port of the leg on the typed gate family, with their words. -/
theorem TypedGateLaws.sigma_typedImage_readFold (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {W : List (Fin R₀.letters)} (hW : ∀ a ∈ W, good a) {Q : List (Fin R₀.letters)} (hQ : leg Q) (l : H)
    (hU : Expr.Untwisted T.σ (readFold far dualL nextPort gate W Q)) :
    (⟨_, _, LiftedLetters.typedImage I l (readFold far dualL nextPort gate W Q) hU⟩ :
        Σ u v, OExpr R.signature u v) =
      ⟨_, _, readFold (farOf lineT ℓ₀T) (dualOf R lineT ℓ₀T) (typedNext T leg good lineT ℓ₀T)
        (typedGate T leg good lineT ℓ₀T far dualL nextPort gate laws I) (T.word W l) (T.word Q l)⟩ := by
  refine sigma_comp ?_ ((sigma_bendCastExpr _ _ _).trans (sigma_tensor ?_
    ((sigma_bendCastExpr _ _ _).trans (sigma_tensor ?_ ?_))))
  · rw [typedImage_castTarget]
    exact (sigma_castTarget _ _).trans
      ((laws.sigma_typedImage_gateFold I W hW Q hQ l _).trans (sigma_castTarget _ _).symm)
  · rw [typedImage_readsOn]
    refine sigma_readsOn ?_
    have e := leftLift_eq_of_untwisted hU l
    rw [← leftLift_append, ← e, laws.leftLift_leg hQ, laws.map_far_good hW, laws.map_farOf_word W hW l]
  · refine sigma_id ?_
    rw [innerPort_fixed nextPort (fun a => laws.fix a Q hQ) W, laws.leftLift_dualRev hW, laws.leftLift_leg hQ,
      laws.innerPort_typed W hW Q hQ l]
  · rw [typedImage_readsOn]
    exact sigma_readsOn (by rw [laws.leftLift_dualRev hW, laws.word_dualRev W hW l])

end Family

end SymPlGH.Record.Direct

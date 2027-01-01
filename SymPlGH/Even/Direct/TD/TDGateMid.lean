module

public import SymPlGH.Even.Direct.TD.TDStripMid
public import SymPlGH.Even.Direct.Route.RouteSelections
public import SymPlGH.Even.Direct.Route.RouteLeafOutputs
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Even.Direct.Route.RouteLeafWordsOld

/-!
# The gate law of the strips

Lemma 14.37 (a word subdivision is the read gate of its letters on one gate
family; the enlarged leg `[Aᵛ, Aᵛ, A]`: the left rail and the leg port pass every letter, the right rail is
closed by its cap and opened again by its cup), at the lifts of the letters (Lemma 14.24).

The consistent labels of a forced expression at the lifts are `1` at every node (`topsOne_of_liftConsistent`), so its
output selected word at a lift is the one with no label (`outSelP`, `outSelL_eq_outSelP`). By kind, a passage
`[a, b] → [b, a]` of a letter `b` of permutation one swaps the two selected letters with their slots
(`couponOutLOf_pass`), and a cup outputs its first leg at its first slot (`couponOutLOf_cup`). Through the gate of a
letter on the enlarged leg (`gateY`) the left rail passes the letter with its slot (`outSelP_leftPass`), and so does the
leg port through the leg of the strip (`outSelP_legMid`), and the right rail is consumed by the cap of the rail and
output by its cup (`outSelP_rightPass`): the middle of the output is the input with its last letter at its first slot
(`outSelP_gateY_mid`, `railReset`). The gates of the strips of the route at the leg ports are these gates
(`sigma_stripGate_leg`), so the untyped gate law holds (`RouteIslandC.gateMidL_of_stripGate`); the typed gate at a
matched pair is the typed image of the gate, untyped its output is the output at the lifts, and the gate law `GateMid`
of the strips follows (`RouteIslandC.gateMid_of_gateMidL`). At the island data of the route this is
`routeIslandCReplayOld_gateMid`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Labels of root `1` everywhere -/

section Tops

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ}

/-- **Labels of root `1` at every node** and no reader. -/
def TopsOne : ∀ {u v : List (Fin n)} (e : OExpr S u v), Expr.Labels G readers e → Prop
  | _, _, .coupon _, g => g = 1
  | _, _, .id _, g => g = 1
  | _, _, .read _, _ => False
  | _, _, .comp f g, ℓ => ℓ.1 = 1 ∧ TopsOne f ℓ.2.1 ∧ TopsOne g ℓ.2.2
  | _, _, .tensor f g, ℓ => ℓ.1 = 1 ∧ TopsOne f ℓ.2.1 ∧ TopsOne g ℓ.2.2

/-- An expression whose tops are one has top one. -/
theorem top_of_topsOne : ∀ {u v : List (Fin n)} (e : OExpr S u v) (ℓ : Expr.Labels G readers e),
    TopsOne e ℓ → Expr.top e ℓ = 1
  | _, _, .coupon _, _, h => h
  | _, _, .id _, _, h => h
  | _, _, .read _, _, h => h.elim
  | _, _, .comp _ _, _, h => h.1
  | _, _, .tensor _ _, _, h => h.1

end Tops

/-! ## Output selected words at labels of root `1` -/

section Plain

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)

/-- **The output selected word at a right lift with no label**: every coupon at the label `1`, no move at a tensor
product. -/
def outSelP : H → ∀ {u v : List (Fin n)}, OExpr S u v → TSel readers → TSel readers
  | ρ, _, _, .coupon k, tu => couponOutL ρ k 1 tu
  | _, _, _, .id _, tu => tu
  | _, _, _, .read _, tu => tu
  | ρ, _, _, .comp f g, tu => outSelP ρ g (outSelP ρ f tu)
  | ρ, _, _, .tensor (u := u) (v' := v') f g, tu =>
      outSelP (leftLift T.σ v' ρ) f (tu.take u.length) ++ outSelP ρ g (tu.drop u.length)

/-- **At labels of root `1` the output selected word at a lift is the one with no label.** -/
theorem outSelL_eq_outSelP : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v)
    (ℓ : Expr.Labels R.Perms readers e), TopsOne e ℓ → ∀ tu : TSel readers,
      T.outSelL readers hreaders couponOutL ρ e ℓ tu = outSelP T couponOutL ρ e tu
  | ρ, _, _, .coupon k, g, h, tu => by
      change couponOutL ρ k g tu = couponOutL ρ k 1 tu
      rw [show g = 1 from h]
  | _, _, _, .id _, _, _, _ => rfl
  | _, _, _, .read _, _, h, _ => h.elim
  | ρ, _, _, .comp f g, ℓ, h, tu => by
      change T.outSelL readers hreaders couponOutL ρ g ℓ.2.2 (T.outSelL readers hreaders couponOutL ρ f ℓ.2.1 tu) =
        outSelP T couponOutL ρ g (outSelP T couponOutL ρ f tu)
      rw [outSelL_eq_outSelP ρ f ℓ.2.1 h.2.1, outSelL_eq_outSelP ρ g ℓ.2.2 h.2.2]
  | ρ, _, _, .tensor (u := u) (v' := v') f g, ℓ, h, tu => by
      change T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
          (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) ++
        T.outSelL readers hreaders couponOutL ρ g ℓ.2.2 (tu.drop u.length) = _
      rw [top_of_topsOne g ℓ.2.2 h.2.2, T.moveSel_one readers hreaders, outSelL_eq_outSelP _ f ℓ.2.1 h.2.1,
        outSelL_eq_outSelP ρ g ℓ.2.2 h.2.2]
      rfl

variable {T couponOutL}

/-- The output with no label has the output letters, when the coupons' do. -/
theorem letters_outSelP (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = S.input k →
      TSel.letters (couponOutL ρ k g tu) = S.output k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (tu : TSel readers), TSel.letters tu = u →
      TSel.letters (outSelP T couponOutL ρ e tu) = v
  | ρ, _, _, .coupon k, tu, h => couponLettersL ρ k 1 tu h
  | _, _, _, .id _, _, h => h
  | _, _, _, .read _, _, h => h
  | ρ, _, _, .comp f g, tu, h =>
      letters_outSelP couponLettersL ρ g _ (letters_outSelP couponLettersL ρ f tu h)
  | ρ, _, _, .tensor (u := u) (v' := v') f g, tu, h => by
      change TSel.letters (outSelP T couponOutL _ f _ ++ outSelP T couponOutL ρ g _) = _
      rw [TSel.letters_append, letters_outSelP couponLettersL _ f _ (by rw [TSel.letters_take, h, List.take_left' rfl]),
        letters_outSelP couponLettersL ρ g _ (by rw [TSel.letters_drop, h, List.drop_left' rfl])]

/-- Expressions equal with their words have the same output with no label. -/
theorem outSelP_of_sigma {u v u' v' : List (Fin n)} {e₁ : OExpr S u v} {e₂ : OExpr S u' v'}
    (h : (⟨u, v, e₁⟩ : Σ a b, OExpr S a b) = ⟨u', v', e₂⟩) (ρ : H) :
    outSelP T couponOutL ρ e₁ = outSelP T couponOutL ρ e₂ := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₃
  rfl

end Plain


/-! ## The slots through the gate of a letter on the enlarged leg -/

section Trace

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {readers : Fin n → ℕ} {S : CouponSignature n}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}
  (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = S.input k →
    TSel.letters (couponOutL ρ k g tu) = S.output k)
  {lo : Letter → Fin n} {A : ℕ}
  {rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z]}
  {cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)]}
  {cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] []}
  (hrot : ∀ ρ z (x y : Σ a : Fin n, Fin (readers a)), x.1 = lo z → y.1 = lo (A, true) →
    outSelP T couponOutL ρ (rot z) [x, y] = [y, x])

/-- A typed selection with two letters is a pair of slots of those letters. -/
theorem tsel_pair {tw : TSel readers} {a b : Fin n} (h : TSel.letters tw = [a, b]) :
    ∃ x y, tw = [x, y] ∧ x.1 = a ∧ y.1 = b := by
  match tw, h with
  | [x, y], h =>
      simp only [TSel.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      exact ⟨x, y, rfl, h.1, h.2⟩

/-- A typed selection with no letters is empty. -/
theorem tsel_nil {tw : TSel readers} (h : TSel.letters tw = []) : tw = [] :=
  List.map_eq_nil_iff.mp h

include couponLettersL hrot in
/-- **The leg of a strip keeps the slot of the dual rail**: `[Aᵛ] → [y, Aᵛ, yᵛ]`. -/
theorem outSelP_legMid (y : Letter) (ρ : H) (x : Σ a : Fin n, Fin (readers a)) (hx : x.1 = lo (A, true)) :
    ∃ c₁ c₂ : Σ a : Fin n, Fin (readers a), c₁.1 = lo y ∧ c₂.1 = lo (dualLetter y) ∧
      outSelP T couponOutL ρ (legMid lo A rot cup y) [x] = [c₁, x, c₂] := by
  obtain ⟨c₁, c₂, hc, h₁, h₂⟩ :=
    tsel_pair (letters_outSelP (T := T) couponLettersL (leftLift T.σ [lo (A, true)] ρ) (cup y) [] rfl)
  refine ⟨c₁, c₂, h₁, h₂, ?_⟩
  simp only [legMid, outSelP, List.length_nil, List.take_zero, List.drop_zero, hc, List.cons_append,
    List.nil_append, List.length_cons, zero_add, List.take_succ_cons, List.drop_succ_cons]
  rw [hrot ρ _ c₂ x h₂ hx]

include couponLettersL in
/-- The output selection of a cap is empty. -/
theorem outSelP_cap (ρ : H) (b : Letter) (tu : TSel readers) (h : TSel.letters tu = [lo (dualLetter b), lo b]) :
    outSelP T couponOutL ρ (cap b) tu = [] :=
  tsel_nil (letters_outSelP couponLettersL ρ (cap b) tu h)

include couponLettersL hrot in
/-- **The left rail passing a letter keeps its slot**: `[Aᵛ, y] → [y, Aᵛ]`. -/
theorem outSelP_leftPass (y : Letter) (ρ : H) (x c : Σ a : Fin n, Fin (readers a)) (hx : x.1 = lo (A, true))
    (hc : c.1 = lo y) :
    ∃ d : Σ a : Fin n, Fin (readers a), outSelP T couponOutL ρ (leftPass lo A rot cup cap y) [x, c] = [d, x] := by
  obtain ⟨d₁, d₂, hd, h₁, h₂⟩ :=
    tsel_pair (letters_outSelP (T := T) couponLettersL (leftLift T.σ [lo (A, true), lo y] ρ) (cup y) [] rfl)
  refine ⟨d₁, ?_⟩
  simp only [leftPass, outSelP, List.length_nil, List.take_zero, List.drop_zero, hd, List.cons_append,
    List.nil_append, List.length_cons, zero_add, List.take_succ_cons, List.drop_succ_cons]
  rw [hrot _ _ d₂ x h₂ hx]
  simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.drop_succ_cons, List.take_zero,
    List.drop_zero]
  rw [outSelP_cap couponLettersL ρ y [d₂, c] (by simp [h₂, hc])]

include couponLettersL in
/-- **The right rail passing a dual letter is opened again at its first slot**: `[yᵛ, A] → [A, yᵛ]`, the rail of the
output the first leg of the cup of the rail. -/
theorem outSelP_rightPass (h0 : 0 < readers (lo (A, false)))
    (hcup : ∀ ρ, ∃ r, outSelP T couponOutL ρ (cup (A, false)) [] = [⟨lo (A, false), ⟨0, h0⟩⟩, r])
    (y : Letter) (ρ : H) (c x : Σ a : Fin n, Fin (readers a)) (hc : c.1 = lo (dualLetter y))
    (hx : x.1 = lo (A, false)) :
    ∃ r : Σ a : Fin n, Fin (readers a),
      outSelP T couponOutL ρ (rightPass lo A rot cup cap y) [c, x] = [⟨lo (A, false), ⟨0, h0⟩⟩, r] := by
  obtain ⟨r₀, hr₀⟩ := hcup (leftLift T.σ [lo (dualLetter y), lo (A, false)] ρ)
  have hl₀ := letters_outSelP (T := T) couponLettersL (leftLift T.σ [lo (dualLetter y), lo (A, false)] ρ)
    (cup (A, false)) [] rfl
  rw [hr₀] at hl₀
  have hr₁ : r₀.1 = lo (A, true) := by
    simp only [TSel.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl₀
    exact hl₀.2
  obtain ⟨s₁, s₂, hs, -, h₂⟩ := tsel_pair (letters_outSelP (T := T) couponLettersL
    (leftLift T.σ [lo (A, false)] ρ) (rotSnake lo A rot cup cap y) [r₀, c] (by simp [hr₁, hc]))
  refine ⟨s₁, ?_⟩
  simp only [rightPass, outSelP, List.length_nil, List.take_zero, List.drop_zero, hr₀, List.cons_append,
    List.nil_append, List.length_cons, zero_add, List.take_succ_cons, List.drop_succ_cons, hs]
  rw [outSelP_cap couponLettersL ρ (A, false) [s₂, x] (by simp [h₂, hx]; rfl)]

include couponLettersL hrot in
/-- **The middle of the gate of a letter on the enlarged leg** (Lemma 14.37): on `[Aᵛ, Aᵛ, A]` the left rail and the leg
port keep their slots, and the right rail is the first leg of the cup of the rail, at its first slot. -/
theorem outSelP_gateY_mid (h0 : 0 < readers (lo (A, false)))
    (hcup : ∀ ρ, ∃ r, outSelP T couponOutL ρ (cup (A, false)) [] = [⟨lo (A, false), ⟨0, h0⟩⟩, r])
    (y : Letter) (ρ : H) (tu : TSel readers)
    (htu : TSel.letters tu = [lo (A, true), lo (A, true), lo (A, false)]) :
    ((outSelP T couponOutL ρ (gateY lo A rot cup cap y) tu).drop 1).take 3 = railReset readers tu := by
  obtain ⟨x₁, x₂, x₃, rfl, h₁, h₂, h₃⟩ : ∃ x₁ x₂ x₃ : Σ a : Fin n, Fin (readers a), tu = [x₁, x₂, x₃] ∧
      x₁.1 = lo (A, true) ∧ x₂.1 = lo (A, true) ∧ x₃.1 = lo (A, false) := by
    rcases tu with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, t⟩⟩⟩⟩ <;>
      simp only [TSel.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true, reduceCtorEq,
        and_false] at htu
    exact ⟨x₁, x₂, x₃, rfl, htu.1, htu.2.1, htu.2.2⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hm⟩ := outSelP_legMid couponLettersL hrot y
    (leftLift T.σ [lo (A, false)] ρ) x₂ h₂
  obtain ⟨d, hd⟩ := outSelP_leftPass (T := T) (rot := rot) (cup := cup) (cap := cap) couponLettersL hrot y
    (leftLift T.σ [lo (A, true), lo (A, false), lo (dualLetter y)] ρ) x₁ c₁ h₁ hc₁
  obtain ⟨r, hr⟩ := outSelP_rightPass (rot := rot) (cap := cap) couponLettersL h0 hcup y ρ c₂ x₃ hc₂ h₃
  simp only [gateY, outSelP, List.length_cons, List.length_nil, zero_add, List.take_succ_cons, List.drop_succ_cons,
    List.take_zero, List.drop_zero, List.cons_append, List.nil_append]
  rw [hm]
  simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.drop_succ_cons, List.take_zero,
    List.drop_zero, hd, hr]
  obtain ⟨a₃, i₃⟩ := x₃
  obtain rfl : a₃ = lo (A, false) := h₃
  show [x₁, x₂, ⟨lo (A, false), ⟨0, h0⟩⟩] = [x₁, x₂] ++ railReset readers [⟨lo (A, false), i₃⟩]
  simp only [railReset, h0, ↓reduceDIte, List.cons_append, List.nil_append]

end Trace

/-! ## Consistent labels of forced expressions at the lifts -/

section Consistent

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {n : ℕ} {S : CouponSignature n} {H : Type}
  [Group H] {dim : Fin n → ℕ} {σ : Fin n → H} {P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K}
  {B : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {good : Fin S.coupons → Prop}

/-- **The consistent labels at the lifts of an expression forced by natural coupons have root `1` everywhere**, when
the twists fix the label `1`. -/
theorem topsOne_of_liftConsistent (hgood : ∀ k, good k → ∀ ρ, R.LiftNatural laws dim σ P mat B ρ k)
    (hact : ∀ t, act t 1 = 1) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (ℓ : Expr.Labels R.Perms readers e), ForcedBy good e →
      R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ → TopsOne e ℓ
  | ρ, _, _, .coupon k, _, hF, h => h (hgood k hF ρ)
  | _, _, _, .id _, _, _, h => h
  | _, _, _, .read _, _, hF, _ => hF.elim
  | ρ, _, _, .comp f g, ℓ, hF, h => by
      have hf := topsOne_of_liftConsistent hgood hact ρ f ℓ.2.1 hF.1 h.1
      have hg := topsOne_of_liftConsistent hgood hact ρ g ℓ.2.2 hF.2 h.2.1
      refine ⟨?_, hf, hg⟩
      rw [h.2.2, top_of_topsOne f ℓ.2.1 hf, top_of_topsOne g ℓ.2.2 hg, hact, one_mul]
  | ρ, _, _, .tensor (v' := v') f g, ℓ, hF, h => by
      have hf := topsOne_of_liftConsistent hgood hact (leftLift σ v' ρ) f ℓ.2.1 hF.1 h.1
      have hg := topsOne_of_liftConsistent hgood hact ρ g ℓ.2.2 hF.2 h.2.1
      refine ⟨?_, hf, hg⟩
      rw [h.2.2, top_of_topsOne f ℓ.2.1 hf, top_of_topsOne g ℓ.2.2 hg, hact, one_mul]

end Consistent

/-! ## The passages and the cups by kind at the lifts -/

section Kinds

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters RT n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (hunlo : ∀ l a, un (T.lo l a) = a)
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (hpos : ∀ a, 0 < RT.readerCount a)

include hunlo in
/-- **A passage `[a, b] → [b, a]` of a letter of permutation one keeps both slots at the lifts** by kind: the letter
`a` passes with its slot, the letter `b` keeps its slot. -/
theorem couponOutLOf_pass {k : Fin S.coupons} {a b : Fin n} (hin : S.input k = [a, b]) (hout : S.output k = [b, a])
    (hb : T.σ b = 1) (ρ : H) (g : RT.Perms) (x y : Σ c : Fin n, Fin (readers c)) (hx : x.1 = a) (hy : y.1 = b) :
    couponOutLOf T readers hreaders un hun I (kindCouponOut RT hpos) ρ k g [x, y] = [y, x] := by
  obtain ⟨a', i⟩ := x
  obtain ⟨b', j⟩ := y
  obtain rfl : a' = a := hx
  obtain rfl : b' = b := hy
  have hL : leftLift T.σ [b', a'] ρ = leftLift T.σ [a', b'] ρ := by
    simp [leftLift, hb]
  unfold couponOutLOf kindCouponOut
  rw [I.input ρ k, I.output ρ k, hin, hout, hL]
  have hv : T.word [b', a'] (leftLift T.σ [a', b'] ρ) =
      [T.lo (leftLift T.σ [a', b'] ρ) b', T.lo (leftLift T.σ [a', b'] ρ) a'] := by
    simp [LiftedLetters.word, hb]
  rw [kindOutSel_of_pass RT hpos (show T.word [a', b'] (leftLift T.σ [a', b'] ρ) = [T.lo (leftLift T.σ [a', b'] ρ) a',
    T.lo (T.σ a' * leftLift T.σ [a', b'] ρ) b'] from rfl) hv ((hreaders _ b').trans (hreaders _ b').symm)]
  simp only [LiftedLetters.selWord, swapSel]
  split_ifs with hj
  · simp only [untypeSel, List.map_cons, List.map_nil]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
    · exact Sigma.ext (hunlo _ b') ((Fin.heq_ext_iff (congrArg readers (hunlo _ b'))).mpr rfl)
    · exact Sigma.ext (hunlo _ a') ((Fin.heq_ext_iff (congrArg readers (hunlo _ a'))).mpr rfl)
  · exact (hj (by simp [hreaders])).elim

include hunlo in
/-- **A cup outputs its first leg at its first slot at the lifts** by kind. -/
theorem couponOutLOf_cup {k : Fin S.coupons} {a b : Fin n} (hin : S.input k = []) (hout : S.output k = [a, b])
    (h0 : 0 < readers a) (ρ : H) (g : RT.Perms) :
    ∃ r, couponOutLOf T readers hreaders un hun I (kindCouponOut RT hpos) ρ k g [] = [⟨a, ⟨0, h0⟩⟩, r] := by
  unfold couponOutLOf kindCouponOut
  rw [I.input ρ k, I.output ρ k, hin, hout]
  simp only [LiftedLetters.word, LiftedLetters.selWord, kindOutSel, firstSlotSel, untypeSel, List.map_cons,
    List.map_nil]
  exact ⟨_, congrArg₂ List.cons (Sigma.ext (hunlo _ a) ((Fin.heq_ext_iff (congrArg readers (hunlo _ a))).mpr rfl))
    rfl⟩

end Kinds

/-! ## The gate law of the strips from the gates at the lifts -/

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (readers : Fin (C.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  (un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters)
  (hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x))
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)

/-- **The untyped gate law of the strips**: at a good letter and a leg port, the gates output at every lift, on a
selected word of the port, the port with its last letter at its first slot in the middle. -/
def GateMidL : Prop :=
  ∀ a, D.good a → ∀ P, D.leg P → ∀ (l : Equiv.Perm V) (tu : TSel readers), TSel.letters tu = P →
    ((outSelP (routeLifted TD f conj s) (couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I
      (kindCouponOut (TD.datum f conj) hpos)) l (D.gate a P) tu).drop 1).take P.length = railReset readers tu

variable {D I readers hreaders un hun hpos}

/-- **The gate law of the strips at the typed datum from the untyped gate law** (Lemma 14.37 at the lifts): the
typed gate at a matched pair is the typed image of the gate, its consistent labels are the typed labels of labels
consistent at the lifts, which are `1` on the forced gate, and untyped its output is the output at the lifts. -/
theorem gateMid_of_gateMidL (hB1 : B 1 = 1) (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
    (hL : D.GateMidL I readers hreaders un hun hpos) :
    D.GateMid I (kindCouponOut (TD.datum f conj) hpos) readers hreaders un hun := by
  intro a ha P hP l ℓg su hc hs
  have hU := D.gateLaws.untwisted a P
  have hσ := D.gateLaws.sigma_typedGate_matched (ℓ₀T := D.ℓ₀) I hP ha l
  obtain ⟨ℓ₂, hsel₀, hc₂⟩ := outSel_of_sigma (laws := laws) (kindCouponOut (TD.datum f conj) hpos) hσ ℓg
  have hsel : ∀ su, outSel (kindCouponOut (TD.datum f conj) hpos)
      (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)) ℓg su =
      outSel (kindCouponOut (TD.datum f conj) hpos) (LiftedLetters.typedImage I l (D.gate a P) hU) ℓ₂ su := hsel₀
  set E := LiftedLetters.typedLabels (G := (TD.datum f conj).Perms) I readers hreaders l (D.gate a P) hU with hE
  set ℓu := E.symm ℓ₂ with hℓu
  have hℓ₂ : ℓ₂ = LiftedLetters.typedLabel (G := (TD.datum f conj).Perms) I readers hreaders l (D.gate a P) hU ℓu :=
    (E.apply_symm_apply ℓ₂).symm
  have hcu := (LiftedLetters.liftConsistentNode_iff_typed I laws readers hreaders B hB1 (fun _ g => g)
    (fun _ => rfl) l (D.gate a P) hU ℓu).mpr (hℓ₂ ▸ hc₂ hc)
  have htops : TopsOne (D.gate a P) ℓu :=
    topsOne_of_liftConsistent laws (fun _ h => h) (fun _ => rfl) l (D.gate a P) ℓu (D.gateForced a P) hcu
  have hco := couponOutLOf_spec (routeLifted TD f conj s) readers hreaders un hun I
    (kindCouponOut (TD.datum f conj) hpos) hunlo (kindCouponOut_letters _ hpos)
  have hcoL := letters_couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I
    (kindCouponOut (TD.datum f conj) hpos) hunlo (kindCouponOut_letters _ hpos)
  have hsu' : su.letters = (routeLifted TD f conj s).word P (leftLift (routeLifted TD f conj s).σ P l) :=
    hs.trans (D.gateLaws.typedGate_source hP rfl).symm
  have hout := untypeSel_outSel_typedImage_of_letters (routeLifted TD f conj s) readers hreaders un hun hunlo I
    (kindCouponOut (TD.datum f conj) hpos) _ hco hcoL l (D.gate a P) hU ℓu su hsu'
  rw [← hℓ₂] at hout
  replace hout := hout.trans (outSelL_eq_outSelP (routeLifted TD f conj s) hreaders _ l (D.gate a P) ℓu htops _)
  have hlet := letters_outSel (kindCouponOut_letters _ hpos)
    (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)) ℓg su hs
  have hnx : D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l) =
      (routeLifted TD f conj s).word P ((routeLifted TD f conj s).σ a * l) :=
    D.gateLaws.typedNext_matched hP ha l
  replace hlet := hlet.trans (congrArg (fun w => [D.tdFar ((routeLifted TD f conj s).lo l a)] ++
    (w ++ [D.tdDual ((routeLifted TD f conj s).lo l a)])) hnx)
  have hlw : ((routeLifted TD f conj s).word P ((routeLifted TD f conj s).σ a * l)).length = P.length :=
    LiftedLetters.length_word _ _ _
  have hmidL : SelWord.letters (((outSel (kindCouponOut (TD.datum f conj) hpos)
      (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word P l)) ℓg su).drop 1).take
        P.length) = (routeLifted TD f conj s).word P ((routeLifted TD f conj s).σ a * l) := by
    simp only [SelWord.letters, List.map_take, List.map_drop] at hlet ⊢
    rw [hlet, ← hlw]
    simp
  rw [← selWord_untypeSel (routeLifted TD f conj s) readers hreaders un hun hunlo _ P _ hmidL]
  congr 1
  have hsu : TSel.letters (untypeSel readers un hun su) = P := by
    rw [letters_untypeSel, hs]
    exact map_un_word _ un hunlo P l
  rw [← hL a ha P hP l _ hsu]
  refine Eq.trans ?_ (congrArg (fun z => (z.drop 1).take P.length) hout)
  rw [hsel su]
  simp only [untypeSel, List.map_take, List.map_drop]

end RouteIslandC

end Island

/-! ## The gates of the enlarged strips of the route -/

section Strips

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {nodup : κ.names.Nodup} {T : ReplayTable L.K} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}

/-- **The gate of the strips at a leg port is the gate of its shore on the enlarged leg**, with its words. -/
theorem sigma_stripGate_leg {P : List (Fin (C.datum f conj).letters)} (hP : P ∈ legPorts C f conj T)
    (a : Fin (C.datum f conj).letters) :
    ∃ sh, P = legW C f conj T sh ∧
      (⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a P⟩ :
        Σ u v, OExpr (C.datum f conj).signature u v) =
      ⟨_, _, gateY (loD C f conj) (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
        (cupL C f conj) (capL C f conj) (gateLetter C f conj line ℓ₀ a)⟩ := by
  by_cases h₀ : P = legW C f conj T false
  · refine ⟨false, h₀, ?_⟩
    rw [stripGate, dite_eq_left h₀]
    exact (sigma_castSource _ _).trans ((sigma_castTarget _ _).trans ((sigma_castSource _ _).trans
      (sigma_castTarget _ _)))
  · have h₁ : P = legW C f conj T true := by
      simp only [legPorts, List.mem_cons, List.not_mem_nil, or_false] at hP
      exact hP.resolve_left h₀
    refine ⟨true, h₁, ?_⟩
    rw [stripGate, dite_eq_right h₀, dite_eq_left h₁]
    exact (sigma_castSource _ _).trans ((sigma_castTarget _ _).trans ((sigma_castSource _ _).trans
      (sigma_castTarget _ _)))

end Strips

section IslandStrips

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable {D : RouteIslandC C TD f conj s laws B M rail table T NT states}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  {readers : Fin (C.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
  {un : Fin (TD.datum f conj).letters → Fin (C.datum f conj).letters}
  {hun : ∀ x, (TD.datum f conj).readerCount x = readers (un x)}
  {hpos : ∀ a, 0 < (TD.datum f conj).readerCount a}

/-- **The untyped gate law of the enlarged strips** (Lemma 14.37 at the lifts): when the gates at the leg ports are
those
of the enlarged strips of the two shores, on rails of permutation one, the left rail and the leg port pass every letter
with their slots and the right rail is opened again by its cup at its first slot. -/
theorem gateMidL_of_stripGate (nodup : κ.names.Nodup) (rotIdx : Bool → Letter → Fin C.coupons)
    (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
    (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
    (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
    (phys : ∀ sh, T.L.strand sh ∈ κ.names) (hA : ∀ sh, s (T.L.strand sh, true) = 1)
    (hunlo : ∀ l a, un ((routeLifted TD f conj s).lo l a) = a)
    (hleg : ∀ P, D.leg P → P ∈ legPorts C f conj T)
    (hgate : ∀ a P, D.leg P → (⟨_, _, D.gate a P⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
      ⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a P⟩) :
    D.GateMidL I readers hreaders un hun hpos := by
  intro a _ P hP l tu htu
  obtain ⟨sh, rfl, hσ⟩ := sigma_stripGate_leg (nodup := nodup) (rotIn := rotIn) (rotOut := rotOut) (line := line)
    (ℓ₀ := ℓ₀) (hleg _ hP) a
  refine Eq.trans (congrArg (fun z => (z.drop 1).take (legW C f conj T sh).length)
    (congrFun (outSelP_of_sigma ((hgate a _ hP).trans hσ) l) tu)) ?_
  have hcl := letters_couponOutLOf (routeLifted TD f conj s) readers hreaders un hun I
    (kindCouponOut (TD.datum f conj) hpos) hunlo (kindCouponOut_letters _ hpos)
  have h0 : 0 < readers (loD C f conj (T.L.strand sh, false)) := hreaders 1 _ ▸ hpos _
  have hb : (routeLifted TD f conj s).σ (loD C f conj (T.L.strand sh, true)) = 1 :=
    (routeLifted_σ_lo (phys sh)).trans (hA sh)
  refine outSelP_gateY_mid hcl ?_ h0 ?_ _ l tu htu
  · intro ρ z x y hx hy
    refine (congrFun (outSelP_of_sigma (e₂ := SymPlGH.Evaluation.Odd.Record.Expr.coupon
      (C.tableCoupon f conj (rotIdx sh z))) ((sigma_castTarget _ _).trans (sigma_castSource _ _)) ρ) [x, y]).trans ?_
    exact couponOutLOf_pass (routeLifted TD f conj s) readers hreaders un hun hunlo I hpos
      (rotC_input C f conj T sh (rotIdx sh) (rotIn sh) z) (rotC_output C f conj T sh (rotIdx sh) (rotOut sh) z) hb
      ρ 1 x y hx hy
  · intro ρ
    obtain ⟨r, hr⟩ := couponOutLOf_cup (routeLifted TD f conj s) readers hreaders un hun hunlo I hpos
      (datumCup_input _ _) (datumCup_output _ _) h0 ρ 1
    exact ⟨r, (congrFun (outSelP_of_sigma (e₂ := SymPlGH.Evaluation.Odd.Record.Expr.coupon
      (datumCup (C.datum f conj) (loD C f conj (T.L.strand sh, false))))
      ((sigma_castTarget _ _).trans (sigma_castSource _ _)) ρ) []).trans hr⟩

end RouteIslandC

end IslandStrips

/-! ## The gate law of the strips at the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The gate law of the strips at the island data of the route** (Lemma 14.37 at the lifts; the hypothesis
`GateMid` of `RouteIslandC.stripOP_run_sel`): at the data of the island cores of the route at the respelled final
states of a replay, for the coupon outputs by kind, at a typed good letter and a typed leg port of one lift the middle
of the output of the typed gate on a selected word of the port is the leg at the lift after the letter, its last letter
at its first slot. -/
theorem routeIslandCReplayOld_gateMid
    {laws : ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).Laws}
    {B : Equiv.Perm (ClassVariant D DL DR C) →
      Matrix ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Reg (routeLetters X).K.K}
    (hB1 : B 1 = 1)
    (M : MoritaLines ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) laws)
    (hlineOld : ∀ l (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length)),
      coreGood (routeTable X (routeTyping X)) a →
        lineTest M ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true)
    {ι : Type} (final : ι → MacroState) {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ}
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (shapes : ∀ x, RouteOwnerShapes (routeTable X (routeTyping X))
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x))
    (I : (routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).CouponImage
        (routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)))
    (readers : Fin (2 * (routeKeyData X (routeTyping X)).names.length) → ℕ)
    (hreaders : ∀ l a, ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount ((routeLifted (routeTD X (routeTyping X))
        (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
          (tablePerm D DL DR C X.fixed X.finite)).lo l a) = readers a)
    (un : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names).length) →
      Fin (2 * (routeKeyData X (routeTyping X)).names.length))
    (hun : ∀ x, ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount x = readers (un x))
    (hpos : ∀ a, 0 < ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    (hunlo : ∀ l a, un ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = a) :
    (routeIslandCReplayOld X hB1 M hlineOld final hwf typed shapes).GateMid I
      (kindCouponOut ((routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)) hpos) readers hreaders un hun :=
  RouteIslandC.gateMid_of_gateMidL hB1 hunlo (RouteIslandC.gateMidL_of_stripGate (routeNames_nodup X (routeTyping X))
    (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X))
    (routeLine X (routeTyping X)) ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false))
    (fun sh => (routeStrand_names X (routeTyping X) sh).1)
    (fun sh => tablePerm_of_not_old X (routeStrand_names X (routeTyping X) sh).2 true) hunlo (fun _ h => h)
    (fun _ _ _ => rfl))

end Route

end SymPlGH.Record.Direct

module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1

/-!
# Codes of the arrangements of the constructions (C1) (Lemma 14.50, in the proof of Lemma 14.36)

The arrangement `C1Front` of a construction (C1) of `D⁺` read off the expansion of its body (`c1FrontOf`) is a row of
holes and legs, each leg a juxtaposition of identities, ending in a leg. Such a row is given by finite data: for every
hole its port and front, for every leg the words of its identities, and the words of the last leg (`ArrItem`,
`decodeArr`). The code of an arrangement is read off the body and the expression (`arrOf`), and it decodes to the
arrangement (`arrOf_decode`). At bounds on the number of items and on the lengths of the words, the codes form a finite
type (`arrCode_finite`). Every hole also carries the port and the front of its disc in the body, and every leg the
word of its leg in the body, from which the top label of the juxtaposition is computed (`arrTopF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body Disc)

/-! ## Juxtapositions of identities -/

section IdTree

variable {n : ℕ} {S : CouponSignature n}

/-- The word of a juxtaposition of identities on the words `ws`. -/
def idW : List (List (Fin n)) → List (Fin n)
  | [] => []
  | [w] => w
  | w :: w' :: ws => w ++ idW (w' :: ws)

variable (S) in
/-- **The juxtaposition of identities** on the words `ws`, the last one on its own. -/
def idE : (ws : List (List (Fin n))) → Expr S (idW ws) (idW ws)
  | [] => .id []
  | [w] => .id w
  | w :: w' :: ws => .tensor (.id w) (idE (w' :: ws))

/-- **The words of a juxtaposition of identities**, none for any other expression. -/
def idCode : {u v : List (Fin n)} → Expr S u v → Option (List (List (Fin n)))
  | _, _, .id w => some [w]
  | _, _, .tensor e₁ e₂ =>
      match e₁ with
      | .id w => (idCode e₂).map (w :: ·)
      | _ => none
  | _, _, .coupon _ => none
  | _, _, .read _ => none
  | _, _, .comp _ _ => none

theorem idCode_ne_nil : ∀ {u v : List (Fin n)} (e : Expr S u v) {ws : List (List (Fin n))},
    idCode e = some ws → ws ≠ []
  | _, _, .id _, _, h => by simp only [idCode, Option.some.injEq] at h; subst h; simp
  | _, _, .tensor e₁ _, _, h => by
      cases e₁ <;> simp only [idCode, reduceCtorEq, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      simp
  | _, _, .coupon _, _, h => by simp [idCode] at h
  | _, _, .read _, _, h => by simp [idCode] at h
  | _, _, .comp _ _, _, h => by simp [idCode] at h

theorem sig_tensor_id (w : List (Fin n)) {u v x y : List (Fin n)} {e : Expr S u v} {f : Expr S x y}
    (h : (⟨u, v, e⟩ : Σ u v : List (Fin n), Expr S u v) = ⟨x, y, f⟩) :
    (⟨w ++ u, w ++ v, .tensor (.id w) e⟩ : Σ u v : List (Fin n), Expr S u v) = ⟨w ++ x, w ++ y, .tensor (.id w) f⟩ := by
  cases h; rfl

/-- **An expression with the words of a juxtaposition of identities is that juxtaposition.** -/
theorem idCode_spec : ∀ {u v : List (Fin n)} (e : Expr S u v) {ws : List (List (Fin n))},
    idCode e = some ws → (⟨u, v, e⟩ : Σ u v : List (Fin n), Expr S u v) = ⟨idW ws, idW ws, idE S ws⟩
  | _, _, .id w, _, h => by simp only [idCode, Option.some.injEq] at h; subst h; rfl
  | _, _, .tensor e₁ e₂, ws, h => by
      cases e₁ with
      | id w =>
          simp only [idCode, Option.map_eq_some_iff] at h
          obtain ⟨ws', h', rfl⟩ := h
          have ih := idCode_spec e₂ h'
          obtain ⟨w', ws'', rfl⟩ : ∃ w' ws'', ws' = w' :: ws'' := by
            cases ws' with
            | nil => exact absurd rfl (idCode_ne_nil e₂ h')
            | cons w' ws'' => exact ⟨w', ws'', rfl⟩
          exact sig_tensor_id _ ih
      | coupon _ => simp [idCode] at h
      | read _ => simp [idCode] at h
      | comp _ _ => simp [idCode] at h
      | tensor _ _ => simp [idCode] at h
  | _, _, .coupon _, _, h => by simp [idCode] at h
  | _, _, .read _, _, h => by simp [idCode] at h
  | _, _, .comp _ _, _, h => by simp [idCode] at h

end IdTree

/-! ## The codes of the arrangements -/

section Codes

variable {n : ℕ} {S : CouponSignature n}

/-- **An item of an arrangement**: a hole with its port and front in the expression and the port and front of its
disc in the body, or a leg with the words of its identities and the word of its leg in the body. -/
inductive ArrItem (n : ℕ) where
  | hole (u v pw fw : List (Fin n))
  | leg (ws : List (List (Fin n))) (w : List (Fin n))
  deriving DecidableEq

/-- **The code of an arrangement**: its items and the words of the identities of its last leg. -/
abbrev ArrCode (n : ℕ) : Type := List (ArrItem n) × List (List (Fin n))

/-- Two arrangements side by side. -/
def sigTensor (F₁ F₂ : Σ u v : List (Fin n), C1Front S u v) : Σ u v : List (Fin n), C1Front S u v :=
  ⟨F₁.1 ++ F₂.1, F₁.2.1 ++ F₂.2.1, .tensor F₁.2.2 F₂.2.2⟩

variable (S) in
/-- **The arrangement of a code**: its items side by side, holes and legs of identities, ending in the last leg. -/
def decodeArr : List (ArrItem n) → List (List (Fin n)) → Σ u v : List (Fin n), C1Front S u v
  | [], t => ⟨idW t, idW t, .leg (idE S t)⟩
  | .hole u v _ _ :: l, t => sigTensor ⟨u, v, .disc u v⟩ (decodeArr l t)
  | .leg ws _ :: l, t => sigTensor ⟨idW ws, idW ws, .leg (idE S ws)⟩ (decodeArr l t)

variable {W A : Type} (hw : Disc W A → List (Fin n) × List (Fin n)) (lw : List W → List (Fin n))

/-- **The code of the arrangement of a body on an expression** (as `c1FrontOf`): at a disc of the body and a tensor
product a hole with the port and front of the left factor and the words `hw` of the disc, at a leg and a tensor
product a leg with the words of the identities of the left factor and the word `lw` of the leg, at the end the words
of the identities of the expression; none where a factor is not of that form. -/
def arrOf : Body W A → ∀ {u v : List (Fin n)}, Expr S u v → Option (ArrCode n)
  | .nil, _, _, e => (idCode e).map fun t => ([], t)
  | .disc d r, _, _, .tensor (u := u) (v := v) _ e₂ =>
      (arrOf r e₂).map fun a => (.hole u v (hw d).1 (hw d).2 :: a.1, a.2)
  | .leg w r, _, _, .tensor e₁ e₂ =>
      (idCode e₁).bind fun ws => (arrOf r e₂).map fun a => (.leg ws (lw w) :: a.1, a.2)
  | .disc _ _, _, _, .coupon _ => none
  | .disc _ _, _, _, .id _ => none
  | .disc _ _, _, _, .read _ => none
  | .disc _ _, _, _, .comp _ _ => none
  | .leg _ _, _, _, .coupon _ => none
  | .leg _ _, _, _, .id _ => none
  | .leg _ _, _, _, .read _ => none
  | .leg _ _, _, _, .comp _ _ => none

theorem sig_leg {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    (h : (⟨u, v, e⟩ : Σ u v : List (Fin n), Expr S u v) = ⟨u', v', e'⟩) :
    (⟨u, v, .leg e⟩ : Σ u v : List (Fin n), C1Front S u v) = ⟨u', v', .leg e'⟩ := by
  cases h; rfl

/-- **The code of the arrangement of a body decodes to the arrangement** (`c1FrontOf`). -/
theorem arrOf_decode : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) {a : ArrCode n},
    arrOf hw lw b e = some a → decodeArr S a.1 a.2 = ⟨u, v, c1FrontOf b e⟩
  | .nil, _, _, e, a, h => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact (sig_leg (idCode_spec e ht)).symm
  | .disc d r, _, _, .tensor e₁ e₂, a, h => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨a', ha', rfl⟩ := h
      have ih := arrOf_decode r e₂ ha'
      simp only [decodeArr]
      rw [ih]
      rfl
  | .leg w r, _, _, .tensor e₁ e₂, a, h => by
      simp only [arrOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨ws, hws, a', ha', rfl⟩ := h
      have ih := arrOf_decode r e₂ ha'
      simp only [decodeArr]
      rw [ih, ← sig_leg (idCode_spec e₁ hws)]
      rfl
  | .disc _ _, _, _, .coupon _, _, h => by simp [arrOf] at h
  | .disc _ _, _, _, .id _, _, h => by simp [arrOf] at h
  | .disc _ _, _, _, .read _, _, h => by simp [arrOf] at h
  | .disc _ _, _, _, .comp _ _, _, h => by simp [arrOf] at h
  | .leg _ _, _, _, .coupon _, _, h => by simp [arrOf] at h
  | .leg _ _, _, _, .id _, _, h => by simp [arrOf] at h
  | .leg _ _, _, _, .read _, _, h => by simp [arrOf] at h
  | .leg _ _, _, _, .comp _ _, _, h => by simp [arrOf] at h

/-- The number of holes of an arrangement of a code. -/
theorem decodeArr_holes : ∀ (l : List (ArrItem n)) (t : List (List (Fin n))),
    (decodeArr S l t).2.2.holes = (l.filter fun x => match x with | .hole .. => true | .leg .. => false).length
  | [], _ => rfl
  | .hole _ _ _ _ :: l, t => by
      simp only [decodeArr, sigTensor, C1Front.holes, decodeArr_holes l t, List.filter_cons_of_pos,
        List.length_cons]
      omega
  | .leg _ _ :: l, t => by
      simp only [decodeArr, sigTensor, C1Front.holes, decodeArr_holes l t]
      simp

end Codes

/-! ## Bounded codes form a finite type -/

section Finite

/-- **Lists of bounded length of members of a finite subtype form a finite type.** -/
theorem finite_boundedListP {α : Type} (P : α → Prop) [Finite {x // P x}] (H : ℕ) :
    Finite {l : List α // l.length ≤ H ∧ ∀ x ∈ l, P x} := by
  refine Finite.of_injective (fun l : {l : List α // l.length ≤ H ∧ ∀ x ∈ l, P x} =>
    ((⟨l.1.length, Nat.lt_succ_of_le l.2.1⟩ : Fin (H + 1)),
      fun j : Fin H => if h : (j : ℕ) < l.1.length then
        some (⟨l.1[(j : ℕ)], l.2.2 _ (List.getElem_mem h)⟩ : {x // P x}) else none)) ?_
  intro a b hab
  simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
  obtain ⟨hl, hf⟩ := hab
  apply Subtype.ext
  apply List.ext_getElem hl
  intro j h1 h2
  have hj : j < H := lt_of_lt_of_le h1 a.2.1
  have := congrFun hf ⟨j, hj⟩
  simp only [h1, h2, dite_true, Option.some.injEq, Subtype.mk.injEq] at this
  exact this

theorem finite_words (α : Type) [Finite α] (N : ℕ) : Finite {w : List α // w.length ≤ N} := by
  have : Finite {x : α // True} := Finite.of_injective (fun x : {x : α // True} => x.1) fun a b h => Subtype.ext h
  have h := finite_boundedListP (fun _ : α => True) N
  exact Finite.of_injective (fun w : {w : List α // w.length ≤ N} =>
    (⟨w.1, w.2, fun _ _ => trivial⟩ : {l : List α // l.length ≤ N ∧ ∀ x ∈ l, True}))
    fun a b hab => by
      have := congrArg Subtype.val hab
      exact Subtype.ext this

variable {n : ℕ}

/-- The words of the identities of a leg are at most `N`, each of length at most `N`. -/
def IdWordsBnd (N : ℕ) (ws : List (List (Fin n))) : Prop := ws.length ≤ N ∧ ∀ w ∈ ws, w.length ≤ N

/-- **An item of bounded words.** -/
def ArrItem.Bnd (N : ℕ) : ArrItem n → Prop
  | .hole u v pw fw => u.length ≤ N ∧ v.length ≤ N ∧ pw.length ≤ N ∧ fw.length ≤ N
  | .leg ws w => IdWordsBnd N ws ∧ w.length ≤ N

/-- **A code of at most `Dn` items with bounded words.** -/
def ArrCode.Bnd (Dn N : ℕ) (a : ArrCode n) : Prop :=
  (a.1.length ≤ Dn ∧ ∀ x ∈ a.1, x.Bnd N) ∧ IdWordsBnd N a.2

theorem finite_idWords (N : ℕ) : Finite {ws : List (List (Fin n)) // IdWordsBnd N ws} := by
  have := finite_words (Fin n) N
  exact finite_boundedListP (fun w : List (Fin n) => w.length ≤ N) N

theorem finite_arrItem (N : ℕ) : Finite {x : ArrItem n // x.Bnd N} := by
  have h1 := finite_words (Fin n) N
  have h2 := finite_idWords (n := n) N
  let B := {w : List (Fin n) // w.length ≤ N}
  let f : {x : ArrItem n // x.Bnd N} → (B × B × B × B) ⊕ ({ws : List (List (Fin n)) // IdWordsBnd N ws} × B) :=
    fun x => match x with
      | ⟨.hole u v pw fw, h⟩ => Sum.inl (⟨u, h.1⟩, ⟨v, h.2.1⟩, ⟨pw, h.2.2.1⟩, ⟨fw, h.2.2.2⟩)
      | ⟨.leg ws w, h⟩ => Sum.inr (⟨ws, h.1⟩, ⟨w, h.2⟩)
  refine Finite.of_injective f ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  cases x <;> cases y <;> simp only [f, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    Subtype.mk.injEq, ArrItem.hole.injEq, ArrItem.leg.injEq] at hxy ⊢ <;> simpa [B, Subtype.ext_iff] using hxy

/-- **The bounded codes form a finite type.** -/
theorem arrCode_finite (Dn N : ℕ) : Finite {a : ArrCode n // a.Bnd Dn N} := by
  have := finite_arrItem (n := n) N
  have h1 := finite_boundedListP (fun x : ArrItem n => x.Bnd N) Dn
  have h2 := finite_idWords (n := n) N
  exact Finite.of_injective (fun a : {a : ArrCode n // a.Bnd Dn N} =>
    ((⟨a.1.1, a.2.1⟩ : {l : List (ArrItem n) // l.length ≤ Dn ∧ ∀ x ∈ l, x.Bnd N}),
      (⟨a.1.2, a.2.2⟩ : {ws : List (List (Fin n)) // IdWordsBnd N ws})))
    fun a b hab => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
      exact Subtype.ext (Prod.ext hab.1 hab.2)

end Finite

/-! ## The local labels of an arrangement are finite -/

section LocalFinite

variable {n : ℕ} {S : CouponSignature n} (readers : Fin n → ℕ) (G : Type) [Fintype G]

theorem finite_tselOf (v : List (Fin n)) : Finite {tw : TSel readers // tw.letters = v} := by
  have := finite_words (Σ a : Fin n, Fin (readers a)) v.length
  refine Finite.of_injective (fun tw : {tw : TSel readers // tw.letters = v} =>
    (⟨tw.1, le_of_eq (by simpa [TSel.letters] using congrArg List.length tw.2)⟩ :
      {w : List (Σ a : Fin n, Fin (readers a)) // w.length ≤ v.length})) fun a b h => ?_
  have := congrArg Subtype.val h
  exact Subtype.ext this

/-- **The local labels of an arrangement form a finite type.** -/
theorem finite_local : ∀ {u v : List (Fin n)} (F : C1Front S u v), Finite (F.Local readers G)
  | _, v, .disc _ _ => by
      have := finite_tselOf readers v
      exact inferInstanceAs (Finite (G × {tw : TSel readers // tw.letters = v}))
  | _, v, .leg E => by
      have := finite_tselOf readers v
      exact inferInstanceAs (Finite (Expr.Labels G readers E × {tw : TSel readers // tw.letters = v}))
  | _, _, .tensor F₁ F₂ => by
      have := finite_local F₁
      have := finite_local F₂
      exact inferInstanceAs (Finite (G × F₁.Local readers G × F₂.Local readers G))

end LocalFinite

/-! ## The top label of the juxtaposition from a code -/

section Top

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) {G : Type} [Monoid G] (act : H → G → G)

/-- The front of the body of a code: the fronts of its discs and the words of its legs. -/
def arrFront : List (ArrItem n) → List (Fin n)
  | [] => []
  | .hole _ _ _ fw :: l => fw ++ arrFront l
  | .leg _ w :: l => w ++ arrFront l

/-- The source of the body of a code: the ports of its discs and the words of its legs. -/
def arrSrc : List (ArrItem n) → List (Fin n)
  | [] => []
  | .hole _ _ pw _ :: l => pw ++ arrSrc l
  | .leg _ w :: l => w ++ arrSrc l

/-- **The top label of the juxtaposition of the body of a code** at the right lift `r` from the top labels `ts` of its
discs (as `bodyTopF`): the product of the tops of the discs from the left, each later factor moved by the twist of the
node of its left neighbour at its lift; the legs carry `1`. -/
def arrTopF (r : H) : List (ArrItem n) → List G → G
  | [], _ => 1
  | .hole _ _ pw fw :: l, ts => ts.headD 1 * act (nodeTwist σ pw fw (leftLift σ (arrFront l) r)) (arrTopF r l ts.tail)
  | .leg _ _ :: l, ts => arrTopF r l ts

end Top

end SymPlGH.Paper.Section14Record

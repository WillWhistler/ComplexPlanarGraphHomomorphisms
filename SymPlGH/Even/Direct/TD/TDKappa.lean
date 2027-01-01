module

public import SymPlGH.Even.Direct.Typed.TypedSelLifts
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain
public import SymPlGH.Evaluation.Odd.Record.GlobalSlotTwist
public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The twists of the decorations of the typed oracle and the typing of its references

Lemmas 14.34 and 14.37 (the position of a letter is the slot image of its start
variable under the product of the decorations on its path from the root of the piece, and a decoration node maps the
accumulated member `a` of `G` to `a h(z)`), read in the labelled frame of Lemmas 14.24, 14.34 and 14.37 (the
stored list `α_g A_t`; a key is kept only when its sort action sends the start sorts, after the stored decorations,
to the prescribed global reader sorts: at a letter the sorts are compared, at a concatenation the two children
are checked with their forced lifts, at a turn the order is reversed and the type change inverted, and at a
decoration the known sort actions are composed; every key generated this way is typed by the propagation rules).

At the lifts a list is a permutation `α_g A_t` of the global slots, and the lists compose in the semidirect product
`G ⋊ H` (`listHom`): `α_g A_t · α_d A_t' = α_(g · t d) A_(t t')`. The value of a group word at the lifts is its value
in `G ⋊ H` at the pairs of the leaves (`pairValue`), read on the global slots (`liftValue`, `pairValue_list`); its
twist is the value of the word at the twists of the leaves (`pairValue_right`).

The typed decorated program reads the decoration of the copy of a node `i` at a lift `l` at the twist `l⁻¹ κ_i`. The
key check of the text decides which twists are right there: a twist `u` **types** the node `i` (`TypesNode`) when,
for every letter `x` of `i`, the twist `u` followed by the twists of the decorations on the path of `x` carries the
sort of the reader of the start of `x` to the sort of the letter at the lift of `x` in the copy of `i` at the lift
`1`, by the four propagation rules: a letter compares the sorts, a concatenation checks its second part at the lift
after the first, a dual at the lift before its word, and a decoration composes its twist. A reference of a term read at
the lift `l` of its first letter with a member of twist `t` is typed when `l t` types its port (`TypedSelL`), and the
oracle at a state is typed (`TypedRefsL`) when every reference of its values is typed at the lift of the turn
coordinate of its first letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The twists act on the slot permutations -/

section Act

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))} {act : H → R.Perms → R.Perms}

/-- The slot permutation `g` is determined by its action on the global slots. -/
theorem slotSigma_injective (R : RecordDatum L) : Function.Injective R.slotSigma := by
  intro g g' h
  funext s
  ext i
  have e : (⟨s, g s i⟩ : Σ s, Fin (R.slots s)) = ⟨s, g' s i⟩ := congrArg (fun e => e ⟨s, i⟩) h
  rw [eq_of_heq (Sigma.mk.inj_iff.mp e).2]

variable (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (act t g) * τ t)
  (hmul : ∀ t u, τ (t * u) = τ t * τ u)

include hmul in
/-- The twist of the unit is the identity. -/
theorem twist_one_of_mul' : τ 1 = 1 := by
  have h := hmul 1 1
  rw [mul_one] at h
  exact mul_eq_left.mp h.symm

omit [Group H] in
include hact in
/-- **A twist conjugates the slot permutations** (`A_t α_g A_t⁻¹ = α_(t g)`). -/
theorem slotSigma_act (t : H) (g : R.Perms) : R.slotSigma (act t g) = τ t * R.slotSigma g * (τ t)⁻¹ := by
  rw [hact t g, mul_inv_cancel_right]

omit [Group H] in
include hact in
/-- The action is multiplicative in the acted element. -/
theorem act_mul_of (t : H) (g g' : R.Perms) : act t (g * g') = act t g * act t g' := by
  apply slotSigma_injective R
  rw [R.slotSigma_mul, slotSigma_act hact, slotSigma_act hact, slotSigma_act hact, R.slotSigma_mul]
  group

include hact hmul in
/-- Acting twice is acting by the product. -/
theorem act_act_of (t u : H) (g : R.Perms) : act t (act u g) = act (t * u) g := by
  apply slotSigma_injective R
  rw [slotSigma_act hact, slotSigma_act hact, slotSigma_act hact, hmul]
  group

include hact hmul in
/-- Acting by the identity leaves the element unchanged. -/
theorem act_one_of (g : R.Perms) : act 1 g = g := by
  apply slotSigma_injective R
  rw [slotSigma_act hact, twist_one_of_mul' hmul]
  group

/-- **The twist `t` as an automorphism of the slot permutations.** -/
def actAut (t : H) : R.Perms ≃* R.Perms where
  toFun := act t
  invFun := act t⁻¹
  left_inv g := by
    rw [act_act_of hact hmul, inv_mul_cancel, act_one_of hact hmul]
  right_inv g := by
    rw [act_act_of hact hmul, mul_inv_cancel, act_one_of hact hmul]
  map_mul' := act_mul_of hact t

/-- **The twists act on the slot permutations** (for Lemma 12.4). -/
def actHom : H →* MulAut R.Perms where
  toFun := actAut hact hmul
  map_one' := MulEquiv.ext fun g => act_one_of hact hmul g
  map_mul' t u := MulEquiv.ext fun g => (act_act_of hact hmul t u g).symm

/-- The action homomorphism acts by `act`. -/
theorem actHom_apply (t : H) (g : R.Perms) : actHom hact hmul t g = act t g := rfl

/-- **The lists of the lifts on the global slots** (for Lemma 12.4): the pair `(g, t)` of `G ⋊ H` acts as
`α_g A_t`, and the lists compose in the semidirect product. -/
def listHom : R.Perms ⋊[actHom hact hmul] H →* Equiv.Perm (Σ s, Fin (R.slots s)) :=
  MonoidHom.mk' (fun x => R.slotSigma x.left * τ x.right) fun x y => by
    change R.slotSigma (x.left * act x.right y.left) * τ (x.right * y.right) =
      R.slotSigma x.left * τ x.right * (R.slotSigma y.left * τ y.right)
    rw [R.slotSigma_mul, hmul]
    calc R.slotSigma x.left * R.slotSigma (act x.right y.left) * (τ x.right * τ y.right)
        = R.slotSigma x.left * (R.slotSigma (act x.right y.left) * τ x.right) * τ y.right := by
          simp only [mul_assoc]
      _ = R.slotSigma x.left * (τ x.right * R.slotSigma y.left) * τ y.right := by rw [hact x.right y.left]
      _ = R.slotSigma x.left * τ x.right * (R.slotSigma y.left * τ y.right) := by simp only [mul_assoc]

/-- The list homomorphism multiplies the slot lift by the twist. -/
theorem listHom_apply (x : R.Perms ⋊[actHom hact hmul] H) :
    listHom hact hmul x = R.slotSigma x.left * τ x.right := rfl

end Act

/-! ## The values of the group words at the lifts -/

section Values

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]

/-- **The value of a group word at the lifts on the global slots** (Lemmas 14.24 and 14.34): every leaf acting as its
list `α_g A_t`. -/
def liftValue (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (words : List GroupWordNode) (leaf : ℕ → R.Perms × H)
    (i : ℕ) : Equiv.Perm (Σ s, Fin (R.slots s)) :=
  groupWordValue words (fun j => R.slotSigma (leaf j).1 * τ (leaf j).2) i

variable {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))} {act : H → R.Perms → R.Perms}
  (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

/-- **The value of a group word in `G ⋊ H`** at the pairs of the leaves. -/
def pairValue (words : List GroupWordNode) (leaf : ℕ → R.Perms × H) (i : ℕ) : R.Perms ⋊[actHom hact hmul] H :=
  groupWordValue words (fun j => ⟨(leaf j).1, (leaf j).2⟩) i

/-- **The twist of the value of a group word is the value of the word at the twists of the leaves.** -/
theorem pairValue_right (words : List GroupWordNode) (leaf : ℕ → R.Perms × H) (i : ℕ) :
    (pairValue hact hmul words leaf i).right = groupWordValue words (fun j => (leaf j).2) i :=
  map_groupWordValue SemidirectProduct.rightHom words _ i

/-- **The value of a group word on the global slots is the list of its value in `G ⋊ H`.** -/
theorem pairValue_list (words : List GroupWordNode) (leaf : ℕ → R.Perms × H) (i : ℕ) :
    liftValue τ words leaf i =
      R.slotSigma (pairValue hact hmul words leaf i).left * τ (pairValue hact hmul words leaf i).right := by
  have h := map_groupWordValue (listHom hact hmul) words
    (fun j => (⟨(leaf j).1, (leaf j).2⟩ : R.Perms ⋊[actHom hact hmul] H)) i
  rw [listHom_apply] at h
  exact h.symm

end Values

/-! ## The typing of the references -/

section Typing

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H)

/-- **A twist types a node** (for Lemma 12.4): the start reader of a label `lab` is the letter `(st lab).2` at
the lift `(st lab).1`; a twist `u` types a letter when it carries the sort of the start reader of its label to the
sort of the letter at the lift `1`, a concatenation when it types the first part and its product with the
permutation of the first part types the second, a dual when its product with the inverse permutation of the word
types the word, and a decoration `h` when its product with the twist `tw h` of `h` types the decorated node. -/
def TypesNode (P : DecoProgram) (i : ℕ) (u : H) : Prop :=
  match P.node i with
  | .empty => True
  | .letter p => RT.letterSort (T.lo ((st p.2).1 * u⁻¹) (st p.2).2) = RT.letterSort (T.lo 1 (lo p.1))
  | .cat j k =>
      (if _ : j < i then TypesNode P j u else True) ∧
        (if _ : k < i then TypesNode P k (wordPerm T.σ ((decoWordBefore P i j).map lo) * u) else True)
  | .dual j =>
      if _ : j < i then TypesNode P j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * u) else True
  | .deco h j => if _ : j < i then TypesNode P j (u * tw h) else True
termination_by i

/-- **A twist types a port**: its node forward, the dual of its node at the lift before the node. -/
def TypesPort (P : DecoProgram) (p : ℕ × Bool) (u : H) : Prop :=
  if p.2 then TypesNode T lo st tw P p.1 u
  else TypesNode T lo st tw P p.1 ((wordPerm T.σ (((P.word p.1).map Prod.fst).map lo))⁻¹ * u)

/-- **A term read at the lifts of its letters is typed** (Lemma 14.37): every reference, read at the lift of its
first letter with a member of twist `t` (`tw` of its address), has a port typed by the product of that lift and `t`,
the second part of a concatenation being read at the lifts after the letters of the first; an explicit word, without
member, decorations or starts, is typed by its typed selected word. -/
def TypedSelL (P : DecoProgram) : DecoSel R₀ ℕ → List H → Prop
  | .lit _, _ => True
  | .ref j m b, ls => TypesPort T lo st tw P (j, b) (ls.headD 1 * tw m)
  | .cat x y, ls => TypedSelL P x ls ∧ TypedSelL P y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => True

/-- **The oracle values of an expression are typed** (Lemma 14.37: every key generated this way is typed by
the propagation rules): at every word node of the expression `c`, at the offset `off`, the listed value of its
key is
typed at the lifts `lifts.getD off []` of the turn coordinates of the word node. -/
def TypedRefsL (P : DecoProgram) (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H))
    (c : CExpr R₀.signature) : Prop :=
  ∀ off < nWord c, ∀ σ, turns.lookup off = some σ → TypedSelL T lo st tw P σ (lifts.getD off [])

end Typing

/-! ## The sorts of the typed letters -/

section Sorts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}

/-- A slot permutation read at equal sorts through slots of equal numbers. -/
theorem val_perm_congr (g : RT.Perms) {s s' : RT.sorts} (hs : s = s') (j : Fin (RT.slots s)) (j' : Fin (RT.slots s'))
    (hj : j.val = j'.val) : (g s j).val = (g s' j').val := by
  subst hs
  rw [Fin.ext hj]

/-- Two elements of the global slots with equal sorts and equal numbers are equal. -/
theorem sigma_slot_ext {s s' : RT.sorts} {j : Fin (RT.slots s)} {j' : Fin (RT.slots s')} (hs : s = s')
    (hj : j.val = j'.val) : (⟨s, j⟩ : Σ s, Fin (RT.slots s)) = ⟨s', j'⟩ := by
  subst hs
  rw [Fin.ext hj]

variable (hτ : SlotTwist T A act readers hreaders τ)
include hτ

/-- **Equal sorts of typed letters stay equal under a common twist of their lifts** (`SlotTwist.sort`): the sort of
`T.lo (l * v) a` is the image of the sort of `T.lo l a` under the sort map of `v⁻¹`. -/
theorem letterSort_mul_right_congr (hpos : ∀ a, 0 < readers a) {l₁ l₂ : H} {a b : Fin R₀.letters} (v : H)
    (h : RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b)) :
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) := by
  have h₁ := hτ.sortMap_letterSort v⁻¹ l₁ a ⟨0, by rw [hreaders]; exact hpos a⟩
  have h₂ := hτ.sortMap_letterSort v⁻¹ l₂ b ⟨0, by rw [hreaders]; exact hpos b⟩
  rw [inv_inv] at h₁ h₂
  rw [← h₁, ← h₂, h]

omit hτ in
/-- At a datum reading its principal slots, typed letters of one untyped letter have as many slots of their sorts. -/
theorem slots_letterSort_lo [RT.PrincipalReaders] (hr : ∀ l a, RT.readerCount (T.lo l a) = readers a) (l l' : H)
    (a : Fin R₀.letters) : RT.slots (RT.letterSort (T.lo l a)) = RT.slots (RT.letterSort (T.lo l' a)) :=
  (RT.readerCount_eq_slots _).symm.trans ((hr l a).trans ((hr l' a).symm.trans (RT.readerCount_eq_slots _)))

/-- **A twist carries the slot of a typed letter to the slot of the same number of the letter at the moved lift**
(`SlotTwist.letter`, at a datum reading its principal slots). -/
theorem letter_slot [RT.PrincipalReaders] (t l : H) (a : Fin R₀.letters)
    (i : Fin (RT.slots (RT.letterSort (T.lo l a)))) :
    τ t ⟨RT.letterSort (T.lo l a), i⟩ =
      ⟨RT.letterSort (T.lo (l * t⁻¹) a), Fin.cast (slots_letterSort_lo hreaders l (l * t⁻¹) a) i⟩ := by
  have h := hτ.letter t l a (Fin.cast (RT.readerCount_eq_slots _).symm i)
  simpa only [RecordDatum.readerSlot_eq_cast, Fin.cast_cast, Fin.cast_refl, id_eq] using h

/-- **A twisted slot permutation read at the sort of a typed letter** reads the slot permutation at the sort of the
letter at the lift moved by the twist, with the slot numbers kept (`SlotTwist.act`, `SlotTwist.letter`). -/
theorem val_act_letterSort [RT.PrincipalReaders] (u : H) (g : RT.Perms) (l : H) (a : Fin R₀.letters)
    (i : Fin (RT.slots (RT.letterSort (T.lo l a)))) :
    ((act u g) (RT.letterSort (T.lo l a)) i).val =
      (g (RT.letterSort (T.lo (l * u⁻¹⁻¹) a)) (Fin.cast (slots_letterSort_lo hreaders l (l * u⁻¹⁻¹) a) i)).val := by
  have e : ∀ (g' : RT.Perms) (s : RT.sorts) (j : Fin (RT.slots s)), RT.slotSigma g' ⟨s, j⟩ = ⟨s, g' s j⟩ :=
    fun _ _ _ => rfl
  have key := congrArg (fun f : Equiv.Perm (Σ s, Fin (RT.slots s)) => (f ⟨RT.letterSort (T.lo l a), i⟩).2.val)
    (slotSigma_act hτ.act u g)
  simp only [Equiv.Perm.mul_apply] at key
  rw [← hτ.inv u, letter_slot hτ u⁻¹ l a i, e, e, letter_slot hτ u (l * u⁻¹⁻¹) a] at key
  simpa only [Fin.val_cast] using key

/-- **Twists with equal moved sorts read a slot permutation alike at the sort of a typed letter.** -/
theorem act_letterSort_congr [RT.PrincipalReaders] {u u' : H} (g : RT.Perms) (l : H) (a : Fin R₀.letters)
    (h : RT.letterSort (T.lo (l * u) a) = RT.letterSort (T.lo (l * u') a)) :
    (act u g) (RT.letterSort (T.lo l a)) = (act u' g) (RT.letterSort (T.lo l a)) := by
  ext i
  rw [val_act_letterSort hτ u g l a i, val_act_letterSort hτ u' g l a i]
  exact val_perm_congr g (by rw [inv_inv, inv_inv]; exact h) _ _ (by simp only [Fin.val_cast])

end Sorts

/-! ## The typed letters of the typed decorated words -/

section Letters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

variable (H) in
/-- The address of the group word of the decoration at a typed address (`0` off the decorations). -/
def decoOfAddr (P : DecoProgram) (k : ℕ) : ℕ :=
  match P.node ((k - 1) / Fintype.card H) with
  | .deco h _ => h
  | _ => 0

/-- The decoration of a typed address of a decoration node is its decoration. -/
theorem decoOfAddr_typedAddr {P : DecoProgram} {i h j : ℕ} (hn : P.node i = .deco h j) (l : H) :
    decoOfAddr H P (typedAddr i l) = h := by
  unfold decoOfAddr
  rw [typedAddr_div, hn]

variable (H) in
/-- **The twist of the decorations of a typed letter**: the product of the twists of its decorations, outermost
first. -/
def decoTw (tw : ℕ → H) (P : DecoProgram) (t : DecoLetter) : H := (t.2.2.map fun k => tw (decoOfAddr H P k)).prod

/-- The twist of a decorated letter multiplies by the twist of its decoration. -/
theorem decoTw_decorate (tw : ℕ → H) {P : DecoProgram} {i h j : ℕ} (hn : P.node i = .deco h j) (l : H)
    (t : DecoLetter) : decoTw H tw P (DecoLetter.decorate (typedAddr i l) t) = tw h * decoTw H tw P t := by
  simp only [decoTw, DecoLetter.decorate, List.map_cons, List.prod_cons, decoOfAddr_typedAddr hn]

/-- **Every letter of a typed decorated word is a typed letter.** -/
theorem lifted_of_mem_typedDecoWord (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (P : DecoProgram) : ∀ (i : ℕ) (l : H), ∀ t ∈ typedDecoWord T lo tl P i l, ∃ (x : Letter) (m : H), t.1 = tl x m := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l t ht
    rw [typedDecoWord] at ht
    revert ht
    rcases P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
    · intro ht
      simp at ht
    · intro ht
      dsimp only at ht
      rw [List.mem_singleton] at ht
      exact ⟨p.1, l, by rw [ht]⟩
    · intro ht
      dsimp only at ht
      rcases List.mem_append.mp ht with ht | ht
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte] at ht
          exact ih j hj l t ht
        · simp [hj] at ht
      · by_cases hk : k < i
        · simp only [hk, ↓reduceDIte] at ht
          exact ih k hk _ t ht
        · simp [hk] at ht
    · intro ht
      dsimp only at ht
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        obtain ⟨x, m, hx⟩ := ih j hj _ t' (List.mem_reverse.mp ht')
        exact ⟨dualLetter x, T.σ (lo x) * m, by rw [hdual x m]; exact congrArg dualLetter hx⟩
      · simp [hj] at ht
    · intro ht
      dsimp only at ht
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact ih j hj l t' ht'
      · simp [hj] at ht

variable (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)

/-- **A typing twist carries the start sorts to the sorts of the letters** (Lemma 14.37): at a copy of the
node `i` at the lift `l` reached with the twist `T₀` above it, when `l * T₀` types `i`, the twist `T₀` followed by the
decorations of a letter carries the sort of the start reader of its label to the sort of the letter. -/
theorem typesNode_letters
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (P : DecoProgram) :
    ∀ (i : ℕ) (l T₀ : H), TypesNode T lo st tw P i (l * T₀) → ∀ t ∈ typedDecoWord T lo tl P i l,
      RT.letterSort (T.lo ((st t.2.1).1 * (T₀ * decoTw H tw P t)⁻¹) (st t.2.1).2) = RT.letterSort (loT t.1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l T₀ h t ht
    rw [TypesNode] at h
    rw [typedDecoWord] at ht
    revert h ht
    rcases hni : P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
    · intro _ ht
      simp at ht
    · intro h ht
      dsimp only at h ht
      rw [List.mem_singleton] at ht
      subst ht
      have h' := hsortR _ _ _ _ l h
      rw [one_mul] at h'
      have e : (st p.2).1 * (l * T₀)⁻¹ * l = (st p.2).1 * (T₀ * 1)⁻¹ := by group
      rw [e] at h'
      simpa [decoTw, hlo] using h'
    · intro h ht
      dsimp only at h ht
      obtain ⟨h1, h2⟩ := h
      rcases List.mem_append.mp ht with ht | ht
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte] at ht h1
          exact ih j hj l T₀ h1 t ht
        · simp [hj] at ht
      · by_cases hk : k < i
        · simp only [hk, ↓reduceDIte] at ht h2
          exact ih k hk _ T₀ (by rwa [mul_assoc]) t ht
        · simp [hk] at ht
    · intro h ht
      dsimp only at h ht
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at ht h
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        have := ih j hj _ T₀ (by rwa [mul_assoc]) t' (List.mem_reverse.mp ht')
        change RT.letterSort (T.lo ((st t'.2.1).1 * (T₀ * decoTw H tw P t')⁻¹) (st t'.2.1).2) =
          RT.letterSort (loT (dualLetter t'.1))
        rw [hsd]
        exact this
      · simp [hj] at ht
    · intro h ht
      dsimp only at h ht
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at ht h
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        have := ih j hj l (T₀ * tw g) (by rwa [← mul_assoc]) t' ht'
        rw [decoTw_decorate tw hni, ← mul_assoc]
        exact this
      · simp [hj] at ht

/-- **A twist types a node at a copy when it carries the start sorts to the sorts of all its letters** (the converse of
`typesNode_letters`). -/
theorem typesNode_of_letters
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (P : DecoProgram) :
    ∀ (i : ℕ) (l T₀ : H), (∀ t ∈ typedDecoWord T lo tl P i l,
      RT.letterSort (T.lo ((st t.2.1).1 * (T₀ * decoTw H tw P t)⁻¹) (st t.2.1).2) = RT.letterSort (loT t.1)) →
      TypesNode T lo st tw P i (l * T₀) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l T₀ h
    rw [TypesNode]
    have hw : ∀ t ∈ typedDecoWord T lo tl P i l,
        RT.letterSort (T.lo ((st t.2.1).1 * (T₀ * decoTw H tw P t)⁻¹) (st t.2.1).2) = RT.letterSort (loT t.1) := h
    rw [typedDecoWord] at hw
    revert hw
    rcases hni : P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
    · intro _
      trivial
    · intro hw
      dsimp only at hw ⊢
      have h1 := hw _ (List.mem_singleton_self _)
      simp only [decoTw, List.map_nil, List.prod_nil, mul_one, hlo] at h1
      have h' := hsortR _ _ _ _ l⁻¹ h1
      rw [mul_inv_cancel] at h'
      rw [← h']
      congr 2
      group
    · intro hw
      dsimp only at hw ⊢
      refine ⟨?_, ?_⟩
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          exact ih j hj l T₀ fun t ht => hw t (List.mem_append_left _ (by simpa [hj] using ht))
        · simp [hj]
      · by_cases hk : k < i
        · simp only [hk, ↓reduceDIte]
          rw [← mul_assoc]
          exact ih k hk _ T₀ fun t ht => hw t (List.mem_append_right _ (by simpa [hk] using ht))
        · simp [hk]
    · intro hw
      dsimp only at hw ⊢
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hw ⊢
        rw [← mul_assoc]
        refine ih j hj _ T₀ fun t' ht' => ?_
        have := hw (DecoLetter.dual t') (List.mem_map_of_mem (List.mem_reverse.mpr ht'))
        change RT.letterSort (T.lo ((st t'.2.1).1 * (T₀ * decoTw H tw P t')⁻¹) (st t'.2.1).2) =
          RT.letterSort (loT (dualLetter t'.1)) at this
        rw [hsd] at this
        exact this
      · simp [hj]
    · intro hw
      dsimp only at hw ⊢
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at hw ⊢
        rw [mul_assoc]
        refine ih j hj l (T₀ * tw g) fun t' ht' => ?_
        have := hw (DecoLetter.decorate (typedAddr i l) t') (List.mem_map_of_mem ht')
        rw [decoTw_decorate tw hni, ← mul_assoc] at this
        exact this
      · simp [hj]

/-- **A twist types a node exactly when it carries the start sorts to the sorts of the letters of the copy of the node
at the lift `1`**, letter by letter (Lemma 14.37). -/
theorem typesNode_iff
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (P : DecoProgram) (i : ℕ) (u : H) :
    TypesNode T lo st tw P i u ↔ ∀ t ∈ typedDecoWord T lo tl P i 1,
      RT.letterSort (T.lo ((st t.2.1).1 * (u * decoTw H tw P t)⁻¹) (st t.2.1).2) = RT.letterSort (loT t.1) := by
  constructor
  · intro h
    exact typesNode_letters st tw hsortR hlo hsd P i 1 u (by rwa [one_mul])
  · intro h
    have := typesNode_of_letters st tw hsortR hlo hsd P i 1 u h
    rwa [one_mul] at this

/-- **A typing twist of a port carries the start sorts to the sorts of the letters of the port.** -/
theorem typesPort_letters
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (P : DecoProgram) (j : ℕ) (b : Bool) (l T₀ : H) (h : TypesPort T lo st tw P (j, b) (l * T₀)) :
    ∀ t ∈ typedDecoPortWord T lo tl P j b l,
      RT.letterSort (T.lo ((st t.2.1).1 * (T₀ * decoTw H tw P t)⁻¹) (st t.2.1).2) = RT.letterSort (loT t.1) := by
  intro t ht
  cases b
  · simp only [TypesPort, Bool.false_eq_true, ↓reduceIte] at h
    simp only [typedDecoPortWord, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    have := typesNode_letters st tw hsortR hlo hsd P j _ T₀ (by rwa [mul_assoc]) t' (List.mem_reverse.mp ht')
    change RT.letterSort (T.lo ((st t'.2.1).1 * (T₀ * decoTw H tw P t')⁻¹) (st t'.2.1).2) =
      RT.letterSort (loT (dualLetter t'.1))
    rw [hsd]
    exact this
  · simp only [TypesPort, ↓reduceIte] at h
    simp only [typedDecoPortWord, ↓reduceIte] at ht
    exact typesNode_letters st tw hsortR hlo hsd P j l T₀ h t ht

end Letters

/-! ## The decorations read at the twists above them -/

section Decos

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **The value in `G ⋊ H` of the decorations of a typed letter**: the product of the values of their group words,
outermost first. -/
def decoPair (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (P : DecoProgram) (t : DecoLetter) :
    RT.Perms ⋊[actHom hτ.act hτ.mul] H :=
  (t.2.2.map fun k => pv (decoOfAddr H P k)).prod

/-- The twist of the value of the decorations of a typed letter is the product of their twists. -/
theorem decoPair_right (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (P : DecoProgram) (t : DecoLetter) :
    (decoPair hτ pv P t).right = decoTw H (fun h => (pv h).right) P t := by
  have h := map_list_prod (SemidirectProduct.rightHom : RT.Perms ⋊[actHom hτ.act hτ.mul] H →* H)
    (t.2.2.map fun k => pv (decoOfAddr H P k))
  simp only [SemidirectProduct.rightHom_eq_right, List.map_map] at h
  exact h

/-- The pair of a decorated letter multiplies by the pair of its decoration. -/
theorem decoPair_decorate (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {P : DecoProgram} {i h j : ℕ}
    (hn : P.node i = .deco h j) (l : H) (t : DecoLetter) :
    decoPair hτ pv P (DecoLetter.decorate (typedAddr i l) t) = pv h * decoPair hτ pv P t := by
  simp only [decoPair, DecoLetter.decorate, List.map_cons, List.prod_cons, decoOfAddr_typedAddr hn]

/-- **Every decoration of a typed letter is read at the twist above it** (Lemmas 14.34 and 14.37): at
a copy of the node `i` at the lift `l` reached with the twist `T₀` above it, when `l * T₀` types `i` and `κ i` types
`i` whenever a twist does, the product of the decorations of a letter in the typed reading, at the sort of the letter,
is the value of its decorations in `G ⋊ H` read at the twist `T₀`. -/
theorem typesNode_decos [RT.PrincipalReaders] (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (P : DecoProgram)
    (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u →
      TypesNode T lo st (fun h => (pv h).right) P i (κ i)) :
    ∀ (i : ℕ) (l T₀ : H), TypesNode T lo st (fun h => (pv h).right) P i (l * T₀) → ∀ t ∈ typedDecoWord T lo tl P i l,
      (t.2.2.map (typedDecoVal (fun h => (pv h).left) P act κ)).prod (RT.letterSort (loT t.1)) =
        act T₀ (decoPair hτ pv P t).left (RT.letterSort (loT t.1)) := by
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have act1 : ∀ u : H, act u 1 = 1 := fun u => (actHom hτ.act hτ.mul u).map_one
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l T₀ h t ht
    have h0 := h
    have ht0 := ht
    rw [TypesNode] at h
    rw [typedDecoWord] at ht
    revert h ht
    rcases hni : P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
    · intro _ ht
      simp at ht
    · intro _ ht
      dsimp only at ht
      rw [List.mem_singleton] at ht
      subst ht
      simp [decoPair, act1]
    · intro h ht
      dsimp only at h ht
      obtain ⟨h1, h2⟩ := h
      rcases List.mem_append.mp ht with ht | ht
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte] at ht h1
          exact ih j hj l T₀ h1 t ht
        · simp [hj] at ht
      · by_cases hk : k < i
        · simp only [hk, ↓reduceDIte] at ht h2
          exact ih k hk _ T₀ (by rwa [mul_assoc]) t ht
        · simp [hk] at ht
    · intro h ht
      dsimp only at h ht
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at ht h
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        have := ih j hj _ T₀ (by rwa [mul_assoc]) t' (List.mem_reverse.mp ht')
        change (t'.2.2.map (typedDecoVal (fun h => (pv h).left) P act κ)).prod (RT.letterSort (loT (dualLetter t'.1))) =
          act T₀ (decoPair hτ pv P t').left (RT.letterSort (loT (dualLetter t'.1)))
        rw [hsd]
        exact this
      · simp [hj] at ht
    · intro h ht
      dsimp only at h ht
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte] at ht h
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        have IH := ih j hj l (T₀ * (pv g).right) (by rwa [← mul_assoc]) t' ht'
        -- the letter of the copy as a typed letter
        obtain ⟨x, m, hx⟩ := lifted_of_mem_typedDecoWord hdual P i l _ ht0
        have hσ : RT.letterSort (loT (DecoLetter.decorate (typedAddr i l) t').1) =
            RT.letterSort (T.lo m (lo x)) := by rw [hx, hlo]
        -- the two twists typing the node read the decoration alike at the sort of the letter
        have B1 := typesNode_letters st (fun h => (pv h).right) hsortR hlo hsd P i l T₀ h0 _ ht0
        have hκi : TypesNode T lo st (fun h => (pv h).right) P i (l * (l⁻¹ * κ i)) := by
          rw [mul_inv_cancel_left]
          exact hκ i _ h0
        have B2 := typesNode_letters st (fun h => (pv h).right) hsortR hlo hsd P i l (l⁻¹ * κ i) hκi _ ht0
        rw [hσ] at B1 B2
        have C1 := letterSort_mul_right_congr hτ hpos T₀ B1.symm
        have C2 := letterSort_mul_right_congr hτ hpos (l⁻¹ * κ i) B2.symm
        set d := decoTw H (fun h => (pv h).right) P (DecoLetter.decorate (typedAddr i l) t') with hd
        have e1 : (st (DecoLetter.decorate (typedAddr i l) t').2.1).1 * (T₀ * d)⁻¹ * T₀ =
            (st (DecoLetter.decorate (typedAddr i l) t').2.1).1 * d⁻¹ := by group
        have e2 : (st (DecoLetter.decorate (typedAddr i l) t').2.1).1 * (l⁻¹ * κ i * d)⁻¹ * (l⁻¹ * κ i) =
            (st (DecoLetter.decorate (typedAddr i l) t').2.1).1 * d⁻¹ := by group
        rw [e1] at C1
        rw [e2] at C2
        have hagree := act_letterSort_congr hτ (pv g).left m (lo x) (C2.trans C1.symm)
        -- the product of the decorations at the sort of the letter
        have hfirst : typedDecoVal (fun h => (pv h).left) P act κ (typedAddr i l) = act (l⁻¹ * κ i) (pv g).left :=
          typedDecoVal_deco _ act κ hni l
        change ((typedDecoVal (fun h => (pv h).left) P act κ (typedAddr i l)) *
            (t'.2.2.map (typedDecoVal (fun h => (pv h).left) P act κ)).prod) (RT.letterSort (loT t'.1)) =
          act T₀ (decoPair hτ pv P (DecoLetter.decorate (typedAddr i l) t')).left (RT.letterSort (loT t'.1))
        rw [decoPair_decorate hτ pv hni, SemidirectProduct.mul_left, actHom_apply, act_mul_of hτ.act,
          act_act_of hτ.act hτ.mul, Pi.mul_apply, Pi.mul_apply, IH, hfirst]
        congr 1
        have hσ' : RT.letterSort (loT t'.1) = RT.letterSort (T.lo m (lo x)) := hσ
        rw [hσ']
        exact hagree
      · simp [hj] at ht

/-- **Every decoration of a letter of a typed port is read at the twist above it.** -/
theorem typesPort_decos [RT.PrincipalReaders] (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (P : DecoProgram)
    (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (j : ℕ) (b : Bool) (l T₀ : H) (h : TypesPort T lo st (fun h => (pv h).right) P (j, b) (l * T₀)) :
    ∀ t ∈ typedDecoPortWord T lo tl P j b l,
      (t.2.2.map (typedDecoVal (fun h => (pv h).left) P act κ)).prod (RT.letterSort (loT t.1)) =
        act T₀ (decoPair hτ pv P t).left (RT.letterSort (loT t.1)) := by
  intro t ht
  cases b
  · simp only [TypesPort, Bool.false_eq_true, ↓reduceIte] at h
    simp only [typedDecoPortWord, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    have := typesNode_decos hτ st hpos hlo hdual hsd P pv κ hκ j _ T₀ (by rwa [mul_assoc]) t'
      (List.mem_reverse.mp ht')
    change (t'.2.2.map (typedDecoVal (fun h => (pv h).left) P act κ)).prod (RT.letterSort (loT (dualLetter t'.1))) =
      act T₀ (decoPair hτ pv P t').left (RT.letterSort (loT (dualLetter t'.1)))
    rw [hsd]
    exact this
  · simp only [TypesPort, ↓reduceIte] at h
    simp only [typedDecoPortWord, ↓reduceIte] at ht
    exact typesNode_decos hτ st hpos hlo hdual hsd P pv κ hκ j l T₀ h t ht

/-- **A letter of a typed reference reads the value at the lifts of its member and its decorations**
(Lemmas 14.34 and 14.37): at a reference to a port typed by the product of its lift and the twist of its member,
the selected letter of the reading at the typed datum, as a global slot, is the image of the global slot of the start
of its label, at the sort of its start reader, under the list of the product of the member and the decorations. -/
theorem selOf_typesPort [RT.PrincipalReaders] (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (j : ℕ) (b : Bool) (l : H) (m : ℕ) (h : TypesPort T lo st (fun h => (pv h).right) P (j, b) (l * (pv m).right)) :
    ∀ t ∈ typedDecoPortWord T lo tl P j b l,
      ∃ is : Fin (RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2))),
        is.val = (D₀.start t.2.1 (untyped (loT t.1))).val ∧
        (⟨RT.letterSort (loT t.1), RT.readerSlot (loT t.1)
            ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).selOf (pv m).left t).2⟩ :
          Σ s, Fin (RT.slots s)) =
          listHom hτ.act hτ.mul (pv m * decoPair hτ pv P t)
            ⟨RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2), is⟩ := by
  intro t ht
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have B := typesPort_letters st (fun h => (pv h).right) hsortR hlo hsd P j b l (pv m).right h t ht
  have Adec := typesPort_decos hτ st hpos hlo hdual hsd P pv κ hκ j b l (pv m).right h t ht
  have hslots : RT.readerCount (loT t.1) =
      RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)) := by
    rw [RT.readerCount_eq_slots, ← B]
    exact slots_letterSort_lo hreaders _ _ _
  have hlt : (D₀.start t.2.1 (untyped (loT t.1))).val < RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)) :=
    lt_of_lt_of_eq (D₀.start t.2.1 (untyped (loT t.1))).isLt ((hcount _).trans hslots)
  refine ⟨⟨_, hlt⟩, rfl, ?_⟩
  rw [listHom_apply, Equiv.Perm.mul_apply, SemidirectProduct.mul_right, decoPair_right,
    letter_slot hτ _ (st t.2.1).1 (st t.2.1).2]
  have hsel : RT.readerSlot (loT t.1)
      ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).selOf (pv m).left t).2 =
        ((pv m).left * (t.2.2.map (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).decoVal).prod)
          (RT.letterSort (loT t.1))
          (RT.readerSlot (loT t.1) ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start t.2.1
            (loT t.1))) :=
    RT.readerSlot_act _ _ _
  refine sigma_slot_ext B.symm ?_
  rw [val_perm_congr _ B _ (RT.readerSlot (loT t.1)
    ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start t.2.1 (loT t.1)))
    (by simp [tdReading, RecordDatum.readerSlot_val]), hsel, SemidirectProduct.mul_left, actHom_apply]
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply]
  rw [← Adec]
  rfl

end Decos

/-! ## The typed oracle values at the lifts -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters)

omit [Fintype H] in
/-- The letters of a term do not depend on its members. -/
theorem decoSelLetters_map {G G' : Type} (P : DecoProgram) (f : G → G') :
    ∀ σ : DecoSel R₀ G, decoSelLetters lo P (σ.map f) = decoSelLetters lo P σ
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by
      simp only [DecoSel.map, decoSelLetters, decoSelLetters_map P f x, decoSelLetters_map P f y]
  | .dupRef _ _ _ _ => rfl

variable (RT) in
/-- **The datum of a selected letter of a typed term**: at a reference, its member address with its typed letter; at an
explicit word, its typed selected letter. -/
abbrev SlotDatum := (ℕ × DecoLetter) ⊕ (Σ a : Fin RT.letters, Fin (RT.readerCount a))

variable (T lo tl) in
/-- **The data of the selected letters of a typed term at the lifts of its letters**, in order: at a reference to a
typed port, read at the lift of its first letter, its member address with every typed letter of the port; at an
explicit word, its letters typed at their lifts; the parts of a concatenation, the second at the lifts after the
letters of the first; nothing at a duplicated reference. -/
def selDataL (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram) :
    DecoSel R₀ ℕ → List H → List (SlotDatum RT)
  | .lit s, ls => (T.selWordL R₀.readerCount hreaders₀ s ls).map Sum.inr
  | .ref j m b, ls => (typedDecoPortWord T lo tl P j b (ls.headD 1)).map fun t => .inl (m, t)
  | .cat x y, ls => selDataL hreaders₀ P x ls ++ selDataL hreaders₀ P y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => []

/-- **The relation of a selected letter and its datum**: at a reference datum, the selected letter is the typed letter
of the datum, and its global slot is the image of the global slot of the start of its label under the list of the
product of the member and the decorations; at an explicit datum, the selected letter is the datum. -/
def SlotRel (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters) (P : DecoProgram)
    (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (e : Σ a : Fin RT.letters, Fin (RT.readerCount a)) :
    SlotDatum RT → Prop
  | .inl d => e.1 = loT d.2.1 ∧
      ∃ is : Fin (RT.slots (RT.letterSort (T.lo (st d.2.2.1).1 (st d.2.2.1).2))),
        is.val = (D₀.start d.2.2.1 (untyped (loT d.2.1))).val ∧
        (⟨RT.letterSort e.1, RT.readerSlot e.1 e.2⟩ : Σ s, Fin (RT.slots s)) =
          listHom hτ.act hτ.mul (pv d.1 * decoPair hτ pv P d.2)
            ⟨RT.letterSort (T.lo (st d.2.2.1).1 (st d.2.2.1).2), is⟩
  | .inr x => e = x

/-- **The selected letters of a typed term read the values at the lifts of their members and decorations**
(Lemmas 14.34 and 14.37): at a term typed at the lifts of its letters, every selected letter of a
reference of the typed term over the typed program, read at the typed datum, is the image of the global slot of the
start of its label under the list of the product of its member and its decorations, and every letter of an explicit
word is its typed selected letter, letter by letter along `selDataL`. -/
theorem den_typedSelL_typed [RT.PrincipalReaders] (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u →
      TypesNode T lo st (fun h => (pv h).right) P i (κ i)) :
    ∀ (σ : DecoSel R₀ ℕ) (ls : List H), TypedSelL T lo st (fun h => (pv h).right) P σ ls →
      List.Forall₂ (SlotRel hτ st D₀ untyped P pv (loT := loT))
        (DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
          (typedSelL T lo hreaders₀ P (σ.map fun h => (pv h).left) ls))
        (selDataL T lo tl hreaders₀ P σ ls)
  | .lit s, ls, _ => by
      simp only [DecoSel.map, typedSelL, selDataL]
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x _ => rfl
  | .ref j m b, ls, hs => by
      change TypesPort T lo st (fun h => (pv h).right) P (j, b) (ls.headD 1 * (pv m).right) at hs
      by_cases he : (decoWordAt P j b).length = 0
      · have h₁ : typedDecoPortWord T lo tl P j b (refLiftL P j b ls) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact he)
        have h₂ : typedDecoPortWord T lo tl P j b (ls.headD 1) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact he)
        simp only [DecoSel.map, typedSelL, DecoSel.den_ref, decoWordAt_typedDecoProgram, selDataL, h₁, h₂,
          List.map_nil]
        exact List.Forall₂.nil
      · have hl : refLiftL P j b ls = ls.headD 1 := by
          unfold refLiftL
          exact ite_eq_right he
        simp only [DecoSel.map, typedSelL, hl, DecoSel.den_ref, decoWordAt_typedDecoProgram, selDataL]
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr fun t ht => ⟨rfl, ?_⟩
        exact selOf_typesPort hτ st hpos hlo hdual hsd D₀ untyped hcount P pv κ hκ j b (ls.headD 1) m hs t ht
  | .cat x y, ls, hs => by
      obtain ⟨hx, hy⟩ := hs
      simp only [DecoSel.map, typedSelL, DecoSel.den_cat, selDataL, decoSelLetters_map]
      exact List.rel_append (den_typedSelL_typed hpos hreaders₀ hlo hdual hsd D₀ untyped hcount P pv κ hκ x ls hx)
        (den_typedSelL_typed hpos hreaders₀ hlo hdual hsd D₀ untyped hcount P pv κ hκ y _ hy)
  | .dupRef _ _ _ _, _, _ => List.Forall₂.nil

variable (T lo tl) in
/-- **The data of the turn slots of an expression**, word node by word node in the order of the word nodes
(`oracleTurns`): at the word node at the offset `off`, those of the listed value of its key read at the lifts
`lifts.getD off []` of its turn coordinates. -/
def turnDataL (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (turns : List (ℕ × DecoSel R₀ ℕ))
    (lifts : List (List H)) (P : DecoProgram) : CExpr R₀.signature → ℕ → List (SlotDatum RT)
  | .comp f g, off => turnDataL hreaders₀ turns lifts P f off ++ turnDataL hreaders₀ turns lifts P g (off + nWord f)
  | .tensor f g, off =>
      turnDataL hreaders₀ turns lifts P f off ++ turnDataL hreaders₀ turns lifts P g (off + nWord f)
  | .table _ _ _, off => selDataL T lo tl hreaders₀ P ((turns.lookup off).getD (.lit [])) (lifts.getD off [])
  | .identity _, off => selDataL T lo tl hreaders₀ P ((turns.lookup off).getD (.lit [])) (lifts.getD off [])
  | .cup _, off => selDataL T lo tl hreaders₀ P ((turns.lookup off).getD (.lit [])) (lifts.getD off [])
  | .cap _, off => selDataL T lo tl hreaders₀ P ((turns.lookup off).getD (.lit [])) (lifts.getD off [])
  | _, _ => []

/-- **The turn tuple of the typed oracle reads the values at the lifts of the members and decorations of its letters**
(Lemmas 14.34 and 14.37): when the oracle values are typed at the lifts of their turn coordinates
(`TypedRefsL`), every turn of the turn tuple read from the typed oracle at the typed datum is the number of a selected
letter of the typed datum related to its datum (`SlotRel`), turn by turn along `turnDataL`. -/
theorem oracleTurnsL_typed [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (turns : List (ℕ × DecoSel R₀ ℕ)) (lifts : List (List H)) (c₀ : CExpr R₀.signature)
    (htyped : TypedRefsL T lo st (fun h => (pv h).right) P turns lifts c₀) :
    ∀ (c : CExpr R₀.signature) (off : ℕ), off + nWord c ≤ nWord c₀ →
      List.Forall₂ (fun (t : Fin d) (sd : SlotDatum RT) =>
          ∃ e : Σ a : Fin RT.letters, Fin (RT.readerCount a), t.val = e.2.val ∧
            SlotRel hτ st D₀ untyped P pv (loT := loT) e sd)
        (oracleTurns hr (decoAlg (typedDecoProgram T lo tl P)
            (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ))
          (fun off => tdOracleL T lo hreaders₀ P (tableOracle turns fun m => (pv m).left) lifts off) c off)
        (turnDataL T lo tl hreaders₀ turns lifts P c off) := by
  -- one word node
  have word : ∀ off, off < nWord c₀ →
      List.Forall₂ (fun (t : Fin d) (sd : SlotDatum RT) =>
          ∃ e : Σ a : Fin RT.letters, Fin (RT.readerCount a), t.val = e.2.val ∧
            SlotRel hτ st D₀ untyped P pv (loT := loT) e sd)
        (selTurns hr (DecoSel.den (typedDecoProgram T lo tl P)
          (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
          (tdOracleL T lo hreaders₀ P (tableOracle turns fun m => (pv m).left) lifts off)))
        (selDataL T lo tl hreaders₀ P ((turns.lookup off).getD (.lit [])) (lifts.getD off [])) := by
    intro off hoff
    have hsel : TypedSelL T lo st (fun h => (pv h).right) P ((turns.lookup off).getD (.lit []))
        (lifts.getD off []) := by
      cases hl : turns.lookup off with
      | none => trivial
      | some σ => exact htyped off hoff σ hl
    have key := den_typedSelL_typed hτ st hpos hreaders₀ hlo hdual hsd D₀ untyped hcount P pv κ hκ _ _ hsel
    unfold selTurns
    rw [List.forall₂_map_left_iff]
    exact key.imp fun e sd h => ⟨e, rfl, h⟩
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro off h
      simp only [nWord] at h
      simp only [oracleTurns, turnDataL]
      exact List.rel_append (ihf off (by omega)) (ihg _ (by omega))
  | tensor f g ihf ihg =>
      intro off h
      simp only [nWord] at h
      simp only [oracleTurns, turnDataL]
      exact List.rel_append (ihf off (by omega)) (ihg _ (by omega))
  | table _ _ _ =>
      intro off h
      simp only [nWord] at h
      exact word off (by omega)
  | identity _ =>
      intro off h
      simp only [nWord] at h
      exact word off (by omega)
  | cup _ =>
      intro off h
      simp only [nWord] at h
      exact word off (by omega)
  | cap _ =>
      intro off h
      simp only [nWord] at h
      exact word off (by omega)
  | occ _ => intro _ _; exact List.Forall₂.nil
  | read _ => intro _ _; exact List.Forall₂.nil
  | select _ => intro _ _; exact List.Forall₂.nil

end Oracle

/-! ## The products of the members and the decorations as group words -/

section Products

variable {G : Type} [Group G]

/-- **A word times a list of words, as appended product nodes**: the address of the product. -/
def chainWords (ws : List GroupWordNode) (a : ℕ) : List ℕ → List GroupWordNode × ℕ
  | [] => (ws, a)
  | h :: hs => chainWords (ws ++ [.mul a h]) ws.length hs

/-- **The appended product nodes read the product** of the word and the words of the list, and keep the earlier
nodes. -/
theorem chainWords_spec (leaf : ℕ → G) : ∀ (hs : List ℕ) (ws : List GroupWordNode) (a : ℕ), a < ws.length →
    (∀ h ∈ hs, h < ws.length) →
    (∃ ext, (chainWords ws a hs).1 = ws ++ ext) ∧ (chainWords ws a hs).2 < (chainWords ws a hs).1.length ∧
      groupWordValue (chainWords ws a hs).1 leaf (chainWords ws a hs).2 =
        groupWordValue ws leaf a * (hs.map (groupWordValue ws leaf)).prod
  | [], ws, a, ha, _ => ⟨⟨[], by simp [chainWords]⟩, ha, by simp [chainWords]⟩
  | h :: hs, ws, a, ha, hhs => by
      have hh : h < ws.length := hhs h (List.mem_cons_self ..)
      have hlen : ws.length < (ws ++ [GroupWordNode.mul a h]).length := by simp
      obtain ⟨⟨ext, hext⟩, hlt, hval⟩ := chainWords_spec leaf hs (ws ++ [.mul a h]) ws.length hlen
        (fun h' hh' => by have := hhs h' (List.mem_cons_of_mem _ hh'); simp; omega)
      refine ⟨⟨[GroupWordNode.mul a h] ++ ext, by simp only [chainWords]; rw [hext, List.append_assoc]⟩, hlt, ?_⟩
      have hmap : hs.map (groupWordValue (ws ++ [.mul a h]) leaf) = hs.map (groupWordValue ws leaf) :=
        List.map_congr_left fun h' hh' => groupWordValue_append leaf ws _ (hhs h' (List.mem_cons_of_mem _ hh'))
      simp only [chainWords]
      rw [hval, groupWordValue_push, read_mul_eq, hmap, List.map_cons, List.prod_cons, mul_assoc]

/-- **The products of a list of entries, as appended product nodes**: every entry `(a, hs)` the product of the word
`a` and the words of `hs`; the addresses of the products, in order. -/
def productWords (ws : List GroupWordNode) : List (ℕ × List ℕ) → List GroupWordNode × List ℕ
  | [] => (ws, [])
  | (a, hs) :: rest =>
      ((productWords (chainWords ws a hs).1 rest).1,
        (chainWords ws a hs).2 :: (productWords (chainWords ws a hs).1 rest).2)

/-- **The appended products read the products of the entries** and keep the earlier nodes. -/
theorem productWords_spec (leaf : ℕ → G) : ∀ (es : List (ℕ × List ℕ)) (ws : List GroupWordNode),
    (∀ e ∈ es, e.1 < ws.length ∧ ∀ h ∈ e.2, h < ws.length) →
    (∃ ext, (productWords ws es).1 = ws ++ ext) ∧ (productWords ws es).2.length = es.length ∧
      ∀ (m : ℕ) (e : ℕ × List ℕ), es[m]? = some e → ∃ w, (productWords ws es).2[m]? = some w ∧
        groupWordValue (productWords ws es).1 leaf w =
          groupWordValue ws leaf e.1 * (e.2.map (groupWordValue ws leaf)).prod
  | [], ws, _ => ⟨⟨[], by simp [productWords]⟩, rfl, fun m e h => by simp at h⟩
  | (a, hs) :: rest, ws, hes => by
      obtain ⟨ha, hhs⟩ := hes (a, hs) (List.mem_cons_self ..)
      obtain ⟨⟨ext₁, h₁⟩, hlt₁, hval₁⟩ := chainWords_spec leaf hs ws a ha hhs
      have hrest : ∀ e ∈ rest, e.1 < (chainWords ws a hs).1.length ∧ ∀ h ∈ e.2, h < (chainWords ws a hs).1.length := by
        intro e he
        obtain ⟨h1, h2⟩ := hes e (List.mem_cons_of_mem _ he)
        rw [h₁, List.length_append]
        exact ⟨by omega, fun h hh => by have := h2 h hh; omega⟩
      obtain ⟨⟨ext₂, h₂⟩, hlen₂, hval₂⟩ := productWords_spec leaf rest (chainWords ws a hs).1 hrest
      refine ⟨⟨ext₁ ++ ext₂, by simp only [productWords]; rw [h₂, h₁, List.append_assoc]⟩,
        by simp [productWords, hlen₂], ?_⟩
      intro m e he
      cases m with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          refine ⟨(chainWords ws a hs).2, by simp [productWords], ?_⟩
          simp only [productWords]
          rw [h₂, groupWordValue_append leaf _ _ hlt₁, hval₁]
      | succ m =>
          simp only [List.getElem?_cons_succ] at he
          obtain ⟨w, hw, hv⟩ := hval₂ m e he
          refine ⟨w, by simp [productWords, hw], ?_⟩
          simp only [productWords]
          rw [hv]
          obtain ⟨h1, h2⟩ := hes e (List.mem_cons_of_mem _ (List.mem_of_getElem? he))
          have hmap : e.2.map (groupWordValue (ws ++ ext₁) leaf) = e.2.map (groupWordValue ws leaf) :=
            List.map_congr_left fun h hh => groupWordValue_append leaf _ _ (h2 h hh)
          rw [h₁, groupWordValue_append leaf _ _ h1, hmap]

end Products

/-! ## The turns of the typed oracle as values of group words at the lifts -/

section TurnValues

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- An address of a program of group words, `0` off the program. -/
def guardAddr (ws : List GroupWordNode) (a : ℕ) : ℕ := if a < ws.length then a else 0

/-- The guarded address lies inside the program. -/
theorem guardAddr_lt {ws : List GroupWordNode} (h0 : ws[0]? = some .one) (a : ℕ) : guardAddr ws a < ws.length := by
  unfold guardAddr
  split_ifs with h
  · exact h
  · exact (List.getElem?_eq_some_iff.mp h0).1

/-- A group word off the program reads the unit. -/
theorem groupWordValue_of_length_le {G : Type} [Group G] (ws : List GroupWordNode) (leaf : ℕ → G) {a : ℕ}
    (ha : ws.length ≤ a) : groupWordValue ws leaf a = 1 := by
  unfold groupWordValue
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_groupWordValuesFrom]; exact ha)]
  rfl

/-- A guarded address reads the value of the address when the first node is the unit. -/
theorem groupWordValue_guardAddr {G : Type} [Group G] {ws : List GroupWordNode} (h0 : ws[0]? = some .one)
    (leaf : ℕ → G) (a : ℕ) : groupWordValue ws leaf (guardAddr ws a) = groupWordValue ws leaf a := by
  unfold guardAddr
  split_ifs with h
  · rfl
  · rw [groupWordValue_of_length_le ws leaf (Nat.le_of_not_lt h)]
    cases ws with
    | nil => simp at h0
    | cons w rest =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        subst h0
        rw [show GroupWordNode.one :: rest = [GroupWordNode.one] ++ rest from rfl,
          groupWordValue_append leaf [GroupWordNode.one] rest (by simp)]
        rfl

/-- The related element of an entry of the second list of a pointwise relation. -/
theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) :
    ∀ {m : ℕ} {b : β}, l₂[m]? = some b → ∃ a, l₁[m]? = some a ∧ R a b := by
  induction h with
  | nil => intro m b hb; simp at hb
  | @cons a b' l₁ l₂ hab _ ih =>
      intro m b hb
      cases m with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          exact ⟨a, rfl, hab⟩
      | succ m =>
          simp only [List.getElem?_cons_succ] at hb ⊢
          exact ih hb

variable (H) in
/-- **The entries of the turn slots**: at a reference slot, the guarded address of the member and of every decoration
of its typed letter; the unit at an explicit slot. -/
def turnEntries (base : List GroupWordNode) (P : DecoProgram) (data : List (SlotDatum RT)) : List (ℕ × List ℕ) :=
  data.map fun sd => match sd with
    | .inl dl => (guardAddr base dl.1, (dl.2.2.2.map (decoOfAddr H P)).map (guardAddr base))
    | .inr _ => (0, [])

end TurnValues

/-! ## The twist of the decorations of a node -/

section Kappa

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H)

open Classical in
/-- **The twist of the decorations of a node** (Lemma 14.37): the first lift, in the numbering of the lifts,
typing the node; `1` when no twist types it. The decoration of the copy of the node at the lift `l` is read at
`l⁻¹ κ_i`. -/
def decoKappa (P : DecoProgram) (i : ℕ) : H :=
  match (List.range (Fintype.card H)).find? (fun k => decide (TypesNode T lo st tw P i (liftOfIdx k))) with
  | some k => liftOfIdx k
  | none => 1

open Classical in
/-- **The twist of the decorations of a node types the node whenever a twist does.** -/
theorem decoKappa_types (P : DecoProgram) (i : ℕ) (u : H) (h : TypesNode T lo st tw P i u) :
    TypesNode T lo st tw P i (decoKappa T lo st tw P i) := by
  unfold decoKappa
  have hu : (Fintype.equivFin H u : ℕ) ∈ List.range (Fintype.card H) :=
    List.mem_range.mpr (Fintype.equivFin H u).isLt
  have hp : decide (TypesNode T lo st tw P i (liftOfIdx (Fintype.equivFin H u : ℕ))) = true := by
    rw [liftOfIdx_equivFin]
    exact decide_eq_true h
  cases hf : (List.range (Fintype.card H)).find?
      (fun k => decide (TypesNode T lo st tw P i (liftOfIdx k))) with
  | none =>
      exact absurd hp (by simpa using List.find?_eq_none.mp hf _ hu)
  | some k =>
      simpa using List.find?_some hf

end Kappa

/-! ## The leaves at the lifts -/

section Leaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ}

/-- **The leaf of a variable at the lifts** (Lemmas 14.24 and 14.34): at an occurrence variable, its list decoded
from the
tuple and the twist of its occurrence at its right lift (`CExpr.occLifts` from the root lift `1`); `(1, 1)` at the
other variables. -/
def liftLeaf (code : RT.Perms ↪ Fin d) (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature) (y : List (Fin d))
    (j : ℕ) : RT.Perms × H :=
  match (CExpr.occLifts outP 1 c)[j]? with
  | some (some (k, ρ)) => (((y[j]?).bind (Expr.decodePerm code)).getD 1,
      nodeTwist T.σ (R₀.signature.input k) (R₀.signature.output k) ρ)
  | _ => (1, 1)

/-- **The twist of the leaf of a variable at the lifts**: the twist of its occurrence at its right lift, `1` at the
other variables; it does not depend on the tuple. -/
def liftLeafTwist (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature) (j : ℕ) : H :=
  match (CExpr.occLifts outP 1 c)[j]? with
  | some (some (k, ρ)) => nodeTwist T.σ (R₀.signature.input k) (R₀.signature.output k) ρ
  | _ => 1

/-- The twist of a lifted leaf is its leaf twist. -/
theorem liftLeaf_snd (code : RT.Perms ↪ Fin d) (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature)
    (y : List (Fin d)) (j : ℕ) : (liftLeaf T code outP c y j).2 = liftLeafTwist T outP c j := by
  unfold liftLeaf liftLeafTwist
  split <;> rfl

/-- **The twist of a group word at the lifts** does not depend on the tuple: it is the value of the word at the
twists of the leaves. -/
theorem liftValue_twist {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (code : RT.Perms ↪ Fin d) (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature) (y : List (Fin d))
    (words : List GroupWordNode) (i : ℕ) :
    (pairValue hact hmul words (liftLeaf T code outP c y) i).right =
      groupWordValue words (liftLeafTwist T outP c) i := by
  rw [pairValue_right]
  congr 1
  funext j
  exact liftLeaf_snd T code outP c y j

end Leaves

end SymPlGH.Record.Direct

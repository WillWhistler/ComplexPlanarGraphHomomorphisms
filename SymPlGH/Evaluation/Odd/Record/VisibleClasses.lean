module

public import SymPlGH.Evaluation.Odd.Record.WordTables
public import SymPlGH.Evaluation.Odd.Record.LoopTransportForms
public import SymPlGH.Evaluation.Odd.Record.PermittedTest

/-!
# The visible classes of blocks

Lemma 14.36 (for blocks b, b' of K_a in kappa, write b <= b' if each
test positive at b is also positive at b', and b == b' if the two have equal supports; the visible classes are
the classes H; <= is ==, and each selected letter at a position, as well as its dual, maps visible classes
bijectively onto visible classes; each visible class H has a fixed test T_H, a product of tests, which among
the blocks of type a in kappa is positive exactly on H; on each visible class of right blocks it is constant
whether a column of a native node is nonzero and whether two nonzero columns of one port are parallel),
Section 14 (by the loop calculation, a selected word acts by a bijection that preserves this order in both
directions. Two
comparable blocks of that type in κ are joined by such a word returning to the type. Iterating the induced
permutation to its finite order proves reverse inclusion), Section 14 (a selected letter is a total line).

The tests are the closed expressions with the list `1` at their root, read at a pair `(ρ, b)` of a lift and a block
(`twReadAt`). At a lift `ρ` a block `b` lies below `b'` when every test nonzero at `b` is nonzero at `b'`
(`LiftedLetters.testLe`). A line letter whose selected pieces meet every block at both ends is a bijection of the
blocks (`MoritaLines.exists_lineEquiv`), and the loop of the letter around a test reads at a right block the test at its
left block times a nonzero weight, so the bijection is monotone (`LoopCaps.testLe_letter`). Pairs joined by steps of
line letters (`LiftedLetters.lineStep`) are joined by a chain of such bijections; a step is undone by a forward chain
through the dual letter, whose bijection composed with that of the letter is a permutation of finite order
(`LiftedLetters.TotalLines.reach_symm`). A chain returning to its lift is a monotone permutation of finite order, so two
blocks of one lift joined by line steps that are comparable are equivalent (`LoopCaps.testLe_symm_of_reach`). This
replaces the converse read from the dual letter in Lemma 14.36 by forward words of the letter and its dual.

* `MoritaLines.rows_partial`, `MoritaLines.leftOf_single`, `MoritaLines.exists_lineEquiv`: **a total line letter is a
  bijection of the blocks**;
* `LiftedLetters.TotalLines`: the line letters are total lines with a positive number of slots, closed under the dual;
* `LiftedLetters.lineStep`, `LiftedLetters.TotalLines.reach_symm`, `LiftedLetters.TotalLines.reach_of_eqvGen`: the
  steps of the line letters, and **every chain of steps is undone by a chain of steps**;
* `LiftedLetters.testLe`, `LoopCaps.testLe_letter`, `LoopCaps.reach_perm`, `LoopCaps.testLe_symm_of_reach`: **the order
  of the test supports, and comparable joined blocks are equivalent** (Lemma 14.36);
* `LiftedLetters.visRel`, `LiftedLetters.visSetoid`, `LoopCaps.visibleClasses`: **the visible classes** as the word
  tables use them, every line letter carrying a class into one class;
* `LoopCaps.visibleClasses_classOf_eq_iff`, `LoopCaps.twReadAt_ne_zero_congr`, `LoopCaps.twKernAt_ne_zero_congr`,
  `LoopCaps.twX_colMat_ne_zero_congr`: **the support of every test is a union of classes**, in particular the support
  of the kernel test of a state at two readings and the nonzero columns of a state (Section 12);
* `LiftedLetters.ClosedTest`, `LiftedLetters.constTest`, `LiftedLetters.sepTest`, `LoopCaps.testLe_iff_sepTest`,
  `LoopCaps.classOf_eq_iff_sepTest`: **the separating tests** of a class (Section 12), one for every block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

/-! ## A total line letter is a bijection of the blocks -/

namespace MoritaLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- The partial bijection of a single line letter at a pair of its line. -/
theorem leftOf_single {x : Fin R.letters} (hx : M.isLine x) (i : Fin (R.readerCount x)) {b c : Fin M.blocks}
    (h : 0 < M.mult x i b c) : M.leftOf [⟨x, i⟩] c = some b := by
  classical
  have hex : ∃ b', 0 < M.mult x i b' c := ⟨b, h⟩
  simp only [MoritaLines.leftOf, Option.bind_some]
  rw [dite_eq_left hex]
  exact congrArg some (M.line_partial x hx i _ _ c (Classical.choose_spec hex) h)

/-- A single letter carries a right block to a left block of positive multiplicity. -/
theorem mult_of_leftOf_single {x : Fin R.letters} {i : Fin (R.readerCount x)} {b c : Fin M.blocks}
    (h : M.leftOf [⟨x, i⟩] c = some b) : 0 < M.mult x i b c := by
  classical
  simp only [MoritaLines.leftOf, Option.bind_some] at h
  split_ifs at h with hex
  rw [← Option.some.inj h]
  exact Classical.choose_spec hex

/-- **A total line letter is a bijection of the blocks** (Section 14): its partial bijection at a slot whose selected
piece meets every block at both ends is a permutation of the blocks. -/
theorem exists_lineEquiv {x : Fin R.letters} (hx : M.isLine x) (i : Fin (R.readerCount x))
    (hcol : ∀ c, ∃ b, 0 < M.mult x i b c) (hrow : ∀ b, ∃ c, 0 < M.mult x i b c) :
    ∃ e : Equiv.Perm (Fin M.blocks), ∀ c, M.leftOf [⟨x, i⟩] c = some (e c) := by
  choose f hf using hcol
  have hsurj : Function.Surjective f := fun b => by
    obtain ⟨c, hc⟩ := hrow b
    exact ⟨c, M.line_partial x hx i _ _ c (hf c) hc⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun c => M.leftOf_single hx i (hf c)⟩

end MoritaLines

/-! ## A monotone permutation of a finite preorder -/

/-- **A monotone permutation of finite order reverses the comparisons it makes** (Lemma 14.36: from b <= b' = w(b)
follows w(b) <= w^2(b) <= ... <= w^k(b) = b): when a block lies below its image, the image lies below the block. -/
theorem le_of_le_perm {α : Type} [Fintype α] [DecidableEq α] (r : α → α → Prop) (hrefl : ∀ x, r x x)
    (htrans : ∀ x y z, r x y → r y z → r x z) (e : Equiv.Perm α) (hmono : ∀ x y, r x y → r (e x) (e y)) (b : α)
    (h : r b (e b)) : r (e b) b := by
  have hstep : ∀ j : ℕ, r ((e ^ j) b) ((e ^ (j + 1)) b) := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
        rw [pow_succ' e j, pow_succ' e (j + 1), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact hmono _ _ ih
  have hchain : ∀ j : ℕ, r (e b) ((e ^ (j + 1)) b) := by
    intro j
    induction j with
    | zero => simpa using hrefl (e b)
    | succ j ih => exact htrans _ _ _ ih (hstep (j + 1))
  have hk := orderOf_pos e
  have h1 := hchain (orderOf e - 1)
  rwa [Nat.sub_add_cancel hk, pow_orderOf_eq_one, Equiv.Perm.one_apply] at h1

/-! ## The steps of the line letters -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (M : MoritaLines R laws)

/-- **The line letters are total lines closed under the dual** (Lemma 14.32 and Section 14): at every lift the selected
piece
at every slot of a typed line letter meets every block at both ends, a typed line letter has a slot, the letters have
duals with inverse permutations, and the typed letter of the dual at the lift after a typed line letter is a line. -/
structure TotalLines (dual : Fin n → Fin n) : Prop where
  col : ∀ (l : H) (a : Fin n), M.isLine (T.lo l a) → ∀ (i : Fin (R.readerCount (T.lo l a))) (c : Fin M.blocks),
    ∃ b, 0 < M.mult (T.lo l a) i b c
  row : ∀ (l : H) (a : Fin n), M.isLine (T.lo l a) → ∀ (i : Fin (R.readerCount (T.lo l a))) (b : Fin M.blocks),
    ∃ c, 0 < M.mult (T.lo l a) i b c
  slot : ∀ (l : H) (a : Fin n), M.isLine (T.lo l a) → 0 < R.readerCount (T.lo l a)
  sigma_dual : ∀ a, T.σ a * T.σ (dual a) = 1
  isLine_dual : ∀ (l : H) (a : Fin n), M.isLine (T.lo l a) → M.isLine (T.lo (T.σ a * l) (dual a))

/-- **A step of a line letter** from a right pair to a left pair (Lemma 14.35, line-connected pairs
on the lifted graph):
a typed line letter at the left lift `l`, read at a slot, carries the right block at the lift `σ_a l` to the left
block. -/
def lineStep (p q : H × Fin M.blocks) : Prop :=
  ∃ (a : Fin n) (i : Fin (R.readerCount (T.lo q.1 a))), M.isLine (T.lo q.1 a) ∧ p.1 = T.σ a * q.1 ∧
    M.leftOf [⟨T.lo q.1 a, i⟩] p.2 = some q.2

variable {T M} {dual : Fin n → Fin n}

/-- The bijection of a typed line letter at a slot. -/
theorem TotalLines.exists_equiv (hL : T.TotalLines M dual) (l : H) (a : Fin n) (hx : M.isLine (T.lo l a))
    (i : Fin (R.readerCount (T.lo l a))) :
    ∃ e : Equiv.Perm (Fin M.blocks), ∀ c, M.leftOf [⟨T.lo l a, i⟩] c = some (e c) :=
  M.exists_lineEquiv hx i (hL.col l a hx i) (hL.row l a hx i)

/-- For total lines, the twist of the dual letter times that of the letter is the identity. -/
theorem TotalLines.sigma_dual_mul (hL : T.TotalLines M dual) (a : Fin n) : T.σ (dual a) * T.σ a = 1 :=
  mul_eq_one_comm.mp (hL.sigma_dual a)

/-- **A step of a line letter is undone by a chain of steps** (Section 14): from the left pair the dual letter,
read at the right lift of the letter, steps back to that lift, and the bijection of the letter followed by that of the
dual is a permutation of the blocks there; iterating it to its finite order returns to the right block. -/
theorem TotalLines.reach_of_lineStep (hL : T.TotalLines M dual) {p q : H × Fin M.blocks} (h : T.lineStep M p q) :
    Relation.ReflTransGen (T.lineStep M) q p := by
  rcases p with ⟨ρ, c⟩
  rcases q with ⟨l, d⟩
  obtain ⟨a, i, hx, hρ, hcd⟩ := h
  obtain rfl : ρ = T.σ a * l := hρ
  change M.isLine (T.lo l a) at hx
  change M.leftOf [⟨T.lo l a, i⟩] c = some d at hcd
  obtain ⟨e, he⟩ := hL.exists_equiv l a hx i
  have hx' : M.isLine (T.lo (T.σ a * l) (dual a)) := hL.isLine_dual l a hx
  obtain ⟨e', he'⟩ := hL.exists_equiv (T.σ a * l) (dual a) hx' ⟨0, hL.slot _ _ hx'⟩
  have hlift : l = T.σ (dual a) * (T.σ a * l) := by rw [← mul_assoc, hL.sigma_dual_mul, one_mul]
  have s1 : ∀ y, T.lineStep M (T.σ a * l, y) (l, e y) := fun y => ⟨a, i, hx, rfl, he y⟩
  have s2 : ∀ y, T.lineStep M (l, y) (T.σ a * l, e' y) := fun y => ⟨dual a, ⟨0, hL.slot _ _ hx'⟩, hx', hlift, he' y⟩
  have hπ : ∀ y, Relation.ReflTransGen (T.lineStep M) (T.σ a * l, y) (T.σ a * l, (e.trans e') y) := fun y =>
    Relation.ReflTransGen.head (s1 y) (Relation.ReflTransGen.single (s2 (e y)))
  have hpow : ∀ (j : ℕ) (y : Fin M.blocks),
      Relation.ReflTransGen (T.lineStep M) (T.σ a * l, y) (T.σ a * l, ((e.trans e') ^ j) y) := by
    intro j
    induction j with
    | zero => intro y; simpa using Relation.ReflTransGen.refl
    | succ j ih =>
        intro y
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact (hπ y).trans (ih _)
  have hd : d = e c := Option.some.inj (hcd.symm.trans (he c))
  subst hd
  have hk := orderOf_pos (e.trans e')
  have hc : ((e.trans e') ^ (orderOf (e.trans e') - 1)) ((e.trans e') c) = c := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hk, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  have h2 := hpow (orderOf (e.trans e') - 1) ((e.trans e') c)
  rw [hc] at h2
  exact Relation.ReflTransGen.head (s2 (e c)) h2

/-- **Every chain of steps of line letters is undone by a chain of steps.** -/
theorem TotalLines.reach_symm (hL : T.TotalLines M dual) {p q : H × Fin M.blocks}
    (h : Relation.ReflTransGen (T.lineStep M) p q) : Relation.ReflTransGen (T.lineStep M) q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact (hL.reach_of_lineStep hs).trans ih

/-- **Pairs line-connected in either direction are joined by a chain of steps.** -/
theorem TotalLines.reach_of_eqvGen (hL : T.TotalLines M dual) {p q : H × Fin M.blocks}
    (h : Relation.EqvGen (T.lineStep M) p q) : Relation.ReflTransGen (T.lineStep M) p q := by
  induction h with
  | rel x y hxy => exact Relation.ReflTransGen.single hxy
  | refl x => exact Relation.ReflTransGen.refl
  | symm x y _ ih => exact hL.reach_symm ih
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end LiftedLetters

/-! ## The order of the test supports -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (M : MoritaLines R laws)

/-- **The order of the test supports at a lift** (Section 12): every closed test with the list `1`
at its root nonzero at
the block `b` is nonzero at the block `b'`. -/
def testLe (ρ : H) (b b' : Fin M.blocks) : Prop :=
  ∀ (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D), Expr.top D ℓ = 1 →
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b ρ D ℓ ≠ 0 →
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b' ρ D ℓ ≠ 0

/-- The visibility test relation is reflexive. -/
theorem testLe_refl (ρ : H) (b : Fin M.blocks) : testLe laws T mat A readers hreaders M ρ b b :=
  fun _ _ _ h => h

/-- The visibility test relation is transitive. -/
theorem testLe_trans (ρ : H) (b b' b'' : Fin M.blocks) (h : testLe laws T mat A readers hreaders M ρ b b')
    (h' : testLe laws T mat A readers hreaders M ρ b' b'') : testLe laws T mat A readers hreaders M ρ b b'' :=
  fun D ℓ ht hb => h' D ℓ ht (h D ℓ ht hb)

end LiftedLetters

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

/-- **The loop of a line letter around a test reads the test at the left block** (Lemma 14.36, the loop transport of
Lemma 14.35): at a right block whose left block is `d`, the reading of the loop is a nonzero multiple of the reading
of the
test at `d`. -/
theorem twReadAt_loop1S_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (l : H) (a : Fin n)
    (i : Fin (R.readerCount (T.lo l a))) (hx : M.isLine (T.lo l a)) (D : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers D) (htop : Expr.top D ℓ = 1) {c d : Fin M.blocks}
    (hd : M.leftOf [⟨T.lo l a, i⟩] c = some d) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c (T.σ a * l) (K.loop1S a D)
        (K.loop1LS a (Fin.cast (hreaders l a) i) ℓ) ≠ 0 ↔
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M d l D ℓ ≠ 0 := by
  have hl1 : leftLift T.σ [a] (T.σ a * l) = l := by simp [leftLift]
  have hmd : 0 < M.mult (T.lo l a) i d c := M.mult_of_leftOf_single hd
  rw [K.twReadAt_loop1S_at M hA hT (T.σ a * l) l a hl1 D i ℓ c htop]
  rw [Finset.sum_eq_single d (fun b _ hb => by
    have hw : M.loopWeight (T.lo l a) {i} b c = 0 := by
      by_contra hne
      obtain ⟨i', hi', hm⟩ := (M.loopWeight_ne_zero_iff _ _ _ _).mp hne
      rw [Finset.mem_singleton] at hi'
      subst hi'
      exact hb (M.line_partial _ hx _ _ _ _ hm hmd)
    rw [hw, zero_mul]) (fun h => absurd (Finset.mem_univ d) h)]
  have hw : M.loopWeight (T.lo l a) {i} d c ≠ 0 :=
    (M.loopWeight_ne_zero_iff _ _ _ _).mpr ⟨i, Finset.mem_singleton_self i, hmd⟩
  exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero hw h⟩

include K in
/-- **The bijection of a line letter is monotone for the test supports** (Lemma 14.36: a test positive at l(b) and
enclosed by the loop of X is positive at b, hence at every b' >= b, and the test is positive at l(b')). -/
theorem testLe_letter (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (l : H) (a : Fin n)
    (i : Fin (R.readerCount (T.lo l a))) (hx : M.isLine (T.lo l a)) {c c' d d' : Fin M.blocks}
    (hd : M.leftOf [⟨T.lo l a, i⟩] c = some d) (hd' : M.leftOf [⟨T.lo l a, i⟩] c' = some d')
    (h : LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) c c') :
    LiftedLetters.testLe laws T mat A readers hreaders M l d d' := by
  intro D ℓ htop hD
  have h1 := (K.twReadAt_loop1S_ne_zero_iff M hA hT l a i hx D ℓ htop hd).mpr hD
  exact (K.twReadAt_loop1S_ne_zero_iff M hA hT l a i hx D ℓ htop hd').mp (h _ _ rfl h1)

include K in
/-- **A chain of steps of line letters is a monotone bijection of the blocks** between the lifts of its ends. -/
theorem reach_perm (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) {p q : H × Fin M.blocks} (h : Relation.ReflTransGen (T.lineStep M) p q) :
    ∃ e : Equiv.Perm (Fin M.blocks), e p.2 = q.2 ∧ ∀ x y,
      LiftedLetters.testLe laws T mat A readers hreaders M p.1 x y →
        LiftedLetters.testLe laws T mat A readers hreaders M q.1 (e x) (e y) := by
  induction h with
  | refl => exact ⟨1, rfl, fun x y hxy => hxy⟩
  | @tail u v _ hs ih =>
      obtain ⟨e, he, hmono⟩ := ih
      obtain ⟨a, i, hx, hu, huv⟩ := hs
      obtain ⟨es, hes⟩ := hL.exists_equiv v.1 a hx i
      refine ⟨e.trans es, ?_, fun x y hxy => ?_⟩
      · rw [Equiv.trans_apply, he]
        exact Option.some.inj ((hes u.2).symm.trans huv)
      · have h1 := hmono x y hxy
        rw [hu] at h1
        exact K.testLe_letter M hA hT v.1 a i hx (hes (e x)) (hes (e y)) h1

include K in
/-- **Comparable blocks of one lift joined by steps of line letters are equivalent** (Lemma 14.36 and Section 14:
iterating the induced permutation to its finite order proves reverse inclusion). -/
theorem testLe_symm_of_reach (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) {ρ : H} {b b' : Fin M.blocks}
    (h : Relation.ReflTransGen (T.lineStep M) (ρ, b) (ρ, b'))
    (hle : LiftedLetters.testLe laws T mat A readers hreaders M ρ b b') :
    LiftedLetters.testLe laws T mat A readers hreaders M ρ b' b := by
  obtain ⟨e, he, hmono⟩ := K.reach_perm M hA hT hL h
  simp only at he hmono
  subst he
  exact le_of_le_perm _ (LiftedLetters.testLe_refl laws T mat A readers hreaders M ρ)
    (LiftedLetters.testLe_trans laws T mat A readers hreaders M ρ) e hmono b hle

end LoopCaps

/-! ## The visible classes -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (M : MoritaLines R laws)

/-- **Two pairs of one visible class** (Section 12): line-connected, at one lift, with the same test supports. -/
def visRel (p q : H × Fin M.blocks) : Prop :=
  Relation.EqvGen (T.lineStep M) p q ∧ p.1 = q.1 ∧
    ∀ (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D), Expr.top D ℓ = 1 →
      (twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M p.2 p.1 D ℓ ≠ 0 ↔
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M q.2 q.1 D ℓ ≠ 0)

/-- Mutual visibility is an equivalence relation. -/
theorem visRel_equivalence : Equivalence (visRel laws T mat A readers hreaders M) where
  refl p := ⟨Relation.EqvGen.refl p, rfl, fun _ _ _ => Iff.rfl⟩
  symm h := ⟨Relation.EqvGen.symm _ _ h.1, h.2.1.symm, fun D ℓ ht => (h.2.2 D ℓ ht).symm⟩
  trans h h' := ⟨Relation.EqvGen.trans _ _ _ h.1 h'.1, h.2.1.trans h'.2.1,
    fun D ℓ ht => (h.2.2 D ℓ ht).trans (h'.2.2 D ℓ ht)⟩

/-- The visible classes as a setoid of the pairs of a lift and a block. -/
def visSetoid : Setoid (H × Fin M.blocks) :=
  ⟨visRel laws T mat A readers hreaders M, visRel_equivalence laws T mat A readers hreaders M⟩

/-- **A closed test**: a closed expression with labels carrying the list `1` at its root. -/
def ClosedTest : Type :=
  Σ D : Expr S [] [], {ℓ : Expr.Labels R.Perms readers D // Expr.top D ℓ = 1}

/-- **The constant test** (the empty closed expression with the list `1`). -/
def constTest : ClosedTest (R := R) (S := S) readers := ⟨Expr.id [], ⟨(1 : R.Perms), rfl⟩⟩

/-- If the test from `b` to `y` fails, some reader separates them. -/
theorem exists_sep_of_not_testLe {ρ : H} {b y : Fin M.blocks} (h : ¬ testLe laws T mat A readers hreaders M ρ b y) :
    ∃ t : ClosedTest (R := R) (S := S) readers,
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b ρ t.1 t.2.1 ≠ 0 ∧
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M y ρ t.1 t.2.1 = 0 := by
  unfold testLe at h
  push Not at h
  obtain ⟨D, ℓ, ht, hb, hy⟩ := h
  exact ⟨⟨D, ⟨ℓ, ht⟩⟩, hb, hy⟩

/-- **The separating test at a block** (Lemma 14.36: for classes H != H' with representatives b, b', b' is not >= b, so
some test is positive at b and zero at b'): for a block `y` not above `b` at the lift `ρ`, a test nonzero at `b` and
zero at `y`; the constant test otherwise. -/
def sepTest (ρ : H) (b y : Fin M.blocks) : ClosedTest (R := R) (S := S) readers := by
  classical
  exact if h : testLe laws T mat A readers hreaders M ρ b y then constTest readers else
    Classical.choose (exists_sep_of_not_testLe laws T mat A readers hreaders M h)

/-- When the test holds, the separating test is the constant test. -/
theorem sepTest_of_testLe {ρ : H} {b y : Fin M.blocks} (h : testLe laws T mat A readers hreaders M ρ b y) :
    sepTest laws T mat A readers hreaders M ρ b y = constTest readers := by
  unfold sepTest
  rw [dite_eq_left h]

/-- When the test fails, the twisted reading of the separating test is nonzero at `b` and zero at
    `y`. -/
theorem sepTest_of_not_testLe {ρ : H} {b y : Fin M.blocks} (h : ¬ testLe laws T mat A readers hreaders M ρ b y) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M b ρ
        (sepTest laws T mat A readers hreaders M ρ b y).1 (sepTest laws T mat A readers hreaders M ρ b y).2.1 ≠ 0 ∧
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M y ρ
        (sepTest laws T mat A readers hreaders M ρ b y).1 (sepTest laws T mat A readers hreaders M ρ b y).2.1 = 0 := by
  unfold sepTest
  rw [dite_eq_right h]
  exact Classical.choose_spec (exists_sep_of_not_testLe laws T mat A readers hreaders M h)

end LiftedLetters

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

/-- **A block lies above another exactly when it passes their separating tests** (Section 12): every separating test
of `b` is nonzero at `b`, hence at every block above `b`; a block not above `b` fails its own separating test. -/
theorem testLe_iff_sepTest (hA : TwistLaws R A act) (ρ : H) (b x : Fin M.blocks) :
    LiftedLetters.testLe laws T mat A readers hreaders M ρ b x ↔
      ∀ y, twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M x ρ
        (LiftedLetters.sepTest laws T mat A readers hreaders M ρ b y).1
        (LiftedLetters.sepTest laws T mat A readers hreaders M ρ b y).2.1 ≠ 0 := by
  constructor
  · intro h y
    by_cases hy : LiftedLetters.testLe laws T mat A readers hreaders M ρ b y
    · rw [LiftedLetters.sepTest_of_testLe laws T mat A readers hreaders M hy]
      change twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M x ρ (Expr.id []) (1 : R.Perms) ≠ 0
      rw [twReadAt_id_nil hA M x ρ 1, ite_eq_left rfl]
      exact one_ne_zero
    · exact h _ _ (LiftedLetters.sepTest laws T mat A readers hreaders M ρ b y).2.2
        (LiftedLetters.sepTest_of_not_testLe laws T mat A readers hreaders M hy).1
  · intro h
    by_contra hx
    exact h x (LiftedLetters.sepTest_of_not_testLe laws T mat A readers hreaders M hx).2

variable [Finite H]

include K in
variable (readers hreaders) in
/-- **The visible classes** (Lemma 14.36): the classes of the pairs of a lift and a block that are
line-connected, at one lift, with the same test supports, numbered; every pair has a class, and every line
letter carries a class into one class, its bijection being monotone for the test supports in both directions
(Lemma 14.36). -/
def visibleClasses (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) : WordClasses T M where
  classes := Nat.card (Quotient (LiftedLetters.visSetoid laws T mat A readers hreaders M))
  classOf ρ c := some (Finite.equivFin _ (Quotient.mk (LiftedLetters.visSetoid laws T mat A readers hreaders M) (ρ, c)))
  rep cl := ((Finite.equivFin _).symm cl).out
  classOf_rep cl := by simp
  lift_eq ρ c cl h := by
    have h1 : Quotient.mk (LiftedLetters.visSetoid laws T mat A readers hreaders M) (ρ, c) =
        Quotient.mk (LiftedLetters.visSetoid laws T mat A readers hreaders M) ((Finite.equivFin _).symm cl).out := by
      rw [Quotient.out_eq, ← Option.some.inj h, Equiv.symm_apply_apply]
    exact (Quotient.exact h1).2.1.symm
  closed _ _ _ _ _ _ _ _ := rfl
  letter a l i hx c c' heq _ := by
    obtain ⟨e, he⟩ := hL.exists_equiv l a hx i
    have h2 : LiftedLetters.visRel laws T mat A readers hreaders M (T.σ a * l, c) (T.σ a * l, c') :=
      Quotient.exact ((Finite.equivFin _).injective (Option.some.inj heq))
    have s : ∀ y, T.lineStep M (T.σ a * l, y) (l, e y) := fun y => ⟨a, i, hx, rfl, he y⟩
    have hle : LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) c c' :=
      fun D ℓ ht hc => (h2.2.2 D ℓ ht).mp hc
    have hge : LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) c' c :=
      fun D ℓ ht hc => (h2.2.2 D ℓ ht).mpr hc
    have hrel : LiftedLetters.visRel laws T mat A readers hreaders M (l, e c) (l, e c') :=
      ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (s c)))
          (Relation.EqvGen.trans _ _ _ h2.1 (Relation.EqvGen.rel _ _ (s c'))), rfl,
        fun D ℓ ht => ⟨K.testLe_letter M hA hT l a i hx (he c) (he c') hle D ℓ ht,
          K.testLe_letter M hA hT l a i hx (he c') (he c) hge D ℓ ht⟩⟩
    rw [he c, he c', Option.bind_some, Option.bind_some,
      Quotient.sound (s := LiftedLetters.visSetoid laws T mat A readers hreaders M) hrel]

/-- **Two pairs have the same visible class exactly when they are line-connected, at one lift, with the same test
supports.** -/
theorem visibleClasses_classOf_eq_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (ρ ρ' : H) (c c' : Fin M.blocks) :
    (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c =
      (K.visibleClasses readers hreaders M hA hT hL).classOf ρ' c' ↔
      LiftedLetters.visRel laws T mat A readers hreaders M (ρ, c) (ρ', c') := by
  constructor
  · intro h
    exact Quotient.exact ((Finite.equivFin _).injective (Option.some.inj h))
  · intro h
    change some (Finite.equivFin _ (Quotient.mk _ (ρ, c))) = some (Finite.equivFin _ (Quotient.mk _ (ρ', c')))
    rw [Quotient.sound (s := LiftedLetters.visSetoid laws T mat A readers hreaders M) h]

/-- **The support of every test is a union of visible classes** (Section 12). -/
theorem twReadAt_ne_zero_congr (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) {ρ : H} {c c' : Fin M.blocks}
    (h : (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c =
      (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c')
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (htop : Expr.top D ℓ = 1) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c ρ D ℓ ≠ 0 ↔
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ D ℓ ≠ 0 :=
  ((K.visibleClasses_classOf_eq_iff M hA hT hL ρ ρ c c').mp h).2.2 D ℓ htop

/-- **The kernel of a state at two readings vanishes alike on a visible class** (Lemma 14.36 and Section 14: the doubled
test
`G(λ, μ)` is a test, so its support on the right blocks is a union of visible classes). -/
theorem twKernAt_ne_zero_congr (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (Mr : LiftMirrors R T.dim S mat) {w : List (Fin n)} (P : Expr S [] w)
    (hP : Mr.Good P) (μ lam : Expr.Labels R.Perms readers P) {ρ : H} {c c' : Fin M.blocks}
    (h : (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c =
      (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c') :
    twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ c P μ lam ≠ 0 ↔
      twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ c' P μ lam ≠ 0 := by
  have htop : Expr.top (Mr.kernelE P hP) (Expr.twInvAt T.σ act ρ (Mr.kernelE P hP) (Mr.kernelMask P hP)
      (Mr.kernelLabels T.σ act ρ P hP μ lam)) = 1 := by
    rw [T.twInvAt_kernelLabels Mr]
    exact T.top_kernelLabels (laws := laws) Mr hA ρ P hP μ lam
  have hk : ∀ c₁ : Fin M.blocks,
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c₁ ρ (Mr.kernelE P hP)
          (Expr.twInvAt T.σ act ρ (Mr.kernelE P hP) (Mr.kernelMask P hP) (Mr.kernelLabels T.σ act ρ P hP μ lam)) =
        twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ c₁ P μ lam :=
    fun c₁ => T.kernelE_coord Mr hA hT M ρ c₁ P hP μ lam
  rw [← hk c, ← hk c']
  exact K.twReadAt_ne_zero_congr M hA hT hL h _ _ htop

/-- **Whether a column of a state is nonzero is constant on a visible class** (Lemma 14.36 and Section 14: the diagonal
`G(λ, λ)` is positive precisely for a nonzero row). -/
theorem twX_colMat_ne_zero_congr (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (Mr : LiftMirrors R T.dim S mat) {w : List (Fin n)} (P : Expr S [] w)
    (hP : Mr.Good P) (ℓ : Expr.Labels R.Perms readers P) {ρ : H} {c c' : Fin M.blocks}
    (h : (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c =
      (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c') :
    twX R laws T mat A readers (T.liftedReader readers hreaders) ρ P ℓ * twColMat (T := T) M c ≠ 0 ↔
      twX R laws T mat A readers (T.liftedReader readers hreaders) ρ P ℓ * twColMat (T := T) M c' ≠ 0 := by
  have h1 := twKernAt_self_ne_zero_iff (T := T) (mat := mat) (A := A) (Θ := T.liftedReader readers hreaders) (M := M)
    hA (T.rightLin_liftedReader laws readers hreaders) ρ c P ℓ
  have h2 := twKernAt_self_ne_zero_iff (T := T) (mat := mat) (A := A) (Θ := T.liftedReader readers hreaders) (M := M)
    hA (T.rightLin_liftedReader laws readers hreaders) ρ c' P ℓ
  rw [← h1, ← h2]
  exact K.twKernAt_ne_zero_congr M hA hT hL Mr P hP ℓ ℓ h

/-- **The class of a block line-connected to the representative of a class is that class exactly when the block
passes the separating tests of the representative** (Lemma 14.36: within a class of line-connected pairs at one lift,
a block above the representative is equivalent to it). -/
theorem classOf_eq_iff_sepTest (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (cl : Fin (K.visibleClasses readers hreaders M hA hT hL).classes) (x : Fin M.blocks)
    (hx : Relation.EqvGen (T.lineStep M) ((K.visibleClasses readers hreaders M hA hT hL).rep cl)
      (((K.visibleClasses readers hreaders M hA hT hL).rep cl).1, x)) :
    (K.visibleClasses readers hreaders M hA hT hL).classOf
        ((K.visibleClasses readers hreaders M hA hT hL).rep cl).1 x = some cl ↔
      ∀ y, twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M x
        ((K.visibleClasses readers hreaders M hA hT hL).rep cl).1
        (LiftedLetters.sepTest laws T mat A readers hreaders M ((K.visibleClasses readers hreaders M hA hT hL).rep cl).1
          ((K.visibleClasses readers hreaders M hA hT hL).rep cl).2 y).1
        (LiftedLetters.sepTest laws T mat A readers hreaders M ((K.visibleClasses readers hreaders M hA hT hL).rep cl).1
          ((K.visibleClasses readers hreaders M hA hT hL).rep cl).2 y).2.1 ≠ 0 := by
  rw [← testLe_iff_sepTest M hA, ← (K.visibleClasses readers hreaders M hA hT hL).classOf_rep cl,
    K.visibleClasses_classOf_eq_iff M hA hT hL]
  constructor
  · intro h D ℓ ht hb
    exact (h.2.2 D ℓ ht).mpr hb
  · intro hle
    have hreach := hL.reach_of_eqvGen hx
    have hge := K.testLe_symm_of_reach M hA hT hL hreach hle
    exact ⟨Relation.EqvGen.symm _ _ hx, rfl, fun D ℓ ht => ⟨hge D ℓ ht, hle D ℓ ht⟩⟩

end LoopCaps

end SymPlGH.Evaluation.Odd.Record

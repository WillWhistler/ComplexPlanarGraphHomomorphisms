module

public import SymPlGH.Evaluation.Odd.Record.VisibleClasses

/-!
# A single total piece permutes the visible classes

A typed line letter whose selected pieces meet every block at both ends (a total line) is read, at
one of its slots, as a permutation `e` of the blocks, carrying the right block at the lift `σ_a l`
to the left block at the lift `l` (`LiftedLetters.TotalLines.exists_equiv`). The visible classes are
the classes of pairs of a lift and a block that are line-connected, at one lift, with the same test
supports (`LoopCaps.visibleClasses`).

* `testLe_dual_letter`: the bijection of the dual letter, read back from the left lift to the right
  lift, is monotone for the test supports;
* `testLe_of_letter`: **the bijection of a total line letter reflects the order of the test
  supports**: the composite of the letter and its dual is a monotone permutation of finite order, so
  iterating it to its order brings the comparison of the images back to the blocks;
* `classOf_letter_eq_iff`: **a single total piece carries visible classes to visible classes,
  bijectively**: two right blocks lie in one visible class exactly when their images under the
  bijection of the letter do;
* `exists_letterClassEquiv`: the induced bijection between the visible classes at the right lift and
  those at the left lift.

Lemma 14.32.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TotalPiece

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ}
  {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

include K in
/-- **The dual letter carries the order of the test supports back** from the left lift of a total
line letter to its right lift: the bijection of the dual letter, read at its first slot at the lift
`σ_a l`, is monotone from the lift `l` to the lift `σ_a l`. -/
theorem testLe_dual_letter (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (l : H) (a : Fin n) (hx : M.isLine (T.lo l a))
    {e' : Equiv.Perm (Fin M.blocks)}
    (he' : ∀ c, M.leftOf [⟨T.lo (T.σ a * l) (dual a), ⟨0, hL.slot _ _ (hL.isLine_dual l a hx)⟩⟩]
      c = some (e' c))
    {x y : Fin M.blocks} (h : LiftedLetters.testLe laws T mat A readers hreaders M l x y) :
    LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) (e' x) (e' y) := by
  have hlift : l = T.σ (dual a) * (T.σ a * l) := by rw [← mul_assoc, hL.sigma_dual_mul, one_mul]
  rw [hlift] at h
  exact K.testLe_letter M hA hT (T.σ a * l) (dual a) ⟨0, hL.slot _ _ (hL.isLine_dual l a hx)⟩
    (hL.isLine_dual l a hx) (he' x) (he' y) h

include K in
/-- **The bijection of a total line letter reflects the order of the test supports** (Lemma 14.32):
when the images of two right blocks are comparable at the left lift, the blocks are comparable at
the right lift. The letter followed by its dual is a permutation of the blocks at the right lift,
monotone for the test supports, and some power of it is the identity. -/
theorem testLe_of_letter (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (l : H) (a : Fin n) (i : Fin (R.readerCount (T.lo l a)))
    (hx : M.isLine (T.lo l a))
    {e : Equiv.Perm (Fin M.blocks)} (he : ∀ c, M.leftOf [⟨T.lo l a, i⟩] c = some (e c))
    {c c' : Fin M.blocks}
    (h : LiftedLetters.testLe laws T mat A readers hreaders M l (e c) (e c')) :
    LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) c c' := by
  obtain ⟨e', he'⟩ := hL.exists_equiv (T.σ a * l) (dual a) (hL.isLine_dual l a hx)
    ⟨0, hL.slot _ _ (hL.isLine_dual l a hx)⟩
  have hmono : ∀ x y, LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) x y →
      LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) ((e.trans e') x)
        ((e.trans e') y) :=
    fun x y hxy => testLe_dual_letter K M hA hT hL l a hx he'
      (K.testLe_letter M hA hT l a i hx (he x) (he y) hxy)
  have hpow : ∀ j : ℕ, LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l)
      (((e.trans e') ^ (j + 1)) c) (((e.trans e') ^ (j + 1)) c') := by
    intro j
    induction j with
    | zero => simpa using testLe_dual_letter K M hA hT hL l a hx he' h
    | succ j ih =>
        rw [pow_succ' (e.trans e') (j + 1), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact hmono _ _ ih
  have hk := orderOf_pos (e.trans e')
  have h1 := hpow (orderOf (e.trans e') - 1)
  rwa [Nat.sub_add_cancel hk, pow_orderOf_eq_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at h1

variable [Finite H]

/-- **A single total piece carries visible classes to visible classes, bijectively** (Lemma 14.32): a
typed line letter of total lines, read at one of its slots, is a permutation `e` of the blocks
taking the right block at the lift `σ_a l` to the left block at the lift `l`, and two right blocks
lie in one visible class at `σ_a l` exactly when their images lie in one visible class at `l`. Since
`e` is onto, every visible class at `l` is the image of one at `σ_a l`. -/
theorem classOf_letter_eq_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (l : H) (a : Fin n) (i : Fin (R.readerCount (T.lo l a)))
    (hx : M.isLine (T.lo l a)) :
    ∃ e : Equiv.Perm (Fin M.blocks), (∀ c, M.leftOf [⟨T.lo l a, i⟩] c = some (e c)) ∧
      ∀ c c' : Fin M.blocks,
        (K.visibleClasses readers hreaders M hA hT hL).classOf (T.σ a * l) c =
            (K.visibleClasses readers hreaders M hA hT hL).classOf (T.σ a * l) c' ↔
          (K.visibleClasses readers hreaders M hA hT hL).classOf l (e c) =
            (K.visibleClasses readers hreaders M hA hT hL).classOf l (e c') := by
  obtain ⟨e, he⟩ := hL.exists_equiv l a hx i
  refine ⟨e, he, fun c c' => ?_⟩
  have s : ∀ y, T.lineStep M (T.σ a * l, y) (l, e y) := fun y => ⟨a, i, hx, rfl, he y⟩
  rw [K.visibleClasses_classOf_eq_iff M hA hT hL, K.visibleClasses_classOf_eq_iff M hA hT hL]
  constructor
  · intro h2
    have hle : LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) c c' :=
      fun D ℓ ht hc => (h2.2.2 D ℓ ht).mp hc
    have hge : LiftedLetters.testLe laws T mat A readers hreaders M (T.σ a * l) c' c :=
      fun D ℓ ht hc => (h2.2.2 D ℓ ht).mpr hc
    exact ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (s c)))
        (Relation.EqvGen.trans _ _ _ h2.1 (Relation.EqvGen.rel _ _ (s c'))), rfl,
      fun D ℓ ht => ⟨K.testLe_letter M hA hT l a i hx (he c) (he c') hle D ℓ ht,
        K.testLe_letter M hA hT l a i hx (he c') (he c) hge D ℓ ht⟩⟩
  · intro h2
    have hle : LiftedLetters.testLe laws T mat A readers hreaders M l (e c) (e c') :=
      fun D ℓ ht hc => (h2.2.2 D ℓ ht).mp hc
    have hge : LiftedLetters.testLe laws T mat A readers hreaders M l (e c') (e c) :=
      fun D ℓ ht hc => (h2.2.2 D ℓ ht).mpr hc
    exact ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (s c))
        (Relation.EqvGen.trans _ _ _ h2.1 (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ (s c')))), rfl,
      fun D ℓ ht => ⟨testLe_of_letter K M hA hT hL l a i hx he hle D ℓ ht,
        testLe_of_letter K M hA hT hL l a i hx he hge D ℓ ht⟩⟩

variable (readers hreaders)

/-- The visible classes at a lift: the classes whose representatives lie at that lift. -/
abbrev classesAt (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (ρ : H) : Type :=
  {Kc : Fin (K.visibleClasses readers hreaders M hA hT hL).classes //
    ((K.visibleClasses readers hreaders M hA hT hL).rep Kc).1 = ρ}

/-- The visible class of a block at a lift, as a class at that lift. -/
def classAt (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (ρ : H) (c : Fin M.blocks) : classesAt K readers
    hreaders M hA hT hL ρ :=
  ⟨Finite.equivFin _ (Quotient.mk (LiftedLetters.visSetoid laws T mat A readers hreaders M) (ρ, c)),
    (K.visibleClasses readers hreaders M hA hT hL).lift_eq ρ c _ rfl⟩

theorem classAt_val (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (ρ : H) (c : Fin M.blocks) :
    some (classAt K readers hreaders M hA hT hL ρ c).1 =
      (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c := rfl

theorem classAt_eq_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (ρ : H) (c c' : Fin M.blocks) :
    classAt K readers hreaders M hA hT hL ρ c = classAt K readers hreaders M hA hT hL ρ c' ↔
      (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c =
        (K.visibleClasses readers hreaders M hA hT hL).classOf ρ c' := by
  rw [← classAt_val K readers hreaders M hA hT hL ρ c,
    ← classAt_val K readers hreaders M hA hT hL ρ c',
    Option.some_inj, Subtype.ext_iff]

theorem classAt_surjective (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (ρ : H) : Function.Surjective
    (classAt K readers hreaders M hA hT hL ρ) := by
  intro Kc
  refine ⟨((K.visibleClasses readers hreaders M hA hT hL).rep Kc.1).2, ?_⟩
  have h := (K.visibleClasses readers hreaders M hA hT hL).classOf_rep Kc.1
  rw [Kc.2] at h
  apply Subtype.ext
  exact Option.some.inj ((classAt_val K readers hreaders M hA hT hL ρ _).trans h)

/-- **The bijection of visible classes induced by a single total piece** (Lemma 14.32): the class of a
right block at the lift `σ_a l` goes to the class of its image at the lift `l` under the bijection
of the letter at a slot, and this is a bijection from the visible classes at `σ_a l` onto those at
`l`. -/
theorem exists_letterClassEquiv (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (l : H) (a : Fin n) (i : Fin (R.readerCount (T.lo l a)))
    (hx : M.isLine (T.lo l a)) :
    ∃ (e : Equiv.Perm (Fin M.blocks))
      (φ : classesAt K readers hreaders M hA hT hL (T.σ a * l) ≃ classesAt K readers
        hreaders M hA hT hL l),
      (∀ c, M.leftOf [⟨T.lo l a, i⟩] c = some (e c)) ∧
        ∀ c, φ (classAt K readers hreaders M hA hT hL (T.σ a * l) c) =
          classAt K readers hreaders M hA hT hL l (e c) := by
  obtain ⟨e, he, hiff⟩ := classOf_letter_eq_iff K M hA hT hL l a i hx
  have hsurjR := classAt_surjective K readers hreaders M hA hT hL (T.σ a * l)
  have hsurjL := classAt_surjective K readers hreaders M hA hT hL l
  let f : classesAt K readers hreaders M hA hT hL (T.σ a * l) →
    classesAt K readers hreaders M hA hT hL l :=
    fun Kc => classAt K readers hreaders M hA hT hL l (e (Function.surjInv hsurjR Kc))
  have hf : ∀ c, f (classAt K readers hreaders M hA hT hL (T.σ a * l) c) =
      classAt K readers hreaders M hA hT hL l (e c) := by
    intro c
    have h0 := Function.surjInv_eq hsurjR (classAt K readers hreaders M hA hT hL (T.σ a * l) c)
    rw [classAt_eq_iff K] at h0
    exact (classAt_eq_iff K readers hreaders M hA hT hL l _ _).mpr ((hiff _ _).mp h0)
  have hinj : Function.Injective f := by
    intro K₁ K₂ h12
    obtain ⟨c₁, rfl⟩ := hsurjR K₁
    obtain ⟨c₂, rfl⟩ := hsurjR K₂
    rw [hf, hf, classAt_eq_iff K] at h12
    exact (classAt_eq_iff K readers hreaders M hA hT hL _ _ _).mpr ((hiff _ _).mpr h12)
  have hsurj : Function.Surjective f := by
    intro Kc
    obtain ⟨d, rfl⟩ := hsurjL Kc
    exact ⟨classAt K readers hreaders M hA hT hL (T.σ a * l) (e.symm d), by
      rw [hf, Equiv.apply_symm_apply]⟩
  exact ⟨e, Equiv.ofBijective f ⟨hinj, hsurj⟩, he, hf⟩

end SymPlGH.Paper.TotalPiece

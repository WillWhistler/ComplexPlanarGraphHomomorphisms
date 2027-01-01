module

public import SymPlGH.Evaluation.Odd.Record.ActionGraphTest
public import SymPlGH.Evaluation.Odd.Record.ExteriorClasses
public import SymPlGH.Evaluation.Odd.Record.TwistMembership
public import SymPlGH.Evaluation.Odd.Record.GlobalSlotTwist
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReindex

@[expose] public section

attribute [local simp] Function.swap

/-!
# A probe pair read at shifted lifts

Lemma 13.27 (the probe `D_r` is opened at the right copy `i`, moved through one
reference segment by `χ_(D_r)` and merged at the left copy `j`; the probe has permutation identity), Lemma 14.36 (the
permitted lists and their action graphs are supports of native tests for each input sort `c`), Lemma 14.24 (a
carry read on the left at type `λ` has sort `λ⁻¹ v_a`), Lemma 14.36 (the probe of local sort `r` at slot `i`).

A sort of the datum read by a typed letter `c` at some lift, but at no lift reached by the letters of an expression,
is probed by a copy of `c` read at the lifts moved on the left by a fixed `h`: the lifted letters with a probe pair
(`LiftedLetters.withProbe`) add the letter `0`, the typed letter `c` at the lift `h l`, and its dual `1`, the typed
letter `c'` at `h l`, to the letters `a + 2` of the old alphabet. Their permutations are those of `c`, `c'` conjugated
by `h`, so that a word of probe letters at the lift `l` is the typed word of `c`, `c'` at `h l`; the twist laws of the
letters (`TwistsLetters`, `TwistsReaders`, `SlotTwist`) hold for the probe pair since `(h d)⁻¹ (h b) = d⁻¹ b`.

The old words keep their typed words, permutations, lifts and passages (`LiftedLetters.word_withProbe`,
`wordPerm_withProbe`, `LiftedLetters.wordPassageAt_withProbe`). The signature with a probe pair
(`CouponSignature.withProbe`) has the genuine cups and caps of the probe pair and the old coupons on the mapped words,
with the matrices `LiftedLetters.probeMat`; the loop kit, the mirrors and the classes of `C_0` extend
(`LoopCaps.withProbe`, `LiftMirrors.withProbe`, `LiftedLetters.ExtClass.withProbe`), the old coupons keep their
permitted lists (`LiftedLetters.permitted_withProbe`), and the coupons and retypings with a probe pair are planar maps
when the old ones are (`LoopCaps.holds_probeMat`, `LiftedLetters.holds_retype_withProbe`).

* `LoopCaps.actionGraph_preserved_withProbe`: **the action graph of the permitted lists of a coupon at a class is
  preserved at the sort of the typed letter `c` at the lift moved by `h`**, by the test of the action graph with the
  probe letter `0` as the probe; since `h` is arbitrary, at the sort of `c` at every lift.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]

/-- The old letters among the letters with a probe pair: the letter `a` is `a + 2`. -/
abbrev probeOld (a : Fin n) : Fin (n + 2) := a.succ.succ

namespace LiftedLetters

variable (T : LiftedLetters R n H)

/-- **The lifted letters with a probe pair** (Lemmas 13.27 and 14.24): the letter `0` is the typed letter `c` at the
lift moved on the left by `h`, the letter `1` the typed letter `c'` there, and the letter `a + 2` the letter `a`. The
permutations of the probe pair are those of `c`, `c'` conjugated by `h`. -/
def withProbe (h : H) (c c' : Fin n) : LiftedLetters R (n + 2) H where
  σ := Fin.cons (h⁻¹ * T.σ c * h) (Fin.cons (h⁻¹ * T.σ c' * h) T.σ)
  dim := Fin.cons (T.dim c) (Fin.cons (T.dim c') T.dim)
  lo l := Fin.cons (T.lo (h * l) c) (Fin.cons (T.lo (h * l) c') (T.lo l))
  dim_lo l x := by
    refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun a => ?_) y) x
    · exact T.dim_lo (h * l) c
    · exact T.dim_lo (h * l) c'
    · exact T.dim_lo l a

variable (h : H) (c c' : Fin n)

/-- The probe datum keeps the twist of an old letter. -/
@[simp] theorem withProbe_σ_old (a : Fin n) : (T.withProbe h c c').σ (probeOld a) = T.σ a := rfl

/-- The probe datum keeps the dimension of an old letter. -/
@[simp] theorem withProbe_dim_old (a : Fin n) : (T.withProbe h c c').dim (probeOld a) = T.dim a := rfl

/-- The probe datum keeps the lowering of an old letter. -/
@[simp] theorem withProbe_lo_old (l : H) (a : Fin n) : (T.withProbe h c c').lo l (probeOld a) = T.lo l a := rfl

/-- The twist of the first probe letter is the conjugate of the twist of `c` by `h`. -/
@[simp] theorem withProbe_σ_zero : (T.withProbe h c c').σ 0 = h⁻¹ * T.σ c * h := rfl

/-- The twist of the second probe letter is the conjugate of the twist of `c'` by `h`. -/
@[simp] theorem withProbe_σ_one : (T.withProbe h c c').σ 1 = h⁻¹ * T.σ c' * h := rfl

/-- The lowering of the first probe letter is the lowering of `c` at `h l`. -/
@[simp] theorem withProbe_lo_zero (l : H) : (T.withProbe h c c').lo l 0 = T.lo (h * l) c := rfl

/-- The lowering of the second probe letter is the lowering of `c'` at `h l`. -/
@[simp] theorem withProbe_lo_one (l : H) : (T.withProbe h c c').lo l 1 = T.lo (h * l) c' := rfl

/-- The old words keep their permutations. -/
theorem wordPerm_withProbe : ∀ w : List (Fin n),
    wordPerm (T.withProbe h c c').σ (w.map probeOld) = wordPerm T.σ w
  | [] => rfl
  | a :: w => by
      rw [List.map_cons, wordPerm_cons, wordPerm_cons, wordPerm_withProbe w]
      rfl

/-- The old words keep their left lifts. -/
theorem leftLift_withProbe (w : List (Fin n)) (ρ : H) :
    leftLift (T.withProbe h c c').σ (w.map probeOld) ρ = leftLift T.σ w ρ := by
  simp only [leftLift, wordPerm_withProbe]

/-- The old nodes keep their twists. -/
theorem nodeTwist_withProbe (u v : List (Fin n)) (ρ : H) :
    nodeTwist (T.withProbe h c c').σ (u.map probeOld) (v.map probeOld) ρ = nodeTwist T.σ u v ρ := by
  simp only [nodeTwist, leftLift_withProbe]

/-- **The old words keep their typed words.** -/
theorem word_withProbe : ∀ (w : List (Fin n)) (l : H), (T.withProbe h c c').word (w.map probeOld) l = T.word w l
  | [], _ => rfl
  | a :: w, l => by
      rw [List.map_cons]
      change T.lo l a :: (T.withProbe h c c').word (w.map probeOld) (T.σ a * l) = _
      rw [word_withProbe w]
      rfl

/-- The coordinates of an old word are those of the word. -/
def wordIdxProbe : ∀ w : List (Fin n), WordIdx (T.withProbe h c c').dim (w.map probeOld) ≃ WordIdx T.dim w
  | [] => Equiv.refl _
  | a :: w => (Equiv.refl (Fin (T.dim a))).prodCongr (wordIdxProbe w)

/-- **The old words keep their passages** (renumbered). -/
theorem wordPassageAt_withProbe (laws : R.Laws) : ∀ (w : List (Fin n)) (l : H),
    wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) (w.map probeOld) l =
      (wordPassageAt T.σ (T.passage laws) w l).reindex (T.wordIdxProbe h c c' w)
  | [], _ => RefPassage.ext_of (by ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩; rfl) (by ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩; rfl)
  | a :: w, l => by
      change ((T.passage laws l a).reindex (Equiv.refl _)).cable
          (wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) (w.map probeOld) (T.σ a * l)) =
        _
      rw [wordPassageAt_withProbe laws w (T.σ a * l), RefPassage.reindex_cable]
      rfl

variable {A : H → Matrix R.Reg R.Reg L.K} {laws : R.Laws}

/-- **The probe pair keeps the twist law of the letters**: its passages are those of `c`, `c'` at the lifts moved by
`h`, and `(h d)⁻¹ (h b) = d⁻¹ b`. -/
theorem twistsLetters_withProbe (hT : TwistsLetters A T laws) : TwistsLetters A (T.withProbe h c c') laws := by
  intro x b d
  have key : ∀ l l' : H, (h * l')⁻¹ * (h * l) = l'⁻¹ * l := fun l l' => by group
  refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun a => ?_) y) x
  · have := hT c (h * b) (h * d)
    rw [key b d] at this
    exact this
  · have := hT c' (h * b) (h * d)
    rw [key b d] at this
    exact this
  · exact hT a b d

/-- The letters with a probe pair have positive dimensions when the old letters do. -/
theorem dim_pos_withProbe (hdim : ∀ a, 0 < T.dim a) : ∀ x, 0 < (T.withProbe h c c').dim x := fun x =>
  Fin.cases (hdim c) (fun y => Fin.cases (hdim c') (fun a => hdim a) y) x

end LiftedLetters

/-- The reader counts of the letters with a probe pair: those of `c`, `c'` and of the old letters. -/
def probeReaders (c c' : Fin n) (readers : Fin n → ℕ) : Fin (n + 2) → ℕ :=
  Fin.cons (readers c) (Fin.cons (readers c') readers)

namespace LiftedLetters

variable (T : LiftedLetters R n H) (h : H) (c c' : Fin n)

/-- The letters with a probe pair have the reader counts of their typed letters. -/
theorem hreaders_withProbe {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    ∀ l x, R.readerCount ((T.withProbe h c c').lo l x) = probeReaders c c' readers x := fun l x =>
  Fin.cases (hreaders (h * l) c) (fun y => Fin.cases (hreaders (h * l) c') (fun a => hreaders l a) y) x

/-- A slot of a typed letter along an equality of lifts. -/
theorem slot_lift_eq {l₀ l₁ l₂ : H} (e : l₁ = l₂) (x : Fin n) (i : Fin (R.readerCount (T.lo l₀ x)))
    (h₁ : R.readerCount (T.lo l₀ x) = R.readerCount (T.lo l₁ x))
    (h₂ : R.readerCount (T.lo l₀ x) = R.readerCount (T.lo l₂ x)) :
    (⟨R.letterSort (T.lo l₁ x), R.readerSlot (T.lo l₁ x) (Fin.cast h₁ i)⟩ : Σ s, Fin (R.slots s)) =
      ⟨R.letterSort (T.lo l₂ x), R.readerSlot (T.lo l₂ x) (Fin.cast h₂ i)⟩ := by
  subst e
  rfl

variable {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- **The probe pair keeps the slot twist** (Lemma 14.24): its slots and readers are those of `c`, `c'` at the lifts
moved by `h`, and `h (l t⁻¹) = (h l) t⁻¹`. -/
theorem slotTwist_withProbe {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
    {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))} (hτ : SlotTwist T A act readers hreaders τ) :
    SlotTwist (T.withProbe h c c') A act (probeReaders c c' readers) (T.hreaders_withProbe h c c' hreaders) τ where
  sort := hτ.sort
  letter t l x := by
    revert x
    refine fun x => Fin.cases ?_ (fun y => Fin.cases ?_ (fun a => ?_) y) x
    · intro i
      exact (hτ.letter t (h * l) c i).trans (T.slot_lift_eq (mul_assoc h l t⁻¹) c i _ _)
    · intro i
      exact (hτ.letter t (h * l) c' i).trans (T.slot_lift_eq (mul_assoc h l t⁻¹) c' i _ _)
    · intro i
      exact hτ.letter t l a i
  reader t l x := by
    refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun a => ?_) y) x
    · intro i
      have := hτ.reader t (h * l) c i
      rw [mul_assoc h l t⁻¹] at this
      exact this
    · intro i
      have := hτ.reader t (h * l) c' i
      rw [mul_assoc h l t⁻¹] at this
      exact this
    · intro i
      exact hτ.reader t l a i
  act := hτ.act
  one := hτ.one
  mul := hτ.mul

end LiftedLetters

/-! ## The signature, the matrices and the loop kit with a probe pair -/

/-- The old coupons among the coupons with a probe pair: the coupon `k` is `k + 4`. -/
abbrev probeOldIdx {S : CouponSignature n} (k : Fin S.coupons) : Fin (S.coupons + 4) := k.succ.succ.succ.succ

/-- **The signature with a probe pair**: the genuine cup and cap of the probe letter `0` on the pair word `1 0`, those
of the probe letter `1` on `0 1`, then the old coupons on the old words. -/
def CouponSignature.withProbe (S : CouponSignature n) : CouponSignature (n + 2) where
  coupons := S.coupons + 4
  input := Fin.cons [] (Fin.cons [1, 0] (Fin.cons [] (Fin.cons [0, 1] fun k => (S.input k).map probeOld)))
  output := Fin.cons [1, 0] (Fin.cons [] (Fin.cons [0, 1] (Fin.cons [] fun k => (S.output k).map probeOld)))

namespace LiftedLetters

variable (T : LiftedLetters R n H) (h : H) (c c' : Fin n) {S : CouponSignature n}

/-- **The matrices with a probe pair**: the genuine cups and caps of the probe pair, then the old matrices on the
coordinates of the old words. -/
def probeMat (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K) :
    ∀ k, Matrix (WordIdx (T.withProbe h c c').dim (S.withProbe.output k))
      (WordIdx (T.withProbe h c c').dim (S.withProbe.input k)) L.K :=
  Fin.cons (pairCup _ 1 0) (Fin.cons (pairCap _ 1 0) (Fin.cons (pairCup _ 0 1) (Fin.cons (pairCap _ 0 1)
    fun k => (mat k).submatrix (T.wordIdxProbe h c c' (S.output k)) (T.wordIdxProbe h c c' (S.input k)))))

variable {laws : R.Laws} {A : H → Matrix R.Reg R.Reg L.K}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}

/-- **An old natural coupon stays natural** with a probe pair: its words keep their lifts, twists and passages
(renumbered). -/
theorem liftNatural_withProbe_old (k : Fin S.coupons) (ρ : H)
    (hk : R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) :
    R.LiftNatural laws (T.withProbe h c c').dim (T.withProbe h c c').σ ((T.withProbe h c c').passage laws)
      (T.probeMat h c c' mat) A ρ (probeOldIdx k) := by
  change R.TwistedBy laws (A (nodeTwist (T.withProbe h c c').σ ((S.input k).map probeOld)
      ((S.output k).map probeOld) ρ))
    (conjugate (wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) ((S.input k).map probeOld)
        (leftLift (T.withProbe h c c').σ ((S.input k).map probeOld) ρ))
      (wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) ((S.output k).map probeOld)
        (leftLift (T.withProbe h c c').σ ((S.output k).map probeOld) ρ))
      ((mat k).submatrix (T.wordIdxProbe h c c' (S.output k)) (T.wordIdxProbe h c c' (S.input k))))
  rw [nodeTwist_withProbe, leftLift_withProbe, leftLift_withProbe, wordPassageAt_withProbe, wordPassageAt_withProbe,
    conjugate_reindex]
  exact RecordDatum.TwistedBy.submatrix hk _ _

/-- The pair word `1 0` of the probe letters is the typed pair word `c' c` at the lift moved by `h`. -/
theorem wordPassageAt_probe₁₀ (laws : R.Laws) (l : H) :
    wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) [1, 0] l =
      wordPassageAt T.σ (T.passage laws) [c', c] (h * l) := by
  change (T.passage laws (h * l) c').cable ((T.passage laws (h * ((h⁻¹ * T.σ c' * h) * l)) c).cable
      (RefPassage.trivial R.Reg L.K)) =
    (T.passage laws (h * l) c').cable ((T.passage laws (T.σ c' * (h * l)) c).cable (RefPassage.trivial R.Reg L.K))
  rw [show h * ((h⁻¹ * T.σ c' * h) * l) = T.σ c' * (h * l) by group]

/-- The pair word `0 1` of the probe letters is the typed pair word `c c'` at the lift moved by `h`. -/
theorem wordPassageAt_probe₀₁ (laws : R.Laws) (l : H) :
    wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) [0, 1] l =
      wordPassageAt T.σ (T.passage laws) [c, c'] (h * l) := by
  change (T.passage laws (h * l) c).cable ((T.passage laws (h * ((h⁻¹ * T.σ c * h) * l)) c').cable
      (RefPassage.trivial R.Reg L.K)) =
    (T.passage laws (h * l) c).cable ((T.passage laws (T.σ c * (h * l)) c').cable (RefPassage.trivial R.Reg L.K))
  rw [show h * ((h⁻¹ * T.σ c * h) * l) = T.σ c * (h * l) by group]

/-- Old matrices read along equalities of their words keep their equality. -/
theorem heq_submatrix_wordIdxProbe {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {M : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K} {N : Matrix (WordIdx T.dim v') (WordIdx T.dim u') L.K}
    (hMN : HEq M N) :
    HEq (M.submatrix (T.wordIdxProbe h c c' v) (T.wordIdxProbe h c c' u))
      (N.submatrix (T.wordIdxProbe h c c' v') (T.wordIdxProbe h c c' u')) := by
  subst hu hv
  cases hMN
  rfl

/-- The genuine cup of an old pair word, renumbered, is the genuine cup of the pair word of old letters. -/
theorem pairCup_wordIdxProbe (x a : Fin n) :
    (pairCup (L := L) T.dim x a).submatrix (T.wordIdxProbe h c c' [x, a]) (T.wordIdxProbe h c c' []) =
      pairCup (L := L) (T.withProbe h c c').dim (probeOld x) (probeOld a) := rfl

/-- The genuine cap of an old pair word, renumbered, is the genuine cap of the pair word of old letters. -/
theorem pairCap_wordIdxProbe (x a : Fin n) :
    (pairCap (L := L) T.dim x a).submatrix (T.wordIdxProbe h c c' []) (T.wordIdxProbe h c c' [x, a]) =
      pairCap (L := L) (T.withProbe h c c').dim (probeOld x) (probeOld a) := rfl

end LiftedLetters

/-- The adjoint of a genuine cup of a pair word is its genuine cap. -/
theorem adj_pairCup {m : ℕ} (dim : Fin m → ℕ) (x a : Fin m) :
    R.adj (pairCup (L := L) dim x a) = pairCap (L := L) dim x a := by
  ext p q
  by_cases hq : (q.1 : ℕ) = q.2.1 <;> simp [RecordDatum.adj, pairCup, pairCap, hq]

namespace LoopCaps

variable {T : LiftedLetters R n H} {S : CouponSignature n} {laws : R.Laws} {A : H → Matrix R.Reg R.Reg L.K}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (K : LoopCaps R laws T S mat A) (h : H) {c c' : Fin n}

/-- **The genuine cup of the probe letter `0` is natural**: it is the genuine cup of `c` at the lift moved by `h`. -/
theorem liftNatural_probeCup₀ (hc : K.dual c = c') (ρ : H) :
    R.LiftNatural laws (T.withProbe h c c').dim (T.withProbe h c c').σ ((T.withProbe h c c').passage laws)
      (T.probeMat h c c' mat) A ρ (0 : Fin (S.coupons + 4)) := by
  have key := LoopCaps.twistedBy_cast (K.cup_input c) (K.cup_output c) (K.cup_mat c) (h * ρ) (K.cup_natural c (h * ρ))
  subst hc
  have e1 : h * leftLift (T.withProbe h c (K.dual c)).σ [1, 0] ρ = leftLift T.σ [K.dual c, c] (h * ρ) := by
    simp only [leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  have e2 : nodeTwist (T.withProbe h c (K.dual c)).σ [] [1, 0] ρ = nodeTwist T.σ [] [K.dual c, c] (h * ρ) := by
    simp only [nodeTwist, leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  change R.TwistedBy laws (A (nodeTwist (T.withProbe h c (K.dual c)).σ [] [1, 0] ρ))
    (conjugate (RefPassage.trivial R.Reg L.K)
      (wordPassageAt (T.withProbe h c (K.dual c)).σ ((T.withProbe h c (K.dual c)).passage laws) [1, 0]
        (leftLift (T.withProbe h c (K.dual c)).σ [1, 0] ρ)) (pairCup (L := L) T.dim (K.dual c) c))
  rw [T.wordPassageAt_probe₁₀ h c (K.dual c) laws, e1, e2]
  exact key

/-- **The genuine cap of the probe letter `0` is natural**: it is the genuine cap of `c` at the lift moved by `h`. -/
theorem liftNatural_probeCap₀ (hc : K.dual c = c') (ρ : H) :
    R.LiftNatural laws (T.withProbe h c c').dim (T.withProbe h c c').σ ((T.withProbe h c c').passage laws)
      (T.probeMat h c c' mat) A ρ (1 : Fin (S.coupons + 4)) := by
  have key := LoopCaps.twistedBy_cast (K.cap_input c) (K.cap_output c) (K.cap_mat c) (h * ρ) (K.cap_natural c (h * ρ))
  subst hc
  have e1 : h * leftLift (T.withProbe h c (K.dual c)).σ [1, 0] ρ = leftLift T.σ [K.dual c, c] (h * ρ) := by
    simp only [leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  have e2 : nodeTwist (T.withProbe h c (K.dual c)).σ [1, 0] [] ρ = nodeTwist T.σ [K.dual c, c] [] (h * ρ) := by
    simp only [nodeTwist, leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  change R.TwistedBy laws (A (nodeTwist (T.withProbe h c (K.dual c)).σ [1, 0] [] ρ))
    (conjugate (wordPassageAt (T.withProbe h c (K.dual c)).σ ((T.withProbe h c (K.dual c)).passage laws) [1, 0]
        (leftLift (T.withProbe h c (K.dual c)).σ [1, 0] ρ)) (RefPassage.trivial R.Reg L.K)
      (pairCap (L := L) T.dim (K.dual c) c))
  rw [T.wordPassageAt_probe₁₀ h c (K.dual c) laws, e1, e2]
  exact key

/-- **The genuine cup of the probe letter `1` is natural**: it is the genuine cup of `c'` at the lift moved by `h`. -/
theorem liftNatural_probeCup₁ (hc' : K.dual c' = c) (ρ : H) :
    R.LiftNatural laws (T.withProbe h c c').dim (T.withProbe h c c').σ ((T.withProbe h c c').passage laws)
      (T.probeMat h c c' mat) A ρ (2 : Fin (S.coupons + 4)) := by
  have hN : HEq (mat (K.cup c')) (pairCup (L := L) T.dim c c') :=
    (K.cup_mat c').trans (by rw [hc'])
  have key := LoopCaps.twistedBy_cast (K.cup_input c') ((K.cup_output c').trans (by rw [hc'])) hN (h * ρ)
    (K.cup_natural c' (h * ρ))
  have e1 : h * leftLift (T.withProbe h c c').σ [0, 1] ρ = leftLift T.σ [c, c'] (h * ρ) := by
    simp only [leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  have e2 : nodeTwist (T.withProbe h c c').σ [] [0, 1] ρ = nodeTwist T.σ [] [c, c'] (h * ρ) := by
    simp only [nodeTwist, leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  change R.TwistedBy laws (A (nodeTwist (T.withProbe h c c').σ [] [0, 1] ρ))
    (conjugate (RefPassage.trivial R.Reg L.K)
      (wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) [0, 1]
        (leftLift (T.withProbe h c c').σ [0, 1] ρ)) (pairCup (L := L) T.dim c c'))
  rw [T.wordPassageAt_probe₀₁ h c c' laws, e1, e2]
  exact key

/-- **The genuine cap of the probe letter `1` is natural**: it is the genuine cap of `c'` at the lift moved by `h`. -/
theorem liftNatural_probeCap₁ (hc' : K.dual c' = c) (ρ : H) :
    R.LiftNatural laws (T.withProbe h c c').dim (T.withProbe h c c').σ ((T.withProbe h c c').passage laws)
      (T.probeMat h c c' mat) A ρ (3 : Fin (S.coupons + 4)) := by
  have hN : HEq (mat (K.cap c')) (pairCap (L := L) T.dim c c') :=
    (K.cap_mat c').trans (by rw [hc'])
  have key := LoopCaps.twistedBy_cast ((K.cap_input c').trans (by rw [hc'])) (K.cap_output c') hN (h * ρ)
    (K.cap_natural c' (h * ρ))
  have e1 : h * leftLift (T.withProbe h c c').σ [0, 1] ρ = leftLift T.σ [c, c'] (h * ρ) := by
    simp only [leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  have e2 : nodeTwist (T.withProbe h c c').σ [0, 1] [] ρ = nodeTwist T.σ [c, c'] [] (h * ρ) := by
    simp only [nodeTwist, leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  change R.TwistedBy laws (A (nodeTwist (T.withProbe h c c').σ [0, 1] [] ρ))
    (conjugate (wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) [0, 1]
        (leftLift (T.withProbe h c c').σ [0, 1] ρ)) (RefPassage.trivial R.Reg L.K)
      (pairCap (L := L) T.dim c c'))
  rw [T.wordPassageAt_probe₀₁ h c c' laws, e1, e2]
  exact key

/-- **The loop kit with a probe pair** (Lemmas 14.35 and 13.27): the probe letters are dual to each other, with the
genuine cups and caps of the signature with a probe pair; the old letters keep their duals, cups and caps. -/
def withProbe (hc : K.dual c = c') (hc' : K.dual c' = c) :
    LoopCaps R laws (T.withProbe h c c') S.withProbe (T.probeMat h c c' mat) A where
  dual := Fin.cons 1 (Fin.cons 0 fun a => probeOld (K.dual a))
  cup := Fin.cons (0 : Fin (S.coupons + 4)) (Fin.cons (2 : Fin (S.coupons + 4)) fun a => probeOldIdx (K.cup a))
  cap := Fin.cons (1 : Fin (S.coupons + 4)) (Fin.cons (3 : Fin (S.coupons + 4)) fun a => probeOldIdx (K.cap a))
  cup_input x := by
    refine Fin.cases rfl (fun y => Fin.cases rfl (fun a => ?_) y) x
    change (S.input (K.cup a)).map probeOld = []
    rw [K.cup_input a]
    rfl
  cup_output x := by
    refine Fin.cases rfl (fun y => Fin.cases rfl (fun a => ?_) y) x
    change (S.output (K.cup a)).map probeOld = [probeOld (K.dual a), probeOld a]
    rw [K.cup_output a]
    rfl
  cap_input x := by
    refine Fin.cases rfl (fun y => Fin.cases rfl (fun a => ?_) y) x
    change (S.input (K.cap a)).map probeOld = [probeOld (K.dual a), probeOld a]
    rw [K.cap_input a]
    rfl
  cap_output x := by
    refine Fin.cases rfl (fun y => Fin.cases rfl (fun a => ?_) y) x
    change (S.output (K.cap a)).map probeOld = []
    rw [K.cap_output a]
    rfl
  sigma_dual x := by
    refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun a => K.sigma_dual a) y) x
    · change h⁻¹ * T.σ c * h * (h⁻¹ * T.σ c' * h) = 1
      have e := K.sigma_dual c
      rw [hc] at e
      rw [show h⁻¹ * T.σ c * h * (h⁻¹ * T.σ c' * h) = h⁻¹ * (T.σ c * T.σ c') * h by group, e]
      group
    · change h⁻¹ * T.σ c' * h * (h⁻¹ * T.σ c * h) = 1
      have e := K.sigma_dual c'
      rw [hc'] at e
      rw [show h⁻¹ * T.σ c' * h * (h⁻¹ * T.σ c * h) = h⁻¹ * (T.σ c' * T.σ c) * h by group, e]
      group
  dim_dual x := by
    refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun a => K.dim_dual a) y) x
    · change T.dim c' = T.dim c
      rw [← hc]
      exact K.dim_dual c
    · change T.dim c = T.dim c'
      rw [← hc']
      exact K.dim_dual c'
  cup_mat x := by
    refine Fin.cases HEq.rfl (fun y => Fin.cases HEq.rfl (fun a => ?_) y) x
    exact (T.heq_submatrix_wordIdxProbe h c c' (K.cup_input a) (K.cup_output a) (K.cup_mat a)).trans
      (heq_of_eq (T.pairCup_wordIdxProbe h c c' (K.dual a) a))
  cap_mat x := by
    refine Fin.cases HEq.rfl (fun y => Fin.cases HEq.rfl (fun a => ?_) y) x
    exact (T.heq_submatrix_wordIdxProbe h c c' (K.cap_input a) (K.cap_output a) (K.cap_mat a)).trans
      (heq_of_eq (T.pairCap_wordIdxProbe h c c' (K.dual a) a))
  cup_natural x ρ := by
    refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun a => ?_) y) x
    · exact K.liftNatural_probeCup₀ h hc ρ
    · exact K.liftNatural_probeCup₁ h hc' ρ
    · exact T.liftNatural_withProbe_old h c c' _ ρ (K.cup_natural a ρ)
  cap_natural x ρ := by
    refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun a => ?_) y) x
    · exact K.liftNatural_probeCap₀ h hc ρ
    · exact K.liftNatural_probeCap₁ h hc' ρ
    · exact T.liftNatural_withProbe_old h c c' _ ρ (K.cap_natural a ρ)

end LoopCaps

/-- The adjoint of a genuine cap of a pair word is its genuine cup. -/
theorem adj_pairCap {m : ℕ} (dim : Fin m → ℕ) (x a : Fin m) :
    R.adj (pairCap (L := L) dim x a) = pairCup (L := L) dim x a := by
  ext p q
  by_cases hp : (p.1 : ℕ) = p.2.1 <;> simp [RecordDatum.adj, pairCup, pairCap, hp]

/-- The adjoint of a renumbered matrix is the renumbered adjoint. -/
theorem adj_submatrix {α β α' β' : Type} (M : Matrix α β L.K) (f : α' → α) (g : β' → β) :
    R.adj (M.submatrix f g) = (R.adj M).submatrix g f := rfl

namespace LiftMirrors

variable {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (Mr : LiftMirrors R T.dim S mat) (h : H) (c c' : Fin n)

/-- The mirror coupons with a probe pair: the cup and the cap of each probe letter exchanged, the mirrors of the old
coupons. -/
def probeMir (hgood : ∀ k, Mr.good k) : Fin (S.coupons + 4) → Fin (S.coupons + 4) :=
  Fin.cons (α := fun _ => Fin (S.coupons + 4)) 1 (Fin.cons (α := fun _ => Fin (S.coupons + 4)) 0
    (Fin.cons (α := fun _ => Fin (S.coupons + 4)) 3 (Fin.cons (α := fun _ => Fin (S.coupons + 4)) 2
      fun k => probeOldIdx (Mr.mir k (hgood k)))))

/-- **The mirrors with a probe pair** (Lemma 13.28; reflection takes the adjoint): the genuine cups and caps of the
probe pair mirror each other, and the old coupons keep their mirrors, when every old coupon has one. -/
def withProbe (hgood : ∀ k, Mr.good k) :
    LiftMirrors R (T.withProbe h c c').dim S.withProbe (T.probeMat h c c' mat) where
  good _ := True
  mir k _ := Mr.probeMir hgood k
  input_mir k _ := by
    refine Fin.cases rfl (fun k => Fin.cases rfl (fun k => Fin.cases rfl (fun k => Fin.cases rfl
      (fun k => ?_) k) k) k) k
    change (S.input (Mr.mir k (hgood k))).map probeOld = (S.output k).map probeOld
    rw [Mr.input_mir k (hgood k)]
  output_mir k _ := by
    refine Fin.cases rfl (fun k => Fin.cases rfl (fun k => Fin.cases rfl (fun k => Fin.cases rfl
      (fun k => ?_) k) k) k) k
    change (S.output (Mr.mir k (hgood k))).map probeOld = (S.input k).map probeOld
    rw [Mr.output_mir k (hgood k)]
  mat_mir k _ := by
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_
      (fun k => ?_) k) k) k) k
    · exact heq_of_eq (adj_pairCup _ 1 0).symm
    · exact heq_of_eq (adj_pairCap _ 1 0).symm
    · exact heq_of_eq (adj_pairCup _ 0 1).symm
    · exact heq_of_eq (adj_pairCap _ 0 1).symm
    · exact (T.heq_submatrix_wordIdxProbe h c c' (Mr.input_mir k (hgood k)) (Mr.output_mir k (hgood k))
        (Mr.mat_mir k (hgood k))).trans (heq_of_eq (adj_submatrix _ _ _).symm)

end LiftMirrors

/-! ## The classes and the permitted lists of the old coupons -/

namespace LiftedLetters

variable {T : LiftedLetters R n H} {laws : R.Laws} {M : MoritaLines R laws} (h : H) (c c' : Fin n)

/-- The classes reached from the exterior class stay reached with a probe pair. -/
theorem ExtReach.withProbe : ∀ {β : H × Finset (Fin M.blocks)}, T.ExtReach M β → (T.withProbe h c c').ExtReach M β
  | _, .root => .root
  | _, .step a hβ => .step (probeOld a) (ExtReach.withProbe hβ)

/-- **A class of `C_0` with a probe pair**: the same lift and blocks. -/
def ExtClass.withProbe (β : T.ExtClass M) : (T.withProbe h c c').ExtClass M :=
  ⟨β.lift, β.blocks, ExtReach.withProbe h c c' β.reach⟩

/-- The probe class keeps its lift. -/
@[simp] theorem ExtClass.withProbe_lift (β : T.ExtClass M) : (ExtClass.withProbe h c c' β).lift = β.lift := rfl

/-- The probe class keeps its blocks. -/
@[simp] theorem ExtClass.withProbe_blocks (β : T.ExtClass M) :
    (ExtClass.withProbe h c c' β).blocks = β.blocks := rfl

/-- The probe class of the root is the root. -/
theorem ExtClass.withProbe_root : ExtClass.withProbe h c c' (ExtClass.root T M) = ExtClass.root _ M := rfl

/-- **The classes of the old words stay the classes** with a probe pair. -/
theorem ExtClass.word_withProbe : ∀ (w : List (Fin n)) (β : T.ExtClass M),
    ExtClass.word (w.map probeOld) (ExtClass.withProbe h c c' β) = ExtClass.withProbe h c c' (ExtClass.word w β)
  | [], _ => rfl
  | a :: w, β => by
      rw [List.map_cons]
      change ExtClass.step (probeOld a) (ExtClass.word (w.map probeOld) (ExtClass.withProbe h c c' β)) = _
      rw [ExtClass.word_withProbe w β]
      rfl

end LiftedLetters

/-- Resolving the reference edge commutes with renumbering the words. -/
theorem resolve_submatrix {Λ 𝕜 : Type} [Fintype Λ] [DecidableEq Λ] [CommRing 𝕜] {Y V Y' V' : Type} [Fintype Y]
    [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (Pi : Matrix (Λ × Λ) (Λ × Λ) 𝕜)
    (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (eV : V' ≃ V) (eY : Y' ≃ Y) :
    Expr.resolve Pi (X.submatrix (renumRow eV) (renumCol eY)) =
      (Expr.resolve Pi X).submatrix (renumRow eV) (renumCol eY) := by
  have hk : (Pi ⊗ₖ (1 : Matrix Y' Y' 𝕜)) =
      (Pi ⊗ₖ (1 : Matrix Y Y 𝕜)).submatrix (renumCol eY) (renumCol eY) := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    simp [Matrix.one_apply, eY.injective.eq_iff]
  unfold Expr.resolve
  rw [hk, show (renumCol eY : (Λ × Λ) × Y' → (Λ × Λ) × Y) = ⇑(Equiv.prodCongr (Equiv.refl (Λ × Λ)) eY) from rfl,
    Matrix.submatrix_mul_equiv]

/-- A matrix renumbered by bijections vanishes only if it vanishes. -/
theorem submatrix_ne_zero_iff {α β α' β' : Type} {𝕜 : Type} [Zero 𝕜] (X : Matrix α β 𝕜) (e : α' ≃ α) (f : β' ≃ β) :
    X.submatrix e f ≠ 0 ↔ X ≠ 0 := by
  refine not_congr ⟨fun h0 => ?_, fun h0 => by rw [h0]; rfl⟩
  ext i j
  have := congrFun (congrFun h0 (e.symm i)) (f.symm j)
  simpa using this

namespace LiftedLetters

variable (T : LiftedLetters R n H) (h : H) (c c' : Fin n) {S : CouponSignature n} {laws : R.Laws}
  {A : H → Matrix R.Reg R.Reg L.K} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The coordinates of the input word of an old coupon with a probe pair. -/
def wordIdxProbeIn (k : Fin S.coupons) :
    WordIdx (T.withProbe h c c').dim (S.withProbe.input (probeOldIdx k)) ≃ WordIdx T.dim (S.input k) :=
  T.wordIdxProbe h c c' (S.input k)

/-- The coordinates of the output word of an old coupon with a probe pair. -/
def wordIdxProbeOut (k : Fin S.coupons) :
    WordIdx (T.withProbe h c c').dim (S.withProbe.output (probeOldIdx k)) ≃ WordIdx T.dim (S.output k) :=
  T.wordIdxProbe h c c' (S.output k)

/-- **An old coupon keeps its value at the unit** with a probe pair, renumbered (Lemma 13.25: the completion depends on
its words through their passages). -/
theorem twX_withProbe_old (k : Fin S.coupons) (ρ : H) (g : R.Perms) :
    twX R laws (T.withProbe h c c') (T.probeMat h c c' mat) A (probeReaders c c' readers)
        ((T.withProbe h c c').liftedReader (probeReaders c c' readers) (T.hreaders_withProbe h c c' hreaders)) ρ
        (Expr.coupon (S := S.withProbe) (probeOldIdx k)) g =
      (twX R laws T mat A readers (T.liftedReader readers hreaders) ρ (Expr.coupon (S := S) k) g).submatrix
        (renumRow (T.wordIdxProbeOut h c c' k)) (renumRow (T.wordIdxProbeIn h c c' k)) := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (twistedResolution R A
      (nodeTwist (T.withProbe h c c').σ ((S.input k).map probeOld) ((S.output k).map probeOld) ρ) g)
      (completion (R.regAlgebra laws)
        (wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) ((S.input k).map probeOld)
          (leftLift (T.withProbe h c c').σ ((S.input k).map probeOld) ρ))
        (wordPassageAt (T.withProbe h c c').σ ((T.withProbe h c c').passage laws) ((S.output k).map probeOld)
          (leftLift (T.withProbe h c c').σ ((S.output k).map probeOld) ρ))
        ((mat k).submatrix (T.wordIdxProbe h c c' (S.output k)) (T.wordIdxProbe h c c' (S.input k))))) = _
  rw [nodeTwist_withProbe, leftLift_withProbe, leftLift_withProbe, wordPassageAt_withProbe, wordPassageAt_withProbe,
    completion_reindex, resolve_submatrix, atUnit_reindex]
  rfl

/-- **An old coupon keeps its nonzero right columns** with a probe pair. -/
theorem twColumnNonzero_withProbe (M : MoritaLines R laws) (k : Fin S.coupons) (ρ : H) (g : R.Perms)
    (b : Fin M.blocks) :
    twColumnNonzero R laws (T.withProbe h c c') (T.probeMat h c c' mat) A (probeReaders c c' readers)
        ((T.withProbe h c c').liftedReader (probeReaders c c' readers) (T.hreaders_withProbe h c c' hreaders)) M
        (probeOldIdx k) ρ g b ↔
      twColumnNonzero R laws T mat A readers (T.liftedReader readers hreaders) M k ρ g b := by
  unfold twColumnNonzero
  rw [T.twX_withProbe_old h c c' hreaders k ρ g]
  have hk : (R.leftMul (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
      (1 : Matrix (WordIdx (T.withProbe h c c').dim (S.withProbe.input (probeOldIdx k)))
        (WordIdx (T.withProbe h c c').dim (S.withProbe.input (probeOldIdx k))) L.K)) =
      (R.leftMul (M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩) ⊗ₖ
        (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K)).submatrix
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (T.wordIdxProbeIn h c c' k))
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (T.wordIdxProbeIn h c c' k)) := by
    ext ⟨r, y⟩ ⟨r', y'⟩
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      (T.wordIdxProbeIn h c c' k).injective.eq_iff]
  rw [hk, show (renumRow (T.wordIdxProbeIn h c c' k) : R.Reg × _ → R.Reg × _) =
      ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (T.wordIdxProbeIn h c c' k)) from rfl,
    show (renumRow (T.wordIdxProbeOut h c c' k) : R.Reg × _ → R.Reg × _) =
      ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (T.wordIdxProbeOut h c c' k)) from rfl,
    Matrix.submatrix_mul_equiv, submatrix_ne_zero_iff]

/-- **The old coupons keep their permitted lists** with a probe pair (Lemma 14.36): their classes and their nonzero
right columns are those of the old alphabet. -/
theorem permitted_withProbe (M : MoritaLines R laws) (k : Fin S.coupons) (β : T.ExtClass M) :
    (T.withProbe h c c').permitted M (T.probeMat h c c' mat) A (probeReaders c c' readers)
        ((T.withProbe h c c').liftedReader (probeReaders c c' readers) (T.hreaders_withProbe h c c' hreaders))
        (probeOldIdx k) (ExtClass.withProbe h c c' β) =
      T.permitted M mat A readers (T.liftedReader readers hreaders) k β := by
  ext g
  change (∃ b ∈ (ExtClass.word ((S.input k).map probeOld) (ExtClass.withProbe h c c' β)).blocks,
      twColumnNonzero R laws (T.withProbe h c c') (T.probeMat h c c' mat) A (probeReaders c c' readers)
        ((T.withProbe h c c').liftedReader (probeReaders c c' readers) (T.hreaders_withProbe h c c' hreaders)) M
        (probeOldIdx k) β.lift g b) ↔
    ∃ b ∈ (ExtClass.word (S.input k) β).blocks,
      twColumnNonzero R laws T mat A readers (T.liftedReader readers hreaders) M k β.lift g b
  rw [ExtClass.word_withProbe]
  simp only [ExtClass.withProbe_blocks, T.twColumnNonzero_withProbe h c c' hreaders]

end LiftedLetters

/-! ## The planar maps of the coupons and the retypings with a probe pair -/

/-- A labelled map holds along equalities of its shapes and of its matrices. -/
theorem LabelledCalculus.holds_of_heq (C : LabelledCalculus L.K R.Reg R.letterDim R.Perms R.readerCount)
    {σ : LabShape R.letters} {s t s' t' : Shape R.letters} (hs : s = s') (ht : t = t')
    {M : LabShape.Idx R.Perms R.readerCount σ →
      Matrix (Shape.Idx R.Reg R.letterDim t) (Shape.Idx R.Reg R.letterDim s) L.K}
    {M' : LabShape.Idx R.Perms R.readerCount σ →
      Matrix (Shape.Idx R.Reg R.letterDim t') (Shape.Idx R.Reg R.letterDim s') L.K}
    (hM : HEq M M') (h : C.Holds M) : C.Holds M' := by
  subst hs ht
  cases hM
  exact h

/-- A matrix between words read along equalities of the words. -/
theorem heq_submatrix_castIdx {w₁ w₂ w₁' w₂' : List (Fin R.letters)} (h₁ : w₁' = w₁) (h₂ : w₂' = w₂)
    (Y : Matrix (WordIdx R.letterDim w₂) (WordIdx R.letterDim w₁) L.K) :
    HEq Y (Y.submatrix (castIdx h₂) (castIdx h₁)) := by
  subst h₁ h₂
  rfl

namespace LiftedLetters

variable (T : LiftedLetters R n H) (h : H) (c c' : Fin n)

/-- **The old words keep their coordinates in the datum** with a probe pair. -/
theorem wordEquiv_withProbe_apply : ∀ (w : List (Fin n)) (l : H)
    (p : WordIdx R.letterDim ((T.withProbe h c c').word (w.map probeOld) l)),
    T.wordIdxProbe h c c' w ((T.withProbe h c c').wordEquiv (w.map probeOld) l p) =
      T.wordEquiv w l (castIdx (T.word_withProbe h c c' w l) p)
  | [], _, _ => Subsingleton.elim _ _
  | a :: w, l, p => by
      change WordIdx R.letterDim (T.lo l a :: (T.withProbe h c c').word (w.map probeOld) (T.σ a * l)) at p
      obtain ⟨y, z⟩ := p
      have hrest := T.word_withProbe h c c' w (T.σ a * l)
      have hc : T.lo l a :: (T.withProbe h c c').word (w.map probeOld) (T.σ a * l) =
          T.lo l a :: T.word w (T.σ a * l) := congrArg _ hrest
      show (T.letterEquiv l a y, T.wordIdxProbe h c c' w
          ((T.withProbe h c c').wordEquiv (w.map probeOld) (T.σ a * l) z)) =
        T.wordEquiv (a :: w) l (@castIdx _ R.letterDim _ (T.lo l a :: T.word w (T.σ a * l)) hc
          ((y, z) : WordIdx R.letterDim (T.lo l a :: (T.withProbe h c c').word (w.map probeOld) (T.σ a * l))))
      rw [castIdx_cons hc hrest, wordEquiv_withProbe_apply w (T.σ a * l) z]
      rfl

variable {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}

/-- **An old coupon stays a planar map** with a probe pair: its datum words and its matrix in the coordinates of the
datum are those of the old coupon. -/
theorem holds_coupon_withProbe_old (C : LabelledCalculus L.K R.Reg R.letterDim R.Perms R.readerCount)
    (k : Fin S.coupons) (ρ : H)
    (hk : C.Holds (σ := .unit) (s := .word (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
      (t := .word (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
      fun _ => (mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
        (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ))) :
    C.Holds (σ := .unit) (s := .word ((T.withProbe h c c').word (S.withProbe.input (probeOldIdx k))
        (leftLift (T.withProbe h c c').σ (S.withProbe.input (probeOldIdx k)) ρ)))
      (t := .word ((T.withProbe h c c').word (S.withProbe.output (probeOldIdx k))
        (leftLift (T.withProbe h c c').σ (S.withProbe.output (probeOldIdx k)) ρ)))
      fun _ => (T.probeMat h c c' mat (probeOldIdx k)).submatrix
        ((T.withProbe h c c').wordEquiv (S.withProbe.output (probeOldIdx k))
          (leftLift (T.withProbe h c c').σ (S.withProbe.output (probeOldIdx k)) ρ))
        ((T.withProbe h c c').wordEquiv (S.withProbe.input (probeOldIdx k))
          (leftLift (T.withProbe h c c').σ (S.withProbe.input (probeOldIdx k)) ρ)) := by
  change C.Holds (σ := .unit) (s := .word ((T.withProbe h c c').word ((S.input k).map probeOld)
        (leftLift (T.withProbe h c c').σ ((S.input k).map probeOld) ρ)))
      (t := .word ((T.withProbe h c c').word ((S.output k).map probeOld)
        (leftLift (T.withProbe h c c').σ ((S.output k).map probeOld) ρ)))
      fun _ => ((mat k).submatrix (T.wordIdxProbe h c c' (S.output k)) (T.wordIdxProbe h c c' (S.input k))).submatrix
        ((T.withProbe h c c').wordEquiv ((S.output k).map probeOld)
          (leftLift (T.withProbe h c c').σ ((S.output k).map probeOld) ρ))
        ((T.withProbe h c c').wordEquiv ((S.input k).map probeOld)
          (leftLift (T.withProbe h c c').σ ((S.input k).map probeOld) ρ))
  rw [leftLift_withProbe, leftLift_withProbe]
  have hY : ((mat k).submatrix (T.wordIdxProbe h c c' (S.output k)) (T.wordIdxProbe h c c' (S.input k))).submatrix
      ((T.withProbe h c c').wordEquiv ((S.output k).map probeOld) (leftLift T.σ (S.output k) ρ))
      ((T.withProbe h c c').wordEquiv ((S.input k).map probeOld) (leftLift T.σ (S.input k) ρ)) =
      ((mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
        (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ))).submatrix
        (castIdx (T.word_withProbe h c c' (S.output k) (leftLift T.σ (S.output k) ρ)))
        (castIdx (T.word_withProbe h c c' (S.input k) (leftLift T.σ (S.input k) ρ))) := by
    ext p q
    simp only [Matrix.submatrix_apply]
    rw [T.wordEquiv_withProbe_apply h c c', T.wordEquiv_withProbe_apply h c c']
  rw [hY]
  refine C.holds_of_heq (congrArg Shape.word (T.word_withProbe h c c' _ _).symm)
    (congrArg Shape.word (T.word_withProbe h c c' _ _).symm) ?_ hk
  exact Function.hfunext rfl fun _ _ _ => heq_submatrix_castIdx _ _ _

/-- A coupon read along equalities of its words and its matrix stays a planar map. -/
theorem holds_coupon_cast (C : LabelledCalculus L.K R.Reg R.letterDim R.Perms R.readerCount) {k : Fin S.coupons}
    {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v)
    {N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K} (hN : HEq (mat k) N) (ρ : H)
    (hk : C.Holds (σ := .unit) (s := .word (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
      (t := .word (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
      fun _ => (mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
        (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ))) :
    C.Holds (σ := .unit) (s := .word (T.word u (leftLift T.σ u ρ))) (t := .word (T.word v (leftLift T.σ v ρ)))
      fun _ => N.submatrix (T.wordEquiv v (leftLift T.σ v ρ)) (T.wordEquiv u (leftLift T.σ u ρ)) := by
  subst hu hv
  cases hN
  exact hk

/-- The genuine cup of a pair of typed letters at two lifts stays a planar map along equalities of the lifts. -/
theorem holds_pairCup_lifts (C : LabelledCalculus L.K R.Reg R.letterDim R.Perms R.readerCount) (x y : Fin n)
    {l m l' m' : H} (e : l = l') (e' : m = m')
    (hl : C.Holds (σ := .unit) (s := .word []) (t := .word [T.lo l x, T.lo m y])
      fun _ => (pairCup (L := L) T.dim x y).submatrix
        ((T.letterEquiv l x).prodCongr ((T.letterEquiv m y).prodCongr (Equiv.refl Unit))) (Equiv.refl Unit)) :
    C.Holds (σ := .unit) (s := .word []) (t := .word [T.lo l' x, T.lo m' y])
      fun _ => (pairCup (L := L) T.dim x y).submatrix
        ((T.letterEquiv l' x).prodCongr ((T.letterEquiv m' y).prodCongr (Equiv.refl Unit))) (Equiv.refl Unit) := by
  subst e e'
  exact hl

/-- The genuine cap of a pair of typed letters at two lifts stays a planar map along equalities of the lifts. -/
theorem holds_pairCap_lifts (C : LabelledCalculus L.K R.Reg R.letterDim R.Perms R.readerCount) (x y : Fin n)
    {l m l' m' : H} (e : l = l') (e' : m = m')
    (hl : C.Holds (σ := .unit) (s := .word [T.lo l x, T.lo m y]) (t := .word [])
      fun _ => (pairCap (L := L) T.dim x y).submatrix (Equiv.refl Unit)
        ((T.letterEquiv l x).prodCongr ((T.letterEquiv m y).prodCongr (Equiv.refl Unit)))) :
    C.Holds (σ := .unit) (s := .word [T.lo l' x, T.lo m' y]) (t := .word [])
      fun _ => (pairCap (L := L) T.dim x y).submatrix (Equiv.refl Unit)
        ((T.letterEquiv l' x).prodCongr ((T.letterEquiv m' y).prodCongr (Equiv.refl Unit))) := by
  subst e e'
  exact hl

end LiftedLetters

namespace LoopCaps

variable {T : LiftedLetters R n H} {S : CouponSignature n} {laws : R.Laws} {A : H → Matrix R.Reg R.Reg L.K}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (K : LoopCaps R laws T S mat A) (h : H) {c c' : Fin n}

/-- **The coupons with a probe pair are planar maps** when the old coupons are: the old coupons by their words and
matrices, the genuine cups and caps of the probe pair by those of `c`, `c'` at the lifts moved by `h`. -/
theorem holds_probeMat (C : LabelledCalculus L.K R.Reg R.letterDim R.Perms R.readerCount) (hc : K.dual c = c')
    (hc' : K.dual c' = c)
    (hmat : ∀ (k : Fin S.coupons) (ρ : H), C.Holds (σ := .unit)
      (s := .word (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
      (t := .word (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
      fun _ => (mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
        (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ))) :
    ∀ (k : Fin S.withProbe.coupons) (ρ : H), C.Holds (σ := .unit)
      (s := .word ((T.withProbe h c c').word (S.withProbe.input k)
        (leftLift (T.withProbe h c c').σ (S.withProbe.input k) ρ)))
      (t := .word ((T.withProbe h c c').word (S.withProbe.output k)
        (leftLift (T.withProbe h c c').σ (S.withProbe.output k) ρ)))
      fun _ => (T.probeMat h c c' mat k).submatrix
        ((T.withProbe h c c').wordEquiv (S.withProbe.output k)
          (leftLift (T.withProbe h c c').σ (S.withProbe.output k) ρ))
        ((T.withProbe h c c').wordEquiv (S.withProbe.input k)
          (leftLift (T.withProbe h c c').σ (S.withProbe.input k) ρ)) := by
  subst hc
  intro k ρ
  have e₀ : leftLift T.σ [K.dual c, c] (h * ρ) = h * leftLift (T.withProbe h c (K.dual c)).σ [1, 0] ρ := by
    simp only [leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  have e₁ : T.σ (K.dual c) * leftLift T.σ [K.dual c, c] (h * ρ) =
      h * ((h⁻¹ * T.σ (K.dual c) * h) * leftLift (T.withProbe h c (K.dual c)).σ [1, 0] ρ) := by
    rw [e₀]
    group
  have f₀ : leftLift T.σ [c, K.dual c] (h * ρ) = h * leftLift (T.withProbe h c (K.dual c)).σ [0, 1] ρ := by
    simp only [leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero,
      LiftedLetters.withProbe_σ_one, one_mul]
    group
  have f₁ : T.σ c * leftLift T.σ [c, K.dual c] (h * ρ) =
      h * ((h⁻¹ * T.σ c * h) * leftLift (T.withProbe h c (K.dual c)).σ [0, 1] ρ) := by
    rw [f₀]
    group
  have hv₂ : S.output (K.cup (K.dual c)) = [c, K.dual c] := (K.cup_output (K.dual c)).trans (by rw [hc'])
  have hN₂ : HEq (mat (K.cup (K.dual c))) (pairCup (L := L) T.dim c (K.dual c)) :=
    (K.cup_mat (K.dual c)).trans (by rw [hc'])
  have hu₃ : S.input (K.cap (K.dual c)) = [c, K.dual c] := (K.cap_input (K.dual c)).trans (by rw [hc'])
  have hN₃ : HEq (mat (K.cap (K.dual c))) (pairCap (L := L) T.dim c (K.dual c)) :=
    (K.cap_mat (K.dual c)).trans (by rw [hc'])
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k) k) k
  · exact T.holds_pairCup_lifts C (K.dual c) c e₀ e₁ (T.holds_coupon_cast C (K.cup_input c) (K.cup_output c)
      (K.cup_mat c) (h * ρ) (hmat (K.cup c) (h * ρ)))
  · exact T.holds_pairCap_lifts C (K.dual c) c e₀ e₁ (T.holds_coupon_cast C (K.cap_input c) (K.cap_output c)
      (K.cap_mat c) (h * ρ) (hmat (K.cap c) (h * ρ)))
  · exact T.holds_pairCup_lifts C c (K.dual c) f₀ f₁ (T.holds_coupon_cast C (K.cup_input (K.dual c)) hv₂ hN₂
      (h * ρ) (hmat (K.cup (K.dual c)) (h * ρ)))
  · exact T.holds_pairCap_lifts C c (K.dual c) f₀ f₁ (T.holds_coupon_cast C hu₃ (K.cap_output (K.dual c)) hN₃
      (h * ρ) (hmat (K.cap (K.dual c)) (h * ρ)))
  · exact T.holds_coupon_withProbe_old h c (K.dual c) C k ρ (hmat k ρ)

/-- The duals of an old word with a probe pair are the duals of the word. -/
theorem dualRev_withProbe (hc : K.dual c = c') (hc' : K.dual c' = c) : ∀ w : List (Fin n),
    dualRev (K.withProbe h hc hc').dual (w.map probeOld) = (dualRev K.dual w).map probeOld
  | [] => rfl
  | a :: w => by
      rw [List.map_cons, dualRev, dualRev, dualRev_withProbe hc hc' w, List.map_append]
      rfl

end LoopCaps

/-- Every expression over the signature with a probe pair is good for its mirrors. -/
theorem LiftMirrors.withProbe_good {T : LiftedLetters R n H} {S : CouponSignature n}
    {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    (Mr : LiftMirrors R T.dim S mat) (h : H) (c c' : Fin n) (hgood : ∀ k, Mr.good k) :
    ∀ {u v : List (Fin (n + 2))} (E : Expr S.withProbe u v), (Mr.withProbe h c c' hgood).Good E
  | _, _, .coupon _ => trivial
  | _, _, .id _ => trivial
  | _, _, .read _ => trivial
  | _, _, .comp f g => ⟨LiftMirrors.withProbe_good Mr h c c' hgood f, LiftMirrors.withProbe_good Mr h c c' hgood g⟩
  | _, _, .tensor f g => ⟨LiftMirrors.withProbe_good Mr h c c' hgood f, LiftMirrors.withProbe_good Mr h c c' hgood g⟩

namespace LiftedLetters

variable (T : LiftedLetters R n H) (h : H) (c c' : Fin n)

/-- The retypings of the letters with a probe pair are planar maps when those of the old letters are. -/
theorem holds_retype_withProbe (C : LabelledCalculus L.K R.Reg R.letterDim R.Perms R.readerCount)
    (hret : ∀ (a : Fin n) (l l' : H), C.Holds (σ := .unit) (s := .word [T.lo l a]) (t := .word [T.lo l' a])
      fun _ => T.retype [a] l l') :
    ∀ (x : Fin (n + 2)) (l l' : H), C.Holds (σ := .unit) (s := .word [(T.withProbe h c c').lo l x])
      (t := .word [(T.withProbe h c c').lo l' x]) fun _ => (T.withProbe h c c').retype [x] l l' := fun x l l' =>
  Fin.cases (hret c (h * l) (h * l')) (fun y => Fin.cases (hret c' (h * l) (h * l')) (fun a => hret a l l') y) x

end LiftedLetters

/-! ## The action graph at the sort of the probe pair -/

namespace LoopCaps

variable {T : LiftedLetters R n H} {S : CouponSignature n} {laws : R.Laws} {A : H → Matrix R.Reg R.Reg L.K}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen in
/-- **The action graph of the permitted lists of a coupon at a class is preserved at the sort of a shifted probe**
(Lemmas 13.27 and 14.36, at each input sort `c` and for the probe of local sort `r` at slot `i`): the test of the
action graph with the probe letter `0` of the lifted letters with a probe pair, the typed letter `c` at the lifts moved
by `h`, beside the strands of `X`, is a lifted record of the coupons and the retypings with a probe pair, so in the
family of the labelled frame when the old ones are planar maps; the permitted lists of the old coupon are the old
ones, and the sort of the probe below the coupon is that of `c` at the lift moved by `h`. -/
theorem actionGraph_preserved_withProbe (hgood : ∀ k, Mr.good k) (h : H) {c c' : Fin n} (hc : K.dual c = c')
    (hc' : K.dual c' = c) {d : ℕ} (code : R.Perms ↪ Fin d) (M : MoritaLines R laws) {q : ℕ}
    (hq : R.slotWidth ≤ q) (hrd : ∀ b, R.readerCount b ≤ d) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hdim : ∀ a, 0 < T.dim a) {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}
    (hτ : SlotTwist T A act readers hreaders τ) {op : Fin q → Fin q → Fin q → Fin q}
    (hop : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots R hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (hmat : ∀ (k : Fin S.coupons) (ρ : H),
      (legCalculus R laws (RecordCodeLegs.ofSlots R hq laws) (TwGens (RecordCodeLegs.ofSlots R hq laws) A act)).Holds
        (σ := .unit) (s := .word (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
        (t := .word (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
        fun _ => (mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
          (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)))
    (hret : ∀ (a : Fin n) (l l' : H),
      (legCalculus R laws (RecordCodeLegs.ofSlots R hq laws) (TwGens (RecordCodeLegs.ofSlots R hq laws) A act)).Holds
        (σ := .unit) (s := .word [T.lo l a]) (t := .word [T.lo l' a]) fun _ => T.retype [a] l l')
    (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (X : List (Fin n))
    (β : T.ExtClass M) (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) = LiftedLetters.ExtClass.word (S.input k) β)
    (hTot : ∀ (l : H) (j : Fin (readers c)) (b : Fin M.blocks),
      ∃ b', 0 < M.mult (T.lo l c) (Fin.cast (hreaders l c).symm j) b' b) [R.PrincipalReaders] :
    PreservesRelation op (ActionGraphRel R hq τ (T.permitted M mat A readers (T.liftedReader readers hreaders) k β)
      (nodeTwist T.σ (S.input k) (S.output k) β.lift)
      (R.letterSort (T.lo ((T.σ c)⁻¹ * h * leftLift T.σ (X ++ []) (leftLift T.σ W 1)) c))) := by
  have hr : ∀ x, probeReaders c c' readers x ≤ d := fun x => by
    rw [← T.hreaders_withProbe h c c' hreaders 1 x]
    exact hrd _
  have hτ' := T.slotTwist_withProbe h c c' hτ
  have hw' : dualRev (K.withProbe h hc hc').dual (w.map probeOld) = S.withProbe.input (probeOldIdx k) :=
    (K.dualRev_withProbe h hc hc' w).trans (congrArg _ hw)
  have hW' : LiftedLetters.ExtClass.word (W.map probeOld) (LiftedLetters.ExtClass.root (T.withProbe h c c') M) =
      LiftedLetters.ExtClass.word (S.withProbe.input (probeOldIdx k)) (LiftedLetters.ExtClass.withProbe h c c' β) := by
    rw [← LiftedLetters.ExtClass.withProbe_root, LiftedLetters.ExtClass.word_withProbe, hW]
    exact (LiftedLetters.ExtClass.word_withProbe h c c' (S.input k) β).symm
  have hP := Mr.withProbe_good h c c' hgood ((K.withProbe h hc hc').agState 0 (probeOldIdx k) (w.map probeOld) hw'
    (X.map probeOld))
  have key := (K.withProbe h hc hc').actionGraph_preserved (Mr.withProbe h c c' hgood) code M hq hr hA
    (T.twistsLetters_withProbe h c c' hT) hτ'.twists_readers (T.dim_pos_withProbe h c c' hdim) hτ' hop 0
    (probeOldIdx k) (w.map probeOld) hw' (X.map probeOld) hP (LiftedLetters.ExtClass.withProbe h c c' β)
    (W.map probeOld) hW' (fun l j b => hTot (h * l) j b)
    (liftRecord_mem_twPlanarFamily R laws (RecordCodeLegs.ofSlots R hq laws) code (T.withProbe h c c') hrd hA
      (T.probeMat h c c' mat) (probeReaders c c' readers) (T.hreaders_withProbe h c c' hreaders)
      (K.holds_probeMat h _ hc hc' hmat) (T.holds_retype_withProbe h c c' _ hret)
      ((K.withProbe h hc hc').agTestE (Mr.withProbe h c c' hgood) 0 (probeOldIdx k) (w.map probeOld) hw'
        (X.map probeOld) hP (W.map probeOld))
      ((K.withProbe h hc hc').agTestMask (Mr.withProbe h c c' hgood) 0 (probeOldIdx k) (w.map probeOld) hw'
        (X.map probeOld) hP (W.map probeOld)))
  have hsort : h * leftLift (T.withProbe h c c').σ [0] (leftLift (T.withProbe h c c').σ (X.map probeOld ++ [])
      (leftLift (T.withProbe h c c').σ (W.map probeOld) 1)) =
      (T.σ c)⁻¹ * h * leftLift T.σ (X ++ []) (leftLift T.σ W 1) := by
    rw [show X.map probeOld ++ [] = (X ++ []).map probeOld by simp, T.leftLift_withProbe h c c',
      T.leftLift_withProbe h c c']
    simp only [leftLift, wordPerm_cons, wordPerm_nil, LiftedLetters.withProbe_σ_zero, one_mul]
    group
  rw [T.permitted_withProbe h c c' hreaders M k β] at key
  change PreservesRelation op (ActionGraphRel R hq τ (T.permitted M mat A readers (T.liftedReader readers hreaders) k β)
    (nodeTwist (T.withProbe h c c').σ ((S.input k).map probeOld) ((S.output k).map probeOld) β.lift)
    (R.letterSort (T.lo (h * leftLift (T.withProbe h c c').σ [0] (leftLift (T.withProbe h c c').σ
      (X.map probeOld ++ []) (leftLift (T.withProbe h c c').σ (W.map probeOld) 1))) c))) at key
  rw [T.nodeTwist_withProbe h c c', hsort] at key
  exact key

end LoopCaps

end SymPlGH.Evaluation.Odd.Record

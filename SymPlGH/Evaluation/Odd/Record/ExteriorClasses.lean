module

public import SymPlGH.Evaluation.Odd.Record.BlockLinks
public import SymPlGH.Evaluation.Odd.Record.TwistSupportData

/-!
# The classes of `C_0` along the compile and the permitted lists

Lemma 14.35 (`C_0` is the component of the exterior pair that uses unselected carriers; for a
bounded occurrence `f : Y → V`, choose a path from the exterior to the common right gap of the occurrence that
avoids the reference tree, and apply the class functions along it to get a class `B_f` at `ρ`. Any nonzero
summand of the block expansion uses only nonzero blocks along the path, so its column there lies in `B_f`;
`S_f`), and Lemma 14.34, read in the labelled frame of Lemmas 13.25, 13.27 and 14.24 with the recursion of the
lifted term (`Expr.liftTerm`: a composite keeps the right lift, and in a tensor product the left arm takes the
left lift of the output of the right arm).

The class of a gap is the pair of its lift and the set of blocks reached from the exterior pair `(1, c₀)` along the
path to it through unselected carriers: a letter `a` read from its right gap at the lift `ρ` to its left gap takes a set
`B` of right blocks to the left blocks joined by `a` to a block of `B` (`LiftedLetters.stepBlocks`, through
`MoritaLines.letterLinks`).

* `LiftedLetters.ExtClass`: the classes reached from the exterior class `(1, {c₀})` (`ExtClass.root`, `c₀` the
  reading's block) by such steps (`ExtClass.step`, `ExtClass.word` for a word read from its right end), with their lift
  (`ExtClass.lift`) and blocks (`ExtClass.blocks`); `ExtClass.lift_word`, `ExtClass.mem_blocks_word`: the blocks of
  the class at the left end of a word are those joined to the blocks at its right end by a chain of the letters
  (`LiftedLetters.wordLinks`); `ExtClass.exists_word`: every class is reached from the exterior class by a word.
* `LiftedLetters.wordLinks_of_blockPart`: a nonzero part of a word between two blocks gives such a chain.
* `Expr.coordCoupon`, `Expr.coordPerm`: the coupon whose label sits at a coordinate of the labels of an expression
  (in the order of `Expr.encode`), and the slot permutation at a coordinate.
* `LiftedLetters.nodeClass`, `LiftedLetters.nodeClassAt`: the class of the right gap of the node at a coordinate, by
  the recursion of the lifted term from the exterior class at the root.
* `LiftedLetters.permitted`: **the permitted lists `S_f`** (Lemmas 14.34 and 14.35) of a coupon at a class: the lists
  `g` for which the coupon at the lift of the class has a nonzero column at a block of the class of the left gap of its
  input word (`twColumnNonzero` reads the block of the input reference).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]

/-! ## The coordinates of an expression -/

namespace Expr

variable {S : CouponSignature n}

/-- **The coupon whose label sits at a coordinate** (in the order of `Expr.encode`): the coupon `k` at the coordinate
`0` of its node, `none` at every other coordinate of a node that is not a coupon. -/
def coordCoupon : ∀ {u v : List (Fin n)}, Expr S u v → ℕ → Option (Fin S.coupons)
  | _, _, coupon k, 0 => some k
  | _, _, coupon _, _ + 1 => none
  | _, _, id _, _ => none
  | _, _, read _, _ => none
  | _, _, comp _ _, 0 => none
  | _, _, comp f g, j + 1 => if j < arity f then coordCoupon f j else coordCoupon g (j - arity f)
  | _, _, tensor _ _, 0 => none
  | _, _, tensor f g, j + 1 => if j < arity f then coordCoupon f j else coordCoupon g (j - arity f)

/-- **The slot permutation at a coordinate of the labels** (in the order of `Expr.encode`): the label of a node at
the coordinate `0` of the node, `none` at the reader slot of a reader. -/
def coordPerm {G : Type} {readers : Fin n → ℕ} : ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e → ℕ →
    Option G
  | _, _, coupon _, g, 0 => some g
  | _, _, coupon _, _, _ + 1 => none
  | _, _, id _, g, 0 => some g
  | _, _, id _, _, _ + 1 => none
  | _, _, read _, ℓ, 0 => some ℓ.1
  | _, _, read _, _, _ + 1 => none
  | _, _, comp _ _, ℓ, 0 => some ℓ.1
  | _, _, comp f g, ℓ, j + 1 => if j < arity f then coordPerm f ℓ.2.1 j else coordPerm g ℓ.2.2 (j - arity f)
  | _, _, tensor _ _, ℓ, 0 => some ℓ.1
  | _, _, tensor f g, ℓ, j + 1 => if j < arity f then coordPerm f ℓ.2.1 j else coordPerm g ℓ.2.2 (j - arity f)

/-- **The code of the labels at a coordinate holding a slot permutation is the code of the permutation.** -/
theorem encode_getElem?_of_coordPerm {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
    (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e) (j : ℕ) (g : G), coordPerm e ℓ j = some g →
      (encode code hr e ℓ)[j]? = some (code g)
  | _, _, coupon _, g', 0, g, h => by
      simp only [coordPerm, Option.some.injEq] at h
      subst h
      rfl
  | _, _, coupon _, _, _ + 1, _, h => by simp [coordPerm] at h
  | _, _, id _, g', 0, g, h => by
      simp only [coordPerm, Option.some.injEq] at h
      subst h
      rfl
  | _, _, id _, _, _ + 1, _, h => by simp [coordPerm] at h
  | _, _, read _, ℓ, 0, g, h => by
      simp only [coordPerm, Option.some.injEq] at h
      subst h
      rfl
  | _, _, read _, _, _ + 1, _, h => by simp [coordPerm] at h
  | _, _, comp _ _, ℓ, 0, g, h => by
      simp only [coordPerm, Option.some.injEq] at h
      subst h
      rfl
  | _, _, comp f g', ℓ, j + 1, g, h => by
      simp only [coordPerm] at h
      simp only [encode, List.getElem?_cons_succ]
      split_ifs at h with hj
      · rw [List.getElem?_append_left (by rw [length_encode code hr]; exact hj)]
        exact encode_getElem?_of_coordPerm code hr f ℓ.2.1 j g h
      · rw [List.getElem?_append_right (by rw [length_encode code hr]; omega), length_encode code hr]
        exact encode_getElem?_of_coordPerm code hr g' ℓ.2.2 (j - arity f) g h
  | _, _, tensor _ _, ℓ, 0, g, h => by
      simp only [coordPerm, Option.some.injEq] at h
      subst h
      rfl
  | _, _, tensor f g', ℓ, j + 1, g, h => by
      simp only [coordPerm] at h
      simp only [encode, List.getElem?_cons_succ]
      split_ifs at h with hj
      · rw [List.getElem?_append_left (by rw [length_encode code hr]; exact hj)]
        exact encode_getElem?_of_coordPerm code hr f ℓ.2.1 j g h
      · rw [List.getElem?_append_right (by rw [length_encode code hr]; omega), length_encode code hr]
        exact encode_getElem?_of_coordPerm code hr g' ℓ.2.2 (j - arity f) g h

/-- **A coupon coordinate holds the label of its coupon.** -/
theorem exists_coordPerm_of_coordCoupon {G : Type} {readers : Fin n → ℕ} :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e) (j : ℕ) (k : Fin S.coupons),
      coordCoupon e j = some k → ∃ g, coordPerm e ℓ j = some g
  | _, _, coupon _, g, 0, _, _ => ⟨g, rfl⟩
  | _, _, coupon _, _, _ + 1, _, h => by simp [coordCoupon] at h
  | _, _, id _, _, _, _, h => by simp [coordCoupon] at h
  | _, _, read _, _, _, _, h => by simp [coordCoupon] at h
  | _, _, comp _ _, _, 0, _, h => by simp [coordCoupon] at h
  | _, _, comp f g, ℓ, j + 1, k, h => by
      simp only [coordCoupon] at h
      simp only [coordPerm]
      split_ifs at h ⊢ with hj
      · exact exists_coordPerm_of_coordCoupon f ℓ.2.1 j k h
      · exact exists_coordPerm_of_coordCoupon g ℓ.2.2 (j - arity f) k h
  | _, _, tensor _ _, _, 0, _, h => by simp [coordCoupon] at h
  | _, _, tensor f g, ℓ, j + 1, k, h => by
      simp only [coordCoupon] at h
      simp only [coordPerm]
      split_ifs at h ⊢ with hj
      · exact exists_coordPerm_of_coordCoupon f ℓ.2.1 j k h
      · exact exists_coordPerm_of_coordCoupon g ℓ.2.2 (j - arity f) k h

end Expr

/-! ## The classes of `C_0` -/

namespace LiftedLetters

variable (T : LiftedLetters R n H) (M : MoritaLines R laws)

/-- **A chain of joined blocks along a word** ending at the right lift `ρ`, read from its left end: every letter, at
its left lift, joins its left block to its right block (`MoritaLines.letterLinks`). -/
def wordLinks : List (Fin n) → H → Fin M.blocks → Fin M.blocks → Prop
  | [], _, c, c' => c = c'
  | a :: w, ρ, c, c' => ∃ b, M.letterLinks (T.lo (leftLift T.σ (a :: w) ρ) a) c b ∧ wordLinks w ρ b c'

/-- **A nonzero part of a lifted letter is joined by its typed letter.** -/
theorem letterLinks_of_blockPart (l : H) (a : Fin n) (b c : Fin M.blocks)
    (h : M.blockPart (T.passage laws l a) b c ≠ 0) : M.letterLinks (T.lo l a) b c := by
  refine M.letterLinks_of_blockPart (T.lo l a) b c fun h0 => h ?_
  have hR := passRightAct_reindex (R.regAlgebra laws) (R.refPassage laws (T.lo l a)) (T.passage laws l a)
    (T.letterEquiv l a).symm rfl rfl (M.blockUnit c)
  have hL := kron_one_submatrix (T.letterEquiv l a).symm (leftMulR (R.regAlgebra laws) (M.blockUnit b))
  unfold MoritaLines.blockPart at h0 ⊢
  rw [hR, hL]
  rw [show (Prod.map id (T.letterEquiv l a).symm : R.Reg × Fin (T.dim a) → R.Reg × Fin (R.letterDim (T.lo l a))) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.letterEquiv l a).symm) from rfl, Matrix.submatrix_mul_equiv, h0]
  rfl

/-- The letter at the left end of a word moves the left lift of the word to that of the rest. -/
theorem σ_mul_leftLift_cons (a : Fin n) (w : List (Fin n)) (ρ : H) :
    T.σ a * leftLift T.σ (a :: w) ρ = leftLift T.σ w ρ := by
  have := wordPerm_mul_leftLift_append T.σ [a] w ρ
  simpa using this

/-- **A nonzero part of a word between two blocks gives a chain of joined blocks** (Lemma 14.35: a nonzero summand
of the block expansion uses only nonzero blocks along this path). -/
theorem wordLinks_of_blockPart : ∀ (w : List (Fin n)) (ρ : H) (b c : Fin M.blocks),
    M.blockPart (wordPassageAt T.σ (T.passage laws) w (leftLift T.σ w ρ)) b c ≠ 0 → T.wordLinks M w ρ b c
  | [], _, b, c, h => M.eq_of_blockPart_trivial b c h
  | a :: w, ρ, b, c, h => by
      change M.blockPart ((T.passage laws (leftLift T.σ (a :: w) ρ) a).cable
        (wordPassageAt T.σ (T.passage laws) w (T.σ a * leftLift T.σ (a :: w) ρ))) b c ≠ 0 at h
      rw [T.σ_mul_leftLift_cons a w ρ] at h
      obtain ⟨d, h1, h2⟩ := M.exists_mid_of_blockPart_cable _ _ b c h
      exact ⟨d, T.letterLinks_of_blockPart M _ a b d h1, wordLinks_of_blockPart w ρ d c h2⟩

/-- **The blocks at the left gap of a letter** with right lift `ρ` joined by its typed letter to a block of `B` at its
right gap. -/
def stepBlocks (a : Fin n) (ρ : H) (B : Finset (Fin M.blocks)) : Finset (Fin M.blocks) := by
  classical
  exact Finset.univ.filter fun b => ∃ c ∈ B, M.letterLinks (T.lo (leftLift T.σ [a] ρ) a) b c

/-- A block is reached from `B` by one step at the letter `a` exactly when the letter links it to a block of `B` at
the lift. -/
theorem mem_stepBlocks (a : Fin n) (ρ : H) (B : Finset (Fin M.blocks)) (b : Fin M.blocks) :
    b ∈ T.stepBlocks M a ρ B ↔ ∃ c ∈ B, M.letterLinks (T.lo (leftLift T.σ [a] ρ) a) b c := by
  classical
  unfold stepBlocks
  simp

/-- **The classes reached from the exterior class** `(1, {c₀})` by steps through letters. -/
inductive ExtReach : H × Finset (Fin M.blocks) → Prop
  | root : ExtReach (1, {M.readingBlock})
  | step (a : Fin n) {β : H × Finset (Fin M.blocks)} :
      ExtReach β → ExtReach (leftLift T.σ [a] β.1, T.stepBlocks M a β.1 β.2)

/-- **A class of `C_0`** (Lemmas 14.34 and 14.35): a lift and the set of blocks reached at it from the exterior pair
through unselected carriers. -/
structure ExtClass where
  lift : H
  blocks : Finset (Fin M.blocks)
  reach : T.ExtReach M (lift, blocks)

namespace ExtClass

variable {T M}

/-- Two classes with the same lift and the same blocks are equal. -/
theorem ext' {β β' : T.ExtClass M} (h1 : β.lift = β'.lift) (h2 : β.blocks = β'.blocks) : β = β' := by
  cases β
  cases β'
  simp only at h1 h2
  subst h1 h2
  rfl

/-- The classes of `C_0` embed into the pairs of a lift and a set of blocks. -/
def toPair (β : T.ExtClass M) : H × Finset (Fin M.blocks) := (β.lift, β.blocks)

/-- A class is determined by its lift and its blocks. -/
theorem toPair_injective : Function.Injective (toPair (T := T) (M := M)) := by
  intro β β' h
  exact ext' (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- **Finitely many classes** when the lifts are finitely many. -/
instance [Finite H] : Finite (T.ExtClass M) := Finite.of_injective _ toPair_injective

variable (T M) in
/-- **The exterior class** `(1, {c₀})`, `c₀` the reading's block (Lemma 14.34). -/
def root : T.ExtClass M := ⟨1, {M.readingBlock}, ExtReach.root⟩

/-- **The class of the left gap of a letter** from the class of its right gap. -/
def step (a : Fin n) (β : T.ExtClass M) : T.ExtClass M :=
  ⟨leftLift T.σ [a] β.lift, T.stepBlocks M a β.lift β.blocks, ExtReach.step a β.reach⟩

/-- **The class of the left end of a word** from the class of its right end: the letters from the right. -/
def word : List (Fin n) → T.ExtClass M → T.ExtClass M
  | [], β => β
  | a :: w, β => step a (word w β)

/-- The root class has the lift `1`. -/
@[simp] theorem root_lift : (root T M).lift = 1 := rfl

/-- The root class has only the reading block. -/
@[simp] theorem root_blocks : (root T M).blocks = {M.readingBlock} := rfl

/-- One step at the letter `a` multiplies the lift on the left by the lift of `a`. -/
@[simp] theorem step_lift (a : Fin n) (β : T.ExtClass M) : (step a β).lift = leftLift T.σ [a] β.lift := rfl

/-- The class after a word has the left lift of the word times the lift of the starting class. -/
theorem lift_word : ∀ (w : List (Fin n)) (β : T.ExtClass M), (word w β).lift = leftLift T.σ w β.lift
  | [], β => by simp [word]
  | a :: w, β => by
      change leftLift T.σ [a] (word w β).lift = _
      rw [lift_word w β, ← leftLift_append]
      rfl

/-- **The blocks of the class at the left end of a word are those joined to a block of the right end by a chain.** -/
theorem mem_blocks_word : ∀ (w : List (Fin n)) (β : T.ExtClass M) (b : Fin M.blocks),
    b ∈ (word w β).blocks ↔ ∃ c ∈ β.blocks, T.wordLinks M w β.lift b c
  | [], β, b => by
      simp only [word, wordLinks]
      exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨c, hc, e⟩ => e ▸ hc⟩
  | a :: w, β, b => by
      change b ∈ T.stepBlocks M a (word w β).lift (word w β).blocks ↔ _
      rw [mem_stepBlocks, lift_word]
      have hl : leftLift T.σ [a] (leftLift T.σ w β.lift) = leftLift T.σ (a :: w) β.lift := by
        rw [← leftLift_append]
        rfl
      rw [hl]
      constructor
      · rintro ⟨d, hd, hab⟩
        obtain ⟨c, hc, hdc⟩ := (mem_blocks_word w β d).mp hd
        exact ⟨c, hc, d, hab, hdc⟩
      · rintro ⟨c, hc, d, hab, hdc⟩
        exact ⟨d, (mem_blocks_word w β d).mpr ⟨c, hc, hdc⟩, hab⟩

/-- **Every class of `C_0` is reached from the exterior class by a word.** -/
theorem exists_word (β : T.ExtClass M) : ∃ w : List (Fin n), word w (root T M) = β := by
  suffices key : ∀ (p : H × Finset (Fin M.blocks)) (hp : T.ExtReach M p),
      ∃ w : List (Fin n), word w (root T M) = ⟨p.1, p.2, hp⟩ by
    obtain ⟨l, B, hr⟩ := β
    exact key (l, B) hr
  intro p hp
  induction hp with
  | root => exact ⟨[], rfl⟩
  | step a hβ ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨a :: w, ?_⟩
      change step a (word w (root T M)) = _
      rw [hw]
      rfl

end ExtClass

/-! ## The class of the node at a coordinate -/

variable {S : CouponSignature n}

/-- **The class of the right gap of the node at a coordinate** (Lemma 14.35 along the recursion of the lifted term):
a composite gives its class to both factors; in a tensor product the right arm keeps the class, the left arm takes the
class of the left end of the output word of the right arm. -/
def nodeClass : ∀ {u v : List (Fin n)}, Expr S u v → T.ExtClass M → ℕ → T.ExtClass M
  | _, _, .coupon _, β, _ => β
  | _, _, .id _, β, _ => β
  | _, _, .read _, β, _ => β
  | _, _, .comp _ _, β, 0 => β
  | _, _, .comp f g, β, j + 1 => if j < Expr.arity f then nodeClass f β j else nodeClass g β (j - Expr.arity f)
  | _, _, .tensor _ _, β, 0 => β
  | _, _, .tensor (v' := v') f g, β, j + 1 =>
      if j < Expr.arity f then nodeClass f (ExtClass.word v' β) j else nodeClass g β (j - Expr.arity f)

/-- **The class of the node at a coordinate of a closed expression**, from the exterior class at the root. -/
def nodeClassAt (E : Expr S [] []) (j : ℕ) : T.ExtClass M := T.nodeClass M E (ExtClass.root T M) j

/-! ## The permitted lists -/

variable (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)

/-- **The permitted lists of a coupon at a class** (`S_f`, Lemmas 14.34 and 14.35): the lists `g` at which the coupon
`k` at the lift of the class has a nonzero column at a block of the class of the left gap of its input word. -/
def permitted (k : Fin S.coupons) (β : T.ExtClass M) : Set R.Perms :=
  {g | ∃ c ∈ (ExtClass.word (S.input k) β).blocks, twColumnNonzero R laws T mat A readers Θ M k β.lift g c}

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

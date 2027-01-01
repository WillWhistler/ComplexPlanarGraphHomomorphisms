module

public import SymPlGH.Evaluation.Odd.Record.ProbeForcing
public import SymPlGH.Evaluation.Odd.Record.ReaderSlotTest
public import SymPlGH.Evaluation.Odd.Record.LeftBend

@[expose] public section

attribute [local simp] Function.swap

/-!
# The test of the action graph of the permitted lists of a coupon

Section 14 (for the graph one further comparison, read by a probe through the reference segment
of the coupon, is inserted on that segment and its two variables are retained; both tests are nonnegative
at every block; the second support is `{(L, i, j) : L ∈ S_f, L(c, i) = (c', j)}`), read in the labelled
frame of Section 14.

The probe is a strand of a read letter `a` on the left of the bent coupon `P_k`, with the strands of a word `X`
between them, created by the nested genuine cups of `a :: X` on the left: the state
`P^AG = cupW (a :: X) ; (1 ⊗ (Below ; Node))` with `Below = read a ⊗ 1_X` (the reader at the slot `i` below the coupon)
and `Node = read a ⊗ (1_X ⊗ P_k)` (the reader at the slot `j` beside the coupon). The words `X` adjust the lift of the
region of the probe (the probe of the text has the identity permutation; the route reads the sorts of the positions
only through letters with nontrivial permutations). The test is the kernel test of `P^AG` in the unselected loops of a
word reaching the class of the left end of the input word of the coupon.

At a nonzero record the right column of the state at a block of the class descends along the right arms to a nonzero
column of the coupon at that block, and the reader below forces the slot beside the coupon to the image `g(i)` of the
slot below under the list `g` of the coupon (`LoopCaps.mem_actionGraph_of_agTest`). Conversely, at a permitted list
and a slot below, the state at the labels with the image slot beside the coupon has a nonzero right column at the block
of the coupon: the identity beside the bent coupon, the reader of the probe (a line at every right block) and the left
bend keep it (`LoopCaps.agState_rightCol`), and the record is positive (`LoopCaps.exists_agTest_of_mem_actionGraph`).
The support of the test on its three coordinates is therefore the action graph, and the graph is preserved
(`LoopCaps.actionGraph_preserved`).

* `LoopCaps.agArm`, `LoopCaps.agNode`, `Expr.probeBelow`, `LoopCaps.agState`, `LoopCaps.agTestE`: the arm `1_X ⊗ P_k`,
  the probe node, the reader below, the state and the test;
* `LoopCaps.encode_agState_read₁`, `LoopCaps.encode_agState_read₂`, `LoopCaps.encode_agState_coupon`,
  `LoopCaps.liftKinds_agState_read₁`, `LoopCaps.liftKinds_agState_read₂`, `LoopCaps.coordCoupon_agState`: the codes
  and the kinds of the two reader slots and of the coupon in the state;
* `LoopCaps.kernCoord`, `LoopCaps.codeTuple_kernCoord`, `LoopCaps.liftKinds_kernCoord`, `LoopCaps.agCoordR₁`,
  `LoopCaps.agCoordR₂`, `LoopCaps.agCoordK`: the coordinates of the first copy of the state in its test;
* `LoopCaps.agState_descent`, `LoopCaps.mem_actionGraph_of_agTest`: **the nonzero records lie on the action graph**;
* `LiftedLetters.unitL_tensor_id_rightCol`, `LiftedLetters.unitL_tensor_read_rightCol`,
  `LoopCaps.unitL_cupBend_rightCol`, `LoopCaps.bentE_rightCol_of_col`, `LoopCaps.agLabels`, `LoopCaps.agState_rightCol`,
  `LoopCaps.exists_agTest_of_mem_actionGraph`: **every point of the action graph is the code of a nonzero record**;
* `preserves_actionGraphRel_of_test`, `SlotTwist.twists_readers`, `LoopCaps.coordCoupon_agTest`,
  `LoopCaps.actionGraph_preserved`: **the action graph of the permitted lists is preserved**.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- **The reader below the probe node**: the reader of the probe letter beside the identity of `X`. -/
abbrev probeBelow (a : Fin n) (X : List (Fin n)) : Expr S ([a] ++ (X ++ [])) ([a] ++ (X ++ [])) :=
  tensor (read a) (id (X ++ []))

/-- The code of a tensor product at a coordinate of its second arm. -/
private theorem encode_tensor_getElem?_snd (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (ℓ : Labels G readers (tensor f g)) (j : ℕ) (hj : arity f ≤ j) :
    (encode code hr (tensor f g) ℓ)[j + 1]? = (encode code hr g ℓ.2.2)[j - arity f]? := by
  simp only [encode, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [length_encode]; exact hj), length_encode]

end Expr

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A)

/-- **The arm of the probe**: the strands of `X` beside the bent coupon. -/
abbrev agArm (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (X : List (Fin n)) :
    Expr S (X ++ []) (X ++ (S.output k ++ w)) :=
  Expr.tensor (Expr.id X) (Expr.bentE K.dual K.cupE k w hw)

/-- **The probe node**: the reader of the probe letter beside the arm. -/
abbrev agNode (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) : Expr S ([a] ++ (X ++ [])) ([a] ++ (X ++ (S.output k ++ w))) :=
  Expr.tensor (Expr.read a) (K.agArm k w hw X)

/-- **The state of the test of the action graph**: the nested genuine cups of the probe word on the left, then the
reader below and the probe node beside the duals of the probe word. -/
abbrev agState (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) : Expr S [] (dualRev K.dual (a :: (X ++ [])) ++ ([a] ++ (X ++ (S.output k ++ w)))) :=
  Expr.comp (Bend.cupW K.dual K.cupE (a :: (X ++ [])))
    (Expr.tensor (Expr.id (dualRev K.dual (a :: (X ++ [])))) (Expr.comp (Expr.probeBelow a X) (K.agNode a k w hw X)))

/-- The number of generators of the action-graph state is that of the cup of `a :: X`, plus that of the cup of `w`,
plus `17`. -/
theorem arity_agState (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) :
    Expr.arity (K.agState a k w hw X) =
      Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + Expr.arity (Bend.cupW K.dual K.cupE w) + 17 := by
  simp only [Expr.arity, Expr.arity_couponCast]
  omega

variable {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The code of the slot of the reader below** in the state. -/
theorem encode_agState_read₁ (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (K.agState a k w hw X)) :
    (Expr.encode code hr (K.agState a k w hw X) ℓ)[Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 6]? =
      some (Expr.readerLetter hr ℓ.2.2.2.2.2.1.2.1.2) := by
  set c := Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ [])))
  rw [show c + 6 = (c + 5) + 1 by omega, Expr.encode_comp_getElem?_right code hr _ _ ℓ _ (by omega),
    show c + 5 - Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) = 4 + 1 by omega,
    Expr.encode_tensor_getElem?_snd code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show 4 - Expr.arity (Expr.id (S := S) (dualRev K.dual (a :: (X ++ [])))) = 2 + 1 by simp only [Expr.arity],
    Expr.encode_comp_getElem?_left code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show 2 = 1 + 1 from rfl, Expr.encode_tensor_getElem?_left code hr _ _ _ _ (by simp only [Expr.arity]; omega)]
  rfl

/-- **The code of the slot of the reader beside the coupon** in the state. -/
theorem encode_agState_read₂ (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (K.agState a k w hw X)) :
    (Expr.encode code hr (K.agState a k w hw X) ℓ)[Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 10]? =
      some (Expr.readerLetter hr ℓ.2.2.2.2.2.2.2.1.2) := by
  set c := Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ [])))
  rw [show c + 10 = (c + 9) + 1 by omega, Expr.encode_comp_getElem?_right code hr _ _ ℓ _ (by omega),
    show c + 9 - Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) = 8 + 1 by omega,
    Expr.encode_tensor_getElem?_snd code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show 8 - Expr.arity (Expr.id (S := S) (dualRev K.dual (a :: (X ++ [])))) = 6 + 1 by simp only [Expr.arity],
    Expr.encode_comp_getElem?_right code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show 6 - Expr.arity (Expr.probeBelow (S := S) a X) = 1 + 1 by simp only [Expr.arity],
    Expr.encode_tensor_getElem?_left code hr _ _ _ _ (by simp only [Expr.arity]; omega)]
  rfl

/-- **The code of the coupon** in the state: the code of its list. -/
theorem encode_agState_coupon (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (K.agState a k w hw X)) :
    (Expr.encode code hr (K.agState a k w hw X) ℓ)[Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 15 +
        Expr.arity (Bend.cupW K.dual K.cupE w)]? =
      some (code (Expr.top (Expr.couponCast k hw.symm rfl) ℓ.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) := by
  set c := Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ [])))
  set e := Expr.arity (Bend.cupW K.dual K.cupE w)
  rw [show c + 15 + e = (c + 14 + e) + 1 by omega, Expr.encode_comp_getElem?_right code hr _ _ ℓ _ (by omega),
    show c + 14 + e - Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) = (13 + e) + 1 by omega,
    Expr.encode_tensor_getElem?_snd code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show 13 + e - Expr.arity (Expr.id (S := S) (dualRev K.dual (a :: (X ++ [])))) = (11 + e) + 1 by
      simp only [Expr.arity]; omega,
    Expr.encode_comp_getElem?_right code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show 11 + e - Expr.arity (Expr.probeBelow (S := S) a X) = (6 + e) + 1 by simp only [Expr.arity]; omega,
    Expr.encode_tensor_getElem?_snd code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show 6 + e - Expr.arity (Expr.read (S := S) a) = (3 + e) + 1 by simp only [Expr.arity]; omega,
    Expr.encode_tensor_getElem?_snd code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show 3 + e - Expr.arity (Expr.id (S := S) X) = (1 + e) + 1 by simp only [Expr.arity]; omega,
    Expr.encode_comp_getElem?_right code hr _ _ _ _ (by omega),
    show 1 + e - Expr.arity (Bend.cupW K.dual K.cupE w) = 0 + 1 by omega,
    Expr.encode_tensor_getElem?_left code hr _ _ _ _ (by simp only [Expr.arity_couponCast]; omega)]
  obtain ⟨g, hg⟩ := exists_couponCastLabel k hw.symm rfl ℓ.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hg, Expr.encode_couponCast, Expr.top_couponCastLabel]
  rfl

end LoopCaps

/-! ## The kinds of the labels of the state -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n}

/-- In a composite `f ≫ g`, the lift kind at a generator index `j + 1` with `j` below the arity of `f` is the lift
kind of `f` at `j`. -/
theorem liftKinds_comp_getElem?_left (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ)
    (hj : j < Expr.arity f) : (T.liftKinds ρ (Expr.comp f g))[j + 1]? = (T.liftKinds ρ f)[j]? := by
  simp only [liftKinds, List.getElem?_cons_succ]
  exact List.getElem?_append_left (by rw [T.length_liftKinds]; exact hj)

/-- In a composite `f ≫ g`, the lift kind at a generator index `j + 1` with `j` at least the arity of `f` is the lift
kind of `g` at `j - arity f`. -/
theorem liftKinds_comp_getElem?_right (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (j : ℕ)
    (hj : Expr.arity f ≤ j) : (T.liftKinds ρ (Expr.comp f g))[j + 1]? = (T.liftKinds ρ g)[j - Expr.arity f]? := by
  simp only [liftKinds, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [T.length_liftKinds]; exact hj), T.length_liftKinds]

/-- In a tensor product `f ⊗ g`, the lift kind at index `j + 1` with `j` below the arity of `f` is the lift kind of
`f` at `j`, under the lift shifted past the outputs of `g`. -/
theorem liftKinds_tensor_getElem?_left (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (j : ℕ) (hj : j < Expr.arity f) :
    (T.liftKinds ρ (Expr.tensor f g))[j + 1]? = (T.liftKinds (leftLift T.σ v' ρ) f)[j]? := by
  simp only [liftKinds, List.getElem?_cons_succ]
  exact List.getElem?_append_left (by rw [T.length_liftKinds]; exact hj)

/-- In a tensor product `f ⊗ g`, the lift kind at index `j + 1` with `j` at least the arity of `f` is the lift kind of
`g` at `j - arity f`. -/
theorem liftKinds_tensor_getElem?_right (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (j : ℕ) (hj : Expr.arity f ≤ j) :
    (T.liftKinds ρ (Expr.tensor f g))[j + 1]? = (T.liftKinds ρ g)[j - Expr.arity f]? := by
  simp only [liftKinds, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [T.length_liftKinds]; exact hj), T.length_liftKinds]

end LiftedLetters

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A)

/-- **The kind of the slot of the reader below** in the state at the right lift `ρ`: the reader slot of the typed
letter of the probe at the left lift of the probe on the input side. -/
theorem liftKinds_agState_read₁ (ρ : H) (a : Fin n) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev K.dual w = S.input k) (X : List (Fin n)) :
    (T.liftKinds ρ (K.agState a k w hw X))[Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 6]? =
      some (LabShape.reader (T.lo (leftLift T.σ [a] (leftLift T.σ (X ++ []) ρ)) a)) := by
  set c := Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ [])))
  rw [show c + 6 = (c + 5) + 1 by omega, T.liftKinds_comp_getElem?_right ρ _ _ _ (by omega),
    show c + 5 - Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) = 4 + 1 by omega,
    T.liftKinds_tensor_getElem?_right ρ _ _ _ (by simp only [Expr.arity]; omega),
    show 4 - Expr.arity (Expr.id (S := S) (dualRev K.dual (a :: (X ++ [])))) = 2 + 1 by simp only [Expr.arity],
    T.liftKinds_comp_getElem?_left ρ _ _ _ (by simp only [Expr.arity]; omega),
    show 2 = 1 + 1 from rfl, T.liftKinds_tensor_getElem?_left ρ _ _ _ (by simp only [Expr.arity]; omega)]
  rfl

/-- **The kind of the slot of the reader beside the coupon** in the state at the right lift `ρ`: the reader slot of
the typed letter of the probe at the left lift of the probe on the output side. -/
theorem liftKinds_agState_read₂ (ρ : H) (a : Fin n) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev K.dual w = S.input k) (X : List (Fin n)) :
    (T.liftKinds ρ (K.agState a k w hw X))[Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 10]? =
      some (LabShape.reader (T.lo (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) ρ)) a)) := by
  set c := Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ [])))
  rw [show c + 10 = (c + 9) + 1 by omega, T.liftKinds_comp_getElem?_right ρ _ _ _ (by omega),
    show c + 9 - Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) = 8 + 1 by omega,
    T.liftKinds_tensor_getElem?_right ρ _ _ _ (by simp only [Expr.arity]; omega),
    show 8 - Expr.arity (Expr.id (S := S) (dualRev K.dual (a :: (X ++ [])))) = 6 + 1 by simp only [Expr.arity],
    T.liftKinds_comp_getElem?_right ρ _ _ _ (by simp only [Expr.arity]; omega),
    show 6 - Expr.arity (Expr.probeBelow (S := S) a X) = 1 + 1 by simp only [Expr.arity],
    T.liftKinds_tensor_getElem?_left ρ _ _ _ (by simp only [Expr.arity]; omega)]
  rfl

/-- **The coupon of the state** sits at its coordinate. -/
theorem coordCoupon_agState (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) :
    Expr.coordCoupon (K.agState a k w hw X)
      (Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 15 + Expr.arity (Bend.cupW K.dual K.cupE w)) =
      some k := by
  set c := Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ [])))
  set e := Expr.arity (Bend.cupW K.dual K.cupE w)
  rw [show c + 15 + e = (c + 14 + e) + 1 by omega, Expr.coordCoupon_comp_right _ _ _ (by omega),
    show c + 14 + e - Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) = (13 + e) + 1 by omega,
    Expr.coordCoupon_tensor_right _ _ _ (by simp only [Expr.arity]; omega),
    show 13 + e - Expr.arity (Expr.id (S := S) (dualRev K.dual (a :: (X ++ [])))) = (11 + e) + 1 by
      simp only [Expr.arity]; omega,
    Expr.coordCoupon_comp_right _ _ _ (by simp only [Expr.arity]; omega),
    show 11 + e - Expr.arity (Expr.probeBelow (S := S) a X) = (6 + e) + 1 by simp only [Expr.arity]; omega,
    Expr.coordCoupon_tensor_right _ _ _ (by simp only [Expr.arity]; omega),
    show 6 + e - Expr.arity (Expr.read (S := S) a) = (3 + e) + 1 by simp only [Expr.arity]; omega,
    Expr.coordCoupon_tensor_right _ _ _ (by simp only [Expr.arity]; omega),
    show 3 + e - Expr.arity (Expr.id (S := S) X) = e + 2 by simp only [Expr.arity]; omega,
    Expr.coordCoupon_bentE]

variable (Mr : LiftMirrors R T.dim S mat)

/-- **The test of the action graph** (Section 14): the kernel test of the state enclosed in the unselected loops of
a word. -/
abbrev agTestE (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n)) : Expr S [] [] :=
  K.loopU W (Mr.kernelE (K.agState a k w hw X) hP)

/-- **The mask of the test of the action graph**: the mirrors of its kernel test. -/
abbrev agTestMask (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n)) : ℕ → Bool :=
  loopM W (Mr.kernelE (K.agState a k w hw X) hP) (Mr.kernelMask (K.agState a k w hw X) hP)

omit K in
/-- The number of nodes of the kernel test of a state. -/
theorem arity_kernelE {w : List (Fin n)} (P : Expr S [] w) (hP : Mr.Good P) :
    Expr.arity (Mr.kernelE P hP) = Expr.arity P + Expr.arity (Mr.adjE P hP) + Expr.arity P +
      Expr.arity (Mr.adjE P hP) + 3 := by
  simp only [Expr.arity]
  omega

/-- **A coordinate of the first copy of a state** in its kernel test enclosed in the unselected loops of a word. -/
def kernCoord {w : List (Fin n)} (P : Expr S [] w) (hP : Mr.Good P) (W : List (Fin n)) (j : ℕ)
    (hj : j < Expr.arity P) : Fin (Expr.arity (K.loopU W (Mr.kernelE P hP))) :=
  ⟨posE W (j + 3), by
    rw [K.arity_loopU, arity_kernelE Mr P hP]
    unfold posE
    omega⟩

omit K in
/-- **The coordinates of the first copy are unmasked.** -/
theorem loopM_kernCoord {w : List (Fin n)} (P : Expr S [] w) (hP : Mr.Good P) (W : List (Fin n)) (j : ℕ)
    (hj : j < Expr.arity P) : loopM W (Mr.kernelE P hP) (Mr.kernelMask P hP) (posE W (j + 3)) = false := by
  have e1 : Expr.arity (Expr.comp P (Mr.adjE P hP)) = 1 + Expr.arity P + Expr.arity (Mr.adjE P hP) := rfl
  have e2 : Expr.arity (Expr.comp (Expr.comp P (Mr.adjE P hP)) P) =
      1 + Expr.arity (Expr.comp P (Mr.adjE P hP)) + Expr.arity P := rfl
  have hb1 : 6 * W.length ≤ posE W (j + 3) := by simp [posE]
  have hb2 : posE W (j + 3) < 6 * W.length + Expr.arity (Mr.kernelE P hP) := by
    rw [arity_kernelE Mr P hP]; simp only [posE]; omega
  have hs : posE W (j + 3) - 6 * W.length = j + 3 := by simp [posE]
  have h0 : ¬ (j + 3 = 0) := by omega
  have h1 : j + 3 < 1 + Expr.arity (Expr.comp (Expr.comp P (Mr.adjE P hP)) P) := by rw [e2, e1]; omega
  have h2 : ¬ (j + 3 - 1 = 0) := by omega
  have h3 : j + 3 - 1 < 1 + Expr.arity (Expr.comp P (Mr.adjE P hP)) := by rw [e1]; omega
  have h4 : ¬ (j + 3 - 1 - 1 = 0) := by omega
  have h5 : j + 3 - 1 - 1 < 1 + Expr.arity P := by omega
  simp only [loopM, hb1, hb2, and_self, ite_true, hs, LiftMirrors.kernelMask, Expr.maskComp, h0, h1, h2, h3, h4, h5,
    ite_false]

variable {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The code at a coordinate of the first copy** at the labels of the loops is the code of the state at the labels of
the first copy. -/
theorem codeTuple_kernCoord {w : List (Fin n)} (P : Expr S [] w) (hP : Mr.Good P) (W : List (Fin n)) (j : ℕ)
    (hj : j < Expr.arity P) (ℓ : Expr.Labels R.Perms readers (Mr.kernelE P hP)) :
    some (Expr.codeTuple code hr (K.loopU W (Mr.kernelE P hP)) (K.loopLU W ℓ) (K.kernCoord Mr P hP W j hj)) =
      (Expr.encode code hr P ℓ.2.1.2.1.2.1)[j]? := by
  have hj3 : j + 3 < Expr.arity (Mr.kernelE P hP) := by rw [arity_kernelE Mr P hP]; omega
  have h := K.codeTuple_loopU_posE code hr W _ ℓ ⟨j + 3, hj3⟩
  have e1 : (K.kernCoord Mr P hP W j hj) = ⟨posE W (⟨j + 3, hj3⟩ : Fin _), by
      rw [K.arity_loopU]; unfold posE; omega⟩ := rfl
  rw [e1, h]
  have hl : j + 3 < (Expr.encode code hr (Mr.kernelE P hP) ℓ).length := by
    rw [Expr.length_encode]; exact hj3
  simp only [Expr.codeTuple, List.get_eq_getElem]
  rw [← List.getElem?_eq_getElem hl, show j + 3 = (j + 2) + 1 by omega,
    Expr.encode_comp_getElem?_left code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    show j + 2 = (j + 1) + 1 by omega,
    Expr.encode_comp_getElem?_left code hr _ _ _ _ (by simp only [Expr.arity]; omega),
    Expr.encode_comp_getElem?_left code hr _ _ _ _ hj]

/-- **The kind at a coordinate of the first copy** is the kind of the state at the inner lift of the loops. -/
theorem liftKinds_kernCoord (ρ : H) {w : List (Fin n)} (P : Expr S [] w) (hP : Mr.Good P) (W : List (Fin n))
    (j : ℕ) (hj : j < Expr.arity P) :
    (T.liftKinds ρ (K.loopU W (Mr.kernelE P hP)))[posE W (j + 3)]? = (T.liftKinds (leftLift T.σ W ρ) P)[j]? := by
  rw [K.liftKinds_loopU]
  have hl : (List.replicate (6 * W.length) (LabShape.perm (n := R.letters))).length ≤ posE W (j + 3) := by
    simp [posE]
  rw [List.append_assoc, List.getElem?_append_right hl,
    show posE W (j + 3) - (List.replicate (6 * W.length) (LabShape.perm (n := R.letters))).length = j + 3 by
      simp [posE],
    List.getElem?_append_left (by rw [T.length_liftKinds, arity_kernelE Mr P hP]; omega),
    show j + 3 = (j + 2) + 1 by omega, T.liftKinds_comp_getElem?_left _ _ _ _ (by simp only [Expr.arity]; omega),
    show j + 2 = (j + 1) + 1 by omega, T.liftKinds_comp_getElem?_left _ _ _ _ (by simp only [Expr.arity]; omega),
    T.liftKinds_comp_getElem?_left _ _ _ _ hj]

end LoopCaps

/-! ## The labels of the nodes at a nonzero value -/

section NonzeroArms

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
  [Fintype V'] [DecidableEq V']

omit [Fintype V] [DecidableEq V] in
/-- A nonzero tensor rule has nonzero arms. -/
theorem tensorConjAt_ne_zero_arms (A' : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    (h : tensorConjAt A' PF PB Z X ≠ 0) : atUnit A' Z ≠ 0 ∧ atUnit A' X ≠ 0 := by
  rw [tensorConjAt_eq] at h
  refine ⟨fun h0 => h ?_, fun h0 => h ?_⟩
  · rw [h0, Matrix.zero_mul]
    have e : onFirst (0 : Matrix (Λ × V) (Y × Λ) 𝕜) V' = 0 := by
      ext p q
      simp [onFirst]
    rw [e, Matrix.zero_mul, Matrix.zero_mul]
  · have e : onSecond Y (0 : Matrix (Λ × V') (Λ × Y') 𝕜) = 0 := by
      ext p q
      simp [onSecond]
    rw [h0, e, Matrix.mul_zero, Matrix.zero_mul]

end NonzeroArms

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **A nonzero tensor product has its consistent label and nonzero arms.** -/
theorem unitL_tensor_ne_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (k : R.Perms) (ℓf : Expr.Labels R.Perms readers f)
    (ℓg : Expr.Labels R.Perms readers g)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) (k, ℓf, ℓg) ≠ 0) :
    k = Expr.top f ℓf * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top g ℓg) ∧
      T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓf ≠ 0 ∧
        T.unitL laws mat A readers hreaders ρ g ℓg ≠ 0 := by
  rw [T.unitL_tensor_ite hA hT ρ f g k ℓf ℓg] at h
  split_ifs at h with hk
  · refine ⟨hk.symm, ?_⟩
    have h' : tensorConjAt (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
          readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓf)
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
          readers (T.liftedReader readers hreaders) ρ g ℓg) ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      ext p q
      simp
    exact tensorConjAt_ne_zero_arms _ _ _ _ _ h'
  · exact absurd rfl h

/-- **A nonzero composite has its consistent label and a nonzero product of its values.** -/
theorem unitL_comp_ne_zero (hA : TwistLaws R A act) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (k : R.Perms) (ℓf : Expr.Labels R.Perms readers f) (ℓg : Expr.Labels R.Perms readers g)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.comp f g) (k, ℓf, ℓg) ≠ 0) :
    k = Expr.top g ℓg * act (nodeTwist T.σ v w ρ) (Expr.top f ℓf) ∧
      T.unitL laws mat A readers hreaders ρ g ℓg * T.unitL laws mat A readers hreaders ρ f ℓf ≠ 0 := by
  rw [T.unitL_comp_ite hA ρ f g k ℓf ℓg] at h
  split_ifs at h with hk
  · exact ⟨hk.symm, h⟩
  · exact absurd rfl h

/-- A nonzero reader carries the list `1`. -/
theorem label_of_unitL_read_ne_zero (hA : TwistLaws R A act) (ρ : H) (a : Fin n)
    (ℓ : R.Perms × Fin (readers a)) (h : T.unitL laws mat A readers hreaders ρ (Expr.read (S := S) a) ℓ ≠ 0) :
    ℓ.1 = 1 := by
  rw [T.unitL_read_ite hA ρ a ℓ] at h
  split_ifs at h with h1
  · exact h1.symm
  · exact absurd rfl h

/-- A nonzero identity carries the list `1`. -/
theorem label_of_unitL_id_ne_zero (hA : TwistLaws R A act) (ρ : H) (w : List (Fin n)) (g : R.Perms)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.id (S := S) w) g ≠ 0) : g = 1 := by
  rw [T.unitL_id_ite hA ρ w g] at h
  split_ifs at h with h1
  · exact h1.symm
  · exact absurd rfl h

/-- **The identity of a word beside a map with a nonzero right column** has a nonzero right column at the same block
(the tensor rule at two lifts, the reference passed through the word), when the letters have positive dimensions. -/
theorem unitL_tensor_id_rightCol (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hdim : ∀ a, 0 < T.dim a)
    (M : MoritaLines R laws) (ρ : H) (u : List (Fin n)) {u' v' : List (Fin n)} (g : Expr S u' v')
    (ℓg : Expr.Labels R.Perms readers g) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ g ℓg *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ)) (M.blockUnit c) ≠
        0) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id u) g) (Expr.top g ℓg, (1 : R.Perms), ℓg) *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) (u ++ u') (leftLift T.σ (u ++ u') ρ))
        (M.blockUnit c) ≠ 0 := by
  have hk : Expr.top (Expr.id (S := S) u) (readers := readers) (1 : R.Perms) *
      act (nodeTwist T.σ u u (leftLift T.σ v' ρ)) (Expr.top g ℓg) = Expr.top g ℓg := by
    rw [show Expr.top (Expr.id (S := S) u) (readers := readers) (1 : R.Perms) = 1 from rfl, nodeTwist_self,
      RecordDatum.one_act laws hA, one_mul]
  have hid : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ)
        (Expr.id (S := S) u) (1 : R.Perms)) = 1 := by
    have h' := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      (leftLift T.σ v' ρ) u (1 : R.Perms)
    rw [ite_eq_left rfl] at h'
    exact h'
  rw [T.unitL_tensor_ite hA hT ρ (Expr.id u) g _ (1 : R.Perms) ℓg, ite_eq_left hk,
    T.passRightAct_wordPassageAt_append u u' (leftLift T.σ (u ++ u') ρ) (M.blockUnit c),
    wordPerm_mul_leftLift_append, Matrix.submatrix_mul_equiv, tensorConjAt_mul_rightAct, hid, Matrix.one_mul,
    show onFirst (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ))).cinv
      (WordIdx T.dim v') = passFirstInv (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
        (WordIdx T.dim v') from rfl]
  have := nonempty_wordIdx_of_pos hdim u
  exact submatrix_equiv_ne_zero (passFirstInv_onSecond_passFirst_ne_zero _ _ _ h) _ _

/-- **A reader beside a map with a nonzero right column** has a nonzero right column at the same block (Section 14),
when the reader is a line at every right block of its typed letter at its lift. -/
theorem unitL_tensor_read_rightCol (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws)
    (ρ : H) (a : Fin n) {u' v' : List (Fin n)} (G : Expr S u' v') (ℓG : Expr.Labels R.Perms readers G)
    (j : Fin (readers a))
    (hTot : ∀ b, ∃ b', 0 < M.mult (T.lo (leftLift T.σ [a] (leftLift T.σ v' ρ)) a)
      (Fin.cast (hreaders (leftLift T.σ [a] (leftLift T.σ v' ρ)) a).symm j) b' b) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ G ℓG *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ)) (M.blockUnit c) ≠
        0) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.read a) G) (Expr.top G ℓG, ((1 : R.Perms), j), ℓG) *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) ([a] ++ u') (leftLift T.σ ([a] ++ u') ρ))
        (M.blockUnit c) ≠ 0 := by
  have hk : Expr.top (Expr.read (S := S) a) (readers := readers) ((1 : R.Perms), j) *
      act (nodeTwist T.σ [a] [a] (leftLift T.σ v' ρ)) (Expr.top G ℓG) = Expr.top G ℓG := by
    rw [show Expr.top (Expr.read (S := S) a) (readers := readers) ((1 : R.Perms), j) = 1 from rfl, nodeTwist_self,
      RecordDatum.one_act laws hA, one_mul]
  have hread : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ)
        (Expr.read (S := S) a) ((1 : R.Perms), j)) =
      T.liftedReader readers hreaders (leftLift T.σ [a] (leftLift T.σ v' ρ)) a j := by
    have h' := T.unitL_read_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      (leftLift T.σ v' ρ) a ((1 : R.Perms), j)
    rw [ite_eq_left rfl] at h'
    exact h'
  rw [T.unitL_tensor_ite hA hT ρ (Expr.read a) G _ ((1 : R.Perms), j) ℓG, ite_eq_left hk,
    T.passRightAct_wordPassageAt_append [a] u' (leftLift T.σ ([a] ++ u') ρ) (M.blockUnit c),
    wordPerm_mul_leftLift_append, Matrix.submatrix_mul_equiv, tensorConjAt_mul_rightAct, hread]
  refine submatrix_equiv_ne_zero (mul_passFirst_ne_zero _ ?_) _ _
  -- the stored list of the map beside the reader is invertible
  have hφ : R.TwistedBy laws (R.slotAction (Expr.top G ℓG) * A (nodeTwist T.σ u' v' ρ) * 1)
      (T.unitL laws mat A readers hreaders ρ G ℓG *
        passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ))
          (M.blockUnit c)) := by
    have h2 := R.twisted_passRightAct laws (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ))
      (passLeft_wordPassageAt T.σ (R.regAlgebra laws) (T.passage laws) (T.passLeft_passage laws) u' _)
      (M.blockUnit c)
    rw [RecordDatum.twisted_iff_twistedBy, laws.slotAction_one] at h2
    exact (T.unitL_twistedBy hA ρ G ℓG).mul h2
  have hψ : R.slotAction (Expr.top G ℓG) * A (nodeTwist T.σ u' v' ρ) * 1 *
      (R.adj (A (nodeTwist T.σ u' v' ρ)) * R.slotAction (Expr.top G ℓG)⁻¹) = 1 := by
    rw [Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (A _), hA.mul_adj, Matrix.one_mul,
      ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one]
  exact M.onFirst_reader_onSecond_ne_zero
    (wordPassageAt T.σ (T.passage laws) [a] (leftLift T.σ [a] (leftLift T.σ v' ρ)))
    (T.liftedReader readers hreaders (leftLift T.σ [a] (leftLift T.σ v' ρ)) a j)
    (T.rightLin_liftedReader laws readers hreaders _ a j)
    (fun b => T.liftedReader_mul_passRightAct_ne_zero M readers hreaders _ a j b (hTot b)) _ h hφ hψ

end LiftedLetters

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **At a nonzero value the bent coupon carries the list of its coupon at its root.** -/
theorem top_bentE_of_ne_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (ℓ : Expr.Labels R.Perms readers (Expr.bentE K.dual K.cupE k w hw))
    (h : T.unitL laws mat A readers hreaders ρ (Expr.bentE K.dual K.cupE k w hw) ℓ ≠ 0) :
    Expr.top (Expr.bentE K.dual K.cupE k w hw) ℓ = Expr.top (Expr.couponCast k hw.symm rfl) ℓ.2.2.2.1 := by
  have h' : T.unitL laws mat A readers hreaders ρ (Expr.comp (Bend.cupW K.dual K.cupE w)
      (Expr.tensor (Expr.couponCast k hw.symm rfl) (Expr.id w))) (ℓ.1, ℓ.2.1, ℓ.2.2) ≠ 0 := h
  obtain ⟨hkb, hprod⟩ := T.unitL_comp_ne_zero hA ρ _ _ ℓ.1 ℓ.2.1 ℓ.2.2 h'
  have hν : T.unitL laws mat A readers hreaders ρ (Bend.cupW K.dual K.cupE w) ℓ.2.1 ≠ 0 := fun h0 => hprod (by
    rw [h0, Matrix.mul_zero])
  have hten : T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.couponCast k hw.symm rfl) (Expr.id w))
      ℓ.2.2 ≠ 0 := fun h0 => hprod (by rw [h0, Matrix.zero_mul])
  have hones : Expr.IsOnes (Bend.cupW K.dual K.cupE w) ℓ.2.1 := by
    by_contra hn
    apply hν
    rw [T.unitL_natural hA hT _ (Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE w)
      (Expr.untwisted_cupW T.σ K.dual K.cupE K.untwisted_cupE w) ρ ℓ.2.1, ite_eq_right hn]
  obtain ⟨hkt, -, hid⟩ := T.unitL_tensor_ne_zero hA hT ρ _ _ ℓ.2.2.1 ℓ.2.2.2.1 ℓ.2.2.2.2 hten
  have hkw := T.label_of_unitL_id_ne_zero hA ρ w ℓ.2.2.2.2 hid
  have htop : Expr.top (Bend.cupW K.dual K.cupE w) ℓ.2.1 = 1 := Expr.top_of_isOnes _ _ hones
  show ℓ.1 = _
  rw [hkb, htop, RecordDatum.act_one_right laws hA, mul_one]
  show ℓ.2.2.1 = _
  rw [hkt, hkw, show Expr.top (Expr.id (S := S) w) (readers := readers) (1 : R.Perms) = 1 from rfl,
    RecordDatum.act_one_right laws hA, mul_one]

/-- **The descent in the state of the action graph** (Section 14, the path argument and the comparison read
by a probe): at labels with a
nonzero right column at a block `c`, the coupon has a nonzero column at `c` at the lift `leftLift w ρ` with its list
`g`, and the slot `j` of the reader beside the coupon is the slot `g(i)` moved from the slot `i` of the reader below. -/
theorem agState_descent (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (M : MoritaLines R laws) (ρ : H) (a : Fin n) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (X : List (Fin n))
    (μ : Expr.Labels R.Perms readers (K.agState a k w hw X)) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ (K.agState a k w hw X) μ *
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) ≠ 0) :
    twColumnNonzero R laws T mat A readers (T.liftedReader readers hreaders) M k (leftLift T.σ w ρ)
        (Expr.top (Expr.couponCast k hw.symm rfl) μ.2.2.2.2.2.2.2.2.2.2.2.2.2.1) c ∧
      μ.2.2.2.2.2.2.2.1.2 = T.moveReader hreaders (Expr.top (Expr.couponCast k hw.symm rfl)
        μ.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) ρ)) a
        μ.2.2.2.2.2.1.2.1.2 := by
  have h1 := (LiftedLetters.comp_rightCol hA ρ (Bend.cupW K.dual K.cupE (a :: (X ++ []))) _ μ c h).2
  have h2 := (LiftedLetters.tensor_rightCol hA hT ρ (Expr.id (dualRev K.dual (a :: (X ++ [])))) _ μ.2.2 c h1).1
  have h3 := LiftedLetters.comp_rightCol hA ρ (Expr.probeBelow a X) (K.agNode a k w hw X) μ.2.2.2.2 c h2
  have h4 := LiftedLetters.tensor_rightCol hA hT ρ (Expr.read a) (K.agArm k w hw X) μ.2.2.2.2.2.2 c h3.2
  have h5 := LiftedLetters.tensor_rightCol hA hT ρ (Expr.id X) (Expr.bentE K.dual K.cupE k w hw)
    μ.2.2.2.2.2.2.2.2 c h4.1
  have h5' : T.unitL laws mat A readers hreaders ρ (Expr.bentE K.dual K.cupE k w hw) μ.2.2.2.2.2.2.2.2.2.2 *
      (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) ≠
        0 := by
    rw [← T.passRightAct_trivial_blockUnit M c]
    exact h5.1
  refine ⟨T.twColumnNonzero_of_bentE K.dual K.cupE hA hT K.forcedBy_cupE K.untwisted_cupE M
    (T.liftedReader readers hreaders) k w hw ρ μ.2.2.2.2.2.2.2.2.2.2 c h5', ?_⟩
  -- the values of the nodes at the labels
  have hnz : ∀ {α β γ : Type} [Fintype β] {X : Matrix α β L.K} {Y : Matrix β γ L.K}, X * Y ≠ 0 → X ≠ 0 :=
    fun h' h0 => h' (by rw [h0, Matrix.zero_mul])
  obtain ⟨-, hprod⟩ := T.unitL_comp_ne_zero hA ρ _ _ μ.2.2.2.2.1 μ.2.2.2.2.2.1 μ.2.2.2.2.2.2 (hnz h2)
  -- the labels of the reader below
  have hB := LiftedLetters.tensor_rightCol hA hT ρ (Expr.read a) (Expr.id (X ++ [])) μ.2.2.2.2.2.1 c h3.1
  have hkid := T.label_of_unitL_id_ne_zero hA ρ (X ++ []) _ (hnz hB.1)
  obtain ⟨dB, hdB, -⟩ := hB.2
  have hkr := T.label_of_unitL_read_ne_zero hA _ a _ (hnz hdB)
  obtain ⟨hkB, -, -⟩ := T.unitL_tensor_ne_zero hA hT ρ (Expr.read a) (Expr.id (X ++ [])) μ.2.2.2.2.2.1.1
    μ.2.2.2.2.2.1.2.1 μ.2.2.2.2.2.1.2.2 (hnz h3.1)
  have hlB : μ.2.2.2.2.2.1 = ((1 : R.Perms), ((1 : R.Perms), μ.2.2.2.2.2.1.2.1.2), (1 : R.Perms)) := by
    have e1 : μ.2.2.2.2.2.1.1 = 1 := by
      rw [hkB, show Expr.top (Expr.read (S := S) a) μ.2.2.2.2.2.1.2.1 = μ.2.2.2.2.2.1.2.1.1 from rfl, hkr,
        show Expr.top (Expr.id (S := S) (X ++ [])) (readers := readers) μ.2.2.2.2.2.1.2.2 = μ.2.2.2.2.2.1.2.2 from rfl,
        hkid, RecordDatum.act_one_right laws hA, mul_one]
    exact Prod.ext e1 (Prod.ext (Prod.ext hkr rfl) hkid)
  -- the label of the reader beside the coupon
  obtain ⟨dN, hdN, -⟩ := h4.2
  have hkr' := T.label_of_unitL_read_ne_zero hA _ a _ (hnz hdN)
  have hlN : μ.2.2.2.2.2.2 = (μ.2.2.2.2.2.2.1, ((1 : R.Perms), μ.2.2.2.2.2.2.2.1.2), μ.2.2.2.2.2.2.2.2) :=
    Prod.ext rfl (Prod.ext (Prod.ext hkr' rfl) rfl)
  -- the top list of the arm is the list of the coupon
  obtain ⟨hkA, hidX, hbent⟩ := T.unitL_tensor_ne_zero hA hT ρ (Expr.id X) (Expr.bentE K.dual K.cupE k w hw)
    μ.2.2.2.2.2.2.2.2.1 μ.2.2.2.2.2.2.2.2.2.1 μ.2.2.2.2.2.2.2.2.2.2 (hnz h4.1)
  have hkx := T.label_of_unitL_id_ne_zero hA _ X _ hidX
  have htopA : Expr.top (K.agArm k w hw X) μ.2.2.2.2.2.2.2.2 =
      Expr.top (Expr.couponCast k hw.symm rfl) μ.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
    show μ.2.2.2.2.2.2.2.2.1 = _
    rw [hkA, show Expr.top (Expr.id (S := S) X) (readers := readers) μ.2.2.2.2.2.2.2.2.2.1 =
        μ.2.2.2.2.2.2.2.2.2.1 from rfl, hkx, nodeTwist_self, RecordDatum.one_act laws hA, one_mul,
      K.top_bentE_of_ne_zero hA hT ρ k w hw _ hbent]
  -- the forcing
  have hpm := T.unitL_probe_mul (mat := mat) hA hT hR ρ a (K.agArm k w hw X) μ.2.2.2.2.2.2.1 μ.2.2.2.2.2.2.2.1.2
    μ.2.2.2.2.2.1.2.1.2 μ.2.2.2.2.2.2.2.2
  rw [hlN, hlB] at hprod
  rw [hpm, htopA] at hprod
  by_contra hj
  rw [ite_eq_right hj] at hprod
  exact hprod rfl

/-! ## The column of the state at a block of a nonzero column of the coupon -/

/-- **The left bend keeps a right column** (Section 14): the nested genuine cups of a word `Z` on the left,
then the identity of their left half beside a map `G` on `Z` with a nonzero right column at a block, have a nonzero
right column at that block. -/
theorem unitL_cupBend_rightCol (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws)
    (ρ : H) (Z : List (Fin n)) {v' : List (Fin n)} (G : Expr S Z v') (ℓG : Expr.Labels R.Perms readers G)
    (νZ : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE Z)) (hνZ : Expr.IsOnes _ νZ) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ G ℓG *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ)) (M.blockUnit c) ≠
        0) :
    T.unitL laws mat A readers hreaders ρ
        (Expr.comp (Bend.cupW K.dual K.cupE Z) (Expr.tensor (Expr.id (dualRev K.dual Z)) G))
        (Expr.top G ℓG, νZ, (Expr.top G ℓG, (1 : R.Perms), ℓG)) *
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) ≠ 0 := by
  -- the labels are consistent
  have hk : Expr.top (Expr.tensor (Expr.id (S := S) (dualRev K.dual Z)) G) (Expr.top G ℓG, (1 : R.Perms), ℓG) *
      act (nodeTwist T.σ (dualRev K.dual Z ++ Z) (dualRev K.dual Z ++ v') ρ)
        (Expr.top (Bend.cupW K.dual K.cupE Z) νZ) = Expr.top G ℓG := by
    rw [Expr.top_of_isOnes _ νZ hνZ, RecordDatum.act_one_right laws hA, mul_one]
    rfl
  rw [T.unitL_comp_ite hA ρ (Bend.cupW K.dual K.cupE Z) (Expr.tensor (Expr.id (dualRev K.dual Z)) G) _ νZ _,
    ite_eq_left hk]
  -- the cups are right-linear and natural
  have hcup_r := T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ
    (Bend.cupW K.dual K.cupE Z) νZ (M.blockUnit c)
  have hcupV : T.unitL laws mat A readers hreaders ρ (Bend.cupW K.dual K.cupE Z) νZ =
      conjugate (RefPassage.trivial R.Reg L.K)
        (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z ++ Z) (leftLift T.σ (dualRev K.dual Z ++ Z) ρ))
        (Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z)) := by
    rw [T.unitL_natural hA hT _ (Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE Z)
      (Expr.untwisted_cupW T.σ K.dual K.cupE K.untwisted_cupE Z) ρ νZ, ite_eq_left hνZ,
      T.conjugate_cupW hA hT readers hreaders K.dual K.cupE K.forcedBy_cupE K.untwisted_cupE Z ρ]
  rw [Matrix.mul_assoc, show passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) =
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ)) (M.blockUnit c)
        from rfl, hcup_r, ← Matrix.mul_assoc, hcupV]
  -- the identity of the left half beside `G`
  have hkT : Expr.top (Expr.id (S := S) (dualRev K.dual Z)) (readers := readers) (1 : R.Perms) *
      act (nodeTwist T.σ (dualRev K.dual Z) (dualRev K.dual Z) (leftLift T.σ v' ρ)) (Expr.top G ℓG) =
        Expr.top G ℓG := by
    rw [show Expr.top (Expr.id (S := S) (dualRev K.dual Z)) (readers := readers) (1 : R.Perms) = 1 from rfl,
      nodeTwist_self, RecordDatum.one_act laws hA, one_mul]
  have hid : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ)
        (Expr.id (S := S) (dualRev K.dual Z)) (1 : R.Perms)) = 1 := by
    have h' := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
      (leftLift T.σ v' ρ) (dualRev K.dual Z) (1 : R.Perms)
    rw [ite_eq_left rfl] at h'
    exact h'
  rw [T.unitL_tensor_ite hA hT ρ (Expr.id (dualRev K.dual Z)) G _ (1 : R.Perms) ℓG, ite_eq_left hkT,
    T.passRightAct_wordPassageAt_append (dualRev K.dual Z) Z (leftLift T.σ (dualRev K.dual Z ++ Z) ρ)
      (M.blockUnit c), wordPerm_mul_leftLift_append, Matrix.submatrix_mul_equiv, tensorConjAt_mul_rightAct, hid,
    Matrix.one_mul]
  -- the cups through the inverse passage of the word they create
  have hcinv : (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z ++ Z)
      (leftLift T.σ (dualRev K.dual Z ++ Z) ρ)).cinv =
      ((wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z) (leftLift T.σ (dualRev K.dual Z ++ Z) ρ)).cable
        (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ))).cinv.submatrix
        ⇑(Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev K.dual Z) Z))
        ⇑(Equiv.prodCongr (appendEquiv T.dim (dualRev K.dual Z) Z) (Equiv.refl R.Reg)) := by
    rw [T.wordPassageAt_append_reindex laws (dualRev K.dual Z) Z, wordPerm_mul_leftLift_append]
    rfl
  have hcv : Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K) =
      (((Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z)).submatrix (appendEquiv T.dim (dualRev K.dual Z) Z).symm
        id) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)).submatrix
        ⇑(Equiv.prodCongr (appendEquiv T.dim (dualRev K.dual Z) Z) (Equiv.refl R.Reg)) id := by
    ext ⟨x, r⟩ ⟨u, s⟩
    simp [Matrix.kroneckerMap_apply]
  unfold conjugate
  rw [hcinv, hcv, ← Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hL := leftBend_ne_zero
    (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z) (leftLift T.σ (dualRev K.dual Z ++ Z) ρ))
    (wordPassageAt T.σ (T.passage laws) (dualRev K.dual Z) (leftLift T.σ (dualRev K.dual Z) (leftLift T.σ v' ρ)))
    (wordPassageAt T.σ (T.passage laws) Z (leftLift T.σ Z ρ)) _ h
    ((Expr.value T.dim mat (Bend.cupW K.dual K.cupE Z)).submatrix (appendEquiv T.dim (dualRev K.dual Z) Z).symm id)
    (dualRevIdx T.dim K.dual K.dim_dual Z) (revIdx_bijective T.dim K.dual K.dim_dual Z).1
    (fun y y' => Bend.value_cupW K.dual K.dim_dual mat K.cupE K.value_cupE Z y y')
  refine mul_passage_ne_zero _ (submatrix_equiv_ne_zero ?_ _ (Equiv.refl _))
  rw [← Matrix.mul_assoc]
  exact hL

/-- **The bent coupon at its bent labels has a nonzero right column at a block of a nonzero column of the coupon.** -/
theorem bentE_rightCol_of_col (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws)
    (ρ : H) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE w)) (hν : Expr.IsOnes _ ν) (g : R.Perms)
    (c : Fin M.blocks)
    (h : twColumnNonzero R laws T mat A readers (T.liftedReader readers hreaders) M k (leftLift T.σ w ρ) g c) :
    T.unitL laws mat A readers hreaders ρ (Expr.bentE K.dual K.cupE k w hw) (Expr.bentLabels K.dual K.cupE k w hw ν g) *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ)) (M.blockUnit c) ≠
        0 := by
  have h1 := (T.bentE_col_iff (hreaders := hreaders) K.dual K.cupE hA hT K.forcedBy_cupE K.untwisted_cupE
    K.dim_dual K.value_cupE M (T.liftedReader readers hreaders) k w hw ρ ν hν g c).mpr h
  rw [T.twColMat_eq_kron M c] at h1
  intro h0
  apply h1
  have e1 : passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) [] (leftLift T.σ [] ρ))
      (M.blockUnit c) = leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ
        (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K) := T.passRightAct_trivial_blockUnit M c
  have e2 : R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) =
      leftMulR (R.regAlgebra laws) (M.blockUnit c) * R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) := by
    rw [← R.leftMulR_eq laws (M.unit c _ _), ← R.leftMulR_prod laws, M.blockUnit_prod_unit, ite_eq_left rfl]
  have e3 : (leftMulR (R.regAlgebra laws) (M.blockUnit c) * R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩))
      ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K) =
      (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) *
        (R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [e1] at h0
  rw [e2, e3, ← Matrix.mul_assoc, h0, Matrix.zero_mul]

/-- **The labels of the state of the action graph**: the list `g` at the coupon and at every node above it, the slot `i`
of the reader below and the slot `j` of the reader beside the coupon, the list `1` elsewhere. -/
def agLabels (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (νZ : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE (a :: (X ++ []))))
    (νw : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE w)) (g : R.Perms) (i j : Fin (readers a)) :
    Expr.Labels R.Perms readers (K.agState a k w hw X) :=
  (g, νZ, (g, (1 : R.Perms), (g, ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms)),
    (g, ((1 : R.Perms), j), (g, (1 : R.Perms), Expr.bentLabels K.dual K.cupE k w hw νw g)))))

/-- **The column of the state of the action graph** (Section 14): at the labels with the list `g`, the slot
`i` below and its image `j = g(i)` beside the coupon, the state has a nonzero right column at every block where the
coupon has a nonzero column at the lift `leftLift w ρ` with the list `g`, when the reader of the probe is a line at
every right block. -/
theorem agState_rightCol (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hdim : ∀ a, 0 < T.dim a) (M : MoritaLines R laws) (ρ : H)
    (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (X : List (Fin n))
    (νZ : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE (a :: (X ++ [])))) (hνZ : Expr.IsOnes _ νZ)
    (νw : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE w)) (hνw : Expr.IsOnes _ νw) (g : R.Perms)
    (i j : Fin (readers a))
    (hj : j = T.moveReader hreaders g (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) ρ)) a i)
    (hTot : ∀ b, ∃ b', 0 < M.mult (T.lo (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) ρ)) a)
      (Fin.cast (hreaders (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) ρ)) a).symm j) b' b)
    (c : Fin M.blocks)
    (hcol : twColumnNonzero R laws T mat A readers (T.liftedReader readers hreaders) M k (leftLift T.σ w ρ) g c) :
    T.unitL laws mat A readers hreaders ρ (K.agState a k w hw X) (K.agLabels a k w hw X νZ νw g i j) *
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) ≠ 0 := by
  have hB := K.bentE_rightCol_of_col hA hT M ρ k w hw νw hνw g c hcol
  have hArm := T.unitL_tensor_id_rightCol hA hT hdim M ρ X (Expr.bentE K.dual K.cupE k w hw)
    (Expr.bentLabels K.dual K.cupE k w hw νw g) c hB
  have hNode := T.unitL_tensor_read_rightCol hA hT M ρ a (K.agArm k w hw X)
    (g, (1 : R.Perms), Expr.bentLabels K.dual K.cupE k w hw νw g) j hTot c hArm
  have hkc : Expr.top (K.agNode a k w hw X) (g, ((1 : R.Perms), j), (g, (1 : R.Perms),
      Expr.bentLabels K.dual K.cupE k w hw νw g)) *
      act (nodeTwist T.σ ([a] ++ (X ++ [])) ([a] ++ (X ++ (S.output k ++ w))) ρ)
        (Expr.top (Expr.probeBelow (S := S) a X) (readers := readers)
          ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms))) = g := by
    rw [show Expr.top (Expr.probeBelow (S := S) a X) (readers := readers)
      ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms)) = 1 from rfl, RecordDatum.act_one_right laws hA, mul_one]
    rfl
  have hcomp : T.unitL laws mat A readers hreaders ρ (Expr.comp (Expr.probeBelow a X) (K.agNode a k w hw X))
      (g, ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms)),
        (g, ((1 : R.Perms), j), (g, (1 : R.Perms), Expr.bentLabels K.dual K.cupE k w hw νw g))) =
      T.unitL laws mat A readers hreaders ρ (K.agNode a k w hw X)
        (g, ((1 : R.Perms), j), (g, (1 : R.Perms), Expr.bentLabels K.dual K.cupE k w hw νw g)) := by
    rw [T.unitL_comp_ite hA ρ (Expr.probeBelow a X) (K.agNode a k w hw X) g _ _, ite_eq_left hkc,
      T.unitL_probe_mul (mat := mat) hA hT hR ρ a (K.agArm k w hw X) g j i
        (g, (1 : R.Perms), Expr.bentLabels K.dual K.cupE k w hw νw g),
      ite_eq_left (show j = T.moveReader hreaders (Expr.top (K.agArm k w hw X)
        (g, (1 : R.Perms), Expr.bentLabels K.dual K.cupE k w hw νw g))
          (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) ρ)) a i from hj)]
  have hR' : T.unitL laws mat A readers hreaders ρ (Expr.comp (Expr.probeBelow a X) (K.agNode a k w hw X))
      (g, ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms)),
        (g, ((1 : R.Perms), j), (g, (1 : R.Perms), Expr.bentLabels K.dual K.cupE k w hw νw g))) *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) ([a] ++ (X ++ []))
        (leftLift T.σ ([a] ++ (X ++ [])) ρ)) (M.blockUnit c) ≠ 0 := by
    rw [hcomp]
    exact hNode
  exact K.unitL_cupBend_rightCol hA hT M ρ (a :: (X ++ [])) (Expr.comp (Expr.probeBelow a X) (K.agNode a k w hw X))
    (g, ((1 : R.Perms), ((1 : R.Perms), i), (1 : R.Perms)),
      (g, ((1 : R.Perms), j), (g, (1 : R.Perms), Expr.bentLabels K.dual K.cupE k w hw νw g))) νZ hνZ c hR'

end LoopCaps

/-! ## The support of the test of the action graph: the lists and the graph -/

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)
  {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- The coordinate of the slot of the reader below in the test of the action graph. -/
def agCoordR₁ (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n)) :
    Fin (Expr.arity (K.agTestE Mr a k w hw X hP W)) :=
  K.kernCoord Mr (K.agState a k w hw X) hP W (Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 6)
    (by rw [K.arity_agState]; omega)

/-- The coordinate of the slot of the reader beside the coupon in the test of the action graph. -/
def agCoordR₂ (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n)) :
    Fin (Expr.arity (K.agTestE Mr a k w hw X hP W)) :=
  K.kernCoord Mr (K.agState a k w hw X) hP W (Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 10)
    (by rw [K.arity_agState]; omega)

/-- The coordinate of the coupon in the test of the action graph. -/
def agCoordK (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n)) :
    Fin (Expr.arity (K.agTestE Mr a k w hw X hP W)) :=
  K.kernCoord Mr (K.agState a k w hw X) hP W
    (Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 15 + Expr.arity (Bend.cupW K.dual K.cupE w))
    (by rw [K.arity_agState]; omega)

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- The code tuple of the kernel of the action-graph state at the first reader coordinate. -/
theorem codeTuple_agCoordR₁ (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (Mr.kernelE (K.agState a k w hw X) hP)) :
    Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) (K.loopLU W ℓ) (K.agCoordR₁ Mr a k w hw X hP W) =
      Expr.readerLetter hr ℓ.2.1.2.1.2.1.2.2.2.2.2.1.2.1.2 := by
  have h := K.codeTuple_kernCoord Mr code hr (K.agState a k w hw X) hP W _
    (by rw [K.arity_agState]; omega : Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 6 < _) ℓ
  rw [K.encode_agState_read₁ code hr] at h
  exact Option.some.inj h

/-- The code tuple of the kernel of the action-graph state at the second reader coordinate. -/
theorem codeTuple_agCoordR₂ (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (Mr.kernelE (K.agState a k w hw X) hP)) :
    Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) (K.loopLU W ℓ) (K.agCoordR₂ Mr a k w hw X hP W) =
      Expr.readerLetter hr ℓ.2.1.2.1.2.1.2.2.2.2.2.2.2.1.2 := by
  have h := K.codeTuple_kernCoord Mr code hr (K.agState a k w hw X) hP W _
    (by rw [K.arity_agState]; omega : Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 10 < _) ℓ
  rw [K.encode_agState_read₂ code hr] at h
  exact Option.some.inj h

/-- The code tuple of the kernel of the action-graph state at the kernel coordinate. -/
theorem codeTuple_agCoordK (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (Mr.kernelE (K.agState a k w hw X) hP)) :
    Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) (K.loopLU W ℓ) (K.agCoordK Mr a k w hw X hP W) =
      code (Expr.top (Expr.couponCast k hw.symm rfl) ℓ.2.1.2.1.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1) := by
  have h := K.codeTuple_kernCoord Mr code hr (K.agState a k w hw X) hP W _
    (by rw [K.arity_agState]; omega : Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 15 +
      Expr.arity (Bend.cupW K.dual K.cupE w) < _) ℓ
  rw [K.encode_agState_coupon code hr] at h
  exact Option.some.inj h

variable (M : MoritaLines R laws)

/-- **The lists and the slots of the readers at the nonzero records of the test of the action graph** (Section 14:
for the graph one further comparison is inserted on that segment, and its two variables are retained): the list of the
coupon is permitted at `β`, and the slot `j` of the reader beside the coupon is the slot `g(i)` moved from the slot `i`
of the reader below, on the sort of the typed letter of the probe at its left lift on the output side. -/
theorem mem_actionGraph_of_agTest (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (a : Fin n) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev K.dual w = S.input k) (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X))
    (β : T.ExtClass M) (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (ℓ : Expr.Labels R.Perms readers (K.agTestE Mr a k w hw X hP W))
    (hF : twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.agTestE Mr a k w hw X hP W)
      (Expr.twInvAt T.σ act 1 (K.agTestE Mr a k w hw X hP W) (K.agTestMask Mr a k w hw X hP W) ℓ) ≠ 0)
    (g : R.Perms) (i j : Fin (readers a))
    (hg : Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordK Mr a k w hw X hP W) = code g)
    (hi : (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₁ Mr a k w hw X hP W)).val = i.val)
    (hj : (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₂ Mr a k w hw X hP W)).val = j.val) :
    g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k β ∧
      j = T.moveReader hreaders g (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) (leftLift T.σ W 1))) a
        i := by
  have hmask : ∀ j₀ (hj₀ : j₀ < Expr.arity (K.agState a k w hw X)),
      K.agTestMask Mr a k w hw X hP W (K.kernCoord Mr (K.agState a k w hw X) hP W j₀ hj₀) = false :=
    fun j₀ hj₀ => loopM_kernCoord Mr _ hP W j₀ hj₀
  have mK : K.agTestMask Mr a k w hw X hP W (K.agCoordK Mr a k w hw X hP W) = false := hmask _ _
  have mR₁ : K.agTestMask Mr a k w hw X hP W (K.agCoordR₁ Mr a k w hw X hP W) = false := hmask _ _
  have mR₂ : K.agTestMask Mr a k w hw X hP W (K.agCoordR₂ Mr a k w hw X hP W) = false := hmask _ _
  have hg' := hg
  have hi' := hi
  have hj' := hj
  rw [← Expr.codeTuple_twInvAt code hr T.σ act 1 _ _ ℓ _ mK] at hg'
  rw [← Expr.codeTuple_twInvAt code hr T.σ act 1 _ _ ℓ _ mR₁] at hi'
  rw [← Expr.codeTuple_twInvAt code hr T.σ act 1 _ _ ℓ _ mR₂] at hj'
  generalize Expr.twInvAt T.σ act 1 (K.agTestE Mr a k w hw X hP W) (K.agTestMask Mr a k w hw X hP W) ℓ = ℓ'
    at hF hg' hi' hj'
  -- the root carries the list `1` and the value is nonzero
  have htop : Expr.top (K.agTestE Mr a k w hw X hP W) ℓ' = 1 := by
    by_contra hne
    apply hF
    exact R.liftRecord_eq_zero_of_not_consistent laws T.dim T.σ (T.passage laws) mat A act readers
      (T.liftedReader readers hreaders) hA.one hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
      (fun w b d g => wordPassageAt_twist hT hA w b d g)
      (fun l a i => T.twistedBy_liftedReader laws readers hreaders l a i) _ ℓ' (fun h => hne h.2)
  have hU : T.unitL laws mat A readers hreaders 1 (K.agTestE Mr a k w hw X hP W) ℓ' ≠ 0 := by
    intro h0
    apply hF
    rw [T.twRecord_eq_readRoot mat A readers hreaders _ ℓ', h0, R.leftExtend_zero laws, map_zero]
  obtain ⟨ℓD, rfl, htopD, -⟩ := K.forced_loopU hA hT W 1 _ ℓ' hU htop
  rw [K.codeTuple_agCoordK Mr code hr] at hg'
  rw [K.codeTuple_agCoordR₁ Mr code hr] at hi'
  rw [K.codeTuple_agCoordR₂ Mr code hr] at hj'
  -- the reading at the block of the reading, transported by the loops
  rw [T.twRecord_eq_twReadAt M hA _ _ htop, K.twReadAt_loopU M hA hT W 1 _ ℓD htopD M.readingBlock] at hF
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF
  have hγ : c ∈ (LiftedLetters.ExtClass.word (S.input k) β).blocks := by
    rw [← hW, LiftedLetters.ExtClass.mem_blocks_word]
    exact ⟨M.readingBlock, Finset.mem_singleton_self _,
      (T.unselWeight_ne_zero_iff M W 1 c M.readingBlock).mp (left_ne_zero_of_mul hc)⟩
  have h1 := T.rightCol_of_twReadAt M hA _ _ ℓD c (right_ne_zero_of_mul hc)
  have h2 := T.rightCol_of_kernelE M hA Mr _ _ hP ℓD c h1
  obtain ⟨hcol, hforce⟩ := K.agState_descent hA hT hR M _ a k w hw X _ c h2
  have hlift : leftLift T.σ w (leftLift T.σ W 1) = β.lift := by
    have h₁ := congrArg LiftedLetters.ExtClass.lift hW
    rw [LiftedLetters.ExtClass.lift_word, LiftedLetters.ExtClass.lift_word,
      LiftedLetters.ExtClass.root_lift] at h₁
    rw [h₁, ← hw]
    exact leftLift_bent T.σ K.dual K.sigma_dual w β.lift
  rw [hlift] at hcol
  have hgc := code.injective hg'
  have hic : ℓD.2.1.2.1.2.1.2.2.2.2.2.1.2.1.2 = i := Fin.ext hi'
  have hjc : ℓD.2.1.2.1.2.1.2.2.2.2.2.2.2.1.2 = j := Fin.ext hj'
  rw [hgc] at hcol hforce
  rw [hic, hjc] at hforce
  exact ⟨⟨c, hγ, hcol⟩, hforce⟩


/-- **Every permitted list and every slot give a nonzero record of the test of the action graph** (Section 14: both
tests are nonnegative at every block, so the supports are the required unions over `B_f`): at the labels
with the permitted list `g`, the slot `i` below and its image beside the coupon, the record is the sum over the blocks
of the nonnegative weights of the loops times the kernels of the state, positive at a block where the column of the
coupon is nonzero, when the readers of the probe letter are lines at every right block. -/
theorem exists_agTest_of_mem_actionGraph (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hdim : ∀ a, 0 < T.dim a) (a : Fin n) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X))
    (β : T.ExtClass M) (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (hTot : ∀ (l : H) (j : Fin (readers a)) (b : Fin M.blocks),
      ∃ b', 0 < M.mult (T.lo l a) (Fin.cast (hreaders l a).symm j) b' b)
    (g : R.Perms) (hg : g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k β)
    (i : Fin (readers a)) :
    ∃ ℓ : Expr.Labels R.Perms readers (K.agTestE Mr a k w hw X hP W),
      Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordK Mr a k w hw X hP W) = code g ∧
      (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₁ Mr a k w hw X hP W)).val = i.val ∧
      (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₂ Mr a k w hw X hP W)).val =
        (T.moveReader hreaders g (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) (leftLift T.σ W 1))) a
          i).val ∧
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.agTestE Mr a k w hw X hP W)
        (Expr.twInvAt T.σ act 1 (K.agTestE Mr a k w hw X hP W) (K.agTestMask Mr a k w hw X hP W) ℓ) ≠ 0 := by
  obtain ⟨c, hcγ, hcol⟩ := hg
  obtain ⟨νZ, hνZ⟩ := Expr.exists_isOnes (G := R.Perms) (readers := readers)
    (Bend.cupW K.dual K.cupE (a :: (X ++ []))) (Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE (a :: (X ++ [])))
  obtain ⟨νw, hνw⟩ := Expr.exists_isOnes (G := R.Perms) (readers := readers) (Bend.cupW K.dual K.cupE w)
    (Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE w)
  refine ⟨K.loopLU W (Mr.kernelLabels T.σ act (leftLift T.σ W 1) _ hP
    (K.agLabels a k w hw X νZ νw g i (T.moveReader hreaders g
      (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) (leftLift T.σ W 1))) a i))
    (K.agLabels a k w hw X νZ νw g i (T.moveReader hreaders g
      (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) (leftLift T.σ W 1))) a i))), ?_, ?_, ?_, ?_⟩
  · rw [K.codeTuple_agCoordK Mr code hr]
    exact congrArg code (Expr.top_couponCastLabel (readers := readers) k hw.symm rfl g)
  · rw [K.codeTuple_agCoordR₁ Mr code hr]
    rfl
  · rw [K.codeTuple_agCoordR₂ Mr code hr]
    rfl
  · set μ := K.agLabels a k w hw X νZ νw g i (T.moveReader hreaders g
      (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) (leftLift T.σ W 1))) a i) with hμ
    rw [K.twInvAt_loopU W 1 _ _ _]
    have htopD : Expr.top (Mr.kernelE (K.agState a k w hw X) hP)
        (Expr.twInvAt T.σ act (leftLift T.σ W 1) _ (Mr.kernelMask _ hP)
          (Mr.kernelLabels T.σ act (leftLift T.σ W 1) _ hP μ μ)) = 1 := by
      rw [T.twInvAt_kernelLabels Mr]
      exact T.top_kernelLabels (laws := laws) Mr hA _ _ hP _ _
    rw [T.twRecord_eq_twReadAt M hA _ _ (K.top_loopLU W _ htopD),
      K.twReadAt_loopU M hA hT W 1 _ _ htopD M.readingBlock]
    have hkern : ∀ c' : Fin M.blocks,
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' (leftLift T.σ W 1)
          (Mr.kernelE (K.agState a k w hw X) hP)
          (Expr.twInvAt T.σ act (leftLift T.σ W 1) _ (Mr.kernelMask _ hP)
            (Mr.kernelLabels T.σ act (leftLift T.σ W 1) _ hP μ μ)) =
          twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M (leftLift T.σ W 1) c'
            (K.agState a k w hw X) μ μ :=
      fun c' => T.kernelE_coord Mr hA hT M (leftLift T.σ W 1) c' _ hP _ _
    simp only [hkern]
    have hΘ := T.rightLin_liftedReader laws readers hreaders
    rw [emb_sum_ne_zero_iff _ _ fun c' _ => emb_mul_nonneg (T.unselWeight_nonneg M W 1 c' _)
      (twKernAt_self_nonneg (T := T) (mat := mat) (M := M) hA hΘ _ c' _ _)]
    refine ⟨c, Finset.mem_univ _, mul_ne_zero ?_ ?_⟩
    · rw [T.unselWeight_ne_zero_iff]
      rw [← hW] at hcγ
      obtain ⟨c', hc', hlink⟩ :=
        (LiftedLetters.ExtClass.mem_blocks_word W (LiftedLetters.ExtClass.root T M) c).mp hcγ
      rw [LiftedLetters.ExtClass.root_blocks, Finset.mem_singleton] at hc'
      subst hc'
      exact hlink
    · rw [twKernAt_self_ne_zero_iff (T := T) (mat := mat) (M := M) hA hΘ _ c _ _,
        T.twX_eq_unitL mat A readers hreaders, T.twColMat_eq_kron M c]
      rw [← K.leftLift_permTest M k w hw β W hW] at hcol
      have h1 := K.agState_rightCol hA hT hR hdim M (leftLift T.σ W 1) a k w hw X νZ hνZ νw hνw g i _ rfl
        (hTot _ _) c hcol
      rw [T.passRightAct_trivial_blockUnit M c] at h1
      exact T.unitL_corner_ne_zero hA M _ _ _ c h1

end LoopCaps


/-! ## The action graph read off the support of a test -/

section Legs

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q d : ℕ} (hq : R.slotWidth ≤ q)
  (code : R.Perms ↪ Fin d)

/-- **The action graph of a set of lists read off the support of a test** (Section 14: for the graph one further
comparison is inserted on that segment, and its two variables are retained): when the block record of a closed
expression is zero or a scaled member of a closed family, a coordinate carries slot permutations, two coordinates carry
reader slots of the letters `x₁` and `x₂`, and the codes at the three coordinates of the nonzero labellings are exactly
the lists `g` of a set `G` with a slot `i` of `x₁` and the slot `ι g i` of `x₂`, the image of the slot of the sort of
`x₁` under the list `g` and the twist `t`, the action graph of `G` at the sort of `x₁` is preserved by every operation
preserving the supports of the members (the projection of the support onto the legs of the three coordinates). -/
theorem preserves_actionGraphRel_of_test {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)}
    {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} (hr : ∀ a, readers a ≤ d) (E : Expr S [] [])
    {σ : LabShape R.letters}
    (C : (RecordCodeLegs.ofSlots R hq laws).LegCoding code σ (Expr.Labels R.Perms readers E) (Expr.arity E))
    (hcodes : C.codes = Expr.codeTuple code hr E) (F : Expr.Labels R.Perms readers E → L.K)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) ∈
          fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)))
    (jK j₁ j₂ : Fin (Expr.arity E)) (hkK : C.kind jK = LabShape.perm) (x₁ x₂ : Fin R.letters)
    (hk₁ : C.kind j₁ = LabShape.reader x₁) (hk₂ : C.kind j₂ = LabShape.reader x₂) (G : Set R.Perms) {H : Type}
    (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (t : H)
    (ι : R.Perms → Fin (R.readerCount x₁) → Fin (R.readerCount x₂))
    (hι : ∀ g i, (⟨R.letterSort x₂, R.readerSlot x₂ (ι g i)⟩ : Σ s, Fin (R.slots s)) =
      twSlotList τ g t ⟨R.letterSort x₁, R.readerSlot x₁ i⟩)
    (hcoord : ∀ ℓ : Expr.Labels R.Perms readers E, ∃ g, Expr.codeTuple code hr E ℓ jK = code g)
    (hsub : ∀ ℓ : Expr.Labels R.Perms readers E, F ℓ ≠ 0 → ∀ g, Expr.codeTuple code hr E ℓ jK = code g →
      ∀ (h₁ : (Expr.codeTuple code hr E ℓ j₁).val < R.readerCount x₁)
        (h₂ : (Expr.codeTuple code hr E ℓ j₂).val < R.readerCount x₂),
        g ∈ G ∧ (⟨_, h₂⟩ : Fin (R.readerCount x₂)) = ι g ⟨_, h₁⟩)
    (hsup : ∀ g ∈ G, ∀ i : Fin (R.readerCount x₁), ∃ ℓ : Expr.Labels R.Perms readers E,
      Expr.codeTuple code hr E ℓ jK = code g ∧ (Expr.codeTuple code hr E ℓ j₁).val = i.val ∧
        (Expr.codeTuple code hr E ℓ j₂).val = (ι g i).val ∧ F ℓ ≠ 0)
    (hP₁ : (R.readerSys x₁).OnPrincipal) (hP₂ : (R.readerSys x₂).OnPrincipal) :
    PreservesRelation op (ActionGraphRel R hq τ G t (R.letterSort x₁)) := by
  classical
  obtain ⟨t₁, ht₁, hl₁⟩ := hP₁.leg
  obtain ⟨t₂, ht₂, hl₂⟩ := hP₂.leg
  have hwK : (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind jK) = R.slotWidth := by
    rw [hkK]
    exact R.length_slotWord
  have hw₁ := ofSlots_legWidth_of hq laws hk₁
  have hw₂ := ofSlots_legWidth_of hq laws hk₂
  let embK : Fin R.slotWidth → Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) :=
    fun p => finSigmaFinEquiv ⟨jK, Fin.cast hwK.symm p⟩
  let e₁ : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) :=
    finSigmaFinEquiv ⟨j₁, Fin.cast hw₁.symm t₁⟩
  let e₂ : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) :=
    finSigmaFinEquiv ⟨j₂, Fin.cast hw₂.symm t₂⟩
  let emb : Fin (R.slotWidth + 2) → Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) :=
    Fin.append embK ![e₁, e₂]
  have hpres := (preserves_support_of_member fam hfam hmem).project emb
  have inj : ∀ j a a' y, (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j) a = some y →
      (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j) a' = some y → a = a' :=
    fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock_injective code (C.kind j)
  have hcomp : ∀ y : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) → Fin q,
      y ∘ emb = Fin.append (y ∘ embK) ![y e₁, y e₂] := by
    intro y
    funext p
    refine Fin.addCases (fun p => ?_) (fun p => ?_) p
    · change y (Fin.append embK ![e₁, e₂] (Fin.castAdd 2 p)) = Fin.append (y ∘ embK) ![y e₁, y e₂] (Fin.castAdd 2 p)
      rw [Fin.append_left, Fin.append_left]
      rfl
    · change y (Fin.append embK ![e₁, e₂] (Fin.natAdd R.slotWidth p)) =
        Fin.append (y ∘ embK) ![y e₁, y e₂] (Fin.natAdd R.slotWidth p)
      rw [Fin.append_right, Fin.append_right]
      fin_cases p <;> rfl
  -- the legs of a decoded tuple at the three coordinates
  have hblockK : ∀ (ℓ : Expr.Labels R.Perms readers E)
      (y : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) → Fin q) (g : R.Perms),
      Decodes (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.codeTuple code hr E ℓ) y →
      Expr.codeTuple code hr E ℓ jK = code g → y ∘ embK = R.slotBlock hq g := by
    intro ℓ y g hd hcode
    have hd0 := hd jK
    rw [hcode] at hd0
    funext p
    have := ofSlots_perm_block hq code hkK hwK g _ hd0 (Fin.cast hwK.symm p)
    show blocksOf _ y jK (Fin.cast hwK.symm p) = _
    rw [this]
    congr 1
  have hblock₁ : ∀ (ℓ : Expr.Labels R.Perms readers E)
      (y : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) → Fin q),
      Decodes (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.codeTuple code hr E ℓ) y →
      ∃ hv : (Expr.codeTuple code hr E ℓ j₁).val < R.readerCount x₁,
        y e₁ = Fin.castLE hq (R.globalSlot ⟨R.letterSort x₁,
          R.readerSlot x₁ ⟨(Expr.codeTuple code hr E ℓ j₁).val, hv⟩⟩) := by
    intro ℓ y hd
    obtain ⟨hv, hb⟩ := ofSlots_reader_block hq code hk₁ _ _ (hd j₁)
    exact ⟨hv, (hb t₁).trans
      (congrArg (fun z => Fin.castLE hq (R.globalSlot z)) (ReaderSystem.OnPrincipal.sigma_legs ht₁ hl₁ _))⟩
  have hblock₂ : ∀ (ℓ : Expr.Labels R.Perms readers E)
      (y : Fin (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j)) → Fin q),
      Decodes (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.codeTuple code hr E ℓ) y →
      ∃ hv : (Expr.codeTuple code hr E ℓ j₂).val < R.readerCount x₂,
        y e₂ = Fin.castLE hq (R.globalSlot ⟨R.letterSort x₂,
          R.readerSlot x₂ ⟨(Expr.codeTuple code hr E ℓ j₂).val, hv⟩⟩) := by
    intro ℓ y hd
    obtain ⟨hv, hb⟩ := ofSlots_reader_block hq code hk₂ _ _ (hd j₂)
    exact ⟨hv, (hb t₂).trans
      (congrArg (fun z => Fin.castLE hq (R.globalSlot z)) (ReaderSystem.OnPrincipal.sigma_legs ht₂ hl₂ _))⟩
  have hrel : (fun u => ∃ y, blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth (C.kind j))
      (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code (C.kind j)) (Expr.tupleRecord code F) y ≠ 0 ∧
        u = y ∘ emb) = ActionGraphRel R hq τ G t (R.letterSort x₁) := by
    funext u
    apply propext
    constructor
    · rintro ⟨y, hy, rfl⟩
      unfold blockRecord at hy
      split_ifs at hy with hd
      · rw [Expr.tupleRecord_eq_sum code hr E F] at hy
        obtain ⟨ℓ, hℓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        have hd' := Classical.choose_spec hd
        rw [← hℓ] at hd'
        obtain ⟨g, hg⟩ := hcoord ℓ
        obtain ⟨hv₁, hb₁⟩ := hblock₁ ℓ y hd'
        obtain ⟨hv₂, hb₂⟩ := hblock₂ ℓ y hd'
        obtain ⟨hgG, hgι⟩ := hsub ℓ hne g hg hv₁ hv₂
        refine ⟨g, hgG, R.readerSlot x₁ ⟨_, hv₁⟩, ?_⟩
        rw [hcomp, hblockK ℓ y g hd' hg, hb₁, hb₂, hgι, hι]
      · exact absurd rfl hy
    · rintro ⟨g, hgG, i₀, rfl⟩
      obtain ⟨i, rfl⟩ := hP₁.bij.2 i₀
      obtain ⟨ℓ, hg, hi, hj, hne⟩ := hsup g hgG i
      have hdec := hcodes ▸ C.decodes_legTuple ℓ
      obtain ⟨hv₁, hb₁⟩ := hblock₁ ℓ (C.legTuple ℓ) hdec
      obtain ⟨hv₂, hb₂⟩ := hblock₂ ℓ (C.legTuple ℓ) hdec
      refine ⟨C.legTuple ℓ, ?_, ?_⟩
      · rw [RecordCodeLegs.LegCoding.legTuple, blockRecord_expand inj, hcodes, Expr.tupleRecord_eq_sum code hr E F]
        have hs : Finset.univ.filter (fun ℓ' => Expr.codeTuple code hr E ℓ' = Expr.codeTuple code hr E ℓ) = {ℓ} := by
          ext ℓ'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Expr.codeTuple_injective code hr E h, fun h => h ▸ rfl⟩
        rw [hs, Finset.sum_singleton]
        exact hne
      · have hi' : (⟨_, hv₁⟩ : Fin (R.readerCount x₁)) = i := Fin.ext hi
        have hj' : (⟨_, hv₂⟩ : Fin (R.readerCount x₂)) = ι g i := Fin.ext hj
        rw [hcomp, hblockK ℓ _ g hdec hg, hb₁, hb₂, hi', hj', hι]
  rw [← hrel]
  exact hpres

end Legs


/-! ## The twisted readers of a slot twist -/

namespace SlotTwist

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}

/-- **A slot twist twists the readers** between any two lifts: the reader field at the twist `d⁻¹ b` from the lift
`b`. -/
theorem twists_readers (hτ : SlotTwist T A act readers hreaders τ) : TwistsReaders A T readers hreaders := by
  intro a b d i
  have e : b * (d⁻¹ * b)⁻¹ = d := by group
  have h := hτ.reader (d⁻¹ * b) b a i
  rw [e] at h
  exact h

end SlotTwist

/-! ## The preservation of the action graph of the permitted lists -/

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)
  {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The coupon of the test of the action graph** at its coordinate. -/
theorem coordCoupon_agTest (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k)
    (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X)) (W : List (Fin n)) :
    Expr.coordCoupon (K.agTestE Mr a k w hw X hP W) (K.agCoordK Mr a k w hw X hP W).val = some k := by
  have hj : Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 15 + Expr.arity (Bend.cupW K.dual K.cupE w) <
      Expr.arity (K.agState a k w hw X) := by
    rw [K.arity_agState]
    omega
  change Expr.coordCoupon (K.loopU W (Mr.kernelE (K.agState a k w hw X) hP))
    (posE W (Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 15 + Expr.arity (Bend.cupW K.dual K.cupE w) +
      3)) = some k
  rw [K.coordCoupon_loopU W _ _ (by rw [arity_kernelE Mr _ hP]; omega), Mr.coordCoupon_kernelE _ hP _ hj,
    K.coordCoupon_agState a k w hw X]

variable {d : ℕ} (code : R.Perms ↪ Fin d) (M : MoritaLines R laws)

open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen in
/-- **The action graph of permitted lists of a coupon at a class is preserved** (Section 14, the
second support: the graph
`{(L, i, j): L ∈ S_f, L(c, i) = (c', j)}` is the support of a native test at every pair of `C_0` and every sort read
by a probe): when the record of the test of the action graph of the coupon `k` at the class `β`, with the probe letter
`a` beside the strands of `X`, is zero or a scaled member of a closed family, every operation preserving the supports of
the members preserves the action graph of the permitted lists, with the twist of the coupon, at the sort of the typed
letter of the probe at its lift below the coupon. -/
theorem actionGraph_preserved {q : ℕ} (hq : R.slotWidth ≤ q) (hr : ∀ a, readers a ≤ d) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) (hdim : ∀ a, 0 < T.dim a)
    {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
    {fam : ClosedRecordFamily (L.toMatrixValuePresentation q)} {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ fam.functions m → PreservesRelation op (fun a => F a ≠ 0))
    (a : Fin n) (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (X : List (Fin n))
    (hP : Mr.Good (K.agState a k w hw X)) (β : T.ExtClass M) (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (hTot : ∀ (l : H) (j : Fin (readers a)) (b : Fin M.blocks),
      ∃ b', 0 < M.mult (T.lo l a) (Fin.cast (hreaders l a).symm j) b' b)
    (hmem : blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.agTestE Mr a k w hw X hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.agTestE Mr a k w hw X hP W)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.agTestE Mr a k w hw X hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.agTestE Mr a k w hw X hP W)).symm j)))
        (Expr.tupleRecord code fun ℓ => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.agTestE Mr a k w hw X hP W)
          (Expr.twInvAt T.σ act 1 (K.agTestE Mr a k w hw X hP W) (K.agTestMask Mr a k w hw X hP W) ℓ)) = 0 ∨
      blockRecord (fun j => (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.agTestE Mr a k w hw X hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.agTestE Mr a k w hw X hP W)).symm j)))
        (fun j => (RecordCodeLegs.ofSlots R hq laws).atomBlock code
          ((T.liftKinds 1 (K.agTestE Mr a k w hw X hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.agTestE Mr a k w hw X hP W)).symm j)))
        (Expr.tupleRecord code fun ℓ => twRecord R laws T mat A readers (T.liftedReader readers hreaders)
          (K.agTestE Mr a k w hw X hP W)
          (Expr.twInvAt T.σ act 1 (K.agTestE Mr a k w hw X hP W) (K.agTestMask Mr a k w hw X hP W) ℓ)) ∈
        fam.scaled.functions (∑ j, (RecordCodeLegs.ofSlots R hq laws).legWidth
          ((T.liftKinds 1 (K.agTestE Mr a k w hw X hP W)).get
            (Fin.cast (T.length_liftKinds 1 (K.agTestE Mr a k w hw X hP W)).symm j))))
    [hPR : R.PrincipalReaders] :
    PreservesRelation op (ActionGraphRel R hq τ (T.permitted M mat A readers (T.liftedReader readers hreaders) k β)
      (nodeTwist T.σ (S.input k) (S.output k) β.lift)
      (R.letterSort (T.lo (leftLift T.σ [a] (leftLift T.σ (X ++ []) (leftLift T.σ W 1))) a))) := by
  set b := leftLift T.σ [a] (leftLift T.σ (X ++ []) (leftLift T.σ W 1)) with hb
  set t := nodeTwist T.σ (S.input k) (S.output k) β.lift with ht
  -- the lift of the reader beside the coupon is the lift below moved back by the twist of the coupon
  have hbd : b * t⁻¹ = leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) (leftLift T.σ W 1)) := by
    rw [hb, ht, ← K.leftLift_permTest M k w hw β W hW, ← hw]
    simp only [nodeTwist, leftLift, wordPerm_append, wordPerm_dualRev T.σ K.dual K.sigma_dual, wordPerm_cons,
      wordPerm_nil, List.append_nil]
    group
  have hcc := K.coordCoupon_agTest Mr a k w hw X hP W
  have hkR₁ : (T.liftKinds 1 (K.agTestE Mr a k w hw X hP W))[(K.agCoordR₁ Mr a k w hw X hP W).val]? =
      some (LabShape.reader (T.lo b a)) := by
    rw [show (K.agCoordR₁ Mr a k w hw X hP W).val =
        posE W (Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 6 + 3) from rfl,
      K.liftKinds_kernCoord Mr 1 _ hP W _ (by rw [K.arity_agState]; omega), K.liftKinds_agState_read₁]
  have hkR₂ : (T.liftKinds 1 (K.agTestE Mr a k w hw X hP W))[(K.agCoordR₂ Mr a k w hw X hP W).val]? =
      some (LabShape.reader (T.lo (b * t⁻¹) a)) := by
    rw [show (K.agCoordR₂ Mr a k w hw X hP W).val =
        posE W (Expr.arity (Bend.cupW K.dual K.cupE (a :: (X ++ []))) + 10 + 3) from rfl,
      K.liftKinds_kernCoord Mr 1 _ hP W _ (by rw [K.arity_agState]; omega), K.liftKinds_agState_read₂, hbd]
  refine preserves_actionGraphRel_of_test hq code hfam hr (K.agTestE Mr a k w hw X hP W)
    (T.liftCoding (RecordCodeLegs.ofSlots R hq laws) code readers hreaders hr 1 (K.agTestE Mr a k w hw X hP W)) rfl
    _ hmem (K.agCoordK Mr a k w hw X hP W) (K.agCoordR₁ Mr a k w hw X hP W) (K.agCoordR₂ Mr a k w hw X hP W) ?_
    (T.lo b a) (T.lo (b * t⁻¹) a) ?_ ?_ _ τ t
    (fun g i => Fin.cast (hreaders (b * t⁻¹) a).symm
      (T.moveReader hreaders g (b * t⁻¹) a (Fin.cast (hreaders b a) i))) ?_ ?_ ?_ ?_ (hPR.onPrincipal _)
          (hPR.onPrincipal _)
  · -- the coupon coordinate has the kind of a slot permutation
    have h := T.liftKinds_getElem?_of_coordCoupon 1 _ _ k hcc
    change (T.liftKinds 1 (K.agTestE Mr a k w hw X hP W)).get _ = LabShape.perm
    rw [List.getElem?_eq_getElem (by rw [T.length_liftKinds]; exact (K.agCoordK Mr a k w hw X hP W).isLt)] at h
    exact Option.some.inj h
  · change (T.liftKinds 1 (K.agTestE Mr a k w hw X hP W)).get _ = LabShape.reader (T.lo b a)
    rw [List.getElem?_eq_getElem (by rw [T.length_liftKinds]; exact (K.agCoordR₁ Mr a k w hw X hP W).isLt)] at hkR₁
    exact Option.some.inj hkR₁
  · change (T.liftKinds 1 (K.agTestE Mr a k w hw X hP W)).get _ = LabShape.reader (T.lo (b * t⁻¹) a)
    rw [List.getElem?_eq_getElem (by rw [T.length_liftKinds]; exact (K.agCoordR₂ Mr a k w hw X hP W).isLt)] at hkR₂
    exact Option.some.inj hkR₂
  · -- the slot moved by the list on the sort of the letter below, through the twist
    intro g i
    rw [twSlotList, Equiv.trans_apply, hτ.letter t b a i, Equiv.sigmaCongrRight_apply]
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [← R.readerSlot_act]
    refine congrArg (R.readerSlot (T.lo (b * t⁻¹) a)) (Fin.ext ?_)
    have hi : i.val < R.readerCount (T.lo (b * t⁻¹) a) :=
      lt_of_lt_of_eq i.isLt ((hreaders b a).trans (hreaders (b * t⁻¹) a).symm)
    simp only [Fin.val_cast, LiftedLetters.moveReader, RecordDatum.moveAt, hi, ↓reduceDIte]
    rfl
  · -- every labelling has a slot permutation at the coupon coordinate
    intro ℓ
    obtain ⟨g, hg⟩ := Expr.exists_coordPerm_of_coordCoupon _ ℓ _ k hcc
    refine ⟨g, ?_⟩
    have he := Expr.encode_getElem?_of_coordPerm code hr _ ℓ _ g hg
    have hl : (K.agCoordK Mr a k w hw X hP W).val < (Expr.encode code hr _ ℓ).length := by
      rw [Expr.length_encode]
      exact (K.agCoordK Mr a k w hw X hP W).isLt
    rw [List.getElem?_eq_getElem hl] at he
    simp only [Expr.codeTuple, List.get_eq_getElem]
    exact Option.some.inj he
  · intro ℓ hF g hg h₁ h₂
    have hi₁ : (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₁ Mr a k w hw X hP W)).val <
        readers a := by
      rw [← hreaders b a]
      exact h₁
    have hj₁ : (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₂ Mr a k w hw X hP W)).val <
        readers a := by
      rw [← hreaders (b * t⁻¹) a]
      exact h₂
    obtain ⟨hgG, hjm⟩ := K.mem_actionGraph_of_agTest Mr code hr M hA hT hR a k w hw X hP β W hW ℓ hF g
      ⟨_, hi₁⟩ ⟨_, hj₁⟩ hg rfl rfl
    refine ⟨hgG, Fin.ext ?_⟩
    have hv := congrArg Fin.val hjm
    simp only [LiftedLetters.moveReader] at hv
    simp only [Fin.val_cast, LiftedLetters.moveReader]
    rw [hbd]
    exact hv
  · intro g hg i
    obtain ⟨ℓ, hK, hR₁, hR₂, hne⟩ := K.exists_agTest_of_mem_actionGraph Mr code hr M hA hT hR hdim a k w hw X hP β W
      hW hTot g hg (Fin.cast (hreaders b a) i)
    refine ⟨ℓ, hK, hR₁, ?_, hne⟩
    rw [hR₂]
    simp only [Fin.val_cast, LiftedLetters.moveReader]
    rw [hbd]

end LoopCaps

end SymPlGH.Evaluation.Odd.Record

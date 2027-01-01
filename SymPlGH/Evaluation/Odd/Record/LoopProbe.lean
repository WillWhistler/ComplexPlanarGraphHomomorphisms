module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelRigid
public import SymPlGH.Evaluation.Odd.Record.ProbeBend
public import SymPlGH.Evaluation.Odd.Record.PermittedLoop
public import SymPlGH.Evaluation.Odd.Record.LoopTransportForms

/-!
# The loop-enclosed probe test of a node

Section 14 (glued to its mirror, the input port closed by its right cup and adjoint, the column is recovered by the
snake; the tests are enclosed in the loops of this word. At one step each nonzero block of the carrier
contributes a strictly positive weight), Section 13 (the loop transport to the reading block), Lemma 12.7 (the kernel
test of a state), Section 12 (the supports are read through closed tests whose labels commute with the operation),
read in the labelled frame of Section 14.

The kernel test of the bent probe of a node is enclosed in the nested loops of a word of selected line letters, which
carry the block `b` of its reference at the inner lift `leftLift W 1` to the reading block at the lift `1`. The test is
a closed expression read by the record:

* `LiftedLetters.cons_of_isOnes`, `cons_selReadsLabels`, `cons_selReadsLabelsOn`, `cons_probeLabels`: **the labels of
  the bent probe at a consistent labelling of the node are consistent**;
* `LoopCaps.top_loopLS`, `LoopCaps.cons_loop1S`, `LoopCaps.cons_loopLS`, `LoopCaps.cons_loopKernelLabels`: **the
  labels of the loops around a consistent labelling with the list `1` at its root are consistent**, so are the labels
  of the loop-enclosed kernel test at two consistent readings after the masked edges are reversed;
* `LoopCaps.twRecord_loopKernel`, `LoopCaps.twRecord_loopKernel_ne_zero_iff`: **the record of the loop-enclosed kernel
  test is the kernel of the state at the block of the partial bijection of the word over the reading block, with a
  positive weight**, and it is nonzero exactly when that kernel is;
* `LoopCaps.probeRecord_ne_zero_iff`: hence the record of the loop-enclosed kernel test of the bent probe of a node at
  a labelling, read at the diagonal, **is nonzero exactly when the full row of the node at the label `1` and the twist
  `1` is nonzero at the column linked to that block**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn)
open scoped BigOperators Kronecker ComplexOrder

/-! ## Consistent labels of the bent probe -/

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}

include laws in
/-- **Labels with the list `1` at every node are consistent** (Section 14: a natural map needs no nontrivial list). -/
theorem cons_of_isOnes (hA : TwistLaws R A act) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e), Expr.IsOnes e ℓ →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ
  | _, _, _, .coupon _, _, h => fun _ => h
  | _, _, _, .id _, _, h => h
  | _, _, _, .read _, _, h => h.elim
  | ρ, _, _, .comp f g, ℓ, h => by
      refine ⟨cons_of_isOnes hA ρ f ℓ.2.1 h.2.1, cons_of_isOnes hA ρ g ℓ.2.2 h.2.2, ?_⟩
      rw [h.1, Expr.top_of_isOnes f ℓ.2.1 h.2.1, Expr.top_of_isOnes g ℓ.2.2 h.2.2, act_one_right laws hA, mul_one]
  | ρ, _, _, .tensor (v' := v') f g, ℓ, h => by
      refine ⟨cons_of_isOnes hA (leftLift T.σ v' ρ) f ℓ.2.1 h.2.1, cons_of_isOnes hA ρ g ℓ.2.2 h.2.2, ?_⟩
      rw [h.1, Expr.top_of_isOnes f ℓ.2.1 h.2.1, Expr.top_of_isOnes g ℓ.2.2 h.2.2, act_one_right laws hA, mul_one]

include laws in
/-- **The labels of the layer of readers of a selected word are consistent**: the list `1` at every node. -/
theorem cons_selReadsLabels (hA : TwistLaws R A act) :
    ∀ (ρ : H) (tu : TSel readers),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn (S := S) tu.letters)
        (Expr.selReadsLabels tu)
  | _, [] => rfl
  | ρ, ⟨a, i⟩ :: rest => by
      change R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.tensor (Expr.read a) (readsOn (S := S) (TSel.letters rest)))
        ((1 : R.Perms), ((1 : R.Perms), i), Expr.selReadsLabels rest)
      refine ⟨rfl, cons_selReadsLabels hA ρ rest, ?_⟩
      change (1 : R.Perms) = 1 * act _ (Expr.top (readsOn (S := S) (TSel.letters rest)) (Expr.selReadsLabels rest))
      rw [Expr.top_selReadsLabels, act_one_right laws hA, mul_one]

include laws in
/-- The selected reader labels on a word are consistent at every right lift. -/
theorem cons_selReadsLabelsOn (hA : TwistLaws R A act) (ρ : H) (u : List (Fin n)) (tu : TSel readers)
    (h : tu.letters = u) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn (S := S) u)
      (Expr.selReadsLabelsOn u tu h) := by
  subst h
  exact T.cons_selReadsLabels hA ρ tu

include laws in
/-- **The labels of the bent probe of a node at a consistent labelling are consistent** (Section 14): the cups carry
the list `1`, the layer of readers carries the list `1`, and the composites and the tensor product carry the top list
of the node. -/
theorem cons_probeLabels (hA : TwistLaws R A act) (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a])
    (w : List (Fin n)) {v : List (Fin n)} (tu : TSel readers) (htu : tu.letters = dualRev dual w)
    (e : Expr S (dualRev dual w) v) (ρ : H) (ν : Expr.Labels R.Perms readers (Bend.cupW dual cupL w))
    (hν : Expr.IsOnes _ ν) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ w ρ) e ℓ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.bentProbe dual cupL w (Expr.comp (readsOn (dualRev dual w)) e))
      (Expr.bentProbeLabels dual cupL w _ ν (Expr.top e ℓ, Expr.selReadsLabelsOn _ tu htu, ℓ)) := by
  have h1 : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => act_one_right laws hA t
  refine ⟨T.cons_of_isOnes hA ρ _ ν hν, ⟨⟨T.cons_selReadsLabelsOn hA _ _ tu htu, hc, ?_⟩, rfl, ?_⟩, ?_⟩
  · change Expr.top e ℓ = Expr.top e ℓ * act _ (Expr.top (readsOn (S := S) (dualRev dual w))
      (Expr.selReadsLabelsOn (G' := R.Perms) _ tu htu))
    rw [Expr.top_selReadsLabelsOn, h1, mul_one]
  · change Expr.top e ℓ = Expr.top e ℓ * act _ (1 : R.Perms)
    rw [h1, mul_one]
  · change Expr.top e ℓ = Expr.top e ℓ * act _ (Expr.top (Bend.cupW dual cupL w) ν)
    rw [Expr.top_of_isOnes _ ν hν, h1, mul_one]

end LiftedLetters

/-! ## Consistent labels of the loops -/

namespace LoopCaps

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- **The list at the root of the nested selected loops** is `1` when it is `1` at the root of `D`. -/
theorem top_loopLS : ∀ (W : List (Fin n)) (l : H) {D : Expr S [] []}
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i)))
    (ℓ : Expr.Labels R.Perms readers D), Expr.top D ℓ = 1 → Expr.top (K.loopS W D) (K.loopLS hreaders W l pos ℓ) = 1
  | [], _, _, _, _, h => h
  | a :: W, l, D, pos, ℓ, _ =>
      top_loopLS W (T.σ a * l) (D := K.loop1S a D) (T.posTail pos)
        (K.loop1LS a (Fin.cast (hreaders l a) (T.posHead pos)) ℓ) rfl

/-- **The labels of the loop of a selected letter are consistent** around a consistent labelling of `D` at the inner
lift with the list `1` at its root: the cup and the cap are natural with the list `1`, the identity and the reader
carry `1`, and every composite and tensor product carries `1`. -/
theorem cons_loop1S (hA : TwistLaws R A act) (ρ : H) (a : Fin n) (D : Expr S [] []) (j : Fin (readers a))
    (ℓ : Expr.Labels R.Perms readers D)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ [a] ρ) D ℓ)
    (htop : Expr.top D ℓ = 1) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (K.loop1S a D) (K.loop1LS a j ℓ) := by
  have h1 : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => act_one_right laws hA t
  refine ⟨(T.cons_couponCast ρ (K.cup a) (K.cup_input a) (K.cup_output a) 1).mpr fun _ => rfl,
    ⟨⟨rfl, ⟨hc, rfl, ?_⟩, ?_⟩, (T.cons_couponCast ρ (K.cap a) (K.cap_input a) (K.cap_output a) 1).mpr fun _ => rfl,
      ?_⟩, ?_⟩
  · change (1 : R.Perms) = Expr.top D ℓ * act _ (1 : R.Perms)
    rw [h1, htop, mul_one]
  · change (1 : R.Perms) = 1 * act _ (1 : R.Perms)
    rw [h1, mul_one]
  · change (1 : R.Perms) = Expr.top (Expr.couponCast (K.cap a) (K.cap_input a) (K.cap_output a))
      (Expr.couponCastLabel (readers := readers) (K.cap a) (K.cap_input a) (K.cap_output a) (1 : R.Perms)) *
        act _ (1 : R.Perms)
    rw [Expr.top_couponCastLabel, h1, mul_one]
  · change (1 : R.Perms) = 1 * act _ (Expr.top (Expr.couponCast (K.cup a) (K.cup_input a) (K.cup_output a))
      (Expr.couponCastLabel (readers := readers) (K.cup a) (K.cup_input a) (K.cup_output a) (1 : R.Perms)))
    rw [Expr.top_couponCastLabel, h1, mul_one]

/-- **The labels of the nested selected loops are consistent** around a consistent labelling of `D` at the inner lift
`l = leftLift T.σ W ρ` with the list `1` at its root. -/
theorem cons_loopLS (hA : TwistLaws R A act) :
    ∀ (W : List (Fin n)) (ρ l : H), leftLift T.σ W ρ = l →
      ∀ (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D : Expr S [] [])
        (ℓ : Expr.Labels R.Perms readers D),
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers l D ℓ → Expr.top D ℓ = 1 →
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (K.loopS W D)
          (K.loopLS hreaders W l pos ℓ)
  | [], ρ, l, hl, _, _, _, hc, _ => by
      rw [leftLift_nil] at hl
      subst hl
      exact hc
  | a :: W, ρ, l, hl, pos, D, ℓ, hc, htop => by
      have hl' : leftLift T.σ W ρ = T.σ a * l := by
        rw [← hl, ← T.σ_mul_leftLift_cons a W ρ]
      have hl1 : leftLift T.σ [a] (T.σ a * l) = l := by
        simp [leftLift]
      exact cons_loopLS hA W ρ (T.σ a * l) hl' (T.posTail pos) (K.loop1S a D) _
        (K.cons_loop1S hA (T.σ a * l) a D _ ℓ (by rw [hl1]; exact hc) htop) rfl

variable (Mr : LiftMirrors R T.dim S mat)

/-- **The labels of the loop-enclosed kernel test at two consistent readings are consistent** after the masked edges
are reversed: the loops keep the reversed labels of the kernel test at the inner lift (`twInvAt_loopS`). -/
theorem cons_loopKernelLabels (hA : TwistLaws R A act) (W : List (Fin n)) (ρ : H)
    (pos : (i : Fin (T.word W (leftLift T.σ W ρ)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W ρ)).get i)))
    {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P) (μ lam : Expr.Labels R.Perms readers P)
    (hμ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ W ρ) P μ)
    (hlam : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ W ρ) P lam) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (K.loopS W (Mr.kernelE P h))
      (Expr.twInvAt T.σ act ρ (K.loopS W (Mr.kernelE P h)) (loopM W (Mr.kernelE P h) (Mr.kernelMask P h))
        (K.loopLS hreaders W (leftLift T.σ W ρ) pos (Mr.kernelLabels T.σ act (leftLift T.σ W ρ) P h μ lam))) := by
  rw [K.twInvAt_loopS W (leftLift T.σ W ρ) pos ρ (Mr.kernelE P h) (Mr.kernelMask P h)]
  refine K.cons_loopLS hA W ρ _ rfl pos _ _ (T.cons_kernelLabels Mr hA _ P h μ lam hμ hlam) ?_
  rw [T.twInvAt_kernelLabels Mr]
  exact T.top_kernelLabels (laws := laws) Mr hA _ P h μ lam

/-! ## The record of the loop-enclosed kernel test -/

/-- **The record of the loop-enclosed kernel test** (Sections 13 and 14, Lemma 12.7): the kernel test of a state at the
inner lift `l = leftLift W 1`, enclosed in the nested loops of a word of selected line letters with the reader slots
`pos`, its mirrors reversed, has the record `∑_c w(c, c₀) ·` the kernel of the state at the block `c`, the weight of
the word nonzero only at the block of its partial bijection over the reading block `c₀`. -/
theorem twRecord_loopKernel (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (M : MoritaLines R laws)
    (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W 1), M.isLine x) {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P)
    (μ lam : Expr.Labels R.Perms readers P) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopS W (Mr.kernelE P h))
        (Expr.twInvAt T.σ act 1 (K.loopS W (Mr.kernelE P h)) (loopM W (Mr.kernelE P h) (Mr.kernelMask P h))
          (K.loopLS hreaders W (leftLift T.σ W 1) pos (Mr.kernelLabels T.σ act (leftLift T.σ W 1) P h μ lam))) =
      ∑ c, (if M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock = some c then
          T.selWeight M W (leftLift T.σ W 1) pos c M.readingBlock else 0) *
        twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M (leftLift T.σ W 1) c P μ lam := by
  have htopK : Expr.top (Mr.kernelE P h) (Expr.twInvAt T.σ act (leftLift T.σ W 1) (Mr.kernelE P h)
      (Mr.kernelMask P h) (Mr.kernelLabels T.σ act (leftLift T.σ W 1) P h μ lam)) = 1 := by
    rw [T.twInvAt_kernelLabels Mr]
    exact T.top_kernelLabels (laws := laws) Mr hA _ P h μ lam
  rw [K.twInvAt_loopS W (leftLift T.σ W 1) pos 1 (Mr.kernelE P h) (Mr.kernelMask P h),
    T.twRecord_eq_twReadAt M hA _ _ (K.top_loopLS W _ pos _ htopK),
    K.twReadAt_loopS_line M hA hT W 1 pos hline _ _ htopK M.readingBlock]
  refine Finset.sum_congr rfl fun c _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact T.kernelE_coord Mr hA hT M (leftLift T.σ W 1) c P h μ lam

/-- **The record of the loop-enclosed kernel test is nonzero exactly when the kernel of the state is nonzero at the
block of the partial bijection of the word over the reading block.** -/
theorem twRecord_loopKernel_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (M : MoritaLines R laws) (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W 1), M.isLine x) {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P)
    (μ lam : Expr.Labels R.Perms readers P) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.loopS W (Mr.kernelE P h))
        (Expr.twInvAt T.σ act 1 (K.loopS W (Mr.kernelE P h)) (loopM W (Mr.kernelE P h) (Mr.kernelMask P h))
          (K.loopLS hreaders W (leftLift T.σ W 1) pos (Mr.kernelLabels T.σ act (leftLift T.σ W 1) P h μ lam))) ≠ 0 ↔
      ∃ c, M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock = some c ∧
        twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M (leftLift T.σ W 1) c P μ lam ≠ 0 := by
  rw [K.twRecord_loopKernel Mr hA hT M W pos hline P h μ lam]
  rcases hb : M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock with _ | b
  · simp
  · have hw := selWeight_pos_line M W (leftLift T.σ W 1) pos hline hb
    have hw0 : T.selWeight M W (leftLift T.σ W 1) pos b M.readingBlock ≠ 0 := fun e => by
      rw [e, map_zero] at hw
      exact lt_irrefl _ hw
    rw [Finset.sum_eq_single b (fun c _ hc => by rw [ite_eq_right fun e => hc (Option.some.inj e).symm, zero_mul])
      (by simp), ite_eq_left rfl]
    constructor
    · intro h0
      exact ⟨b, rfl, right_ne_zero_of_mul h0⟩
    · rintro ⟨c, hc, h0⟩
      obtain rfl := Option.some.inj hc
      exact mul_ne_zero hw0 h0

end LoopCaps

end SymPlGH.Evaluation.Odd.Record

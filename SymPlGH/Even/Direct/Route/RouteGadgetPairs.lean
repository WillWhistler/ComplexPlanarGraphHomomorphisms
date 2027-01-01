module

public import SymPlGH.Even.Direct.Route.RouteRowDirections
public import SymPlGH.Evaluation.Odd.Record.Core.CoreGadgetLegs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreGadgetChain

/-!
# The pair test of a node of the route at pairs of tuples

For Lemma 14.36: the pair test `G(λ, μ) = Tr(M_λ M_μ)`, whose support relation is the pullback of the closed record
support under the repeated readings; at the enlarged ports of Lemma 14.37, read in the labelled frame of Lemma 14.24.

The record of the pair test of a node of the route at two readings (`routeGadgetE`, `routeGadgetMask`,
`routeGadgetPairLabels`) is the block record of a closed test at the leg tuple of its labels (`routeClosedRecord_legs`).
On pairs of tuples of a preserved domain, the pairs at which it does not vanish form a preserved relation, when the legs
of the labellings of the node and of the layer of readers of its output commute with the operation
(`routeGadgetPair_support_preserved`): the labels before the reversal of the mirror are copies
(`commutingLegs_gadgetPre`), and they are consistent after the reversal (`cons_loopKernelOf_gadget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace LoopCaps

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type}
  [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (Mr : LiftMirrors R T.dim S mat)

/-- **The labels of the record of the pair test are consistent after the masked edges are reversed**, at two
consistent labellings of the node at the inner lift of the loop. -/
theorem cons_loopKernelOf_gadget (hA : TwistLaws R A act) (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) → Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v) (hN : Mr.Good (LiftedLetters.readNodeE S e))
    (hP : Mr.Good (K.gadgetState Mr u e hN)) (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u))
    (hν : Expr.IsOnes _ ν) (ℓ ℓ' : Expr.Labels R.Perms readers e) (tv tv' : TSel readers) (htv : tv.letters = v)
    (htv' : tv'.letters = v)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ W 1) e ℓ)
    (hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ W 1) e ℓ') :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1
      (K.loopS W (Mr.kernelE (K.gadgetState Mr u e hN) hP))
      (Expr.twInvAt T.σ act 1 (K.loopS W (Mr.kernelE (K.gadgetState Mr u e hN) hP))
        (loopM W (Mr.kernelE (K.gadgetState Mr u e hN) hP)
          (Mr.kernelMaskOf (K.gadgetState Mr u e hN) hP (K.gadgetMaskP u e)))
        (K.loopLS hreaders W (leftLift T.σ W 1) pos (Mr.kernelLabels T.σ act (leftLift T.σ W 1)
          (K.gadgetState Mr u e hN) hP (K.gadgetPre Mr u e hN ν (LiftedLetters.readNodeLabels e ℓ' tv' htv'))
          (K.gadgetPre Mr u e hN ν (LiftedLetters.readNodeLabels e ℓ tv htv))))) := by
  rw [K.twInvAt_loopS W (leftLift T.σ W 1) pos 1 (Mr.kernelE _ hP), T.twInvAt_kernelMaskOf Mr laws hA _ _ hP _
    (K.gadgetMaskP_zero u e), ← K.twInvAt_loopS W (leftLift T.σ W 1) pos 1 (Mr.kernelE _ hP), K.twInvAt_gadgetPre Mr,
    K.twInvAt_gadgetPre Mr]
  exact K.cons_loopKernelLabels Mr hA W 1 pos _ hP _ _ (K.cons_gadgetLabels Mr hA _ u e hN ν hν ℓ' tv' htv' hc')
    (K.cons_gadgetLabels Mr hA _ u e hN ν hν ℓ tv htv hc)

end LoopCaps

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn IsOnes)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (laws₀ : (C₀.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)

/-- **The state of the pair test of a node of the route** (Lemma 12.7): the left bend of its doubled read node. -/
abbrev routeGadgetState (u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) :
    SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] (dualRev K.dual u ++ u) :=
  K.gadgetState (routeMirrors C f conj s C₀ laws₀) u eN (routeMirrors_good C f conj s C₀ laws₀ _)

/-- **The loop-enclosed pair test of a node of the route** (Lemmas 14.35 and 14.36). -/
abbrev routeGadgetE (W u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) :
    SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] [] :=
  K.loopS W (routeKernelE C f conj s C₀ laws₀ (routeGadgetState C f conj s laws C₀ laws₀ A K u eN))

/-- **The mask of the loop-enclosed pair test**: the mirrors of the kernel test and of the doubled node. -/
abbrev routeGadgetMask (W u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) : ℕ → Bool :=
  loopM W (routeKernelE C f conj s C₀ laws₀ (routeGadgetState C f conj s laws C₀ laws₀ A K u eN))
    ((routeMirrors C f conj s C₀ laws₀).kernelMaskOf (routeGadgetState C f conj s laws C₀ laws₀ A K u eN)
      (routeMirrors_good C f conj s C₀ laws₀ _) (K.gadgetMaskP u eN))

/-- **The labels of the loop-enclosed pair test at two readings of a node** (Lemma 12.7): the reader slots `pos` of the
loop word, the kernel test of the state with the outer copies at the reading `(ℓ', tv')` and the middle copies at the
reading `(ℓ, tv)`, with the labels `ν` at the cups, before the reversal of the mirrors. -/
abbrev routeGadgetPairLabels (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE u))
    (tv tv' : TSel readers) (htv : tv.letters = v) (htv' : tv'.letters = v)
    (ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers
      (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN) :=
  K.loopLS hreaders W (leftLift (routeLifted C f conj s).σ W 1) pos
    ((routeMirrors C f conj s C₀ laws₀).kernelLabels (routeLifted C f conj s).σ act
      (leftLift (routeLifted C f conj s).σ W 1) (routeGadgetState C f conj s laws C₀ laws₀ A K u eN)
      (routeMirrors_good C f conj s C₀ laws₀ _)
      (K.gadgetPre (routeMirrors C f conj s C₀ laws₀) u eN (routeMirrors_good C f conj s C₀ laws₀ _) ν
        (LiftedLetters.readNodeLabels eN ℓ' tv' htv'))
      (K.gadgetPre (routeMirrors C f conj s C₀ laws₀) u eN (routeMirrors_good C f conj s C₀ laws₀ _) ν
        (LiftedLetters.readNodeLabels eN ℓ tv htv)))

include laws₀ in
/-- **The support of the pair test at two tuples is preserved** (Lemma 14.36: the support relation is the pullback of
the closed record support under the repeated readings): on pairs of tuples of a preserved domain, the pairs at
which the loop-enclosed pair test of a node, at the readings of the two tuples, does not vanish form a preserved
relation, when the legs of the labellings of the node and of the layer of readers of its output commute with the
operation. -/
theorem routeGadgetPair_support_preserved (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))} {N : ℕ}
    (tv : (Fin N → Fin q) → TSel readers) (htv : ∀ z, (tv z).letters = v)
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE u))
    (hν : IsOnes _ ν) (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN)
    (hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers
        (leftLift (routeLifted C f conj s).σ W 1) eN (ℓ₀ z))
    (hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op
      (leftLift (routeLifted C f conj s).σ W 1) eN D ℓ₀)
    (hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op
      (leftLift (routeLifted C f conj s).σ W 1) (readsOn (S := routeSignatureM C₀ f conj) v) D
      (fun z => selReadsLabelsOn v (tv z) (htv z))) :
    PreservesRelation op (fun zz : Fin (N + N) → Fin q => D (routePairFst zz) ∧ D (routePairSnd zz) ∧
      routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
        (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN) (routeGadgetMask C f conj s laws C₀ laws₀ A K W u eN)
        (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
          (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN)
          (routeGadgetPairLabels C f conj s laws C₀ laws₀ A act readers hreaders K W pos u eN ν
            (tv (routePairFst zz)) (tv (routePairSnd zz)) (htv _) (htv _) (ℓ₀ (routePairFst zz))
            (ℓ₀ (routePairSnd zz)))) ≠ 0) := by
  have hD₂ : PreservesRelation op (fun zz : Fin (N + N) → Fin q => D (routePairFst zz) ∧ D (routePairSnd zz)) :=
    fun z₁ z₂ z₃ h₁ h₂ h₃ => ⟨hD _ _ _ h₁.1 h₂.1 h₃.1, hD _ _ _ h₁.2 h₂.2 h₃.2⟩
  have hP := (routeLifted C f conj s).commutingLegs_gadgetPre hreaders CL code hr (routeMatM C₀ f conj) A op D hmal
    hA K (routeMirrors C f conj s C₀ laws₀) u eN (routeMirrors_good C f conj s C₀ laws₀ _)
    (leftLift (routeLifted C f conj s).σ W 1) ν tv htv ℓ₀ hreads hcomm
  have hPμ := (routeLifted C f conj s).commutingLegs_of_proj CL code hr (routeMatM C₀ f conj) A op _ _ D
    (fun zz : Fin (N + N) → Fin q => D (routePairFst zz) ∧ D (routePairSnd zz)) routePairSnd (fun _ _ _ => rfl)
    (fun _ h => by exact h.2) _ hP
  have hPl := (routeLifted C f conj s).commutingLegs_of_proj CL code hr (routeMatM C₀ f conj) A op _ _ D
    (fun zz : Fin (N + N) → Fin q => D (routePairFst zz) ∧ D (routePairSnd zz)) routePairFst (fun _ _ _ => rfl)
    (fun _ h => by exact h.1) _ hP
  have hK := (routeLifted C f conj s).commutingLegs_kernel CL code hr (routeMatM C₀ f conj) A op _ hA
    (routeMirrors C f conj s C₀ laws₀) _ _ (routeMirrors_good C f conj s C₀ laws₀ _) _ _ hPμ hPl
  have hL := (routeLifted C f conj s).commutingLegs_loopS hreaders CL code hr (routeMatM C₀ f conj) A op _ hmal K W 1
    _ rfl pos _ _ hK
  have h := routeClosed_support_preserved_rigid C f conj s laws CL C₀ A act readers hreaders code hr hA hT mate hf₀ hf
    φ hφ H hrd hfam (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN)
    (routeGadgetMask C f conj s laws C₀ laws₀ A K W u eN) _ hD₂ _
    (fun zz hzz => K.cons_loopKernelOf_gadget (routeMirrors C f conj s C₀ laws₀) hA W pos u eN _ _ ν hν _ _ _ _
      (htv _) (htv _) (hcons _ hzz.1) (hcons _ hzz.2))
    (closedLegsCombine_of_commutingLegs C f conj s laws CL C₀ A readers hreaders code hr _ _ hD₂ _ hL)
  intro z₁ z₂ z₃ h₁ h₂ h₃
  obtain ⟨⟨d₁, d₂⟩, hne⟩ := h z₁ z₂ z₃ ⟨⟨h₁.1, h₁.2.1⟩, h₁.2.2⟩ ⟨⟨h₂.1, h₂.2.1⟩, h₂.2.2⟩ ⟨⟨h₃.1, h₃.2.1⟩, h₃.2.2⟩
  exact ⟨d₁, d₂, hne⟩

include laws₀ in
/-- **The support of the diagonal of the pair test is preserved** (Lemma 12.7: `G(λ, λ) > 0` exactly for a nonzero row):
the tuples of a preserved domain at which the loop-enclosed pair test at their reading does not vanish form a preserved
relation, under the hypotheses of `routeGadgetPair_support_preserved`. -/
theorem routeGadgetDiag_support_preserved (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))} {N : ℕ}
    (tv : (Fin N → Fin q) → TSel readers) (htv : ∀ z, (tv z).letters = v)
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE u))
    (hν : IsOnes _ ν) (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN)
    (hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers
        (leftLift (routeLifted C f conj s).σ W 1) eN (ℓ₀ z))
    (hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op
      (leftLift (routeLifted C f conj s).σ W 1) eN D ℓ₀)
    (hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op
      (leftLift (routeLifted C f conj s).σ W 1) (readsOn (S := routeSignatureM C₀ f conj) v) D
      (fun z => selReadsLabelsOn v (tv z) (htv z))) :
    PreservesRelation op (fun z : Fin N → Fin q => D z ∧
      routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
        (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN) (routeGadgetMask C f conj s laws C₀ laws₀ A K W u eN)
        (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
          (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN)
          (routeGadgetPairLabels C f conj s laws C₀ laws₀ A act readers hreaders K W pos u eN ν
            (tv z) (tv z) (htv _) (htv _) (ℓ₀ z) (ℓ₀ z))) ≠ 0) := by
  have h := routeGadgetPair_support_preserved C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT mate
    hf₀ hf φ hφ H hrd hmal hfam W pos u tv htv eN ν hν D hD ℓ₀ hcons hcomm hreads
  have hc : ∀ z₁ z₂ z₃ : Fin N → Fin q,
      (fun i => op (Fin.append z₁ z₁ i) (Fin.append z₂ z₂ i) (Fin.append z₃ z₃ i)) =
        Fin.append (fun i => op (z₁ i) (z₂ i) (z₃ i)) (fun i => op (z₁ i) (z₂ i) (z₃ i)) := by
    intro z₁ z₂ z₃
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  intro z₁ z₂ z₃ h₁ h₂ h₃
  have := h (Fin.append z₁ z₁) (Fin.append z₂ z₂) (Fin.append z₃ z₃)
    (by simp only [routePairFst_append, routePairSnd_append]; exact ⟨h₁.1, h₁.1, h₁.2⟩)
    (by simp only [routePairFst_append, routePairSnd_append]; exact ⟨h₂.1, h₂.1, h₂.2⟩)
    (by simp only [routePairFst_append, routePairSnd_append]; exact ⟨h₃.1, h₃.1, h₃.2⟩)
  simp only [hc, routePairFst_append, routePairSnd_append] at this
  exact ⟨this.1, this.2.2⟩

end SymPlGH.Record.Direct

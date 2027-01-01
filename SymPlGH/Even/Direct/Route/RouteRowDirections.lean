module

public import SymPlGH.Even.Direct.Route.RouteNodeRows
public import SymPlGH.Evaluation.Odd.Record.Row.RowShared
public import SymPlGH.Evaluation.Odd.Record.ProbePairKernel

/-!
# The direction fibres of the rows of the nodes of the route at bounded ports

Lemma 14.36 (the direction fibres at a column are the fibres of the map sending a label to the representative of
the row of the node there, with the congruence of Lemma 12.7), Lemma 12.7 (the doubled test `G(λ, μ)`: on nonzero rows
positive exactly for parallel rows of one summand), Lemma 15.21, Lemma 14.37 (the rows in the orthogonal sum over all
slot choices), read in the labelled frame of Section 13.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ} {q d : ℕ} (CL : RecordCodeLegs R laws q)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (op : Fin q → Fin q → Fin q → Fin q)

/-- **Commuting legs pull back along a map of tuples that commutes with the operation**, from a domain to a domain
carried into it. -/
theorem commutingLegs_of_proj (ρ : H) {u v : List (Fin n)} (e : Expr S u v) {N N' : ℕ}
    (D : (Fin N → Fin q) → Prop) (D' : (Fin N' → Fin q) → Prop) (π : (Fin N' → Fin q) → Fin N → Fin q)
    (hπ : ∀ z₁ z₂ z₃, π (combineTuple op z₁ z₂ z₃) = combineTuple op (π z₁) (π z₂) (π z₃))
    (hD : ∀ z, D' z → D (π z)) (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e)
    (h : T.CommutingLegs CL code hr mat A op ρ e D lab) :
    T.CommutingLegs CL code hr mat A op ρ e D' (fun z => lab (π z)) := by
  intro j hj hfree
  obtain ⟨B, hBc, hB⟩ := h j hj hfree
  refine ⟨fun z => B (π z), fun z₁ z₂ z₃ d₁ d₂ d₃ => ?_, fun z hz => hB (π z) (hD z hz)⟩
  dsimp only
  rw [hπ]
  exact hBc _ _ _ (hD _ d₁) (hD _ d₂) (hD _ d₃)

end LiftedLetters

/-! ## Reduced banks and parallel vectors -/

section Bank

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}

end Bank

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (bentProbe bentProbeLabels selReadsLabelsOn IsOnes)
open SymPlGH.Evaluation.Odd.Overlap (OneNonzeroValue)
open scoped Kronecker ComplexOrder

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

/-! ## The doubled probe test at two readings -/

/-- A nonzero multiple of a scaled member of a closed family, or of zero, is again one. -/
theorem scaled_smul_or_zero {dd m : ℕ} {P : _} (family : ClosedRecordFamily (d := dd) P)
    {F : (Fin m → Fin dd) → P.K} (hF : F = 0 ∨ F ∈ family.scaled.functions m) {c : P.K} (hc : c ≠ 0) :
    c • F = 0 ∨ c • F ∈ family.scaled.functions m := by
  rcases hF with h0 | ⟨z, hz, g, hg, rfl⟩
  · left
    rw [h0, smul_zero]
  · right
    exact ⟨c * z, mul_ne_zero hc hz, g, hg, smul_smul c z g⟩

/-- **The record of the loop-enclosed kernel test of a state at two labellings is the kernel at the block of the loop,
with a positive weight** (Lemma 12.7 and Section 13), for every state of the route. -/
theorem routeStateKern_record_eq {M : MoritaLines (C.datum f conj) laws} (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (hline : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1), M.isLine x)
    {w : List (Fin (2 * names.length))} (P : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] w)
    (b : Fin M.blocks)
    (hb : M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)) pos)
      M.readingBlock = some b)
    (μ lam : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers P) :
    routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
        (K.loopS W (routeKernelE C f conj s C₀ laws₀ P))
        (loopM W (routeKernelE C f conj s C₀ laws₀ P)
          ((routeMirrors C f conj s C₀ laws₀).kernelMask P (routeMirrors_good C f conj s C₀ laws₀ _)))
        (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
          (K.loopS W (routeKernelE C f conj s C₀ laws₀ P))
          (K.loopLS hreaders W (leftLift (routeLifted C f conj s).σ W 1) pos
            ((routeMirrors C f conj s C₀ laws₀).kernelLabels (routeLifted C f conj s).σ act
              (leftLift (routeLifted C f conj s).σ W 1) P (routeMirrors_good C f conj s C₀ laws₀ _) μ lam))) =
      (routeLifted C f conj s).selWeight M W (leftLift (routeLifted C f conj s).σ W 1) pos b M.readingBlock *
        twKernAt (C.datum f conj) laws (routeLifted C f conj s) (routeMatM C₀ f conj) A readers
          ((routeLifted C f conj s).liftedReader readers hreaders) M (leftLift (routeLifted C f conj s).σ W 1) b P
          μ lam := by
  rw [routeClosedRecord_legs, K.twRecord_loopKernel (routeMirrors C f conj s C₀ laws₀) hA hT M W pos hline _
    (routeMirrors_good C f conj s C₀ laws₀ _) μ lam]
  rw [Finset.sum_eq_single b (fun c _ hc => by rw [ite_eq_right fun e => hc (Option.some.inj (e.symm.trans hb)),
    zero_mul]) (by simp), ite_eq_left hb]

include laws₀ code hr K in
/-- **The kernel of a state of the route at the block of a loop has one nonzero value on the readings of one list**
(Lemma 15.21): it is, up to the positive weight of the loop, the record of a closed test of the route, a scaled
member of the family of the labelled frame. -/
theorem routeStateKern_oneNonzeroValue {M : MoritaLines (C.datum f conj) laws}
    (hA : TwistLaws (C.datum f conj) A act) (hT : TwistsLetters A (routeLifted C f conj s) laws)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d)
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions (q * q)).Finite)
    (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (hline : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1), M.isLine x)
    {w : List (Fin (2 * names.length))} (P : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] w)
    (b : Fin M.blocks)
    (hb : M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)) pos)
      M.readingBlock = some b) (t : (C.datum f conj).Perms) :
    OneNonzeroValue fun (x y : {ℓ // (twGramKernelAt (C.datum f conj) laws (routeLifted C f conj s)
        (routeMatM C₀ f conj) A readers ((routeLifted C f conj s).liftedReader readers hreaders) M hA
        ((routeLifted C f conj s).rightLin_liftedReader laws readers hreaders)
        (leftLift (routeLifted C f conj s).σ W 1) b P).top ℓ = t}) =>
      L.complexEmbedding ((twGramKernelAt (C.datum f conj) laws (routeLifted C f conj s) (routeMatM C₀ f conj) A
        readers ((routeLifted C f conj s).liftedReader readers hreaders) M hA
        ((routeLifted C f conj s).rightLin_liftedReader laws readers hreaders)
        (leftLift (routeLifted C f conj s).σ W 1) b P).kern y.1 x.1) := by
  have hw0 := LoopCaps.selWeight_pos_line (T := routeLifted C f conj s) M W (leftLift (routeLifted C f conj s).σ W 1)
    pos hline hb
  have hw : (routeLifted C f conj s).selWeight M W (leftLift (routeLifted C f conj s).σ W 1) pos b
      M.readingBlock ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hw0
    exact lt_irrefl _ hw0
  refine GramKernel.oneNonzeroValue_of_member (P := L.toMatrixValuePresentation q) (embP := L.complexEmbedding)
    _ (emb_trace_twColMat_pos (T := routeLifted C f conj s) M b) (twPlanarFamily CL A act) finite t
    (F := ((routeLifted C f conj s).selWeight M W (leftLift (routeLifted C f conj s).σ W 1) pos b
      M.readingBlock)⁻¹ • routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
        (K.loopS W (routeKernelE C f conj s C₀ laws₀ P))
        (loopM W (routeKernelE C f conj s C₀ laws₀ P)
          ((routeMirrors C f conj s C₀ laws₀).kernelMask P (routeMirrors_good C f conj s C₀ laws₀ _))))
    ?_ (fun μ lam => routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
      (K.loopS W (routeKernelE C f conj s C₀ laws₀ P))
      (K.loopLS hreaders W (leftLift (routeLifted C f conj s).σ W 1) pos
        ((routeMirrors C f conj s C₀ laws₀).kernelLabels (routeLifted C f conj s).σ act
          (leftLift (routeLifted C f conj s).σ W 1) P (routeMirrors_good C f conj s C₀ laws₀ _) μ lam))) ?_
  · exact scaled_smul_or_zero (twPlanarFamily CL A act)
      (routeClosedRecord_mem C f conj s laws CL C₀ A act readers hreaders code hr hA mate hf₀ hf φ hφ H hrd
        (K.loopS W (routeKernelE C f conj s C₀ laws₀ P))
        (loopM W (routeKernelE C f conj s C₀ laws₀ P)
          ((routeMirrors C f conj s C₀ laws₀).kernelMask P (routeMirrors_good C f conj s C₀ laws₀ _))))
      (inv_ne_zero hw)
  · intro μ lam _ _
    rw [Pi.smul_apply, smul_eq_mul, routeStateKern_record_eq C f conj s laws CL C₀ laws₀ A act readers hreaders
      code hr K hA hT W pos hline P b hb μ lam, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    rfl

/-! ## The doubled relation of two readings read from the tuple -/

/-- The first tuple of a pair of tuples. -/
def routePairFst {N q : ℕ} (zz : Fin (N + N) → Fin q) : Fin N → Fin q := fun i => zz (Fin.castAdd N i)

/-- The second tuple of a pair of tuples. -/
def routePairSnd {N q : ℕ} (zz : Fin (N + N) → Fin q) : Fin N → Fin q := fun i => zz (Fin.natAdd N i)

/-- The first part of an appended pair is the first part. -/
theorem routePairFst_append {N q : ℕ} (z z' : Fin N → Fin q) : routePairFst (Fin.append z z') = z := by
  funext i
  exact Fin.append_left z z' i

/-- The second part of an appended pair is the second part. -/
theorem routePairSnd_append {N q : ℕ} (z z' : Fin N → Fin q) : routePairSnd (Fin.append z z') = z' := by
  funext i
  exact Fin.append_right z z' i

/-! ## The label of the direction fibres -/

end SymPlGH.Record.Direct

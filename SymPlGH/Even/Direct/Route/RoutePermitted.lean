module

public import SymPlGH.Even.Direct.Route.RouteLoopCaps
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelRoute
public import SymPlGH.Evaluation.Odd.Record.PermittedLoop
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftMapSig

/-!
# The permitted lists of the route are preserved

Section 13 (the supports are the required unions over `B_f`), read in the labelled frame of Section 13.

For the route, the untyped datum `C₀` read through the lifted letters of the typed datum `C`, the test of the permitted
lists of a coupon of the untyped signature at a class of `C_0` is built over the signature with mirrors: the kit of the
loop transport is `routeLoopCaps`, the mirrors are `routeMirrors`, and the coupon is kept (`RecordDatum.embedIdx`): its
value at the unit is that of its image in the signature with mirrors (`routeUnitL_toMirrors`), so it has the columns of
the kept coupon.
The record of the test is zero or a scaled member of the family of the labelled frame (`liftRecordMem`), so every
operation preserving the supports of the members of that family preserves the slot blocks of the permitted lists.

* `routeTwColumnNonzero_embedIdx`, `routePermitted_embedIdx`: the columns and the permitted lists of a coupon of the
  untyped signature are those of the kept coupon in the signature with mirrors;
* `routePermitted_preserved`: every operation preserving the supports of the members of the family of the labelled
  frame on the slot legs preserves the slot blocks of the permitted lists of every coupon at every class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf))
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)
  (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  (M : MoritaLines (C.datum f conj) laws)

/-- **The columns of a coupon of the untyped signature are those of the kept coupon** in the signature with mirrors:
the value at the unit of the coupon is that of its image (`routeUnitL_toMirrors`), the kept coupon read along the
equalities of its words. -/
theorem routeTwColumnNonzero_embedIdx (k : Fin (routeSignature C₀ f conj).coupons) (ρ : Equiv.Perm R)
    (g : (C.datum f conj).Perms) (c : Fin M.blocks) :
    twColumnNonzero (C.datum f conj) laws (routeLifted C f conj s) (routeMatM C₀ f conj) A readers
        ((routeLifted C f conj s).liftedReader readers hreaders) M ((C₀.datum f conj).embedIdx k) ρ g c ↔
      twColumnNonzero (C.datum f conj) laws (routeLifted C f conj s) (routeMat C₀ f conj) A readers
        ((routeLifted C f conj s).liftedReader readers hreaders) M k ρ g c := by
  have key : ∀ {a b u v : List (Fin (2 * names.length))} (ha : a = u) (hb : b = v)
      (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) a b)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E)
      (N : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K),
      (routeLifted C f conj s).unitL laws (routeMatM C₀ f conj) A readers hreaders ρ
          (hb ▸ ha ▸ E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
          (cast (SymPlGH.Evaluation.Odd.Record.Expr.labels_cast (C.datum f conj).Perms readers ha hb E).symm ℓ) *
          (N ⊗ₖ (1 : Matrix (WordIdx (routeLifted C f conj s).dim u) (WordIdx (routeLifted C f conj s).dim u) L.K)) ≠
            0 ↔
        (routeLifted C f conj s).unitL laws (routeMatM C₀ f conj) A readers hreaders ρ E ℓ *
          (N ⊗ₖ (1 : Matrix (WordIdx (routeLifted C f conj s).dim a) (WordIdx (routeLifted C f conj s).dim a) L.K)) ≠
            0 := by
    intro a b u v ha hb E ℓ N
    subst ha hb
    exact Iff.rfl
  have h1 := key ((C₀.datum f conj).input_embedIdx k) ((C₀.datum f conj).output_embedIdx k)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon ((C₀.datum f conj).embedIdx k)) g
    ((C.datum f conj).leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩))
  unfold twColumnNonzero
  rw [(routeLifted C f conj s).twX_eq_unitL (routeMatM C₀ f conj) A readers hreaders,
    (routeLifted C f conj s).twX_eq_unitL (routeMat C₀ f conj) A readers hreaders,
    ← routeUnitL_toMirrors C f conj s laws C₀ A readers hreaders ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g]
  exact h1.symm

/-- **The permitted lists of a coupon of the untyped signature are those of the kept coupon** in the signature with
mirrors. -/
theorem routePermitted_embedIdx (k : Fin (routeSignature C₀ f conj).coupons)
    (β : (routeLifted C f conj s).ExtClass M) :
    (routeLifted C f conj s).permitted M (routeMatM C₀ f conj) A readers
        ((routeLifted C f conj s).liftedReader readers hreaders) ((C₀.datum f conj).embedIdx k) β =
      (routeLifted C f conj s).permitted M (routeMat C₀ f conj) A readers
        ((routeLifted C f conj s).liftedReader readers hreaders) k β := by
  have hin : (routeSignatureM C₀ f conj).input ((C₀.datum f conj).embedIdx k) = (routeSignature C₀ f conj).input k :=
    (C₀.datum f conj).input_embedIdx k
  ext g
  unfold LiftedLetters.permitted
  simp only [Set.mem_ofPred_eq, hin]
  exact exists_congr fun c => and_congr Iff.rfl
    (routeTwColumnNonzero_embedIdx C C₀ f conj s laws A readers hreaders M k β.lift g c)

/-- **The permitted lists of the route are preserved** (Section 13): with twists satisfying the twist laws and
twisting the letters, the typed datum carrying the typed coupons of the untyped datum, and reader counts below the
code size, every operation preserving the supports of the members of the family of the labelled frame on the slot legs
preserves the slot blocks of the permitted lists of every coupon of the untyped signature at every class of `C_0`. -/
theorem routePermitted_preserved (laws₀ : (C₀.datum f conj).Laws) {q d : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
    {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms} (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (code : (C.datum f conj).Perms ↪ Fin d)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q}
    (hop : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (k : Fin (routeSignature C₀ f conj).coupons) (β : (routeLifted C f conj s).ExtClass M) :
    PreservesRelation op (SlotBlockRel (C.datum f conj) hq
      ((routeLifted C f conj s).permitted M (routeMat C₀ f conj) A readers
        ((routeLifted C f conj s).liftedReader readers hreaders) k β)) := by
  rw [← routePermitted_embedIdx C C₀ f conj s laws A readers hreaders M k β]
  have hw : dualRev (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).dual
      (dualRev dualAt ((routeSignatureM C₀ f conj).input ((C₀.datum f conj).embedIdx k))) =
        (routeSignatureM C₀ f conj).input ((C₀.datum f conj).embedIdx k) :=
    dualRev_dualRev dualAt EvenDatumCore.dualAt_dualAt _
  obtain ⟨W, hW⟩ := LiftedLetters.ExtClass.exists_word
    (LiftedLetters.ExtClass.word ((routeSignatureM C₀ f conj).input ((C₀.datum f conj).embedIdx k)) β)
  have hr : ∀ a, readers a ≤ d := fun a => by
    rw [← hreaders 1 a]
    exact hrd _
  have hP := routeMirrors_good C f conj s C₀ laws₀
    (Expr.bentE (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).dual
      (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).cupE ((C₀.datum f conj).embedIdx k) _ hw)
  exact (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).permitted_preserved
    (routeMirrors C f conj s C₀ laws₀) M hq hA hT hop code hr ((C₀.datum f conj).embedIdx k) _ hw hP β W hW
    (liftRecordMem C f conj s laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) C₀ A act hA mate hf₀ hf φ hφ H
      readers hreaders code hrd
      ((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).permTestE (routeMirrors C f conj s C₀ laws₀)
        ((C₀.datum f conj).embedIdx k) _ hw hP W)
      ((routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).permTestMask (routeMirrors C f conj s C₀ laws₀)
        ((C₀.datum f conj).embedIdx k) _ hw hP W))

end SymPlGH.Record.Direct

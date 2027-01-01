module

public import SymPlGH.Even.Direct.Route.RouteGadgetPairs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreNativeOf

/-!
# The support and the directions of a visit of a core at a reached column of the route

Lemma 14.36 (the support at a node is preserved by phi_kappa, and so are, at a bounded port, the direction fibres;
these are the fibres of the representative of the value at the node, with the congruence of Lemma 12.7), Lemma 12.7,
at the enlarged ports of Lemma 14.37.

At a visit of a core and a column reached by a word of line letters, the entries of the probe evaluator represent the
probe rows of the value of a node of the route at the lifts (Section 14; the node twisted or not), at the
readings of the tuples and after the input list `α_h A_s` of the visit. The input list is invertible, so these rows
vanish and are parallel exactly when the rows at the list `1` do (`mrow_mul_eq_zero_iff`, `mrow_mul_smul_iff`). The
pair test of the node (`routeGadgetE`) then gives the two facts of `CoreNative` at the visit and the column
(`routeCore_closed_congruent`):

* the support is preserved: on the domain it is the diagonal of the pair test (`gadget_record_diag_ne_zero_iff`),
  a preserved relation (`routeGadgetDiag_support_preserved`);
* the label of the directions is a congruence of the support: the pair test is preserved on pairs
  (`routeGadgetPair_support_preserved`) and, on the slices of the top label and the twist, holds exactly at the pairs
  of parallel rows (`gadget_record_ne_zero_iff_mrow`); the bank has one representative of every line
  (`dirLabel_congruence`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn IsOnes)
open SymPlGH.Evaluation.Odd.Overlap (OneNonzeroValue)
open SymPlGH.Core (LabelCongruence)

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

include laws₀ in
/-- **The support of a visit of a core at a reached column is preserved, and the label of its directions is a
congruence of the support** (Lemmas 12.7, 14.36 and 14.37; the fields `closed` and `congruent` of `CoreNative` at
the visit and the column): when the entries of the probe evaluator represent the probe rows of the value of a node
at the lifts at the readings of the tuples, after the input list of the visit, the top label of the visit is the
label at the root of the node, the legs of the node and of the layer of readers of its output commute with the
operation, the kernel of the pair test has one nonzero value (Lemma 12.7), the top label and the twist are
congruences of the support, and the bank has one representative of every line. -/
theorem routeCore_closed_congruent (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n' d' : ℕ} {S' : CouponSignature n'} {H' : Type} [Group H']
    {readers' : Fin n' → ℕ}
    {mv : (C.datum f conj).Perms → H' → List (Σ a : Fin n', Fin (readers' a)) →
      List (Σ a : Fin n', Fin (readers' a))}
    {N : ℕ} (Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q))
    (Ev : CoreEval Wk M hsize Λ val)
    (ok : H' → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    (vis : CoreVisit.Of Wk) (col : Fin M.blocks)
    (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (hline : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1), M.isLine x)
    (hc : M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)) pos)
      M.readingBlock = some col)
    (u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) (sT : Equiv.Perm R)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE u))
    (hν : IsOnes _ ν) (tv : (Fin N → Fin q) → TSel readers) (htv : ∀ z, (tv z).letters = v)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN)
    (hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers
        (leftLift (routeLifted C f conj s).σ W 1) eN (ℓ₀ z))
    (hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op
      (leftLift (routeLifted C f conj s).σ W 1) eN D ℓ₀)
    (hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op
      (leftLift (routeLifted C f conj s).σ W 1) (readsOn (S := routeSignatureM C₀ f conj) v) D
      (fun z => selReadsLabelsOn v (tv z) (htv z)))
    (hl : ∀ z, D z → ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders (tv z)
      (leftLift (routeLifted C f conj s).σ v (leftLift (routeLifted C f conj s).σ W 1)), M.isLine x.1)
    (hrep : ∀ z, ok vis.row.ρ col → D z →
      Ev.P.Represents (CoreVisit.entryOf Wk Ev vis z col)
        (ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
            (leftLift (routeLifted C f conj s).σ u (leftLift (routeLifted C f conj s).σ W 1) * sT)
            (leftLift (routeLifted C f conj s).σ W 1) eN (ℓ₀ z) (vis.tw z) sT)
          ((routeLifted C f conj s).selWord readers hreaders (tv z)
            (leftLift (routeLifted C f conj s).σ v (leftLift (routeLifted C f conj s).σ W 1)))
          ((routeLifted C f conj s).letters_selWord readers hreaders (tv z)
            (leftLift (routeLifted C f conj s).σ v (leftLift (routeLifted C f conj s).σ W 1)) (htv z)) col))
    (htop : ∀ z, D z → CoreVisit.topOf Wk vis z = SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z))
    (hR1 : ∀ z', D z' → OneNonzeroValue fun (x y : {l // (twGramKernelAt (C.datum f conj) laws
        (routeLifted C f conj s) (routeMatM C₀ f conj) A readers ((routeLifted C f conj s).liftedReader readers
            hreaders)
        M hA ((routeLifted C f conj s).rightLin_liftedReader laws readers hreaders)
        (leftLift (routeLifted C f conj s).σ W 1) col (routeGadgetState C f conj s laws C₀ laws₀ A K u eN)).top l =
          twTopLabel readers (routeGadgetState C f conj s laws C₀ laws₀ A K u eN)
            (K.gadgetLabels (act := act) (routeMirrors C f conj s C₀ laws₀) (leftLift (routeLifted C f conj s).σ W 1)
              u eN (routeMirrors_good C f conj s C₀ laws₀ _) ν (ℓ₀ z') (tv z') (htv z'))}) =>
      L.complexEmbedding ((twGramKernelAt (C.datum f conj) laws (routeLifted C f conj s) (routeMatM C₀ f conj) A
        readers ((routeLifted C f conj s).liftedReader readers hreaders) M hA
        ((routeLifted C f conj s).rightLin_liftedReader laws readers hreaders)
        (leftLift (routeLifted C f conj s).σ W 1) col (routeGadgetState C f conj s laws C₀ laws₀ A K u eN)).kern
          y.1 x.1))
    (htopc : LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) (CoreVisit.topOf Wk vis))
    (htwc : LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) vis.tw)
    (hred : ReducedFamily L.K Ev.P.rep) :
    PreservesRelation op (CoreVisit.entryNZ Wk Ev ok D vis col) ∧
      LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) (dirLabel Wk Ev vis col) := by
  -- the rows of the visit at the tuples, and the rows of the values at the list `1`
  set x : (Fin N → Fin q) → M.PRow := fun z => ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A
      readers hreaders (leftLift (routeLifted C f conj s).σ u (leftLift (routeLifted C f conj s).σ W 1) * sT) (leftLift
          (routeLifted C f conj s).σ W 1) eN (ℓ₀ z) (vis.tw z) sT)
    ((routeLifted C f conj s).selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v (leftLift
        (routeLifted C f conj s).σ W 1)))
    ((routeLifted C f conj s).letters_selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v (leftLift
        (routeLifted C f conj s).σ W 1))
      (htv z)) col with hx
  set x₁ : (Fin N → Fin q) → M.PRow := fun z => ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj)
      A readers hreaders (leftLift (routeLifted C f conj s).σ u (leftLift (routeLifted C f conj s).σ W 1)) (leftLift
          (routeLifted C f conj s).σ W 1) eN (ℓ₀ z) 1 1)
    ((routeLifted C f conj s).selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v (leftLift
        (routeLifted C f conj s).σ W 1)))
    ((routeLifted C f conj s).letters_selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v (leftLift
        (routeLifted C f conj s).σ W 1))
      (htv z)) col with hx₁
  -- the input list of the visit is invertible
  have hΨ := fun h' : (C.datum f conj).Perms => (routeLifted C f conj s).twistMat_mul_inv (laws := laws) hA u
    (leftLift (routeLifted C f conj s).σ u (leftLift (routeLifted C f conj s).σ W 1)) (leftLift (routeLifted C f conj
        s).σ u (leftLift (routeLifted C f conj s).σ W 1) * sT) h' sT
  have hxx : ∀ z, x z = ML.mrow (((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
      (leftLift (routeLifted C f conj s).σ u (leftLift (routeLifted C f conj s).σ W 1)) (leftLift (routeLifted C f conj
          s).σ W 1) eN (ℓ₀ z) 1 1) * (routeLifted C f conj s).twistMat A u
        (leftLift (routeLifted C f conj s).σ u (leftLift (routeLifted C f conj s).σ W 1)) (leftLift (routeLifted C f
            conj s).σ u (leftLift (routeLifted C f conj s).σ W 1) * sT) (vis.tw z) sT)
      ((routeLifted C f conj s).selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v (leftLift
          (routeLifted C f conj s).σ W 1)))
      ((routeLifted C f conj s).letters_selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v
          (leftLift (routeLifted C f conj s).σ W 1))
        (htv z)) col := by
    intro z
    rw [hx]
    exact congrArg (fun V => ML.mrow V _ _ col) ((routeLifted C f conj s).typedVal_eq_mul_twistMat (laws := laws)
      (mat := routeMatM C₀ f conj) (readers := readers) (hreaders := hreaders) hA _ _ eN (ℓ₀ z) (vis.tw z) sT)
  have hx0 : ∀ z, x z ≠ 0 ↔ M.prowAt ((routeLifted C f conj s).word u (leftLift (routeLifted C f conj s).σ u (leftLift
      (routeLifted C f conj s).σ W 1)))
      (x₁ z) ≠ 0 := by
    intro z
    rw [hxx z, hx₁]
    exact ((ML.mrow_mul_eq_zero_iff _ _ _ (hΨ (vis.tw z)) _ _ col).not).trans
      ((ML.mrow_eq_zero_iff_mrowAt _ _ _ col).not)
  -- the record of the pair test at two tuples is the record of the gadget
  have hrec : ∀ z z', routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
      (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN) (routeGadgetMask C f conj s laws C₀ laws₀ A K W u eN)
      (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
        (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN)
        (routeGadgetPairLabels C f conj s laws C₀ laws₀ A act readers hreaders K W pos u eN ν
          (tv z) (tv z') (htv _) (htv _) (ℓ₀ z) (ℓ₀ z'))) =
      K.gadgetRecord (act := act) (hreaders := hreaders) (routeMirrors C f conj s C₀ laws₀) W pos u eN
          (routeMirrors_good C f conj s C₀ laws₀ _)
        (routeMirrors_good C f conj s C₀ laws₀ _) ν (ℓ₀ z) (ℓ₀ z') (tv z) (tv z') (htv z) (htv z') := by
    intro z z'
    rw [routeClosedRecord_legs]
  -- the diagonal: the support
  have hΔx : ∀ z, ok vis.row.ρ col → D z → (routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
      (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN) (routeGadgetMask C f conj s laws C₀ laws₀ A K W u eN)
      (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
        (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN)
        (routeGadgetPairLabels C f conj s laws C₀ laws₀ A act readers hreaders K W pos u eN ν
          (tv z) (tv z) (htv _) (htv _) (ℓ₀ z) (ℓ₀ z))) ≠ 0 ↔ x z ≠ 0) := by
    intro z _ hz
    rw [hrec, K.gadget_record_diag_ne_zero_iff (routeMirrors C f conj s C₀ laws₀) hA hT ML W pos hline col hc u eN
        _ _ ν hν (ℓ₀ z) (tv z) (htv z) (hl z hz) (hR1 z hz), hx0 z]
  have hclosed := entryNZ_preserved_of_diag Wk Ev ok D op vis col x hrep _
    (routeGadgetDiag_support_preserved C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT mate hf₀ hf
      φ hφ H hrd hmal hfam W pos u tv htv eN ν hν D hD ℓ₀ hcons hcomm hreads) hΔx
  refine ⟨hclosed, ?_⟩
  -- the pairs: the directions
  have hpair := routeGadgetPair_support_preserved C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT
    mate hf₀ hf φ hφ H hrd hmal hfam W pos u tv htv eN ν hν D hD ℓ₀ hcons hcomm hreads
  refine dirLabel_congruence Wk Ev ok D op vis col hclosed htopc htwc x (fun z hz => hrep z hz.1 hz.2.1) hred
    (fun z z' => D z ∧ D z' ∧ routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
      (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN) (routeGadgetMask C f conj s laws C₀ laws₀ A K W u eN)
      (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
        (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN)
        (routeGadgetPairLabels C f conj s laws C₀ laws₀ A act readers hreaders K W pos u eN ν
          (tv z) (tv z') (htv _) (htv _) (ℓ₀ z) (ℓ₀ z'))) ≠ 0) ?_ ?_
  · intro a b c' a' b' c'' ha hb hc'
    have happ : ∀ z₁ z₂ z₃ z₁' z₂' z₃' : Fin N → Fin q,
        (fun i => op (Fin.append z₁ z₁' i) (Fin.append z₂ z₂' i) (Fin.append z₃ z₃' i)) =
          Fin.append (fun i => op (z₁ i) (z₂ i) (z₃ i)) (fun i => op (z₁' i) (z₂' i) (z₃' i)) := by
      intro z₁ z₂ z₃ z₁' z₂' z₃'
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
    have := hpair (Fin.append a a') (Fin.append b b') (Fin.append c' c'')
      (by simp only [routePairFst_append, routePairSnd_append]; exact ha)
      (by simp only [routePairFst_append, routePairSnd_append]; exact hb)
      (by simp only [routePairFst_append, routePairSnd_append]; exact hc')
    simp only [happ, routePairFst_append, routePairSnd_append] at this
    exact this
  · intro z z' hz hz' ht htw
    have hd := hz.2.1
    have hd' := hz'.2.1
    have hxz : x z ≠ 0 := ((entryNZ_iff_row Wk Ev ok D vis col x hrep z).mp hz).2.2
    have hxz' : x z' ≠ 0 := ((entryNZ_iff_row Wk Ev ok D vis col x hrep z').mp hz').2.2
    have hτ : SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z) =
        SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z') := by
      rw [← htop z hd, ← htop z' hd', ht]
    have hD1 := K.gadget_record_ne_zero_iff_mrow (routeMirrors C f conj s C₀ laws₀) hA hT ML W pos hline col hc u
      eN (routeMirrors_good C f conj s C₀ laws₀ _) (routeMirrors_good C f conj s C₀ laws₀ _) ν hν (ℓ₀ z) (ℓ₀ z')
      (tv z) (tv z') (htv z) (htv z') hτ (hl z hd) (hl z' hd') ((hx0 z).mp hxz) ((hx0 z').mp hxz') (hR1 z' hd')
    -- the rows at the input list of the visit are parallel exactly when those at the list `1` are
    have hpar : ∀ μ : L.K, x z = μ • x z' ↔ x₁ z = μ • x₁ z' := by
      intro μ
      rw [hxx z, hxx z', htw]
      exact ML.mrow_mul_smul_iff _ _ _ _ (hΨ (vis.tw z')) _ _ _ _ col μ
    constructor
    · rintro ⟨-, -, hne⟩
      rw [hrec] at hne
      obtain ⟨μ, hμ, hpar₁⟩ := hD1.mp hne
      exact ⟨μ, hμ, (hpar μ).mpr ((ML.mrow_smul_iff_mrowAt _ _ _ _ _ _ col μ).mpr hpar₁)⟩
    · rintro ⟨μ, hμ, hparx⟩
      refine ⟨hd, hd', ?_⟩
      rw [hrec]
      exact hD1.mpr ⟨μ, hμ, (ML.mrow_smul_iff_mrowAt _ _ _ _ _ _ col μ).mp ((hpar μ).mp hparx)⟩

end SymPlGH.Record.Direct

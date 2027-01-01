module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNative
public import SymPlGH.Evaluation.Odd.Record.StripDirections

/-!
# The directions of the bent strips of the transports of the route

Lemma 14.36 (at a bounded part of the boundary the direction classes at a column are the classes of the map sending a
tuple to the representative of the row, computed at a complete assignment by Lemma 14.37, on the support, with the
congruence of the positive tests; the pair test), Lemma 14.37 and Lemma 13.1, read in the labelled frame of
Lemma 14.24.

At a node of the route at the lift reached by a word of line letters, with readings and output selections at the
tuples, consistent labels of the top label `1`, and commuting legs, the representative index of its probe rows at the
list `1` at a reached column is a congruence of its support when the nonzero rows lie in the bank
(`routeNode_dirOf_congruent`): the diagonal of the pair test holds exactly where the row is nonzero and the pair test
exactly at the pairs of parallel rows (the gadget of the node enclosed in the loop of the reaching word,
`gadget_record_diag_ne_zero_iff`, `gadget_record_ne_zero_iff_mrow`), both preserved by the operation
(`routeGadgetDiag_support_preserved`, `routeGadgetPair_support_preserved`), the kernel of the pair test having one
nonzero value (`routeStateKern_oneNonzeroValue`).

The bent strip of a transport visit is such a node (`TransportStripRows`): at the lift of the visit, its rows at the
reached columns are represented by the strip entries and are the rows of the typed bent strip. The label of its
directions (`stripDir`, the representative index of the rows at the reached columns, the last index elsewhere) is the
index of the representative of the row (`TransportStripRows.stripDir_eq_iff`) and a congruence of its support
(`TransportStripRows.stripDir_congruent`).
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
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val) {N : ℕ}
  (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)

include laws₀ in
/-- **The representative index of the rows of a node of the route at a reached column is a congruence of its support**
(Lemmas 13.1 and 14.36): at the lift reached by a word of line letters, for a node with readings and output
selections at the tuples, consistent labels of the top label `1` and commuting legs, whose nonzero probe rows at the
list `1` lie in a reduced bank. -/
theorem routeNode_dirOf_congruent (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions (q * q)).Finite)
    (hD : PreservesRelation op D) (hred : ReducedFamily L.K P.rep) (col : Fin M.blocks)
    (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (hline : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1), M.isLine x)
    (hc : M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)) pos)
      M.readingBlock = some col)
    (u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v)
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
    (htop : ∀ z, D z → SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z) = 1)
    (x : (Fin N → Fin q) → M.PRow)
    (hx : ∀ z, D z → x z = ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
        (leftLift (routeLifted C f conj s).σ u (leftLift (routeLifted C f conj s).σ W 1))
        (leftLift (routeLifted C f conj s).σ W 1) eN (ℓ₀ z) 1 1)
      ((routeLifted C f conj s).selWord readers hreaders (tv z)
        (leftLift (routeLifted C f conj s).σ v (leftLift (routeLifted C f conj s).σ W 1)))
      ((routeLifted C f conj s).letters_selWord readers hreaders (tv z)
        (leftLift (routeLifted C f conj s).σ v (leftLift (routeLifted C f conj s).σ W 1)) (htv z)) col)
    (hin : ∀ z, D z → x z ≠ 0 → ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x z = μ • P.rep r) :
    PreservesRelation op (fun z => D z ∧ P.dirOf (x z) ≠ Fin.last _) ∧
      LabelCongruence op (fun z => D z ∧ P.dirOf (x z) ≠ Fin.last _) (fun z => P.dirOf (x z)) := by
  -- the kernel of the pair test has one nonzero value
  have hR1 := fun t => routeStateKern_oneNonzeroValue C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA
    hT mate hf₀ hf φ hφ H hrd finite W pos hline (routeGadgetState C f conj s laws C₀ laws₀ A K u eN) col hc t
  -- the rows vanish exactly when their restrictions to the input word do
  have hx0 : ∀ z, D z → (x z ≠ 0 ↔ M.prowAt ((routeLifted C f conj s).word u (leftLift (routeLifted C f conj s).σ u
      (leftLift (routeLifted C f conj s).σ W 1))) (x z) ≠ 0) := by
    intro z hz
    rw [hx z hz]
    exact (ML.mrow_eq_zero_iff_mrowAt _ _ _ col).not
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
  refine P.dirOf_congruence hred op D x hin
    (fun z => routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
      (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN) (routeGadgetMask C f conj s laws C₀ laws₀ A K W u eN)
      (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
        (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN)
        (routeGadgetPairLabels C f conj s laws C₀ laws₀ A act readers hreaders K W pos u eN ν
          (tv z) (tv z) (htv _) (htv _) (ℓ₀ z) (ℓ₀ z))) ≠ 0)
    (routeGadgetDiag_support_preserved C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT mate hf₀ hf
      φ hφ H hrd hmal hfam W pos u tv htv eN ν hν D hD ℓ₀ hcons hcomm hreads) ?_
    (fun z z' => D z ∧ D z' ∧ routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr
      (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN) (routeGadgetMask C f conj s laws C₀ laws₀ A K W u eN)
      (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr
        (routeGadgetE C f conj s laws C₀ laws₀ A K W u eN)
        (routeGadgetPairLabels C f conj s laws C₀ laws₀ A act readers hreaders K W pos u eN ν
          (tv z) (tv z') (htv _) (htv _) (ℓ₀ z) (ℓ₀ z'))) ≠ 0) ?_ ?_
  · -- the diagonal of the pair test is the support of the rows
    intro z hz
    rw [hrec, K.gadget_record_diag_ne_zero_iff (routeMirrors C f conj s C₀ laws₀) hA hT ML W pos hline col hc u eN
        _ _ ν hν (ℓ₀ z) (tv z) (htv z) (hl z hz) (hR1 _), hx0 z hz, hx z hz]
  · -- the pair test is preserved
    have hpair := routeGadgetPair_support_preserved C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT
      mate hf₀ hf φ hφ H hrd hmal hfam W pos u tv htv eN ν hν D hD ℓ₀ hcons hcomm hreads
    intro a b c' a' b' c'' ha hb hc'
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
  · -- the pair test holds exactly at the pairs of parallel rows
    intro z z' hd hd' hxz hxz'
    have hτ : SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z) =
        SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z') := by
      rw [htop z hd, htop z' hd']
    have hD1 := K.gadget_record_ne_zero_iff_mrow (routeMirrors C f conj s C₀ laws₀) hA hT ML W pos hline col hc u
      eN (routeMirrors_good C f conj s C₀ laws₀ _) (routeMirrors_good C f conj s C₀ laws₀ _) ν hν (ℓ₀ z) (ℓ₀ z')
      (tv z) (tv z') (htv z) (htv z') hτ (hl z hd) (hl z' hd')
      (by rw [← hx z hd]; exact (hx0 z hd).mp hxz) (by rw [← hx z' hd']; exact (hx0 z' hd').mp hxz') (hR1 _)
    constructor
    · rintro ⟨-, -, hne⟩
      rw [hrec] at hne
      obtain ⟨μ, hμ, hpar₁⟩ := hD1.mp hne
      refine ⟨μ, hμ, ?_⟩
      rw [hx z hd, hx z' hd']
      exact (ML.mrow_smul_iff_mrowAt _ _ _ _ _ _ col μ).mpr hpar₁
    · rintro ⟨μ, hμ, hparx⟩
      refine ⟨hd, hd', ?_⟩
      rw [hrec]
      rw [hx z hd, hx z' hd'] at hparx
      exact hD1.mpr ⟨μ, hμ, (ML.mrow_smul_iff_mrowAt _ _ _ _ _ _ col μ).mp hparx⟩

/-! ## The bent strips of the transports -/

/-- **The rows of the bent strip of a transport visit** (Lemma 14.37 at the lifts; Lemma 14.24): the bent
strip as a node of the route at the lift `l` of the visit, with readings and output selections at the tuples,
consistent labels of the top label `1`, commuting legs and output lines; the columns `okT` are reached at `l`, and at
them the probe rows of the node at the list `1` are represented by the strip entries `ent` and are the rows `x` of the
typed bent strip. -/
structure TransportStripRows (l : Equiv.Perm R) (okT : Fin M.blocks → Prop)
    (ent : Fin M.blocks → (Fin N → Fin q) → P.Entry) (x : Fin M.blocks → (Fin N → Fin q) → M.PRow) where
  u : List (Fin (2 * names.length))
  v : List (Fin (2 * names.length))
  eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v
  ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE u)
  hν : IsOnes _ ν
  tv : (Fin N → Fin q) → TSel readers
  htv : ∀ z, (tv z).letters = v
  ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN
  hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
    (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers l eN (ℓ₀ z)
  hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op l eN D ℓ₀
  hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op l
    (readsOn (S := routeSignatureM C₀ f conj) v) D (fun z => selReadsLabelsOn v (tv z) (htv z))
  hl : ∀ z, D z → ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders (tv z)
    (leftLift (routeLifted C f conj s).σ v l), M.isLine x.1
  htop : ∀ z, D z → SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z) = 1
  hreach : ∀ col, okT col → (routeLifted C f conj s).Reached M l col
  hrep : ∀ col z, okT col → D z → P.Represents (ent col z)
    (ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
        (leftLift (routeLifted C f conj s).σ u l) l eN (ℓ₀ z) 1 1)
      ((routeLifted C f conj s).selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v l))
      ((routeLifted C f conj s).letters_selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v l)
        (htv z)) col)
  hx : ∀ col z, okT col → D z →
    ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
        (leftLift (routeLifted C f conj s).σ u l) l eN (ℓ₀ z) 1 1)
      ((routeLifted C f conj s).selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v l))
      ((routeLifted C f conj s).letters_selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v l)
        (htv z)) col = x col z

variable {C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op}

include laws₀ in
/-- **The label of the directions of the bent strip of a transport visit is a congruence of its support**
(Lemma 14.36 at the enlarged ports, Lemma 15.21): at every column, the support of the label is preserved and the
label is a congruence of it, at the reached columns by `routeNode_dirOf_congruent` (the rows lie in the bank, being
represented by the strip entries), at the other columns the support being empty. -/
theorem TransportStripRows.stripDir_congruent {l : Equiv.Perm R} {okT : Fin M.blocks → Prop}
    {ent : Fin M.blocks → (Fin N → Fin q) → P.Entry} {x : Fin M.blocks → (Fin N → Fin q) → M.PRow}
    (Rt : TransportStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x)
    (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions (q * q)).Finite)
    (hD : PreservesRelation op D) (hred : ReducedFamily L.K P.rep) (col : Fin M.blocks) :
    PreservesRelation op (fun z => D z ∧ P.stripDir okT x col z ≠ Fin.last _) ∧
      LabelCongruence op (fun z => D z ∧ P.stripDir okT x col z ≠ Fin.last _) (P.stripDir okT x col) := by
  classical
  by_cases hok : okT col
  · have hdir : P.stripDir okT x col = fun z => P.dirOf (x col z) := by
      funext z
      exact P.stripDir_of_ok okT x hok z
    rw [hdir]
    obtain ⟨W, pos, hlift, hline, hc⟩ := Rt.hreach col hok
    have hrep := Rt.hrep
    have hx := Rt.hx
    have hcons := Rt.hcons
    have hcomm := Rt.hcomm
    have hreads := Rt.hreads
    have hl := Rt.hl
    subst hlift
    refine routeNode_dirOf_congruent C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K ML P D op hA hT mate
      hf₀ hf φ hφ H hrd hmal hfam finite hD hred col W pos hline hc Rt.u Rt.eN Rt.ν Rt.hν Rt.tv Rt.htv Rt.ℓ₀ hcons
      hcomm hreads hl Rt.htop (x col) (fun z hz => (hx col z hok hz).symm) ?_
    intro z hz hxz
    have hr := hrep col z hok hz
    rw [hx col z hok hz] at hr
    obtain ⟨g, r, hg⟩ := (P.represents_some_iff hr).mpr hxz
    have h := hr.2
    rw [hg] at h
    exact ⟨r, ((val g : L.Kˣ) : L.K), Units.ne_zero _, h.symm⟩
  · have hlast : ∀ z, P.stripDir okT x col z = Fin.last _ := fun z => P.stripDir_of_not_ok okT x hok z
    refine ⟨fun z₁ _ _ h₁ _ _ => absurd (hlast z₁) h₁.2, fun a _ _ _ _ _ ha => absurd (hlast a) ha.2⟩

end SymPlGH.Record.Direct

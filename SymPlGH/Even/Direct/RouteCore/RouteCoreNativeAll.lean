module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNative
public import SymPlGH.Evaluation.Odd.Record.Core.CoreNativeClass

/-!
# The native facts of the visits of a core of the route

Lemma 14.36 (the support at a node is preserved by phi_kappa, and so are, at a bounded port, the direction fibres; the
support of every test is a union of visible classes), Lemma 12.7, at the enlarged ports of Lemma 14.37.

At every visit of the nested fold of a core the entries of the probe evaluator represent the probe rows of the value
of a node of the route at the lifts (twisted or not), at the readings of the tuples, at the typed lift of the visit and
after its input list (`RouteVisitRows`: the node, its readings and output selections, their consistency, commuting legs
and lines, the representation, the top label and the congruences of the top label and the twist). Then the support of
every visit at every column is preserved and the label of its directions is a congruence
(`routeCore_closed_congruent_at`, the kernel of Lemma 12.7 from `routeStateKern_oneNonzeroValue`), and the support is
constant on the visible classes reached alike (`entryNZ_classConst`). With the identity of the word subdivisions
(Lemma 14.32) these are the facts of `CoreNative` (`routeCoreNative`).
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
/-- **`routeCore_closed_congruent` at the lift of a reaching word**: the facts of the visit stated at a lift `l`, the
left lift of the reaching word, with the kernel of Lemma 12.7 from `routeStateKern_oneNonzeroValue`. -/
theorem routeCore_closed_congruent_at (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions (q * q)).Finite)
    {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n' d' : ℕ} {S' : CouponSignature n'} {H' : Type} [Group H']
    {readers' : Fin n' → ℕ}
    {mv : (C.datum f conj).Perms → H' → List (Σ a : Fin n', Fin (readers' a)) →
      List (Σ a : Fin n', Fin (readers' a))}
    {N : ℕ} (Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q))
    (Ev : CoreEval Wk M hsize Λ val)
    (ok : H' → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    (vis : CoreVisit.Of Wk) (col : Fin M.blocks) (l : Equiv.Perm R)
    (W : List (Fin (2 * names.length)))
    (pos : (i : Fin ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)).get i)))
    (hlift : leftLift (routeLifted C f conj s).σ W 1 = l)
    (hline : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1), M.isLine x)
    (hc : M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W 1)) pos)
      M.readingBlock = some col)
    (u : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v) (sT : Equiv.Perm R)
    (ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE u))
    (hν : IsOnes _ ν) (tv : (Fin N → Fin q) → TSel readers) (htv : ∀ z, (tv z).letters = v)
    (ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN)
    (hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers l eN
        (ℓ₀ z))
    (hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op l eN D ℓ₀)
    (hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op l
      (readsOn (S := routeSignatureM C₀ f conj) v) D (fun z => selReadsLabelsOn v (tv z) (htv z)))
    (hl : ∀ z, D z → ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders (tv z)
      (leftLift (routeLifted C f conj s).σ v l), M.isLine x.1)
    (hrep : ∀ z, ok vis.row.ρ col → D z →
      Ev.P.Represents (CoreVisit.entryOf Wk Ev vis z col)
        (ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
            (leftLift (routeLifted C f conj s).σ u l * sT) l eN (ℓ₀ z) (vis.tw z) sT)
          ((routeLifted C f conj s).selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v l))
          ((routeLifted C f conj s).letters_selWord readers hreaders (tv z) (leftLift (routeLifted C f conj s).σ v l)
            (htv z)) col))
    (htop : ∀ z, D z → CoreVisit.topOf Wk vis z = SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z))
    (htopc : LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) (CoreVisit.topOf Wk vis))
    (htwc : LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) vis.tw)
    (hred : ReducedFamily L.K Ev.P.rep) :
    PreservesRelation op (CoreVisit.entryNZ Wk Ev ok D vis col) ∧
      LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) (dirLabel Wk Ev vis col) := by
  subst hlift
  exact routeCore_closed_congruent C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT mate hf₀ hf φ hφ
    H hrd hmal hfam ML Wk Ev ok D hD vis col W pos hline hc u eN sT ν hν tv htv ℓ₀ hcons hcomm hreads hl hrep
    htop (fun _ _ => routeStateKern_oneNonzeroValue C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA
      hT mate hf₀ hf φ hφ H hrd finite W pos hline (routeGadgetState C f conj s laws C₀ laws₀ A K u eN) col hc _)
    htopc htwc hred

variable {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n' d' : ℕ} {S' : CouponSignature n'} {H' : Type} [Group H']
  {readers' : Fin n' → ℕ}
  {mv : (C.datum f conj).Perms → H' → List (Σ a : Fin n', Fin (readers' a)) → List (Σ a : Fin n', Fin (readers' a))}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val)
  (ok : H' → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (liftOf : H' → Equiv.Perm R)

/-- **The rows of a visit of a core of the route** (Lemma 14.37): a node of the route with readings and output
selections at the tuples, consistent at the typed lift of the visit, with commuting legs and output lines, whose
value at the lifts has, after the input list `α_h A_(sT)` of the visit, the probe rows represented by the entries of
the visit at every reached column, whose label at the root is the top label of the visit, and whose top label and
twist are congruences of the supports of the visit. -/
structure RouteVisitRows (vis : CoreVisit.Of Wk) where
  u : List (Fin (2 * names.length))
  v : List (Fin (2 * names.length))
  eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) u v
  sT : Equiv.Perm R
  ν : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers (Bend.cupW K.dual K.cupE u)
  hν : IsOnes _ ν
  tv : (Fin N → Fin q) → TSel readers
  htv : ∀ z, (tv z).letters = v
  ℓ₀ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers eN
  hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
    (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers
      (liftOf vis.row.ρ) eN (ℓ₀ z)
  hcomm : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op (liftOf vis.row.ρ) eN D ℓ₀
  hreads : (routeLifted C f conj s).CommutingLegs CL code hr (routeMatM C₀ f conj) A op (liftOf vis.row.ρ)
    (readsOn (S := routeSignatureM C₀ f conj) v) D (fun z => selReadsLabelsOn v (tv z) (htv z))
  hl : ∀ z, D z → ∀ x ∈ (routeLifted C f conj s).selWord readers hreaders (tv z)
    (leftLift (routeLifted C f conj s).σ v (liftOf vis.row.ρ)), M.isLine x.1
  hrep : ∀ col z, ok vis.row.ρ col → D z →
    Ev.P.Represents (CoreVisit.entryOf Wk Ev vis z col)
      (ML.mrow ((routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders
          (leftLift (routeLifted C f conj s).σ u (liftOf vis.row.ρ) * sT) (liftOf vis.row.ρ) eN (ℓ₀ z) (vis.tw z) sT)
        ((routeLifted C f conj s).selWord readers hreaders (tv z)
          (leftLift (routeLifted C f conj s).σ v (liftOf vis.row.ρ)))
        ((routeLifted C f conj s).letters_selWord readers hreaders (tv z)
          (leftLift (routeLifted C f conj s).σ v (liftOf vis.row.ρ)) (htv z)) col)
  htop : ∀ z, D z → CoreVisit.topOf Wk vis z = SymPlGH.Evaluation.Odd.Record.Expr.top eN (ℓ₀ z)
  htopc : ∀ col, LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) (CoreVisit.topOf Wk vis)
  htwc : ∀ col, LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D vis col) vis.tw

include laws₀ in
/-- **The native facts of the visits of a core of the route** (Lemma 14.36; `CoreNative`): when every reached visit
read by the evaluator at its own entry (`CoreReachedE`) has its rows at its typed lift (`RouteVisitRows`), the child
of every subdivision is such a visit (`hchild`), a column reached at the lift of a visit is reached by a word of
line letters at its typed lift, two columns of one visible class are reached alike, and the word subdivisions
satisfy the identity of Lemma 14.32 on the diagonal `dg` (`hstrip`), the supports of these visits are preserved, the
labels of their directions are congruences, and their supports are constant on the visible classes. -/
theorem routeCoreNative (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) (hmal : IsMalTsev op)
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (finite : (projectiveRay (L.toMatrixValuePresentation q).K '' (twPlanarFamily CL A act).functions (q * q)).Finite)
    (hD : PreservesRelation op D) (hred : ReducedFamily L.K Ev.P.rep)
    {dual : Fin (2 * names.length) → Fin (2 * names.length)} (hL : (routeLifted C f conj s).TotalLines M dual)
    {localL stripL leafL : ℕ → Bool} {carries : Fin S'.coupons → Bool}
    {colMap : CoreVisit.Of Wk → (Fin N → Fin q) → Fin M.blocks → Option (Fin M.blocks)}
    {dg : CoreVisit.Of Wk → (Fin N → Fin q) → Prop} {u₀ : CoreVisit.Of Wk}
    (hok : ∀ ρ' col, ok ρ' col → (routeLifted C f conj s).Reached M (liftOf ρ') col)
    (rows : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w →
      RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w)
    (hokc : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → ∀ b b',
      (K.visibleClasses readers hreaders M hA hT hL).classOf (liftOf w.row.ρ) b =
        (K.visibleClasses readers hreaders M hA hT hL).classOf (liftOf w.row.ρ) b' →
      ((K.visibleClasses readers hreaders M hA hT hL).classOf (liftOf w.row.ρ) b).isSome →
        (ok w.row.ρ b ↔ ok w.row.ρ b'))
    (hstrip : ∀ w f₁ g₁, CoreReached Wk leafL carries u₀ w → w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok D w col z ↔ D z ∧ dg w z ∧ ∃ b, colMap w z col = some b ∧
          CoreVisit.entryNZ Wk Ev ok D (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁)) b z)
    (hchild : ∀ w, CoreReached Wk leafL carries u₀ w →
      (coreKind localL stripL leafL w.row.node = .outer ∨ coreKind localL stripL leafL w.row.node = .inner) →
        CoreEntryKind localL stripL leafL (CoreVisit.stripChild Wk w).row.node) :
    CoreNative Wk Ev ok D localL stripL leafL carries op
      (fun ρ' b => (K.visibleClasses readers hreaders M hA hT hL).classOf (liftOf ρ') b) colMap dg u₀ := by
  have key : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w → ∀ col,
      PreservesRelation op (CoreVisit.entryNZ Wk Ev ok D w col) ∧
        LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D w col) (dirLabel Wk Ev w col) := by
    intro w hw col
    by_cases hcol : ok w.row.ρ col
    · obtain ⟨W, pos, hlift, hline, hc⟩ := hok _ _ hcol
      have Rw := rows w hw
      exact routeCore_closed_congruent_at C f conj s laws CL C₀ laws₀ A act readers hreaders code hr K hA hT mate hf₀
        hf φ hφ H hrd hmal hfam finite ML Wk Ev ok D hD w col (liftOf w.row.ρ) W pos hlift hline hc Rw.u Rw.eN
        Rw.sT Rw.ν Rw.hν Rw.tv Rw.htv Rw.ℓ₀ Rw.hcons Rw.hcomm Rw.hreads Rw.hl (Rw.hrep col) Rw.htop (Rw.htopc col)
        (Rw.htwc col) hred
    · have he : ∀ z, ¬ CoreVisit.entryNZ Wk Ev ok D w col z := fun _ hz => hcol hz.1
      exact ⟨fun z₁ _ _ h₁ => absurd h₁ (he z₁), fun a _ _ _ _ _ ha => absurd ha (he a)⟩
  refine ⟨fun w hw col => (key w hw col).1, fun w hw col => (key w hw col).2, fun w hw b b' hbb hsome => ?_, hchild,
    hstrip⟩
  have Rw := rows w hw
  exact LoopCaps.entryNZ_classConst K (routeMirrors C f conj s C₀ laws₀) hA hT ML hL Wk Ev ok D w
    (liftOf w.row.ρ) Rw.sT Rw.u Rw.eN (routeMirrors_good C f conj s C₀ laws₀ _)
    (routeMirrors_good C f conj s C₀ laws₀ _)
    Rw.ν Rw.hν Rw.tv Rw.htv Rw.ℓ₀ Rw.hl Rw.hrep hbb (hokc w hw b b' hbb hsome)

end SymPlGH.Record.Direct

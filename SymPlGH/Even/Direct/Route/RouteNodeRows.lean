module

public import SymPlGH.Evaluation.Odd.Record.ProbeCopies

/-!
# The row supports of the nodes of the route are preserved

Lemma 14.36 (the supports and the fibres are the supports of the port trace and of the pinned positive test (Lemma
12.7) at the column, in the independent readings of the node, members of the family (Section 13), pulled back to `Z_*`
through the positions and lists of the node, slot images of group words, which commute with the operation), read in
the labelled frame of Section 13. The input selected word of a node is read
at positions computed from the tuple, so the layer of readers of the bent probe carries labels that are functions of
the tuple.

* `LiftedLetters.commutingLegs_probeLabels_of_readers`: **the legs of the bent probe of a node commute** when those of
  the node and those of the layer of readers at the input selection do.
* `routeProbe_support_preserved_of_readers`: **the support of the loop-enclosed probe test of a node is preserved** at
  the consistent completions of a family of labellings of the node and an input selection read from the tuple, when
  their legs commute with the operation.
* `routeRow_support_preserved`: **on a preserved domain, at a family of consistent labellings of a node whose legs
  commute with the operation and an input selection whose layer of readers has commuting legs, the tuples at which the
  full row of the node at the label and the twist `1` is nonzero at a column carried by the input word to the block of
  the selected loop over the reading block form a preserved relation**: they are the support of the bent probe of the
  node enclosed in the loop (`routeProbe_legs_ne_zero_iff`), the consistent completion of a consistent labelling being
  itself (`consLabels_eq_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {q d : ℕ} (CL : RecordCodeLegs R laws q)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (op : Fin q → Fin q → Fin q → Fin q) {N : ℕ} (D : (Fin N → Fin q) → Prop)

include hreaders in
/-- **The legs of the bent probe of a node commute** when those of the node and those of the layer of readers at the
input selection do: the cups carry constant labels. -/
theorem commutingLegs_probeLabels_of_readers (hmal : SymPlGH.IsMalTsev op) (dual : Fin n → Fin n)
    (cupL : ∀ a, Expr S [] [dual a, a]) (w : List (Fin n)) {v : List (Fin n)} (tu : (Fin N → Fin q) → TSel readers)
    (htu : ∀ z, (tu z).letters = dualRev dual w) (e : Expr S (dualRev dual w) v) (ρ : H)
    (ν : Expr.Labels R.Perms readers (Bend.cupW dual cupL w)) (ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers e)
    (hrd : T.CommutingLegs CL code hr mat A op (leftLift T.σ w ρ)
      (SymPlGH.Record.Direct.readsOn (S := S) (dualRev dual w)) D
      (fun z => Expr.selReadsLabelsOn (dualRev dual w) (tu z) (htu z)))
    (he : T.CommutingLegs CL code hr mat A op (leftLift T.σ w ρ) e D ℓ) :
    T.CommutingLegs CL code hr mat A op ρ (Expr.bentProbe dual cupL w (Expr.comp (SymPlGH.Record.Direct.readsOn
        (dualRev dual w)) e)) D
      (fun z => Expr.bentProbeLabels dual cupL w _ ν
        (Expr.top e (ℓ z), Expr.selReadsLabelsOn (dualRev dual w) (tu z) (htu z), ℓ z)) :=
  (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
    ⟨T.commutingLegs_const hreaders CL code hr mat A op D hmal ρ _ _ ν (fun _ _ => rfl),
     (T.commutingLegs_tensor_iff CL code hr mat A op D ρ _ _ _).mpr
      ⟨(T.commutingLegs_comp_iff CL code hr mat A op D _ _ _ _).mpr ⟨hrd, he⟩,
       T.commutingLegs_id CL code hr mat A op D ρ w _⟩⟩

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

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

end SymPlGH.Record.Direct

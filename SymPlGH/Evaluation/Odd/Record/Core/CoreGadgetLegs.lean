module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreGadget
public import SymPlGH.Evaluation.Odd.Record.LegCopies

/-!
# The legs and the consistency of the labels of the pair test of a node

Section 14 (the test `G(λ, μ) = Tr(M_λ M_μ)` read from the readings `λ`, `μ`),
Lemma 14.36 (maps commuting with the operation), read in the labelled frame of Section 14 (Lemma 13.27).

The labels of the state of the pair test before the reversal of the mirror (`gadgetPre`) are copies of the labels of
the node and of the layer of readers of its output: the cups carry constant labels, the identity is fixed by
consistency, the mirror copies the codes (`commutingLegs_adjE`). Hence their legs commute with the operation when those
of the node and of the readers do (`commutingLegs_gadgetPre`). At a consistent labelling of the node the labels of the
read node, of the doubled node and of the state are consistent (`cons_readNodeLabels`, `cons_doubledLabels`,
`cons_gadgetLabels`): the root of the doubled node carries `1`, the inverse of the top list of the node at the reversed
twist times that list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn)

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ}
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {q d : ℕ} (CL : RecordCodeLegs R laws q)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (op : Fin q → Fin q → Fin q → Fin q) {N : ℕ} (D : (Fin N → Fin q) → Prop)

include hreaders in
/-- **The legs of the state of the pair test commute** when those of the node and of the layer of readers of its
output do (Lemmas 13.27 and 14.36): the cups carry constant labels and the mirror copies the codes. -/
theorem commutingLegs_gadgetPre (hmal : SymPlGH.IsMalTsev op) {act : H → R.Perms → R.Perms}
    (hA : TwistLaws R A act) (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat) (u : List (Fin n))
    {v : List (Fin n)} (e : Expr S u v) (hN : Mr.Good (readNodeE S e)) (ρ : H)
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u)) (tv : (Fin N → Fin q) → TSel readers)
    (htv : ∀ z, (tv z).letters = v) (ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers e)
    (hrd : T.CommutingLegs CL code hr mat A op ρ (readsOn (S := S) v) D
      (fun z => Expr.selReadsLabelsOn v (tv z) (htv z)))
    (he : T.CommutingLegs CL code hr mat A op ρ e D ℓ) :
    T.CommutingLegs CL code hr mat A op ρ (K.gadgetState Mr u e hN) D
      (fun z => K.gadgetPre Mr u e hN ν (readNodeLabels e (ℓ z) (tv z) (htv z))) := by
  have hNl : T.CommutingLegs CL code hr mat A op ρ (readNodeE S e) D
      (fun z => readNodeLabels e (ℓ z) (tv z) (htv z)) :=
    (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr ⟨he, hrd⟩
  exact (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
    ⟨T.commutingLegs_const hreaders CL code hr mat A op D hmal ρ _ _ ν (fun _ _ => rfl),
     (T.commutingLegs_tensor_iff CL code hr mat A op D ρ _ _ _).mpr
      ⟨T.commutingLegs_id CL code hr mat A op D _ _ _,
       (T.commutingLegs_comp_iff CL code hr mat A op D ρ _ _ _).mpr
        ⟨hNl, T.commutingLegs_adjE CL code hr mat A op D hA Mr ρ _ hN _ hNl⟩⟩⟩

end LiftedLetters

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}

include laws in
/-- **The labels of the read node are consistent** at a consistent labelling of the node: the readers carry `1`. -/
theorem cons_readNodeLabels (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers) (htv : tv.letters = v)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readNodeE S e)
      (readNodeLabels e ℓ tv htv) := by
  refine ⟨hc, T.cons_selReadsLabelsOn hA ρ v tv htv, ?_⟩
  change Expr.top e ℓ = Expr.top (readsOn (S := S) v) (Expr.selReadsLabelsOn (G' := R.Perms) v tv htv) *
    act (nodeTwist T.σ v v ρ) (Expr.top e ℓ)
  rw [Expr.top_selReadsLabelsOn, nodeTwist_self, one_act laws hA, one_mul]

variable (Mr : LiftMirrors R T.dim S mat)

include laws in
/-- **The labels of the doubled node are consistent** at a consistent labelling (Lemma 12.7): the root carries `1`, the
inverse of the top list of the node at the reversed twist times that list. -/
theorem cons_doubledLabels (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (N : Expr S u v) (hN : Mr.Good N)
    (ℓ : Expr.Labels R.Perms readers N)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ N ℓ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (T.doubledE Mr N hN)
      (T.doubledLabels act Mr ρ N hN ℓ) := by
  refine ⟨hc, T.cons_adjE Mr hA ρ N hN ℓ hc, ?_⟩
  change (1 : R.Perms) = Expr.top (Mr.adjE N hN) (Expr.twInvAt T.σ act ρ (Mr.adjE N hN) (fun _ => true)
    (Mr.adjLM N hN ℓ)) * act (nodeTwist T.σ v u ρ) (Expr.top N ℓ)
  rw [T.top_adjE Mr ρ N hN ℓ, act_inv laws hA, inv_mul_cancel]

end LiftedLetters

namespace LoopCaps

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} (Mr : LiftMirrors R T.dim S mat)

/-- **The labels of the state of the pair test are consistent** at a consistent labelling of the node: the cups carry
the list `1`, the identity `1`, and the doubled node the list `1` at its root. -/
theorem cons_gadgetLabels (hA : TwistLaws R A act) (ρ : H) (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e)) (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u))
    (hν : Expr.IsOnes _ ν) (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers) (htv : tv.letters = v)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (K.gadgetState Mr u e hN)
      (K.leftBentLabels u (T.doubledE Mr (LiftedLetters.readNodeE S e) hN) ν
        (T.doubledLabels act Mr ρ (LiftedLetters.readNodeE S e) hN (LiftedLetters.readNodeLabels e ℓ tv htv))) := by
  have hD := T.cons_doubledLabels Mr hA ρ (LiftedLetters.readNodeE S e) hN _
    (T.cons_readNodeLabels hA ρ e ℓ tv htv hc)
  refine ⟨T.cons_of_isOnes hA ρ _ ν hν, ⟨rfl, hD, ?_⟩, ?_⟩
  · change (1 : R.Perms) = (1 : R.Perms) * act _ (1 : R.Perms)
    rw [act_one_right laws hA, mul_one]
  · change (1 : R.Perms) = (1 : R.Perms) * act _ (Expr.top (Bend.cupW K.dual K.cupE u) ν)
    rw [Expr.top_of_isOnes _ ν hν, act_one_right laws hA, mul_one]

end LoopCaps

end SymPlGH.Evaluation.Odd.Record

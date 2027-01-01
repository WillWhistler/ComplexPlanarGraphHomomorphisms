module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapSandwich
public import SymPlGH.Evaluation.Odd.Record.Cap.CapDoubled
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# Record terms with inserted roots are twisted, and their squares are central

Lemma 13.27 (the terms are twisted by their top labels), Lemma 15.17. The root on the
reference commutes with left multiplication, the root being central (`twisted_rootMat`); a map placed between
identities keeps its twist (`twisted_sandwich`); so every composite of record terms, root insertions and adjoints is
twisted by some label (`RootTermR.twisted`), and the square of such a map from the unit, twisted by `1`, has a central
value at the unit (`isCentral_gramValue`). So the centrality in the scalar assertion at the root always holds.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The root on the reference is twisted by `1`.** -/
theorem twisted_rootMat : R.Twisted laws 1 R.rootMat := by
  apply twisted_one
  intro x
  have hc : R.leftMul R.root * R.leftMul x = R.leftMul x * R.leftMul R.root := by
    rw [leftMul_mul_leftMul laws, leftMul_mul_leftMul laws, (PhaseMember.isCentral_iff_prod' R.root).1 laws.root_central x]
  ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  have h := congrFun (congrFun hc i) j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply_eq, mul_one, rootMat, Matrix.of_apply, leftMulR_eq] at h ⊢
  exact h

/-- **A map placed between identities keeps its twist.** -/
theorem twisted_sandwich (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} {g : R.Perms}
    (hX : R.Twisted laws g X) : R.Twisted laws g (R.sandwich laws l r X) :=
  R.twisted_submatrix laws (R.twisted_loopMap laws _ (R.passLeft_wordPassage laws l)
    (fun h => R.slotComm_word laws h l) (R.twisted_submatrix laws (R.twisted_extendRight laws hX) _ _)) _ _

/-- **Every composite of record terms, root insertions and adjoints is twisted.** -/
theorem RootTermR.twisted {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : R.RootTermR laws X) : ∃ g, R.Twisted laws g X := by
  induction h with
  | term e ℓ => exact ⟨_, R.twisted_termX laws e ℓ⟩
  | root l r => exact ⟨1, R.sandwich_rootMat (laws := laws) l r ▸ twisted_sandwich laws l r (twisted_rootMat laws)⟩
  | mul _ _ ihX ihY =>
    obtain ⟨g, hg⟩ := ihX
    obtain ⟨f, hf⟩ := ihY
    exact ⟨_, R.twisted_mul laws hg hf⟩
  | cast hu hv _ ih => subst hu hv; exact ih
  | adj _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨_, R.twisted_adj laws hg⟩

/-- **The square of a composite from the unit has a central value at the unit.** -/
theorem isCentral_gramValue {w : List (Fin R.letters)}
    {W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K} (hW : R.RootTermR laws W) :
    R.IsCentral (R.gramValue W) := by
  obtain ⟨g, hg⟩ := hW.twisted
  have hT : R.Twisted laws 1 (R.adj W * W) := by
    have := R.twisted_mul laws (R.twisted_adj laws hg) hg
    rwa [inv_mul_cancel] at this
  have hM : R.adj W * W = Matrix.of fun p q => R.leftMul (R.gramValue W) p.1 q.1 := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    exact R.adj_mul_eq_leftMul_gramValue laws hW.rightLin i b
  apply R.isCentral_of_ev
  intro y
  have hX := hT (R.ev y)
  rw [laws.slotAction_one, Matrix.one_mulVec, hM] at hX
  have key : R.leftMul (R.prod (R.gramValue W) (R.ev y)) = R.leftMul (R.prod (R.ev y) (R.gramValue W)) := by
    rw [← leftMul_mul_leftMul laws, ← leftMul_mul_leftMul laws]
    ext i b
    have h := congrFun (congrFun hX (i, ())) (b, ())
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.of_apply] at h ⊢
    exact h
  have h2 := congrArg (· *ᵥ R.unit) key
  simp only [leftMul_mulVec_unit laws] at h2
  exact h2.symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

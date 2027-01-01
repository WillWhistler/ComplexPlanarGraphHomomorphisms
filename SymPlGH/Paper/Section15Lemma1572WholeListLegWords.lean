module

public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjection
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# Lemma 15.72(iii): words in the leg letters and strings of legs, as carriers of the coarse label wires

Paragraph *The projection rule with the larger numbering* of Lemma 15.67. A word in the two leg letters, as the
carrier `wordCar` of the passages of the coarse label wires through its letters, is the string of its legs
(`strCarrier`) read through the identification `wordLegsEquiv`: the coarse label wires pass a string of legs
letter by letter, and a juxtaposition of strings as its two parts one after the other.

* `strCarrier_append_block`: the blocks of the passage through `T ++ T'` are those through `T` then `T'`;
* `wordCar_legCarrier_block`: **the blocks of the passage through a word are those through its string of legs**;
* `probeHalfBraid_reindex`: a half-braid read through a bijection of the second wire.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemma 13.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Legs

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q)

/-- **The coarse label wires pass a juxtaposition of strings as its two parts one after the other.** -/
theorem strCarrier_append_block (s : Bool) (a b : F.X s) : ∀ T T' : List Bool,
    passageBlock ((K.strCarrier (T ++ T')).pass s) a b =
      (passageBlock (((K.strCarrier T).tensor (K.strCarrier T')).pass s) a b).submatrix
        (strAppendEquiv (q := q) T T') (strAppendEquiv (q := q) T T')
  | [], T' => by
    refine Matrix.ext fun x y => ?_
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    change passageBlock ((K.strCarrier T').pass s) a b x y = _
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    change _ = ∑ h, passageBlock ((Carrier.unitC F).pass s) h b () () *
      passageBlock ((K.strCarrier T').pass s) a h x y
    simp only [Carrier.unitC_block]
    rw [Finset.sum_eq_single b (fun h _ hh => by simp [hh]) (by simp)]
    simp
  | c :: T, T' => by
    refine Matrix.ext fun ⟨x, y⟩ ⟨x', y'⟩ => ?_
    change passageBlock (((K.legCarrier c).tensor (K.strCarrier (T ++ T'))).pass s) a b (x, y) (x', y') = _
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    have hT : ∀ h, passageBlock ((K.strCarrier (T ++ T')).pass s) a h y y' =
        ∑ g, passageBlock ((K.strCarrier T).pass s) g h (strAppendEquiv (q := q) T T' y).1
            (strAppendEquiv (q := q) T T' y').1 *
          passageBlock ((K.strCarrier T').pass s) a g (strAppendEquiv (q := q) T T' y).2
            (strAppendEquiv (q := q) T T' y').2 := by
      intro h
      have e := congrFun (congrFun (strCarrier_append_block s a h T T') y) y'
      rw [e, Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
      simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    simp only [hT, Finset.mul_sum]
    change _ = ∑ g, passageBlock (((K.legCarrier c).tensor (K.strCarrier T)).pass s) g b
        (x, (strAppendEquiv (q := q) T T' y).1) (x', (strAppendEquiv (q := q) T T' y').1) *
      passageBlock ((K.strCarrier T').pass s) a g (strAppendEquiv (q := q) T T' y).2
        (strAppendEquiv (q := q) T T' y').2
    simp only [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring

/-- **The coarse label wires pass a word in the leg letters as its string of legs.** -/
theorem wordCar_legCarrier_block (s : Bool) : ∀ (u : Word Bool) (a b : F.X s),
    passageBlock ((Fine.wordCar K.legCarrier u).pass s) a b =
      (passageBlock ((K.strCarrier (wordLegs u)).pass s) a b).submatrix (wordLegsEquiv q u) (wordLegsEquiv q u)
  | .empty, a, b => by
    refine Matrix.ext fun x y => ?_
    rfl
  | .letter c, a, b => by
    refine Matrix.ext fun x y => ?_
    change passageBlock ((K.legCarrier c).pass s) a b x y =
      passageBlock (((K.legCarrier c).tensor (Carrier.unitC F)).pass s) a b (x, ()) (y, ())
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Carrier.unitC_block]
    rw [Finset.sum_eq_single a (fun h _ hh => by simp [Ne.symm hh]) (by simp)]
    simp
  | .tensor u v, a, b => by
    refine Matrix.ext fun ⟨x, y⟩ ⟨x', y'⟩ => ?_
    change passageBlock (((Fine.wordCar K.legCarrier u).tensor (Fine.wordCar K.legCarrier v)).pass s) a b
      (x, y) (x', y') = passageBlock ((K.strCarrier (wordLegs u ++ wordLegs v)).pass s) a b
        ((strAppendEquiv (q := q) _ _).symm (wordLegsEquiv q u x, wordLegsEquiv q v y))
        ((strAppendEquiv (q := q) _ _).symm (wordLegsEquiv q u x', wordLegsEquiv q v y'))
    rw [strCarrier_append_block K s a b]
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Carrier.tensor_pass,
      passageBlock_successiveCarrierPassage]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [wordCar_legCarrier_block s u h b, wordCar_legCarrier_block s v a h]
    rfl

end Legs

section Reindex

variable {P Q Q' X : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
  [Fintype X] [DecidableEq X]

/-- **A half-braid read through a bijection of the second wire.** -/
theorem probeHalfBraid_reindex (e : Q' ≃ Q) {C : Matrix (Q × P) (P × Q) ℂ} {Rm : Matrix (X × P) (P × X) ℂ}
    {S : Matrix (X × Q) (Q × X) ℂ} (h : ProbeHalfBraid C Rm S) :
    ProbeHalfBraid (C.submatrix (Prod.map e id) (Prod.map id e)) Rm (S.submatrix (Prod.map id e) (Prod.map e id)) := by
  intro p u q v
  have k := h p u (e q) (e v)
  have hb : ∀ a b : Q', passageBlock (S.submatrix (Prod.map id e) (Prod.map e id)) a b = passageBlock S (e a) (e b) :=
    fun a b => rfl
  simp only [hb, Matrix.submatrix_apply, Prod.map, id]
  calc ∑ x : P × Q', C (e v, u) (x.1, e x.2) • (passageBlock Rm x.1 p * passageBlock S (e x.2) (e q))
      = ∑ i : P × Q, C (e v, u) i • (passageBlock Rm i.1 p * passageBlock S i.2 (e q)) :=
        Fintype.sum_equiv ((Equiv.refl P).prodCongr e) _ _ (fun _ => rfl)
    _ = ∑ j : Q × P, C j (p, e q) • (passageBlock S (e v) j.1 * passageBlock Rm u j.2) := k
    _ = ∑ x : Q' × P, C (e x.1, x.2) (p, e q) • (passageBlock S (e v) (e x.1) * passageBlock Rm u x.2) :=
        (Fintype.sum_equiv (e.prodCongr (Equiv.refl P)) _ _ (fun _ => rfl)).symm

end Reindex

end SymPlGH.Paper.Section15Steps

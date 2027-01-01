module

public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrier
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Evaluation.Odd.Codes.FrobRightAt

/-!
# The cable of a tensor of carriers, and the cable of a word carrier (Theorem 13.16 and Lemma 13.19)

Theorem 13.16 and Lemma 13.19.

* `Carrier.cable_tensor`: the cable of a tensor of carriers over a word is the successive passage of the cables of the
  two carriers (every letter passes the first carrier and then the second), from the interchange of successive cable
  and carrier passages (`successiveCable_successiveCarrier`);
* `crossBackPass_eq_cable`: a code passing back through a word is the cable of the code, as a carrier, over the word,
  on the codes (the blocks of the cable commute with the projection of the code, `codeLetter_cable_block_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

/-- **Two passages with the same blocks are equal.** -/
theorem passage_ext_blocks {Y U : Type} {P Q : Matrix (Y × U) (U × Y) ℂ}
    (h : ∀ a b, passageBlock P a b = passageBlock Q a b) : P = Q := by
  ext ⟨y, a⟩ ⟨b, z⟩
  exact congrFun (congrFun (h a b) y) z

/-- **Successive cable and carrier passages interchange.** -/
theorem successiveCable_successiveCarrier {X Y U S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] [Fintype S] [DecidableEq S] (A : Matrix (X × U) (U × X) ℂ)
    (B : Matrix (Y × U) (U × Y) ℂ) (A' : Matrix (X × S) (S × X) ℂ) (B' : Matrix (Y × S) (S × Y) ℂ) :
    successiveCablePassage (successiveCarrierPassage A B) (successiveCarrierPassage A' B') =
      successiveCarrierPassage (successiveCablePassage A A') (successiveCablePassage B B') := by
  apply passage_ext_blocks
  rintro ⟨u, s⟩ ⟨v, t⟩
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCarrierPassage,
    passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, Matrix.mul_kronecker_mul]

/-- The blocks of a passage followed by a Kronecker map on its input. -/
theorem passageBlock_mul_kronecker {Y U : Type} [Fintype Y] [Fintype U] (P : Matrix (Y × U) (U × Y) ℂ)
    (Q : Matrix U U ℂ) (R : Matrix Y Y ℂ) (a b : U) :
    passageBlock (P * (Q ⊗ₖ R)) a b = ∑ b', Q b' b • (passageBlock P a b' * R) := by
  ext y z
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun z' _ => by ring

/-- **Projections on the input of the two parts of a successive passage**, the carrier projection commuting with the
blocks of the second part. -/
theorem successiveCable_mul_proj {Y U S : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype S]
    [DecidableEq S] (A : Matrix (Y × U) (U × Y) ℂ) (C : Matrix (Y × S) (S × Y) ℂ) (Q : Matrix U U ℂ)
    (Q' : Matrix S S ℂ) (R : Matrix Y Y ℂ) (hR : R * R = R)
    (hC : ∀ a b, passageBlock C a b * R = R * passageBlock C a b) :
    successiveCablePassage (A * (Q ⊗ₖ R)) (C * (Q' ⊗ₖ R)) = successiveCablePassage A C * ((Q ⊗ₖ Q') ⊗ₖ R) := by
  apply passage_ext_blocks
  rintro ⟨u, s⟩ ⟨v, t⟩
  rw [passageBlock_successiveCablePassage, passageBlock_mul_kronecker, passageBlock_mul_kronecker,
    passageBlock_mul_kronecker, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [passageBlock_successiveCablePassage, Matrix.kroneckerMap_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Matrix.mul_assoc (passageBlock A u v'), ← Matrix.mul_assoc R, ← hC, Matrix.mul_assoc (passageBlock C s t'),
    hR, ← Matrix.mul_assoc]

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- The blocks of the cable over a word with a first letter. -/
theorem Carrier.cable_cons_block {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (s : σ) (w : List σ)
    (u v : (F.code s).H) (us vs : F.word w) :
    passageBlock (V.cable (s :: w)) ((u, us) : F.word (s :: w)) ((v, vs) : F.word (s :: w)) =
      passageBlock (V.pass s) u v * passageBlock (V.cable w) us vs :=
  rfl

/-- The blocks of the cable over the empty word are the identity. -/
theorem Carrier.cable_nil_block {Z : Type} [Fintype Z] [DecidableEq Z] (V : F.Carrier Z) (a b : F.word []) :
    passageBlock (V.cable []) a b = 1 := by
  rw [Carrier.cable_nil]
  have h := passageBlock_unitCarrierPassage (Y := Z) a b
  exact h.trans (ite_eq_left_of_eq_true _ _ (eq_true rfl))

/-- **The cable of a tensor of carriers** is the successive passage of the cables of the two carriers. -/
theorem Carrier.cable_tensor (V : F.Carrier X) (V' : F.Carrier Y) :
    ∀ w : List σ, (V.tensor V').cable w = successiveCarrierPassage (V.cable w) (V'.cable w)
  | [] => by
    apply passage_ext_blocks
    intro a b
    rw [passageBlock_successiveCarrierPassage, Carrier.cable_nil_block]
    simp only [Carrier.cable_nil_block, Matrix.one_kronecker_one]
    rw [Finset.sum_eq_single b (fun h _ hh => absurd (rfl : h = b) hh) (fun hb => absurd (Finset.mem_univ _) hb)]
  | s :: w => by
    rw [Carrier.cable_cons, Carrier.cable_cons, Carrier.cable_cons, Carrier.tensor_pass, Carrier.cable_tensor V V' w,
      successiveCable_successiveCarrier]
    rfl

variable (F) in
/-- The blocks of the cable of a code over a word commute with the projection of the code. -/
theorem codeLetter_cable_block_comm (c : σ) :
    ∀ (w : List σ) (a b : F.word w), passageBlock ((F.codeLetterCarrier c).cable w) a b * (F.code c).P =
      (F.code c).P * passageBlock ((F.codeLetterCarrier c).cable w) a b
  | [], a, b => by rw [Carrier.cable_nil_block, Matrix.one_mul, Matrix.mul_one]
  | s :: w, ⟨u, us⟩, ⟨v, vs⟩ => by
    have hT : passageBlock (F.T s c) u v * (F.code c).P = (F.code c).P * passageBlock (F.T s c) u v :=
      (matrixCarrierNaturality_iff_block (F.T s c) (F.T s c) (F.code c).P).mp (F.carrier s c) u v
    rw [Carrier.cable_cons_block, Matrix.mul_assoc, codeLetter_cable_block_comm c w us vs, ← Matrix.mul_assoc,
      codeLetterCarrier_pass, hT, Matrix.mul_assoc]

variable (F) in
/-- **A code passing back through a word is the cable of the code over the word, on the codes.** -/
theorem crossBackPass_eq_cable (c : σ) :
    ∀ w : List σ, F.crossBackPass c w = (F.codeLetterCarrier c).cable w * (F.wordProj w ⊗ₖ (F.code c).P)
  | [] => by
    apply passage_ext_blocks
    intro a b
    rw [passageBlock_mul_kronecker, Finset.sum_eq_single b (fun h _ hh => absurd (rfl : h = b) hh)
      (fun hb => absurd (Finset.mem_univ _) hb), Carrier.cable_nil_block, F.wordProj_nil, Matrix.one_apply_eq,
      one_smul, Matrix.one_mul]
    ext a₂ a₃
    exact crossBackPass_nil F c a₂ a b a₃
  | b :: w => by
    rw [crossBackPass_cons, crossBackPass_eq_cable c w,
      successiveCable_mul_proj _ _ _ _ _ (F.code c).idem (F.codeLetter_cable_block_comm c w)]
    have hk : ((F.code b).P ⊗ₖ F.wordProj w : Matrix (F.word (b :: w)) (F.word (b :: w)) ℂ) = F.wordProj (b :: w) := by
      ext ⟨v', vs'⟩ ⟨v, vs⟩
      exact (F.wordProj_head_apply b w v' v vs' vs).symm
    rw [hk]
    rfl

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes

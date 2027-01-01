module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyBlocks
public import SymPlGH.Paper.Section15StepsNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.43(i): the passages of a string of fine classes, cut to a range

For passages `c b` of the fine classes of the two sides through the range of a projection `Q` (a
`PassageOnRange`), the passage of a string of fine classes and their duals is made letter by letter
(`stringPass`). Its entries, cut by `Q` on the right (`cutBlock`), are the ordered products of the
entries of the letters, the empty string giving `Q`. This file shows:

* `passageBlock_letterPass`: a dual letter passes as the letter itself, the entries being Hermitian;
* `cutBlock_nil`, `cutBlock_cons`: the entries of the string letter by letter;
* `cutBlock_adj`, `cutBlock_mul_adj`: the passage of the string is unitary on the range of `Q`;
* `cutBlock_passes`: if every letter passes a map `f : 𝒯₁ ⊗ 𝒯₂ → 𝒯₃` cut on both sides to the ranges,
  so does every string.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

section Letters

variable {Tw : Type} [Fintype Tw] [DecidableEq Tw]

theorem passageBlock_letterPass (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
    (hc : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c b) a a')ᴴ = passageBlock (c b) a a')
    (l : FineLetter) (a a' : fineWire d l.1) :
    passageBlock (letterPass d c l) a a' = passageBlock (c l.1) a a' := by
  unfold letterPass
  split
  · ext y y'
    have e := congrFun (congrFun (hc l.1 a a') y) y'
    simp only [passageBlock, letterPassDual, Matrix.of_apply, conjTranspose_apply] at e ⊢
    exact e
  · rfl

/-- **The entries of the passage of a string, cut on the right by `Q`.** -/
def cutBlock (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ)
    (L : List FineLetter) (a a' : stringWire d L) : Matrix Tw Tw ℂ :=
  passageBlock (stringPass d c L) a a' * Q

theorem cutBlock_nil (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ)
    (a a' : stringWire d []) : cutBlock d c Q [] a a' = Q := by
  unfold cutBlock
  have : passageBlock (stringPass d c []) a a' = 1 := by
    ext t t'
    simp [stringPass, passageBlock, Matrix.one_apply]
  rw [this, Matrix.one_mul]

/-- The coordinates of a string with one more letter in front. -/
def stringSplit (l : FineLetter) (L : List FineLetter) : stringWire d (l :: L) ≃ fineWire d l.1 × stringWire d L :=
  Equiv.refl _

instance hostSupply_stringWire_nil_unique : Unique (stringWire d []) := inferInstanceAs (Unique Unit)

theorem cutBlock_cons (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (Q : Matrix Tw Tw ℂ)
    (hc : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c b) a a')ᴴ = passageBlock (c b) a a')
    (l : FineLetter) (L : List FineLetter) (u u' : fineWire d l.1) (s s' : stringWire d L) :
    cutBlock d c Q (l :: L) ((stringSplit d l L).symm (u, s)) ((stringSplit d l L).symm (u', s')) =
      passageBlock (c l.1) u u' * cutBlock d c Q L s s' := by
  unfold cutBlock
  have e : passageBlock (stringPass d c (l :: L)) ((stringSplit d l L).symm (u, s))
      ((stringSplit d l L).symm (u', s')) =
      passageBlock (letterPass d c l) u u' * passageBlock (stringPass d c L) s s' :=
    passageBlock_successiveCablePassage (letterPass d c l) (stringPass d c L) u u' s s'
  rw [e, passageBlock_letterPass d c hc, Matrix.mul_assoc]

theorem stringWire_sum_cons {M : Type} [AddCommMonoid M] (l : FineLetter) (L : List FineLetter)
    (g : stringWire d (l :: L) → M) :
    ∑ e, g e = ∑ u, ∑ t, g ((stringSplit d l L).symm (u, t)) := by
  rw [← Fintype.sum_prod_type', ← (stringSplit d l L).symm.sum_comp]

theorem stringSplit_symm_eq_iff (l : FineLetter) (L : List FineLetter) (u u' : fineWire d l.1)
    (s s' : stringWire d L) :
    (stringSplit d l L).symm (u, s) = (stringSplit d l L).symm (u', s') ↔ u = u' ∧ s = s' := by
  rw [(stringSplit d l L).symm.injective.eq_iff, Prod.mk.injEq]

end Letters

section Range

variable {Tw : Type} [Fintype Tw] [DecidableEq Tw]

/-- The range of a passage on a range is a projection. -/
theorem PassageOnRange.proj {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {Q : Matrix Tw Tw ℂ}
    {c : Matrix (Tw × D) (D × Tw) ℂ} (h : PassageOnRange Q c) : Qᴴ = Q ∧ Q * Q = Q := by
  obtain x := Classical.arbitrary D
  have hsum := h.2.2.2.2.2 x
  have hh := h.hostSupply_herm
  have h4 := h.2.2.2.1
  constructor
  · rw [← hsum, conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => hh a x
  · calc Q * Q = ∑ a, ∑ b, passageBlock c a x * passageBlock c b x := by
          rw [← hsum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ a, passageBlock c a x := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [h4]
          rw [Finset.sum_ite_eq]
          simp
      _ = Q := hsum

variable (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) {Q : Matrix Tw Tw ℂ}
  (hc : ∀ b, PassageOnRange Q (c b)) (hQ : Qᴴ = Q ∧ Q * Q = Q)

include hc hQ in
theorem cutBlock_left : ∀ (L : List FineLetter) (a a' : stringWire d L), Q * cutBlock d c Q L a a' = cutBlock d c Q L a a'
  | [], a, a' => by rw [cutBlock_nil, hQ.2]
  | l :: L, a, a' => by
      obtain ⟨⟨u, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      obtain ⟨⟨u', s'⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a' := ⟨stringSplit d l L a', by simp⟩
      rw [cutBlock_cons d c Q (fun b => (hc b).hostSupply_herm) l L u u' s s', ← Matrix.mul_assoc,
        ((hc l.1).2.2.1 u u').2]

include hQ in
theorem cutBlock_right (L : List FineLetter) (a a' : stringWire d L) : cutBlock d c Q L a a' * Q = cutBlock d c Q L a a' := by
  unfold cutBlock
  rw [Matrix.mul_assoc, hQ.2]

include hc hQ in
/-- **The passage of a string is an isometry on the range**: `∑_d B(d, a)ᴴ B(d, a') = [a = a'] Q`. -/
theorem cutBlock_adj : ∀ (L : List FineLetter) (a a' : stringWire d L),
    ∑ e, (cutBlock d c Q L e a)ᴴ * cutBlock d c Q L e a' = if a = a' then Q else 0
  | [], a, a' => by
      simp only [cutBlock_nil, hQ.1, hQ.2]
      rw [Fintype.sum_unique, if_pos (Subsingleton.elim a a')]
  | l :: L, a, a' => by
      have hh := fun b => (hc b).hostSupply_herm
      have hu := (hostSupply_adj_mul_iff (c l.1) Q).1 (hc l.1).1
      obtain ⟨⟨u, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      obtain ⟨⟨u', s'⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a' := ⟨stringSplit d l L a', by simp⟩
      rw [stringWire_sum_cons d l L]
      simp only [cutBlock_cons d c Q hh, conjTranspose_mul, stringSplit_symm_eq_iff]
      calc ∑ v, ∑ t, (cutBlock d c Q L t s)ᴴ * (passageBlock (c l.1) v u)ᴴ *
            (passageBlock (c l.1) v u' * cutBlock d c Q L t s')
          = ∑ t, (cutBlock d c Q L t s)ᴴ * (∑ v, (passageBlock (c l.1) v u)ᴴ * passageBlock (c l.1) v u') *
              cutBlock d c Q L t s' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [Matrix.mul_assoc]
        _ = if u = u' ∧ s = s' then Q else 0 := by
            rw [hu]
            by_cases huu : u = u'
            · subst huu
              simp only [if_pos rfl, true_and, if_true]
              have e : ∀ t, (cutBlock d c Q L t s)ᴴ * Q * cutBlock d c Q L t s' =
                  (cutBlock d c Q L t s)ᴴ * cutBlock d c Q L t s' := by
                intro t
                rw [Matrix.mul_assoc, cutBlock_left d c hc hQ]
              rw [Finset.sum_congr rfl fun t _ => e t]
              exact cutBlock_adj L s s'
            · simp [huu]

include hc hQ in
/-- **The passage of a string is a coisometry onto the range**: `∑_d B(a, d) B(a', d)ᴴ = [a = a'] Q`. -/
theorem cutBlock_mul_adj : ∀ (L : List FineLetter) (a a' : stringWire d L),
    ∑ e, cutBlock d c Q L a e * (cutBlock d c Q L a' e)ᴴ = if a = a' then Q else 0
  | [], a, a' => by
      simp only [cutBlock_nil, hQ.1, hQ.2]
      rw [Fintype.sum_unique, if_pos (Subsingleton.elim a a')]
  | l :: L, a, a' => by
      have hh := fun b => (hc b).hostSupply_herm
      have hu := (hostSupply_mul_adj_iff (c l.1) Q).1 (hc l.1).2.1
      obtain ⟨⟨u, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      obtain ⟨⟨u', s'⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a' := ⟨stringSplit d l L a', by simp⟩
      rw [stringWire_sum_cons d l L]
      simp only [cutBlock_cons d c Q hh, conjTranspose_mul, stringSplit_symm_eq_iff]
      calc ∑ v, ∑ t, passageBlock (c l.1) u v * cutBlock d c Q L s t *
            ((cutBlock d c Q L s' t)ᴴ * (passageBlock (c l.1) u' v)ᴴ)
          = ∑ v, passageBlock (c l.1) u v * (∑ t, cutBlock d c Q L s t * (cutBlock d c Q L s' t)ᴴ) *
              (passageBlock (c l.1) u' v)ᴴ := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [Matrix.mul_assoc]
        _ = if u = u' ∧ s = s' then Q else 0 := by
            rw [cutBlock_mul_adj L s s']
            by_cases hss : s = s'
            · subst hss
              simp only [if_pos rfl, and_true, if_true]
              have e : ∀ v, passageBlock (c l.1) u v * Q * (passageBlock (c l.1) u' v)ᴴ =
                  passageBlock (c l.1) u v * (passageBlock (c l.1) u' v)ᴴ := by
                intro v
                rw [((hc l.1).2.2.1 u v).1]
              rw [Finset.sum_congr rfl fun v _ => e v]
              exact hu u u'
            · simp [hss]

end Range

section Passes

variable {T₁ T₂ T₃ : Type} [Fintype T₁] [DecidableEq T₁] [Fintype T₂] [DecidableEq T₂]
  [Fintype T₃] [DecidableEq T₃]
  (c₁ : ∀ b : Bool, Matrix (T₁ × fineWire d b) (fineWire d b × T₁) ℂ)
  (c₂ : ∀ b : Bool, Matrix (T₂ × fineWire d b) (fineWire d b × T₂) ℂ)
  (c₃ : ∀ b : Bool, Matrix (T₃ × fineWire d b) (fineWire d b × T₃) ℂ)
  {Q₁ : Matrix T₁ T₁ ℂ} {Q₂ : Matrix T₂ T₂ ℂ} {Q₃ : Matrix T₃ T₃ ℂ} (f : Matrix T₃ (T₁ × T₂) ℂ)

include c₁ in
/-- **Every string passes a map that every letter passes**, the map being cut on both sides to the
ranges: `Q₃ f = f (Q₁ ⊗ Q₂)`. -/
theorem cutBlock_passes
    (h₁ : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c₁ b) a a')ᴴ = passageBlock (c₁ b) a a')
    (h₂ : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c₂ b) a a')ᴴ = passageBlock (c₂ b) a a')
    (h₃ : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (c₃ b) a a')ᴴ = passageBlock (c₃ b) a a')
    (hletter : ∀ (b : Bool) (y x : fineWire d b),
      passageBlock (c₃ b) y x * f = f * ∑ z, passageBlock (c₁ b) z x ⊗ₖ passageBlock (c₂ b) y z)
    (hbase : Q₃ * f = f * (Q₁ ⊗ₖ Q₂)) :
    ∀ (L : List FineLetter) (y x : stringWire d L),
      cutBlock d c₃ Q₃ L y x * f = f * ∑ z, cutBlock d c₁ Q₁ L z x ⊗ₖ cutBlock d c₂ Q₂ L y z
  | [], y, x => by
      simp only [cutBlock_nil]
      rw [Fintype.sum_unique, hbase]
  | l :: L, a, a' => by
      obtain ⟨⟨u, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      obtain ⟨⟨u', s'⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a' := ⟨stringSplit d l L a', by simp⟩
      rw [stringWire_sum_cons d l L]
      simp only [cutBlock_cons d _ _ h₁, cutBlock_cons d _ _ h₂, cutBlock_cons d _ _ h₃]
      rw [Matrix.mul_assoc, cutBlock_passes h₁ h₂ h₃ hletter hbase L s s', ← Matrix.mul_assoc, hletter,
        Matrix.mul_assoc, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Matrix.mul_kronecker_mul]

end Passes

end SymPlGH.Paper.Section15Steps

module

public import SymPlGH.Paper.Section15StepsNeutral
public import SymPlGH.Paper.Section15StepsLiftsRule
public import SymPlGH.Paper.Section15StepsLiftsBase

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.41 (Step 8) for strings of fine classes

For a wire `𝒯` that the fine classes pass (`FinePassedWire`, Lemma 15.31), a string `X` of fine
classes passes `𝒯` letter by letter (`stringPass`) and the dual wire `𝒯̄` by the mates of the
passages (`stringPass` of `W.mate`). This file proves that the pair passes the cup of `𝒯` and that
the passage is unitary, so that the projection rule applies to the part of grade zero.

* `CupRel c c̄`: the pair `(c, c̄)` carries the cup of `𝒯` across, `∑_h B_{h b} (B̄_{a h})ᵀ = δ_{a b}`
  for the entries; `passesVector_wireCup_of_cupRel`: this is `PassesVector (objectPassPair c c̄)
  wire_cup 1`.
* `cupRel_cable`: the relation passes to strings passed letter by letter.
* `FinePassedWire.pass_blocks`, `FinePassedWire.dualPass_eq_mate`: the entries of the passage of a fine wire
  form a magic array, and the passage through the dual wire is the mate.
* `string_cupRel`, `string_unitary`: the cup relation and the unitarity for every string.
* `string_projection_rule` (150): `c_X (1 ⊗ E) = (E ⊗ 1) c_X` on the part of grade zero, given the
  relation (141) of Lemma 15.31 at the bent vector `t_E` of `𝒯 ⊗ 𝒯̄`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section CupRel

variable {T D U S : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D] [Fintype U]
  [DecidableEq U] [Fintype S] [DecidableEq S]

/-- **The pair `(c, c̄)` carries the cup of the wire across**, read on the entries. -/
def CupRel (c cb : Matrix (T × D) (D × T) ℂ) : Prop :=
  ∀ a b, ∑ h, passageBlock c h b * (passageBlock cb a h)ᵀ = if a = b then 1 else 0

theorem passesVector_wireCup_of_cupRel {c cb : Matrix (T × D) (D × T) ℂ} (h : CupRel c cb) :
    PassesVector (objectPassPair c cb) wire_cup 1 := by
  intro w x' x
  have e := congrFun (congrFun (h x' x) w.1) w.2
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, passageBlock,
    Matrix.of_apply] at e
  simp only [objectPassPair, wire_cup, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm, e]
  by_cases hw : w.1 = w.2 <;> by_cases hx : x' = x <;> simp [hw, hx, Matrix.one_apply]

/-- **The cup relation passes to strings passed letter by letter.** -/
theorem cupRel_cable {c₁ cb₁ : Matrix (T × U) (U × T) ℂ} {c₂ cb₂ : Matrix (T × S) (S × T) ℂ}
    (h₁ : CupRel c₁ cb₁) (h₂ : CupRel c₂ cb₂) :
    CupRel (successiveCablePassage c₁ c₂) (successiveCablePassage cb₁ cb₂) := by
  rintro ⟨u', s'⟩ ⟨u₀, s₀⟩
  simp only [Fintype.sum_prod_type, passageBlock_successiveCablePassage, Matrix.transpose_mul]
  have e : ∀ u₁, ∑ s₁, passageBlock c₁ u₁ u₀ * passageBlock c₂ s₁ s₀ *
      ((passageBlock cb₂ s' s₁)ᵀ * (passageBlock cb₁ u' u₁)ᵀ) =
      passageBlock c₁ u₁ u₀ * (∑ s₁, passageBlock c₂ s₁ s₀ * (passageBlock cb₂ s' s₁)ᵀ) *
        (passageBlock cb₁ u' u₁)ᵀ := by
    intro u₁
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun s₁ _ => by simp only [Matrix.mul_assoc]
  simp only [e, h₂ s' s₀]
  by_cases hs : s' = s₀
  · simp only [hs, if_true, Matrix.mul_one, h₁ u' u₀, Prod.mk.injEq, and_true]
  · simp [hs]

end CupRel

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

namespace FineSidesWire

variable {B : Bool → Prop} (W : FineSidesWire d B)

/-- **The entries of the passage of a fine wire form a magic array** (Lemma 13.4): it is unitary,
natural for the product and carries `𝟙` across. -/
theorem pass_blocks (b : Bool) (hb : B b) : CheckerboardBlockProjections (W.pass b) := by
  refine checkerboardBlockProjections_of_copyNatural (W.pass b) (W.pass_unitary b hb).1
    (W.pass_unitary b hb).2 (W.pass_mul b hb) fun a => ?_
  ext y y'
  have e := congrFun (W.pass_unit b hb (fun t => if t = y' then 1 else 0)) (y, a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  rw [Matrix.sum_apply, Matrix.one_apply]
  simpa [passageBlock] using e

/-- The pair of the passage and the passage through the dual wire carries the cup across. -/
theorem cupRel (b : Bool) (hb : B b) : CupRel (W.pass b) (W.mate b) := by
  intro a a₀
  ext t₁ t₂
  have e := congrFun (W.mate_cup b hb (fun x => if x = a₀ then 1 else 0)) ((t₁, t₂), a)
  have hb : ∀ p r, successiveCarrierPassage (W.pass b) (W.mate b) p r =
      passageBlock (successiveCarrierPassage (W.pass b) (W.mate b)) p.2 r.1 p.1 r.2 := fun _ _ => rfl
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hb, passageBlock_successiveCarrierPassage,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ite_mul, one_mul, zero_mul] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm, e]
  by_cases h1 : a = a₀ <;> by_cases h2 : t₁ = t₂ <;> simp [h1, h2, Matrix.one_apply]

/-- **The passage through the dual wire is the mate** of the passage through the wire. -/
theorem dualPass_eq_mate (b : Bool) (hb : B b) : W.mate b = SymPlGH.Paper.StepsDualYB.mate (W.pass b) :=
  mate_of_cup (W.pass_blocks b hb) (W.cupRel b hb)

end FineSidesWire

namespace FinePassedWire

variable (W : FinePassedWire d)

/-- **The entries of the passage of a fine wire form a magic array** (Lemma 13.4): it is unitary,
natural for the product and carries `𝟙` across. -/
theorem pass_blocks (b : Bool) : CheckerboardBlockProjections (W.pass b) :=
  FineSidesWire.pass_blocks W.toSides b trivial

/-- The pair of the passage and the passage through the dual wire carries the cup across. -/
theorem cupRel (b : Bool) : CupRel (W.pass b) (W.mate b) :=
  FineSidesWire.cupRel W.toSides b trivial

/-- **The passage through the dual wire is the mate** of the passage through the wire. -/
theorem dualPass_eq_mate (b : Bool) : W.mate b = SymPlGH.Paper.StepsDualYB.mate (W.pass b) :=
  FineSidesWire.dualPass_eq_mate W.toSides b trivial

end FinePassedWire

section Dual

variable {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]

theorem passageBlock_letterPassDual (c : Matrix (T × D) (D × T) ℂ) (a b : D) :
    passageBlock (letterPassDual c) a b = (passageBlock c a b)ᴴ := by
  ext y y'
  simp [letterPassDual, passageBlock, Matrix.conjTranspose_apply]

/-- A passage with Hermitian entries is its own dual passage (the basis of a fine wire is real). -/
theorem letterPassDual_eq_self {c : Matrix (T × D) (D × T) ℂ}
    (herm : ∀ a b, (passageBlock c a b).IsHermitian) : letterPassDual c = c := by
  ext ⟨y, a⟩ ⟨b, y'⟩
  have e := congrFun (congrFun (passageBlock_letterPassDual c a b) y) y'
  rw [(herm a b).eq] at e
  exact e

end Dual

/-- The entries of the mate of a passage with Hermitian entries are Hermitian. -/
theorem mate_blocks_hermitian {T D : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]
    {c : Matrix (T × D) (D × T) ℂ} (herm : ∀ a b, (passageBlock c a b).IsHermitian) (a b : D) :
    (passageBlock (SymPlGH.Paper.StepsDualYB.mate c) a b).IsHermitian := by
  rw [SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c herm]
  exact (herm b a).transpose

instance stringWire_nil_unique : Unique (stringWire d []) := inferInstanceAs (Unique Unit)

namespace FineSidesWire

variable {B : Bool → Prop} (W : FineSidesWire d B)

/-- The passage of a letter through `𝒯`, and through `𝒯̄`, are those of its side. -/
theorem letterPass_pass (l : FineLetter) (hl : B l.1) : letterPass d W.pass l = W.pass l.1 := by
  unfold letterPass
  split_ifs
  · exact letterPassDual_eq_self (W.pass_blocks l.1 hl).hermitian
  · rfl

theorem letterPass_mate (l : FineLetter) (hl : B l.1) : letterPass d W.mate l = W.mate l.1 := by
  unfold letterPass
  split_ifs
  · rw [W.dualPass_eq_mate l.1 hl]
    exact letterPassDual_eq_self (mate_blocks_hermitian (W.pass_blocks l.1 hl).hermitian)
  · rfl

/-- **The pair of passages of a string through `𝒯` and through `𝒯̄` carries the cup across**, for a string of
letters of the sides `B`. -/
theorem string_cupRel : (L : List FineLetter) → (∀ l ∈ L, B l.1) →
    CupRel (stringPass d W.pass L) (stringPass d W.mate L)
  | [], _ => by
      intro a b
      obtain rfl : a = b := rfl
      rw [if_pos rfl, Fintype.sum_unique]
      ext t t'
      simp [stringPass, passageBlock, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply]
  | l :: L, hL => by
      have hl := hL l List.mem_cons_self
      show CupRel (successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L))
        (successiveCablePassage (letterPass d W.mate l) (stringPass d W.mate L))
      rw [W.letterPass_pass l hl, W.letterPass_mate l hl]
      exact cupRel_cable (W.cupRel l.1 hl) (string_cupRel L fun l' h' => hL l' (List.mem_cons_of_mem _ h'))

/-- **The passage of a string through `𝒯` is unitary**, for a string of letters of the sides `B`. -/
theorem string_unitary : (L : List FineLetter) → (∀ l ∈ L, B l.1) →
    (stringPass d W.pass L)ᴴ * stringPass d W.pass L = 1 ∧ stringPass d W.pass L * (stringPass d W.pass L)ᴴ = 1
  | [], _ => by
      have hu : ∀ x y : stringWire d [], (x = y) = True := fun _ _ => eq_true rfl
      constructor <;> ext ⟨u, t⟩ ⟨u', t'⟩ <;>
        simp [stringPass, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Prod.ext_iff,
          Fintype.sum_prod_type, hu, eq_comm] <;> split_ifs <;> simp
  | l :: L, hL => by
      have hl := hL l List.mem_cons_self
      have ih := string_unitary L fun l' h' => hL l' (List.mem_cons_of_mem _ h')
      have h := successiveCablePassage_unitary (W.pass l.1) (stringPass d W.pass L) (W.pass_unitary l.1 hl).1
        (W.pass_unitary l.1 hl).2 ih.1 ih.2
      show (successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L))ᴴ *
          successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L) = 1 ∧
        successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L) *
          (successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L))ᴴ = 1
      rw [W.letterPass_pass l hl]
      exact h

end FineSidesWire

namespace FinePassedWire

variable (W : FinePassedWire d)

/-- The passage of a letter through `𝒯`, and through `𝒯̄`, are those of its side. -/
theorem letterPass_pass (l : FineLetter) : letterPass d W.pass l = W.pass l.1 :=
  FineSidesWire.letterPass_pass W.toSides l trivial

theorem letterPass_mate (l : FineLetter) : letterPass d W.mate l = W.mate l.1 :=
  FineSidesWire.letterPass_mate W.toSides l trivial

/-- **The pair of passages of a string through `𝒯` and through `𝒯̄` carries the cup across.** -/
theorem string_cupRel (L : List FineLetter) : CupRel (stringPass d W.pass L) (stringPass d W.mate L) :=
  FineSidesWire.string_cupRel W.toSides L fun _ _ => trivial

/-- **The passage of a string through `𝒯` is unitary.** -/
theorem string_unitary (L : List FineLetter) :
    (stringPass d W.pass L)ᴴ * stringPass d W.pass L = 1 ∧ stringPass d W.pass L * (stringPass d W.pass L)ᴴ = 1 :=
  FineSidesWire.string_unitary W.toSides L fun _ _ => trivial

end FinePassedWire

/-- **Lemma 15.41 (Step 8), the projection rule (150), for the part of grade zero of a string**: let
`𝒯` be a wire that the fine classes pass, `X` the part of grade zero of a string `L` of fine classes,
and `E ≠ 0` an idempotent on `𝒯`. If `X` passes the bent vector `t_E` of `𝒯 ⊗ 𝒯̄` as in (141) (by
Lemma 15.31 at the wire `𝒯 ⊗ 𝒯̄`), then `c_X (1 ⊗ E) = (E ⊗ 1) c_X` on `P_X X ⊗ 𝒯`. -/
theorem string_projection_rule (W : FinePassedWire d) (L : List FineLetter) (Pz : GradeZeroString d L)
    {E : Matrix W.Tw W.Tw ℂ} (hE : E * E = E) (hE0 : E ≠ 0)
    (neutral : NeutralRelation Pz.P (objectPassPair (stringPass d W.pass L) (stringPass d W.mate L))
      (bentVec E)) :
    stringPass d W.pass L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ E) *
        (Pz.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) =
      (E ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d W.pass L *
        (Pz.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) := by
  obtain ⟨U, hUP, -, hU⟩ := neutral
  exact (projection_rule _ _ (W.string_unitary L).1
    (passesVector_wireCup_of_cupRel (W.string_cupRel L)) hE hE0 Pz.idem hUP
    (passesVectorOn_of_neutral Pz.idem hU)).2

end SymPlGH.Paper.Section15Steps

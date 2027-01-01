module

public import Mathlib

/-!
# Maps between strings of a label wire, in coordinates

For Theorem 13.16. A label wire with label set `I` has the orthonormal basis `(e_a)`, and we identify
its space with `ℂ^I`. A string of copies of the wire with places `α` then has the space of the
functions `α → I`, with the basis of the tensor products of the vectors `e_a`; a linear map from the
string `β` to the string `α` is a matrix `Op I α β`. Juxtaposition is `tens`, on the sum of the place
types, and `Op.map` relabels the places of both strings. On the strings `Fin k` of `k` places,
`juxt` is the juxtaposition, and `lay p q M` is `1_p ⊗ M ⊗ 1_q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Coordinates

open Matrix
open scoped Matrix

/-- Linear maps from the string with places `β` to the string with places `α`, in the bases of
the tensor products of the basis vectors. -/
abbrev Op (I α β : Type) := Matrix (α → I) (β → I) ℂ

/-- Linear maps from `k` places to `j`... from `j` places to `k` places. -/
abbrev Mat (I : Type) (k j : ℕ) := Op I (Fin k) (Fin j)

variable {I : Type} [Fintype I] [DecidableEq I]

section Map

variable {α α' α'' β β' β'' γ γ' : Type}

/-- Relabelling the places of both strings. -/
def Op.map (eo : α ≃ α') (ei : β ≃ β') (M : Op I α β) : Op I α' β' :=
  Matrix.of fun y x => M (y ∘ eo) (x ∘ ei)

@[simp] theorem Op.map_apply (eo : α ≃ α') (ei : β ≃ β') (M : Op I α β) (y : α' → I)
    (x : β' → I) : Op.map eo ei M y x = M (y ∘ eo) (x ∘ ei) := rfl

theorem Op.map_map (e1 : α ≃ α') (e2 : β ≃ β') (e3 : α' ≃ α'') (e4 : β' ≃ β'') (M : Op I α β) :
    Op.map e3 e4 (Op.map e1 e2 M) = Op.map (e1.trans e3) (e2.trans e4) M := rfl

theorem Op.map_refl (M : Op I α β) : Op.map (Equiv.refl α) (Equiv.refl β) M = M := rfl

theorem Op.map_conjTranspose (eo : α ≃ α') (ei : β ≃ β') (M : Op I α β) :
    (Op.map eo ei M)ᴴ = Op.map ei eo Mᴴ := rfl

theorem Op.map_add (eo : α ≃ α') (ei : β ≃ β') (M N : Op I α β) :
    Op.map eo ei (M + N) = Op.map eo ei M + Op.map eo ei N := rfl

theorem Op.map_smul (eo : α ≃ α') (ei : β ≃ β') (c : ℂ) (M : Op I α β) :
    Op.map eo ei (c • M) = c • Op.map eo ei M := rfl

theorem Op.map_mul [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (ea : α ≃ α') (eb : β ≃ β') (ec : γ ≃ γ') (M : Op I α β) (N : Op I β γ) :
    Op.map ea ec (M * N) = Op.map ea eb M * Op.map eb ec N := by
  ext y x
  simp only [Op.map_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv (Equiv.arrowCongr eb.symm (Equiv.refl I)) _ _ fun _ => rfl).symm

theorem Op.map_one [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] (e : α ≃ α') :
    Op.map e e (1 : Op I α α) = 1 := by
  ext y x
  simp only [Op.map_apply, Matrix.one_apply]
  have h : y ∘ e = x ∘ e ↔ y = x :=
    ⟨fun h => funext fun a => by simpa using congrFun h (e.symm a), fun h => h ▸ rfl⟩
  simp only [h]

theorem Op.map_injective (eo : α ≃ α') (ei : β ≃ β') : Function.Injective (Op.map (I := I) eo ei) := by
  intro M N h
  have := congrArg (Op.map eo.symm ei.symm) h
  simp only [Op.map_map, Equiv.self_trans_symm] at this
  exact this

end Map

section Tens

variable {α α' β β' γ γ' : Type}

/-- Juxtaposition: the tensor product of two maps, on the sums of the place types. -/
def tens (M : Op I α β) (N : Op I α' β') : Op I (α ⊕ α') (β ⊕ β') :=
  Matrix.of fun y x => M (y ∘ Sum.inl) (x ∘ Sum.inl) * N (y ∘ Sum.inr) (x ∘ Sum.inr)

theorem tens_apply (M : Op I α β) (N : Op I α' β') (y : α ⊕ α' → I) (x : β ⊕ β' → I) :
    tens M N y x = M (y ∘ Sum.inl) (x ∘ Sum.inl) * N (y ∘ Sum.inr) (x ∘ Sum.inr) := rfl

theorem tens_mul [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (M : Op I α β) (N : Op I α' β') (M' : Op I β γ) (N' : Op I β' γ') :
    tens M N * tens M' N' = tens (M * M') (N * N') := by
  ext y x
  simp only [Matrix.mul_apply, tens_apply]
  rw [← (Equiv.sumArrowEquivProdArrow β β' I).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show ((Equiv.sumArrowEquivProdArrow β β' I).symm (a, b)) ∘ Sum.inl = a from rfl,
    show ((Equiv.sumArrowEquivProdArrow β β' I).symm (a, b)) ∘ Sum.inr = b from rfl]
  ring

theorem tens_one [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α'] :
    tens (1 : Op I α α) (1 : Op I α' α') = 1 := by
  ext y x
  simp only [tens_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    by_cases h1 : y ∘ Sum.inl = x ∘ Sum.inl
    · have h2 : y ∘ Sum.inr ≠ x ∘ Sum.inr := fun h2 => h (funext fun z => by
        cases z with
        | inl a => exact congrFun h1 a
        | inr b => exact congrFun h2 b)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem tens_conjTranspose (M : Op I α β) (N : Op I α' β') : (tens M N)ᴴ = tens Mᴴ Nᴴ := by
  ext y x
  simp [tens_apply, Matrix.conjTranspose_apply, mul_comm]

theorem tens_assoc {δ δ' : Type} (A : Op I α β) (B : Op I α' β') (C : Op I δ δ') :
    Op.map (Equiv.sumAssoc α α' δ) (Equiv.sumAssoc β β' δ') (tens (tens A B) C) =
      tens A (tens B C) := by
  ext y x
  simp only [tens_apply, Op.map_apply]
  rw [mul_assoc]
  rfl

theorem map_tens {α'' β'' δ δ' : Type} (e1 : α ≃ α'') (e2 : β ≃ β'') (e3 : α' ≃ δ) (e4 : β' ≃ δ')
    (M : Op I α β) (N : Op I α' β') :
    tens (Op.map e1 e2 M) (Op.map e3 e4 N) =
      Op.map (Equiv.sumCongr e1 e3) (Equiv.sumCongr e2 e4) (tens M N) := rfl

theorem tens_add_left (M M' : Op I α β) (N : Op I α' β') :
    tens (M + M') N = tens M N + tens M' N := by
  ext y x; simp [tens_apply, add_mul]

theorem tens_add_right (M : Op I α β) (N N' : Op I α' β') :
    tens M (N + N') = tens M N + tens M N' := by
  ext y x; simp [tens_apply, mul_add]

theorem tens_smul_left (c : ℂ) (M : Op I α β) (N : Op I α' β') :
    tens (c • M) N = c • tens M N := by
  ext y x; simp [tens_apply, mul_assoc]

theorem tens_smul_right (c : ℂ) (M : Op I α β) (N : Op I α' β') :
    tens M (c • N) = c • tens M N := by
  ext y x; simp [tens_apply]; ring

end Tens

section Juxt

variable {k j k' j' k'' j'' l l' : ℕ}

/-- Juxtaposition of maps between strings of `Fin` places. -/
def juxt (M : Mat I k j) (N : Mat I k' j') : Mat I (k + k') (j + j') :=
  Op.map finSumFinEquiv finSumFinEquiv (tens M N)

theorem juxt_apply (M : Mat I k j) (N : Mat I k' j') (y : Fin (k + k') → I)
    (x : Fin (j + j') → I) :
    juxt M N y x = M (fun i => y (Fin.castAdd k' i)) (fun i => x (Fin.castAdd j' i)) *
      N (fun i => y (Fin.natAdd k i)) (fun i => x (Fin.natAdd j i)) := by
  simp only [juxt, Op.map_apply, tens_apply]
  congr 1 <;> congr 1 <;> funext i <;> simp

theorem juxt_mul (M : Mat I k j) (N : Mat I k' j') (M' : Mat I j l) (N' : Mat I j' l') :
    juxt M N * juxt M' N' = juxt (M * M') (N * N') := by
  simp only [juxt]
  rw [← Op.map_mul, tens_mul]

theorem juxt_one : juxt (1 : Mat I k k) (1 : Mat I k' k') = 1 := by
  simp only [juxt]
  rw [tens_one, Op.map_one]

theorem juxt_conjTranspose (M : Mat I k j) (N : Mat I k' j') :
    (juxt M N)ᴴ = juxt Mᴴ Nᴴ := by
  simp only [juxt, Op.map_conjTranspose, tens_conjTranspose]

theorem juxt_add_left (M M' : Mat I k j) (N : Mat I k' j') :
    juxt (M + M') N = juxt M N + juxt M' N := by
  simp only [juxt, tens_add_left, Op.map_add]

theorem juxt_add_right (M : Mat I k j) (N N' : Mat I k' j') :
    juxt M (N + N') = juxt M N + juxt M N' := by
  simp only [juxt, tens_add_right, Op.map_add]

theorem juxt_smul_left (c : ℂ) (M : Mat I k j) (N : Mat I k' j') :
    juxt (c • M) N = c • juxt M N := by
  simp only [juxt, tens_smul_left, Op.map_smul]

theorem juxt_smul_right (c : ℂ) (M : Mat I k j) (N : Mat I k' j') :
    juxt M (c • N) = c • juxt M N := by
  simp only [juxt, tens_smul_right, Op.map_smul]

/-- Juxtaposition is associative, up to the identification of `Fin ((a + b) + c)` with
`Fin (a + (b + c))`. -/
theorem juxt_assoc (A : Mat I k j) (B : Mat I k' j') (C : Mat I k'' j'') :
    Op.map (finCongr (Nat.add_assoc k k' k'')) (finCongr (Nat.add_assoc j j' j''))
        (juxt (juxt A B) C) = juxt A (juxt B C) := by
  have hC : C = Op.map (Equiv.refl _) (Equiv.refl _) C := rfl
  have hA : A = Op.map (Equiv.refl _) (Equiv.refl _) A := rfl
  simp only [juxt]
  conv_lhs => rw [hC, map_tens, Op.map_map, Op.map_map]
  conv_rhs => rw [hA, map_tens, Op.map_map, ← tens_assoc, Op.map_map]
  congr 1 <;> ext x <;> rcases x with (x | x) | x <;> simp [Fin.ext_iff] <;> omega

/-- The juxtaposition with the empty string on the right is the map itself. -/
theorem juxt_zero_right (M : Mat I k j) : juxt M (1 : Mat I 0 0) = M := by
  ext y x
  rw [juxt_apply]
  simp only [Matrix.one_apply]
  rw [if_pos (Subsingleton.elim _ _), mul_one]
  rfl

/-- The juxtaposition with the empty string on the left is the map itself, relabelled. -/
theorem juxt_zero_left (M : Mat I k j) :
    juxt (1 : Mat I 0 0) M = Op.map (finCongr (Nat.zero_add k).symm)
      (finCongr (Nat.zero_add j).symm) M := by
  ext y x
  rw [juxt_apply]
  simp only [Matrix.one_apply, Op.map_apply]
  rw [if_pos (Subsingleton.elim _ _), one_mul]
  congr 1 <;> funext i <;> congr 1 <;> ext <;> simp

end Juxt

section Lay

variable {m m' m'' : ℕ}

/-- `1_p ⊗ M ⊗ 1_q`: the map `M` at the places `p, …, p + m - 1` of a string. -/
def lay (p q : ℕ) (M : Mat I m' m) : Mat I (p + m' + q) (p + m + q) :=
  juxt (juxt (1 : Mat I p p) M) (1 : Mat I q q)

theorem lay_mul (p q : ℕ) (M : Mat I m' m) (N : Mat I m m'') :
    lay p q M * lay p q N = lay p q (M * N) := by
  simp only [lay, juxt_mul, Matrix.one_mul]

theorem lay_one (p q : ℕ) : lay p q (1 : Mat I m m) = 1 := by
  simp only [lay, juxt_one]

theorem lay_conjTranspose (p q : ℕ) (M : Mat I m' m) : (lay p q M)ᴴ = lay p q Mᴴ := by
  simp only [lay, juxt_conjTranspose, Matrix.conjTranspose_one]

theorem lay_add (p q : ℕ) (M N : Mat I m' m) : lay p q (M + N) = lay p q M + lay p q N := by
  simp only [lay, juxt_add_left, juxt_add_right]

theorem lay_smul (p q : ℕ) (c : ℂ) (M : Mat I m' m) : lay p q (c • M) = c • lay p q M := by
  simp only [lay, juxt_smul_left, juxt_smul_right]

theorem lay_apply (p q : ℕ) (M : Mat I m' m) (y : Fin (p + m' + q) → I) (x : Fin (p + m + q) → I) :
    lay p q M y x =
      (if (∀ i : Fin p, y (Fin.castAdd q (Fin.castAdd m' i)) = x (Fin.castAdd q (Fin.castAdd m i))) ∧
          (∀ i : Fin q, y (Fin.natAdd (p + m') i) = x (Fin.natAdd (p + m) i)) then 1 else 0) *
        M (fun i => y (Fin.castAdd q (Fin.natAdd p i))) (fun i => x (Fin.castAdd q (Fin.natAdd p i))) := by
  simp only [lay, juxt_apply, Matrix.one_apply, funext_iff]
  by_cases h1 : ∀ i : Fin p, y (Fin.castAdd q (Fin.castAdd m' i)) = x (Fin.castAdd q (Fin.castAdd m i))
  · by_cases h2 : ∀ i : Fin q, y (Fin.natAdd (p + m') i) = x (Fin.natAdd (p + m) i)
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

end Lay

end SymPlGH.Paper.Coordinates

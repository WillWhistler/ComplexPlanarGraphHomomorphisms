module

public import Mathlib.Data.Fintype.Perm
public import SymPlGH.Even.Support.CodeFrame
public import SymPlGH.Even.Support.Words
public import SymPlGH.Decision.Even.Bound.NameCount
public import SymPlGH.Problem.Field.FieldReaderClasses

/-!
# The dimensions of the objects of the finite support

Theorem 42.2 (all single-code regular frames have dimension at most `k` by the count of
regular lists, since each code has at most `q` points, and every current has dimension at most
`q`) and Lemma 13.28 (the squared norm of `1_K` counts the regular lists).

* `card_regularFrame`, `card_regularFrame_le`: the regular frame of a placed code with `r` points has dimension
  the number of regular (bijective) lists, at most `r!`.
* `blockCount_le`: the maximal code of a shore with `q` colours has at most `q` atoms.
* `card_fieldReaderClass_le`: there are at most as many reader classes as control colours.
* `card_wordObj`: the dimension of a word of objects is the product of the dimensions of its letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.TwoSorted SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.Decision.Spaces.Pair
  SymPlGH.Envelope
open scoped Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

variable (Q : PlacedCode R)

/-- The trace of the regular projection is the number of regular lists. -/
theorem regularProj_trace : Q.proj.trace = (Q.frameCount : ℂ) := by
  rw [SymPlGH.CopyPartition.physicalDistinctTupleProjection_trace Q.S.exchange Q.square Q.braid Q.self Q.fix
    Q.natural, PlacedCode.frameCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- **The regular frame has dimension the number of regular lists** (Lemma 13.28). -/
theorem card_regularFrame : Fintype.card Q.regularFrame.X = Q.frameCount := by
  have h : ((Fintype.card Q.regularFrame.X : ℕ) : ℂ) = (Q.frameCount : ℂ) := by
    rw [← regularProj_trace Q]
    change ((Fintype.card (Fin (isoRank Q.proj)) : ℕ) : ℂ) = _
    rw [Fintype.card_fin]
    exact isoRank_eq_trace Q.proj_herm Q.proj_idem
  exact_mod_cast h

/-- The regular lists of `r` slots on `r` points number `r!`. -/
theorem frameCount_le_factorial : Q.frameCount ≤ (Q.slots + 2).factorial := by
  classical
  unfold PlacedCode.frameCount
  calc (Finset.univ.filter fun x : CodeWordIndex Q.C (Q.slots + 2) => Function.Injective x).card
      ≤ Fintype.card (Fin (Q.slots + 2) ↪ Q.C) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_le_of_injective (fun x => ⟨x.1, (Finset.mem_filter.1 x.2).2⟩) ?_
        intro x y h
        exact Subtype.ext (congrArg (fun e : Fin (Q.slots + 2) ↪ Q.C => (e : Fin (Q.slots + 2) → Q.C)) h)
    _ = (Q.slots + 2).factorial := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Q.full, Nat.descFactorial_self]

/-- **The regular frame of a placed code with `r` points has dimension at most `r!`** (Section 42). -/
theorem card_regularFrame_le : Fintype.card Q.regularFrame.X ≤ (Q.slots + 2).factorial := by
  rw [card_regularFrame Q]
  exact frameCount_le_factorial Q

/-- **The maximal code of a shore with `q` colours has at most `q` atoms**: the atoms index the blocks of the
unitary split of the colours. -/
theorem blockCount_le {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
    {embed : P.field.K →+* ℂ} (C : NativeUniformCodeModel R side colour embed) :
    C.split.blockCount ≤ Fintype.card I := by
  classical
  have h1 := card_le_of_isometry C.split.unitary C.split.isometry
  have h2 : Fintype.card (Fin C.split.blockCount) ≤
      Fintype.card (SymPlGH.SplitBlockCarrier C.split.size C.split.multiplicity) := by
    refine Fintype.card_le_of_injective (fun a => ⟨a, ⟨0, C.split.size_pos a⟩, ⟨0, C.split.multiplicity_pos a⟩⟩) ?_
    intro a b h
    exact (Sigma.mk.inj_iff.mp h).1
  rw [Fintype.card_fin] at h2
  exact h2.trans h1

/-- **There are at most as many reader classes as control colours.** -/
theorem card_fieldReaderClass_le {C I K : Type*} [Fintype C] [Field K] (V : C → I → K)
    [Fintype (FieldReaderClass V)] : Fintype.card (FieldReaderClass V) ≤ Fintype.card C :=
  Fintype.card_le_of_surjective _ (fieldReaderClass_surjective V)

/-- The dimension of a tensor product of objects is the product of the dimensions. -/
theorem card_tensor (Y Z : NativeObject R) : Fintype.card (Y.tensor Z).X = Fintype.card Y.X * Fintype.card Z.X :=
  Fintype.card_prod _ _

/-- **The dimension of a word of objects is the product of the dimensions of its letters.** -/
theorem card_wordObj {β : Type} (M : β → NativeObject R) :
    ∀ w : List β, Fintype.card (wordObj M w).X = (w.map fun b => Fintype.card (M b).X).prod
  | [] => by simp
  | b :: w => by
    change Fintype.card ((M b).X × (wordObj M w).X) = _
    rw [Fintype.card_prod, card_wordObj M w, List.map_cons, List.prod_cons]

/-- A word of `n` letters of dimension at most `d` has dimension at most `d^n`. -/
theorem card_wordObj_le {β : Type} (M : β → NativeObject R) (d : ℕ) (hd : ∀ b, Fintype.card (M b).X ≤ d)
    (w : List β) : Fintype.card (wordObj M w).X ≤ d ^ w.length := by
  rw [card_wordObj]
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hd b) ih

/-- The total dimension of the family `K · w`, `w` the words of length below `s` in letters of dimension at most
`d`, is at most `dim K · ∑_{j < s} (n d)^j`, `n` the number of letters. -/
theorem sum_card_words_le {α : Type} [Fintype α] (K : NativeObject R) (M : α → NativeObject R) (d s : ℕ)
    (hM : ∀ a, Fintype.card (M a).X ≤ d) :
    ∑ b : (Σ j : Fin s, (Fin j → α)), Fintype.card (K.tensor (wordObj M (List.ofFn b.2))).X ≤
      Fintype.card K.X * ∑ j ∈ Finset.range s, (Fintype.card α * d) ^ j := by
  rw [Fintype.sum_sigma, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ∑ v : Fin j → α, Fintype.card (K.tensor (wordObj M (List.ofFn v))).X
      ≤ ∑ _v : Fin j → α, Fintype.card K.X * d ^ (j : ℕ) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [card_tensor]
        refine Nat.mul_le_mul_left _ ?_
        have := card_wordObj_le M d hM (List.ofFn v)
        rwa [List.length_ofFn] at this
    _ = Fintype.card K.X * (Fintype.card α * d) ^ (j : ℕ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_pow]
        ring

end SymPlGH.Decision.Even.Bound

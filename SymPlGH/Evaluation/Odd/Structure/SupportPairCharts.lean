module

public import SymPlGH.Evaluation.Odd.Structure.DoubleHadamard
public import SymPlGH.Problem.Cyclic.CyclicFramedCheckerboard

/-!
# The two charts of a support pair and their class refinement (Section 15)

See Section 15.

* `OddSupportPair.exists_sourceSupport_case`, `OddSupportPair.exists_sourceSupport`: a vector `w` with
  `supp w = S` and `supp Hw = T` (the field of the pair or the conjugate of its response, Lemma 15.5), in
  terms of the right unary of the pair.
* `OddSupportPair.classRefinement`: See Corollary 15.10: `T` is a union of left fine classes, `S` a
  union of right fine classes, every fine class lies in one opposite outer class, and the
  number of fine classes in an outer class is the same on both shores and constant.
* `OddSupportPair.exists_doubleHadamardCharts_of_cyclic`: at the local palette of a framed
  cyclic presentation with finite raw type, both charts of Corollary 15.10.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

private theorem leftSupport_iff (pair : OddSupportPair R) (i : Fin q) :
    i ∈ pair.leftSupport ↔ pair.left.gadget.tensor (fun _ => Sum.inl i) ≠ 0 := by
  have read := pair.left.gadget.swapShores_tensor (fun _ => rfl) (fun _ => Sum.inl i)
  change pair.left.swapShores.gadget.tensor (fun _ => Sum.inr i) = _ at read
  simp only [OddSupportPair.leftSupport,SelectedUnary.rightSupport,Finset.mem_filter,
    Finset.mem_univ,true_and,read]
  exact Iff.rfl

private theorem rightSupport_iff (pair : OddSupportPair R) (i : Fin q) :
    i ∈ pair.rightSupport ↔ pair.right.gadget.tensor (fun _ => Sum.inr i) ≠ 0 := by
  simp only [OddSupportPair.rightSupport,SelectedUnary.rightSupport,Finset.mem_filter,
    Finset.mem_univ,true_and]

/-- The support pair `(S, T, w)` of Lemma 15.8 in complex coordinates: a vector `w` on the right
shore with `supp w = S` and `supp Hw = T`. If the field of the pair is on the left (the right unary has
grade `−1`), `w` is the conjugate of its response, the right unary; otherwise `w` is the right unary
itself. Then `Hw` is `q` times the conjugate of the left unary when the left unary carries the word (its
grade is `1`), and the left unary itself when it is the response (its grade is `−1`). -/
theorem OddSupportPair.exists_sourceSupport_case (pair : OddSupportPair R)
    (hadamard : (core P).IsHadamard) :
    ∃ w : Fin q → ℂ, w ≠ 0 ∧ (∀ a, w a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
      (∀ b, (core P *ᵥ w) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
      ((pair.right.grade = -1 ∧ ∀ i,
          w i = star (P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) ∨
        (pair.right.grade = 1 ∧ ∀ i,
          w i = P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) ∧
      ((pair.left.grade = 1 ∧ ∀ i, (core P *ᵥ w) i =
          (Fintype.card (Fin q) : ℂ) * star (P.field.complexEmbedding (pair.left.gadget.tensor (fun _ => Sum.inl i)))) ∨
        (pair.left.grade = -1 ∧ ∀ i,
          (core P *ᵥ w) i = P.field.complexEmbedding (pair.left.gadget.tensor (fun _ => Sum.inl i)))) := by
  let embed := P.field.complexEmbedding
  let V := core P
  obtain ⟨a,active⟩ := pair.right.rightSupport_nonempty
  rcases pair.original with ⟨word,_,gL,gR,mark,response⟩ | ⟨word,_,gR,gL,mark,response⟩
  · let t := gradedProductTable P.leftFields word
    let v : Fin q → ℂ := fun i => embed (t i)
    have before (i : Fin q) : v i ≠ 0 ↔ i ∈ pair.leftSupport := by
      rw [leftSupport_iff]
      have raw := mark (⟨.inl i,rfl⟩ : UnmarkedUnary.Colour q q false)
      change pair.left.gadget.tensor (fun _ => Sum.inl i) = t i at raw
      rw [raw]
      exact map_ne_zero embed
    have after (i : Fin q) : (Vᵀ *ᵥ v) i ≠ 0 ↔ i ∈ pair.rightSupport := by
      rw [rightSupport_iff]
      have raw := response (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = ∑ x, t x * P.block x i at raw
      have value : embed (pair.right.gadget.tensor (fun _ => Sum.inr i)) = (Vᵀ *ᵥ v) i := by
        first | rw [raw,map_sum] | (rw [raw]; dsimp only; rw [map_sum])
        simp only [map_mul,mulVec,dotProduct,transpose_apply,V,v,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [← value]
      exact map_ne_zero embed
    let w := star (Vᵀ *ᵥ v)
    have own (i : Fin q) : w i ≠ 0 ↔ i ∈ pair.rightSupport := star_ne_zero.trans (after i)
    have reverse : Vᵀᵀ *ᵥ w = (Fintype.card (Fin q) : ℂ) • star v := by
      rw [show w = star (Vᵀ *ᵥ v) from rfl,mulVec_transpose,star_mulVec,
        vecMul_vecMul,hadamard.transpose.conjTranspose_mul,vecMul_smul,vecMul_one]
    have countLive : (Fintype.card (Fin q) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
    have image (i : Fin q) : (V *ᵥ w) i ≠ 0 ↔ i ∈ pair.leftSupport := by
      rw [show V *ᵥ w = (Fintype.card (Fin q) : ℂ) • star v by
          simpa only [transpose_transpose] using reverse,
        Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff,Pi.star_apply,star_ne_zero,before,
        and_iff_right countLive]
    refine ⟨w,fun dead => (own a).mpr active (congrFun dead a),own,image,Or.inl ⟨gR,fun i => ?_⟩,
      Or.inl ⟨gL,fun i => ?_⟩⟩
    · have raw := response (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = ∑ x, t x * P.block x i at raw
      have value : embed (pair.right.gadget.tensor (fun _ => Sum.inr i)) = (Vᵀ *ᵥ v) i := by
        first | rw [raw,map_sum] | (rw [raw]; dsimp only; rw [map_sum])
        simp only [map_mul,mulVec,dotProduct,transpose_apply,V,v,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      change star ((Vᵀ *ᵥ v) i) = _
      rw [← value]
    · have raw := mark (⟨.inl i,rfl⟩ : UnmarkedUnary.Colour q q false)
      change pair.left.gadget.tensor (fun _ => Sum.inl i) = t i at raw
      have hw : V *ᵥ w = (Fintype.card (Fin q) : ℂ) • star v := by
        simpa only [transpose_transpose] using reverse
      change (V *ᵥ w) i = _
      rw [hw, Pi.smul_apply, smul_eq_mul, Pi.star_apply, raw]
  · let t := gradedProductTable P.rightFields word
    let w : Fin q → ℂ := fun i => embed (t i)
    have before (i : Fin q) : w i ≠ 0 ↔ i ∈ pair.rightSupport := by
      rw [rightSupport_iff]
      have raw := mark (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = t i at raw
      rw [raw]
      exact map_ne_zero embed
    have after (i : Fin q) : (V *ᵥ w) i ≠ 0 ↔ i ∈ pair.leftSupport := by
      rw [leftSupport_iff]
      have raw := response (⟨.inl i,rfl⟩ : UnmarkedUnary.Colour q q false)
      change pair.left.gadget.tensor (fun _ => Sum.inl i) = ∑ y, t y * P.block i y at raw
      have value : embed (pair.left.gadget.tensor (fun _ => Sum.inl i)) = (V *ᵥ w) i := by
        first | rw [raw,map_sum] | (rw [raw]; dsimp only; rw [map_sum])
        simp only [map_mul,mulVec,dotProduct,V,w,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [← value]
      exact map_ne_zero embed
    refine ⟨w,fun dead => (before a).mpr active (congrFun dead a),before,after,Or.inr ⟨gR,fun i => ?_⟩,
      Or.inr ⟨gL,fun i => ?_⟩⟩
    · have raw := mark (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = t i at raw
      change embed (t i) = _
      rw [raw]
    · have raw := response (⟨.inl i,rfl⟩ : UnmarkedUnary.Colour q q false)
      change pair.left.gadget.tensor (fun _ => Sum.inl i) = ∑ y, t y * P.block i y at raw
      have value : embed (pair.left.gadget.tensor (fun _ => Sum.inl i)) = (V *ᵥ w) i := by
        first | rw [raw,map_sum] | (rw [raw]; dsimp only; rw [map_sum])
        simp only [map_mul,mulVec,dotProduct,V,w,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      exact value.symm

/-- The support pair `(S, T, w)` of Lemma 15.8 in complex coordinates: a vector `w` on the right
shore with `supp w = S` and `supp Hw = T`. -/
theorem OddSupportPair.exists_sourceSupport (pair : OddSupportPair R) (hadamard : (core P).IsHadamard) :
    ∃ w : Fin q → ℂ, w ≠ 0 ∧ (∀ a, w a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
      (∀ b, (core P *ᵥ w) b ≠ 0 ↔ b ∈ pair.leftSupport) := by
  obtain ⟨w, h1, h2, h3, -⟩ := pair.exists_sourceSupport_case hadamard
  exact ⟨w, h1, h2, h3⟩

/-- **(Corollary 15.10)** (class refinement) at the two charts of a support pair. With `C` the
S-form (fine row classes `λ`, outer column classes `J`) and `A` the T-form (its rows are the
columns of `H`: fine column classes `μ`, outer row classes `I`):
1. `T` is a union of left fine classes; 2. `S` is a union of right fine classes;
3. every left fine class lies in one left outer class; 4. every right fine class lies in one
right outer class; 5. the number of left fine classes in a left outer class equals the number
of right fine classes in a right outer class, for all choices (the constant `m`), and
`h_R · m = |T|`. -/
theorem OddSupportPair.classRefinement (pair : OddSupportPair R) (hadamard : (core P).IsHadamard)
    (charts : DoubleHadamardCharts P pair.rightSupport pair.leftSupport) :
    (∀ a b, (charts.right.row a).2 = (charts.right.row b).2 →
        (a ∈ pair.leftSupport ↔ b ∈ pair.leftSupport)) ∧
      (∀ a b, (charts.left.row a).2 = (charts.left.row b).2 →
        (a ∈ pair.rightSupport ↔ b ∈ pair.rightSupport)) ∧
      (∀ a b, (charts.right.row a).2 = (charts.right.row b).2 →
        (charts.left.column a).1 = (charts.left.column b).1) ∧
      (∀ a b, (charts.left.row a).2 = (charts.left.row b).2 →
        (charts.right.column a).1 = (charts.right.column b).1) ∧
      (∀ I J, Fintype.card {l : pair.rightSupport // charts.right.outerOfFine charts.left l = I} =
        Fintype.card {μ : pair.leftSupport // charts.left.outerOfFine charts.right μ = J}) ∧
      (∀ I, Fintype.card (Fin (q / pair.rightSupport.card)) *
        Fintype.card {l : pair.rightSupport // charts.right.outerOfFine charts.left l = I} =
          pair.leftSupport.card) := by
  obtain ⟨w,_,rightSupport,leftSupport⟩ := pair.exists_sourceSupport hadamard
  obtain ⟨unionLeft,unionRight,refines,opposite⟩ :=
    charts.rightForm.pair_classRefinement hadamard charts.leftForm w rightSupport leftSupport
  refine ⟨unionLeft,unionRight,refines,opposite,fun I J => ?_,fun I => ?_⟩
  · exact MaskedHadamardClassNumbering.paired_card_outerOfFine_fibre charts.right charts.left
      refines opposite I J
  · have h := MaskedHadamardClassNumbering.card_outerOfFine_fibre charts.right charts.left refines I
    simpa only [Fintype.card_fin] using h

variable {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- **(Corollary 15.10) at a cyclic datum** (Section 15): the local palette of a framed cyclic
presentation with finite raw type gives, at every support pair, the S-form of `H` on `S` and
the T-form on `T`. The common period is the entry period. -/
theorem OddSupportPair.exists_doubleHadamardCharts_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) :
    Nonempty (DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) := by
  obtain ⟨a,_⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  refine pair.exists_doubleHadamardCharts period C.entryPositive (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_right _ _) (fun x y => ?_) (C.local_isHadamard positive)
    (fun n word => C.finite_markedRays_of_rawType finite word)
  rw [← map_pow,C.entryPeriodic,map_one]

/-- `core` of the local palette is the unscaled Hadamard core of the cyclic datum. -/
theorem core_isHadamard_of_cyclic (C : FramedCyclicPresentation D period) (positive : 0 < q) :
    (core D.presentation).IsHadamard :=
  C.local_isHadamard positive

end SymPlGH.Evaluation.Odd

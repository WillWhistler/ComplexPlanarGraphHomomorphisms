module

public import SymPlGH.Even.Support.Schur

/-!
# Finitely many classes of simple summands

See Theorem 42.2: one `B` is constructed such that every old word `w` satisfies `w ⪯ B`, so each simple
occurring in such a word occurs in `B`, by a nonzero component of the embedding between simples. This chooses one
name for each class of simple summands of old words, with the tensor unit for zero, and native unitary
decompositions; the finite tests of Lemma 43.2 hold since every transition is native, hence block scalar by
simplicity, and conversely every allowed map between old words is native.

For a family of native objects `obj w`, each dominated by one finite family `B`:

* `exists_equivalent_of_dominated`: every minimal projection on a dominated object is equivalent to a minimal
  projection of a fixed decomposition of a member of `B`;
* `exists_classRepresentatives`: finitely many minimal projections `p i` on objects of the family, pairwise
  inequivalent, to one of which every minimal projection on every object of the family is equivalent;
* `exists_nameDecomposition`: the identity of every object of the family is the sum of `uₖ uₖᴴ` for native
  partial isometries `uₖ` from representatives (`uₖᴴ uₖ = p (lab k)`, `uₖᴴ uₖ' = 0` for `k ≠ k'`);
* `blockScalar_ne`, `blockScalar_eq`: the blocks `u'ᴴ F u` of a native map are zero between inequivalent
  representatives and scalar multiples of the representative at one representative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted Matrix
open scoped Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace NativeObject

/-- **A minimal projection on a dominated object meets a member of the family** (Theorem 42.2). -/
theorem exists_equivalent_of_dominated (Mi : MirrorData R) {β : Type} {Y : NativeObject R}
    {B : β → NativeObject R} (hY : Dominated Y B) {e : Matrix Y.X Y.X ℂ} (he : Y.IsMinimal e)
    (m : β → ℕ) (q : ∀ b, Fin (m b) → Matrix (B b).X (B b).X ℂ) (hq : ∀ b k, (B b).IsMinimal (q b k))
    (hsum : ∀ b, ∑ k, q b k = 1) :
    ∃ b k, Equivalent Y (B b) e (q b k) := by
  classical
  obtain ⟨S, _, j, ι, hι, hιsum⟩ := hY
  -- some component of the embedding does not kill `e`
  have hex : ∃ s, ι s * e ≠ 0 := by
    by_contra hall
    push Not at hall
    apply he.ne_zero
    calc e = e * 1 * e := by rw [Matrix.mul_one, he.proj.idem]
      _ = ∑ s, (ι s * e)ᴴ * (ι s * e) := by
          rw [← hιsum, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [conjTranspose_mul, he.proj.herm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hall]
  obtain ⟨s, hs⟩ := hex
  have hex2 : ∃ k, q (j s) k * ι s * e ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hs
    calc ι s * e = (∑ k, q (j s) k) * (ι s * e) := by rw [hsum, Matrix.one_mul]
      _ = 0 := by
          rw [Matrix.sum_mul]
          exact Finset.sum_eq_zero fun k _ => by rw [← Matrix.mul_assoc]; exact hall k
  obtain ⟨k, hk⟩ := hex2
  exact ⟨j s, k, equivalent_of_ne_zero Mi he (hq (j s) k) (hι s) hk⟩

/-- **Finitely many classes** (Theorem 42.2): representatives of the classes of minimal projections on the
objects of a family dominated by one finite family. -/
theorem exists_classRepresentatives (Mi : MirrorData R) {ι β : Type} [Finite β] (obj : ι → NativeObject R)
    (B : β → NativeObject R) (hdom : ∀ w, Dominated (obj w) B) :
    ∃ (n : ℕ) (Z : Fin n → ι) (p : ∀ i, Matrix (obj (Z i)).X (obj (Z i)).X ℂ),
      (∀ i, (obj (Z i)).IsMinimal (p i)) ∧
      (∀ i j, Equivalent (obj (Z i)) (obj (Z j)) (p i) (p j) → i = j) ∧
      ∀ w (e : Matrix (obj w).X (obj w).X ℂ), (obj w).IsMinimal e → ∃ i, Equivalent (obj w) (obj (Z i)) e (p i) := by
  classical
  have : Fintype β := Fintype.ofFinite β
  choose m q hq horth hsum using fun b => exists_decomposition Mi (B b)
  let T := Σ b, Fin (m b)
  let Reached : T → Prop := fun τ =>
    ∃ w, ∃ e : Matrix (obj w).X (obj w).X ℂ, (obj w).IsMinimal e ∧ Equivalent (obj w) (B τ.1) e (q τ.1 τ.2)
  let T' := {τ : T // Reached τ}
  let rel : T' → T' → Prop := fun τ τ' => Equivalent (B τ.1.1) (B τ'.1.1) (q τ.1.1 τ.1.2) (q τ'.1.1 τ'.1.2)
  have equiv : Equivalence rel :=
    ⟨fun τ => Equivalent.refl (hq _ _).proj,
     fun h => Equivalent.symm Mi h,
     fun h h' => Equivalent.trans (hq _ _).proj (hq _ _).proj h h'⟩
  let st : Setoid T' := ⟨rel, equiv⟩
  let Qt := Quotient st
  have : Finite Qt := inferInstance
  let eqv : Qt ≃ Fin (Nat.card Qt) := Finite.equivFin Qt
  -- the witness of a reached index
  let wit : T' → ι := fun τ => Classical.choose τ.2
  have witSpec : ∀ τ : T', ∃ e : Matrix (obj (wit τ)).X (obj (wit τ)).X ℂ, (obj (wit τ)).IsMinimal e ∧
      Equivalent (obj (wit τ)) (B τ.1.1) e (q τ.1.1 τ.1.2) := fun τ => Classical.choose_spec τ.2
  let witE : ∀ τ : T', Matrix (obj (wit τ)).X (obj (wit τ)).X ℂ := fun τ => Classical.choose (witSpec τ)
  have witE_spec : ∀ τ : T', (obj (wit τ)).IsMinimal (witE τ) ∧
      Equivalent (obj (wit τ)) (B τ.1.1) (witE τ) (q τ.1.1 τ.1.2) := fun τ => Classical.choose_spec (witSpec τ)
  let rep : Fin (Nat.card Qt) → T' := fun i => Quotient.out (eqv.symm i)
  refine ⟨Nat.card Qt, fun i => wit (rep i), fun i => witE (rep i), fun i => (witE_spec (rep i)).1, ?_, ?_⟩
  · intro i j hij
    apply eqv.symm.injective
    rw [← Quotient.out_eq (eqv.symm i), ← Quotient.out_eq (eqv.symm j)]
    apply Quotient.sound
    change Equivalent (B (rep i).1.1) (B (rep j).1.1) _ _
    have hi := witE_spec (rep i)
    have hj := witE_spec (rep j)
    exact Equivalent.trans (hq _ _).proj (hq _ _).proj
      (Equivalent.trans (hq _ _).proj hj.1.proj (Equivalent.symm Mi hi.2) hij) hj.2
  · intro w e he
    obtain ⟨b, k, hbk⟩ := exists_equivalent_of_dominated Mi (hdom w) he m q hq hsum
    let τ : T' := ⟨⟨b, k⟩, w, e, he, hbk⟩
    refine ⟨eqv ⟦τ⟧, ?_⟩
    have hrep : rep (eqv ⟦τ⟧) ≈ τ := by
      change Quotient.out (eqv.symm (eqv ⟦τ⟧)) ≈ τ
      rw [Equiv.symm_apply_apply]
      exact Quotient.mk_out τ
    have hw := witE_spec (rep (eqv ⟦τ⟧))
    exact Equivalent.trans he.proj hw.1.proj
      (Equivalent.trans he.proj (hq _ _).proj hbk (Equivalent.symm Mi hrep)) (Equivalent.symm Mi hw.2)

/-- **Unitary decompositions into representatives** (Lemma 14.20): partial
isometries `uₖ` from representatives into an object of the family, with `uₖᴴ uₖ = p (lab k)`,
`uₖᴴ uₖ' = 0` for `k ≠ k'` and `∑ uₖ uₖᴴ = 1`. -/
theorem exists_nameDecomposition (Mi : MirrorData R) {ι : Type} (obj : ι → NativeObject R) {n : ℕ}
    (Z : Fin n → ι) (p : ∀ i, Matrix (obj (Z i)).X (obj (Z i)).X ℂ)
    (complete : ∀ w (e : Matrix (obj w).X (obj w).X ℂ), (obj w).IsMinimal e →
      ∃ i, Equivalent (obj w) (obj (Z i)) e (p i)) (w : ι) :
    ∃ (m : ℕ) (lab : Fin m → Fin n) (u : ∀ k, Matrix (obj w).X (obj (Z (lab k))).X ℂ),
      (∀ k, u k ∈ (obj (Z (lab k))).Hom (obj w)) ∧ (∀ k, (u k)ᴴ * u k = p (lab k)) ∧
      (∀ k k', k ≠ k' → (u k)ᴴ * u k' = 0) ∧ ∑ k, u k * (u k)ᴴ = 1 := by
  classical
  obtain ⟨m, f, hf, horth, hsum⟩ := exists_decomposition Mi (obj w)
  choose lab hlab using fun k => complete w (f k) (hf k)
  choose v hv hv₁ hv₂ using hlab
  refine ⟨m, lab, fun k => (v k)ᴴ, fun k => adjoint_mem Mi (hv k), fun k => ?_, fun k k' hkk' => ?_, ?_⟩
  · rw [conjTranspose_conjTranspose]; exact hv₂ k
  · show ((v k)ᴴ)ᴴ * (v k')ᴴ = 0
    rw [conjTranspose_conjTranspose]
    have h₁ : v k * f k = v k := mul_initial (hf k).proj.idem (v k) (hv₁ k)
    have h₂ : v k' * f k' = v k' := mul_initial (hf k').proj.idem (v k') (hv₁ k')
    calc v k * (v k')ᴴ = (v k * f k) * (v k' * f k')ᴴ := by rw [h₁, h₂]
      _ = v k * (f k * f k') * (v k')ᴴ := by
          rw [conjTranspose_mul, (hf k').proj.herm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [horth k k' hkk', Matrix.mul_zero, Matrix.zero_mul]
  · rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_conjTranspose]
    exact hv₁ k

end NativeObject

end SymPlGH.Even.Support

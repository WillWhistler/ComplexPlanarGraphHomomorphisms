module

public import SymPlGH.Paper.ProcedureTheorem
public import SymPlGH.Paper.ProcedureForward
public import SymPlGH.Paper.ProcedurePurifiedTable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The steps on the purified block decide the normal form, and return one

Let `A` be a bipartite block and `B` a purification of it (`IsPurification`):
every entry of `B` is a root of unity times a positive rational, and `B` has
the multiplicative relations of `A`. The steps on `B`:

1. the classes of proportional rows and columns, 2. the magnitudes, 3. the
table `K = B/(ρ ρ')` and `U = (K K^* K)/K` (as in `Labelling`, `ClassPass`);
4. the table `N = 2^{l(v)}` from free exponent vectors of `|K|` and `U` and a
separating form (`ExponentData`); its classes of equal rows are the parts;
5. the interval test on `N Nᵀ` gives the graph of the cube on the parts;
6. each column receives the word of the rows whose largest entry of `N` it
holds; 7. the indices from proportional rows on the columns of one word
(`Labelling.PurifiedSpec`); 8., 9. the remaining data by quotients and the two
laws (`Labelling.Step8Pass`, `Labelling.Step9Pass`).

**Soundness** (`purifiedOutput`, `hasBipartiteNormalForm_of_purifiedSteps`): if
the tests pass, the data computed on `B`, carried back to `A` by the inverse of
the purification, are a bipartite normal form of `A`.

**Completeness** (`purifiedSteps_pass_of_form`): if `B` has a bipartite normal
form, then for every choice made in Steps 1 to 7 (every set of free exponent
vectors, every separating form, every reading of the cube) and every choice of
the square roots in Step 8, the diagonal test of Step 5 passes and Steps 8
and 9 pass (`purifiedTests_of_form`); and the steps can be run
(`exists_purifiedLabelling`).

So `A` has a bipartite normal form exactly when the steps on `B` succeed
(`hasBipartiteNormalForm_iff_purifiedSteps`). The purification is used only
in Step 4, to see every bit in `N` (`ExponentData.bitWeight_ne_zero`).
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators ComplexConjugate Matrix

variable {l r : ℕ}

/-- Every entry is a root of unity times a positive rational. -/
def IsPurifiedTable (B : Fin l → Fin r → ℂ) : Prop :=
  ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ B x y = φ * c

theorem isPurified_of_isPurification {A B : Fin l → Fin r → ℂ} (h : IsPurification A B) :
    IsPurifiedTable B :=
  h.2.1

namespace Labelling

variable {B : Fin l → Fin r → ℂ} (L : Labelling B) (Ed : ExponentData L.K)

/-- **Steps 4 to 7 on the purified block**: the words are constant exactly on
the classes of equal rows of `N` (Step 4), adjacent exactly at the edges of the
interval test (Step 5), and a column has the word of a row exactly when it
holds a largest entry of `N` in that row (Step 6); the indices are those of
the rigidity test on the columns, resp. rows, of the word of the fixed column,
resp. row (Step 7). -/
structure PurifiedSpec : Prop where
  rowWord_iff : ∀ x x', L.rowWord x = L.rowWord x' ↔ SameTableRows Ed.table x x'
  rowAdj_iff : ∀ x x', hammingDist (L.rowWord x) (L.rowWord x') = 1 ↔ IntervalAdj Ed.table x x'
  matching : ∀ x y, L.colWord y = L.rowWord x ↔ RowMax Ed.table x y
  rowIndex_iff : ∀ x x', L.rowIndex x = L.rowIndex x' ↔ SameCoreRows L.K L.o' x x'
  colIndex_iff : ∀ y y', L.colIndex y = L.colIndex y' ↔ SameCoreRows (transposeTable L.K) L.o y y'

/-- **The tests of Steps 3 and 5**: `U` has no zero, and `N Nᵀ` has a constant
diagonal. -/
structure PurifiedTests : Prop where
  path_ne_zero : ∀ x y, pathRatio L.K x y ≠ 0
  gram_diag : ∀ x x', gram Ed.table x x = gram Ed.table x' x'

end Labelling

/-! ### The couplings of a purified block -/

/-- On a purified block every coupling of a normal form is a root of unity
times a positive rational: it is a quotient of entries times roots of unity. -/
theorem _root_.SymPlGH.Paper.BipartiteNormalForm.coupling_purified {B : Fin l → Fin r → ℂ}
    (hB : IsPurifiedTable B)
    (hB0 : ∀ x y, B x y ≠ 0) (F : BipartiteNormalForm B) (j : Fin F.bits) :
    ∃ (τ : ℂ) (q : ℚ), IsOfFinOrder τ ∧ 0 < q ∧ F.coupling j = τ * q :=
  InGroup.purified hB (F.purCoupling_inGroup hB0 j)

/-- Every bit vector occurs on `order × colTwins` columns. -/
theorem card_cw_fibre {B : Fin l → Fin r → ℂ} (F : BipartiteNormalForm B) (v : Fin F.bits → Bool) :
    (Finset.univ.filter fun y => cw F y = v).card = F.order * F.colTwins := by
  have e : ∀ a, (Finset.univ.filter fun y => cw F y = v).filter (fun y => ci F y = a) =
      Finset.univ.filter fun y => ci F y = a ∧ cw F y = v := by
    intro a; ext y; simp [and_comm]
  rw [Finset.card_eq_sum_card_fiberwise (f := ci F) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp_rw [e, fibre_card_cols]
  simp

/-! ### Steps 4 to 6 recover the words of a normal form -/

section Recover

variable {B : Fin l → Fin r → ℂ} (hB : IsPurifiedTable B) (hB0 : ∀ x y, B x y ≠ 0) [NeZero r]
  (F : BipartiteNormalForm B) (L : Labelling B) (hC : L.ClassPass) (Ed : ExponentData L.K)

include hB hB0 hC in
/-- On a purified block with a bipartite normal form, `N` is a product over the
bits of the words of the form. -/
theorem exists_cubeProduct_of_form :
    ∃ (c : ℝ) (ν : Fin F.bits → ℝ), IsCubeProduct Ed.table (rw F) (cw F) c ν :=
  Ed.is_cube_product (quotientPresentation F (rowScale F L hC) (colScale F L hC))
    (quotientPresentation_reduced F (rowScale F L hC) (colScale F L hC))
    (uniformClasses_quotient F (rowScale F L hC) (colScale F L hC)) (F.coupling_purified hB hB0)

theorem relabelWord_xor {e e' : ℕ} (π : Fin e ≃ Fin e') (t : Fin e' → Bool) (v b : Fin e → Bool) :
    relabelWord π t (fun i => xor (v i) (b i)) =
      relabelWord π (fun j => xor (t j) (b (π.symm j))) v := by
  funext j
  dsimp only [relabelWord]
  cases v (π.symm j) <;> cases b (π.symm j) <;> cases t j <;> rfl

theorem largestWord_largestWord {E : Type} (ν : E → ℝ) (a : E → Bool) :
    largestWord ν (largestWord ν a) = a := by
  funext j; unfold largestWord; cases a j <;> cases largestShift ν j <;> rfl

include hB hB0 hC in
/-- **Steps 4 to 7 on the purified block recover the labels of the form**, up
to one bijection of the bits, a translation on each side and bijections of
the indices. -/
theorem exists_relabel_purified (hS : L.PurifiedSpec Ed) : Nonempty (Relabel F L) := by
  obtain ⟨c, ν, hN⟩ := exists_cubeProduct_of_form hB hB0 F L hC Ed
  set R := rowScale F L hC
  set R' := colScale F L hC
  have hM := card_cw_fibre F
  have hw : ∀ x x', rw F x = rw F x' ↔ L.rowWord x = L.rowWord x' := fun x x' =>
    (sameTableRows_iff hN (cw_surjective F) x x').symm.trans (hS.rowWord_iff x x').symm
  have hadj : ∀ x x', hammingDist (rw F x) (rw F x') = 1 ↔
    hammingDist (L.rowWord x) (L.rowWord x') = 1 :=
    fun x x' => (intervalAdj_iff hN (rw_surjective F) (cw_surjective F) hM x x').symm.trans
      (hS.rowAdj_iff x x').symm
  obtain ⟨π, tL, hL⟩ := exists_cube_relabel (rw F) L.rowWord (rw_surjective F)
    L.rowWord_surjective hw hadj
  have hcol : ∀ y, L.colWord y = relabelWord π
    (fun j => xor (tL j) (largestShift ν (π.symm j))) (cw F y) := by
    intro y
    obtain ⟨x, hx⟩ := rw_surjective F (largestWord ν (cw F y))
    have hm : L.colWord y = L.rowWord x := (hS.matching x y).mpr
      ((rowMax_iff hN (cw_surjective F) x y).mpr
      (by rw [hx, largestWord_largestWord]))
    rw [hm, hL x, hx, ← relabelWord_xor]
    rfl
  obtain ⟨α, hα⟩ := exists_index_relabel (ri F) L.rowIndex (ri_surjective F) L.rowIndex_surjective
    (fun x x' => (sameCoreRows_quotient_iff F R R' L.o' x x').symm.trans
      (hS.rowIndex_iff x x').symm)
  obtain ⟨α', hα'⟩ := exists_index_relabel (ci F) L.colIndex (ci_surjective F) L.colIndex_surjective
    (fun y y' => (sameCoreCols_quotient_iff F R R' L.o y y').symm.trans (hS.colIndex_iff y y').symm)
  exact ⟨⟨π, tL, _, α, α', hL, hcol, hα, hα'⟩⟩

include hB hB0 F hC in
/-- The tests of Steps 3 and 5 pass on a purified block with a bipartite
normal form. -/
theorem purifiedTests_of_form : L.PurifiedTests Ed := by
  obtain ⟨c, ν, hN⟩ := exists_cubeProduct_of_form hB hB0 F L hC Ed
  exact ⟨(quotientPresentation F (rowScale F L hC) (colScale F L hC)).pathRatio_ne_zero
    (uniformClasses_quotient F (rowScale F L hC) (colScale F L hC)), gram_diag hN (card_cw_fibre F)⟩

include hB hB0 F hC in
/-- **Completeness**: on a purified block with a bipartite normal form, for
every labelling found by Steps 1 to 7 and every choice of the square roots of
the couplings, Steps 8 and 9 pass. -/
theorem purifiedSteps_pass_of_form (hS : L.PurifiedSpec Ed)
    (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) :
    L.Step8Pass ∧ L.Step9Pass := by
  obtain ⟨ρel⟩ := exists_relabel_purified hB hB0 F L hC Ed hS
  set P := presentedByOfRelabel F L hC ρel
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩⟩ := colourLaws_of_relabel F L hC ρel
  exact ⟨Labelling.step8Pass_of_presented P hsq, Labelling.step9Pass_of_presented P hsq r1 r2 c1 c2⟩

end Recover

/-! ### The steps can be run -/

section Run

variable {B : Fin l → Fin r → ℂ} (F : BipartiteNormalForm B)

/-- The word translated by a fixed word. -/
def xorWord {e : ℕ} (s b : Fin e → Bool) : Fin e → Bool := fun j => xor (s j) (b j)

theorem xorWord_xorWord {e : ℕ} (s b : Fin e → Bool) : xorWord (xorWord s b) b = s := by
  funext j; unfold xorWord; cases s j <;> cases b j <;> rfl

theorem xorWord_injective {e : ℕ} (b : Fin e → Bool) : Function.Injective fun s => xorWord s b :=
  fun s s' h => by
    rw [← xorWord_xorWord s b, ← xorWord_xorWord s' b]; exact congrArg (xorWord · b) h

/-- The labelling of the form with the column words translated by `b`, before
the square roots are chosen. -/
def shiftedLabelling (b : Fin F.bits → Bool) : Labelling B where
  bits := F.bits
  order := F.order
  rowWord := rw F
  rowIndex := ri F
  colWord y := xorWord (cw F y) b
  colIndex := ci F
  rowMag := rm F
  colMag := cm F
  rowRep a s := rowOf F s a ⟨0, F.rowTwins_pos⟩
  colRep a u := colOf F (xorWord u b) a ⟨0, F.colTwins_pos⟩
  rowRep_word a s := rw_rowOf F _ _ _
  rowRep_index a s := ri_rowOf F _ _ _
  colRep_word a u := by
    rw [cw_colOf, xorWord_xorWord]
  colRep_index a u := ci_colOf F _ _ _
  rowBase := ⟨0, F.order_pos⟩
  colBase := ⟨0, F.order_pos⟩
  coupling := F.coupling

/-- The same labelling with square roots of the cross ratios as couplings. -/
def runLabelling (b : Fin F.bits → Bool) : Labelling B :=
  { shiftedLabelling F b with
    coupling := fun ν => (IsAlgClosed.exists_pow_nat_eq ((shiftedLabelling F b).crossRatioAt ν)
      two_pos).choose }

theorem runLabelling_sq (b : Fin F.bits → Bool) (ν : Fin F.bits) :
    (runLabelling F b).coupling ν ^ 2 = (runLabelling F b).crossRatioAt ν :=
  (IsAlgClosed.exists_pow_nat_eq ((shiftedLabelling F b).crossRatioAt ν) two_pos).choose_spec

theorem classPass_runLabelling (b : Fin F.bits → Bool) : (runLabelling F b).ClassPass where
  rows := (classPass_ofForm F).rows
  cols y y' := by
    rw [(classPass_ofForm F).cols y y']
    change cw F y = cw F y' ∧ ci F y = ci F y' ↔ xorWord (cw F y) b = xorWord (cw F y') b ∧
      ci F y = ci F y'
    rw [(xorWord_injective b).eq_iff]
  rowAligned := (classPass_ofForm F).rowAligned
  colAligned := (classPass_ofForm F).colAligned

variable (hB : IsPurifiedTable B) (hB0 : ∀ x y, B x y ≠ 0) [NeZero r]

include F hB hB0 in
/-- **The steps can be run** on a purified block with a bipartite normal form:
there are data of Step 4, and a labelling meeting the specifications of
Steps 1 to 7, with square roots of the cross ratios. -/
theorem exists_purifiedLabelling :
    ∃ (L : Labelling B) (Ed : ExponentData L.K), L.ClassPass ∧ L.PurifiedSpec Ed ∧
      ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν := by
  set G := quotientPresentation F (MagScale.refl (rm F)) (MagScale.refl (cm F))
  have hU := uniformClasses_quotient F (MagScale.refl (rm F)) (MagScale.refl (cm F))
  obtain ⟨Ed⟩ := exists_exponentData (K := quotientTable B (rm F) (cm F)) G.table_ne_zero
    (G.pathRatio_ne_zero hU)
  obtain ⟨c, ν, hN⟩ := exists_cubeProduct_of_form hB hB0 F (labellingOfForm F)
    (classPass_ofForm F) Ed
  set L := runLabelling F (largestShift ν)
  refine ⟨L, Ed, classPass_runLabelling F _, ?_, runLabelling_sq F _⟩
  exact
  { rowWord_iff := fun x x' => (sameTableRows_iff hN (cw_surjective F) x x').symm
    rowAdj_iff := fun x x' =>
      (intervalAdj_iff hN (rw_surjective F) (cw_surjective F) (card_cw_fibre F) x x').symm
    matching := fun x y =>
      (show xorWord (cw F y) (largestShift ν) = rw F x ↔ cw F y = largestWord ν (rw F x) from
        ⟨fun e => by rw [← e]; exact (xorWord_xorWord _ _).symm,
          fun e => by rw [e]; exact xorWord_xorWord (rw F x) (largestShift ν)⟩).trans
        (rowMax_iff hN (cw_surjective F) x y).symm
    rowIndex_iff := fun x x' =>
      (sameCoreRows_quotient_iff F (MagScale.refl (rm F)) (MagScale.refl (cm F)) L.o' x x').symm
    colIndex_iff := fun y y' =>
      (sameCoreCols_quotient_iff F (MagScale.refl (rm F)) (MagScale.refl (cm F)) L.o y y').symm }

end Run

/-! ### The theorem -/

section Theorem

variable {A B : Fin l → Fin r → ℂ}

/-- **The output of the steps**: the bipartite normal form computed on the
purification `B`, carried back to `A` by the inverse of the purification. It
has the colours, bit vectors, indices, twin numbers, Hadamard factor and
phases computed on `B`. -/
def purifiedOutput [NeZero l] (hA : ∀ x y, A x y ≠ 0) (hP : IsPurification A B) (L : Labelling B)
    (hC : L.ClassPass) (h8 : L.Step8Pass) (h9 : L.Step9Pass) : BipartiteNormalForm A :=
  (L.toBipartiteNormalForm hC h8 h9).transferForm hP.1 hA hP.2.2.symm

/-- **Soundness.** If the tests of Steps 1, 2, 7, 8 and 9 pass on the
purification, the block has a bipartite normal form, `purifiedOutput`. -/
theorem hasBipartiteNormalForm_of_purifiedSteps [NeZero l] (hA : ∀ x y, A x y ≠ 0)
    (hP : IsPurification A B) (L : Labelling B) (hC : L.ClassPass) (h8 : L.Step8Pass)
    (h9 : L.Step9Pass) : HasBipartiteNormalForm A :=
  ⟨purifiedOutput hA hP L hC h8 h9⟩

/-- **Completeness.** If the block has a bipartite normal form, then on any
purification, for every labelling found by Steps 1 to 7 from any data of
Step 4 and every choice of the square roots, the tests of Steps 3, 5, 8 and 9
pass. -/
theorem purifiedSteps_pass_of_block [NeZero r] (hA : ∀ x y, A x y ≠ 0) (hP : IsPurification A B)
    (F : BipartiteNormalForm A) (L : Labelling B) (hC : L.ClassPass) (Ed : ExponentData L.K)
    (hS : L.PurifiedSpec Ed) (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) :
    L.PurifiedTests Ed ∧ L.Step8Pass ∧ L.Step9Pass := by
  set FB := F.transferForm hA hP.1 hP.2.2
  exact ⟨purifiedTests_of_form (isPurified_of_isPurification hP) hP.1 FB L hC Ed,
    purifiedSteps_pass_of_form (isPurified_of_isPurification hP) hP.1 FB L hC Ed hS hsq⟩

/-- **Theorem (the explicit steps on the purified block).** A bipartite block
has a bipartite normal form exactly when the steps on a purification of it
succeed; then they return one (`purifiedOutput`). -/
theorem hasBipartiteNormalForm_iff_purifiedSteps [NeZero l] [NeZero r] (hA : ∀ x y, A x y ≠ 0)
    (hP : IsPurification A B) :
    HasBipartiteNormalForm A ↔ ∃ (L : Labelling B) (Ed : ExponentData L.K), L.ClassPass ∧
      L.PurifiedSpec Ed ∧ (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) ∧ L.PurifiedTests Ed ∧
        L.Step8Pass ∧ L.Step9Pass := by
  constructor
  · rintro ⟨F⟩
    set FB := F.transferForm hA hP.1 hP.2.2
    obtain ⟨L, Ed, hC, hS, hsq⟩ := exists_purifiedLabelling FB
      (isPurified_of_isPurification hP) hP.1
    exact ⟨L, Ed, hC, hS, hsq, purifiedSteps_pass_of_block hA hP F L hC Ed hS hsq⟩
  · rintro ⟨L, -, hC, -, -, -, h8, h9⟩
    exact hasBipartiteNormalForm_of_purifiedSteps hA hP L hC h8 h9

end Theorem

end SymPlGH.Paper.Procedure

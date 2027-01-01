module

public import SymPlGH.Evaluation.Odd.Record.FineCutRange
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds

@[expose] public section

attribute [local simp] Function.swap

/-!
# The count of the Gram of the product at a fine cut (Lemma 15.17)

Lemma 15.17 (v v^* on J_(ij) is the number of ways of writing a grade of H_i cap H_j as a
sum of two, that is |H_i cap H_j| times I; every pair (i, j) occurs, through the grade-zero pair of units).

At a fine cut `c`:

* `Opens.eq_of_eq`: two maps of words opening the same natural map are equal (the converse of `Opens.eq`);
* `cUnitPair_ne_zero`, `jUncutRange_ne_zero`: the pair of host units is nonzero on the carriers (columns of ones), so
  the range `J′`, which contains it, is nonzero;
* `card_grades_le`: the grades of the host are at most `q²` (as many as the atoms of the two maximal codes);
* `jGram_of_carrier`: a Gram identity on the carriers is the Gram identity at the cut;
* `jGram_count_carrier`: **if the Gram of the product on the carriers is `ρ J′`, then `(d_B k²)² ρ` is a natural
  number at most `q²`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

section Kron

variable {α β γ δ : Type} [Fintype β] [Fintype δ]

/-- The Kronecker product of two nonzero matrices is nonzero. -/
theorem kronecker_ne_zero {A : Matrix α β ℂ} {B : Matrix γ δ ℂ} (hA : A ≠ 0) (hB : B ≠ 0) : A ⊗ₖ B ≠ 0 := by
  intro h
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hc
    exact hA (Matrix.ext fun i j => by_contra fun hne => hc ⟨i, j, hne⟩)
  obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra hc
    exact hB (Matrix.ext fun k l => by_contra fun hne => hc ⟨k, l, hne⟩)
  have e := congrFun (congrFun h (i, k)) (j, l)
  rw [Matrix.kroneckerMap_apply, Matrix.zero_apply] at e
  exact mul_ne_zero hij hkl e

end Kron

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **Two maps of words opening the same natural map are equal.** -/
theorem op_eq_of_eq {A B : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)} {f f' : A ⟶ B}
    {g g' : c.cw A.word ⟶ c.cw B.word} (h : c.Op f g) (h' : c.Op f' g') (e : g = g') : f = f' := by
  subst e
  unfold FineCut.Op Opens at h h'
  have e := (cancel_mono _).mp (h.trans h'.symm)
  exact e

/-- The zero map of words opens the zero map. -/
theorem op_zero {A B : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)} :
    c.Op (0 : A ⟶ B) (0 : c.cw A.word ⟶ c.cw B.word) := by
  unfold FineCut.Op Opens
  rw [show (0 : c.cw A.word ⟶ c.cw B.word) = (0 : ℂ) • (0 : c.cw A.word ⟶ c.cw B.word) from (zero_smul ℂ _).symm,
    CategoryTheory.Functor.map_smul, zero_smul, Limits.comp_zero]
  exact Limits.zero_comp

/-- A map of carriers is nonzero when its matrix is. -/
theorem carrier_ne_zero {P Q : PassedCarrier c.R c.hV c.hp} {f : P ⟶ Q} (h : PassedCarrier.mat f ≠ 0) : f ≠ 0 :=
  fun h0 => h (by rw [h0, PassedCarrier.mat_zero])

/-- The tensor product of two nonzero maps of carriers is nonzero. -/
theorem carrier_tensor_ne_zero {P Q P' Q' : PassedCarrier c.R c.hV c.hp} {f : P ⟶ Q} {g : P' ⟶ Q'}
    (hf : f ≠ 0) (hg : g ≠ 0) : f ⊗ₘ g ≠ 0 := by
  refine c.carrier_ne_zero ?_
  rw [PassedCarrier.mat_tensorHom]
  exact kronecker_ne_zero (fun h => hf (PassedCarrier.hom_ext (h.trans PassedCarrier.mat_zero.symm)))
    (fun h => hg (PassedCarrier.hom_ext (h.trans PassedCarrier.mat_zero.symm)))

/-- A map out of a left unitor is nonzero when the map is. -/
theorem leftUnitor_inv_comp_ne_zero {P Q : PassedCarrier c.R c.hV c.hp} {f : c.cw .empty ⊗ P ⟶ Q} (hf : f ≠ 0) :
    (λ_ P).inv ≫ f ≠ 0 := by
  intro h
  apply hf
  have e := congrArg (fun g => (λ_ P).hom ≫ g) h
  simp only [Limits.comp_zero] at e
  erw [Iso.hom_inv_id_assoc] at e
  exact e

/-- The column of ones of a fine strand is nonzero. -/
theorem cUnit_ne_zero (p : Bool) : c.cUnit p ≠ 0 := by
  refine c.carrier_ne_zero ?_
  obtain ⟨x⟩ := d.nonempty p
  intro h
  have e := congrFun (congrFun h x) ()
  exact one_ne_zero e

/-- **The pair of host units is nonzero on the carriers.** -/
theorem cUnitPair_ne_zero : c.cUnitPair ≠ 0 := by
  have hu : c.cHostUnit ≠ 0 :=
    c.leftUnitor_inv_comp_ne_zero (c.carrier_tensor_ne_zero (c.cUnit_ne_zero true) (c.cUnit_ne_zero false))
  exact c.leftUnitor_inv_comp_ne_zero (c.carrier_tensor_ne_zero hu hu)

/-- **The range `J′` at the cut is nonzero** ("every pair occurs, through the grade-zero pair of units"). -/
theorem jUncutRange_ne_zero : c.vacuum.jUncutRange ≠ 0 := by
  intro h0
  have hz : c.cJRange = 0 := by
    have h1 := c.opens_jUncutRange
    rw [h0] at h1
    exact Opens.eq c.r_pos h1 c.op_zero rfl
  have h := c.cUnitPair_range
  rw [hz, Limits.comp_zero] at h
  exact c.cUnitPair_ne_zero h.symm

/-- **The grades of the host at the cut are at most `q²`.** -/
theorem card_grades_le : Fintype.card (c.strands.KR.ι × c.strands.KL.ι) ≤ q ^ 2 := by
  rw [Fintype.card_prod, sq]
  have hR : Fintype.card c.strands.KR.ι ≤ q := by
    change Fintype.card (Fin (d.codeFamily.slotCount c.sort true)) ≤ q
    rw [Fintype.card_fin, c.full]
    exact ((Fintype.card_fin _).le.trans (d.s_le_card true)).trans (fineProbeLabel_card_le S T true)
  have hL : Fintype.card c.strands.KL.ι ≤ q := by
    change Fintype.card (Fin (d.codeFamily.slotCount c.sort false)) ≤ q
    rw [Fintype.card_fin, c.full]
    exact ((Fintype.card_fin _).le.trans (d.s_le_card false)).trans (fineProbeLabel_card_le S T false)
  exact Nat.mul_le_mul hR hL

/-- **A Gram identity of the product on the carriers is the Gram identity at the cut.** -/
theorem jGram_of_carrier {ρ : ℂ}
    (h : PassedCarrier.adj ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange) ≫
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange = ρ • c.cJRange) :
    (d.fineDagger c.R c.hV c.hp c.pass).adjoint
        ((c.vacuum.jUncutRange ⊗ₘ c.vacuum.jUncutRange) ≫ c.crossings.pairMulRaw ≫ c.vacuum.jUncutRange) ≫
      (c.vacuum.jUncutRange ⊗ₘ c.vacuum.jUncutRange) ≫ c.crossings.pairMulRaw ≫ c.vacuum.jUncutRange =
        ρ • c.vacuum.jUncutRange := by
  have hv := (c.opens_jUncutRange.tensor c.opens_jUncutRange).comp (c.opens_pairMulRaw.comp c.opens_jUncutRange)
  exact c.op_eq_of_eq (hv.adjoint.comp hv) (c.opens_jUncutRange.smul ρ) h

/-- **The Gram of the product at a fine cut counts** (Lemma 15.17): if the Gram of the product on the carriers is
`ρ J′`, then `(d_B k²)² ρ` is a natural number at most `q²`. -/
theorem jGram_count_carrier {ρ : ℂ}
    (h : PassedCarrier.adj ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange) ≫
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRaw ≫ c.cJRange = ρ • c.cJRange) :
    ∃ n : ℕ, n ≤ q ^ 2 ∧ (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2) ^ 2) * ρ = n := by
  obtain ⟨n, hn, e⟩ :=
    c.vacuum.jGram_count_adj c.vacuum.centre_facts c.pairsPass c.jUncutRange_ne_zero (c.jGram_of_carrier h)
  exact ⟨n, hn.trans c.card_grades_le, e⟩

end FineCut

end SymPlGH.Evaluation.Odd.Fine

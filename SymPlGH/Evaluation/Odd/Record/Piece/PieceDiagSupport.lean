module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairCarrier
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCut
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.RecordFamily
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEncodingRecord

@[expose] public section

attribute [local simp] Function.swap

/-!
# A block acting diagonally on a selected piece has its support above the atom (Lemma 15.17)

Lemma 15.17 (the projections of the distinct points sum to `I` on `Y_(ij)`; reading the diagonal; the block cut
lies on the support of its block).

The block cut `Q_k` of a vacuum lies on the support `s_k` of its block, so the unit of the block followed by its cut
absorbs the action of `s_k`, on either side of any word (`RecordVacua.unitLeft_sW_unitQ_left`,
`RecordVacua.unitLeft_sW_unitQ_right`). A selected piece is the range of the reader of a piece cut by an atom `c`,
carried to a word by an isometry; when the cut unit of a block acts on it as the identity, the piece is cut by `s_k`,
so its reader is cut by `s_k c` (`ocut_eq_of_unitLeft_conj`). The product of an atom with a self-adjoint idempotent of
its algebra is zero or the atom (`LetterAlgebra.prod_atom_eq_zero_or`); the reader being nonzero at the atom, the atom
lies below the support (`RecordVacua.prod_s_of_diag_left`, `RecordVacua.prod_s_of_diag_right`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The unit of the reference is nonzero.** -/
theorem unit_ne_zero_of_laws (laws : R.Laws) : R.unit ≠ 0 := by
  intro h
  have hr := R.rdim_pos laws
  have e := laws.unit_mul ⟨0, hr⟩ ⟨0, hr⟩
  simp only [h, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ↓reduceIte] at e
  exact zero_ne_one e

/-- **The product of an atom with a self-adjoint idempotent of its algebra is zero or the atom.** -/
theorem LetterAlgebra.prod_atom_eq_zero_or {ls : Set (Fin R.letters)} {P : R.LetterAlgebra laws ls}
    {c s : R.Reg → L.K} (hc : P.IsAtom c) (hs : P.mem s) (hss : R.star s = s) (hsi : R.prod s s = s) :
    R.prod c s = 0 ∨ R.prod c s = c := by
  have hsc : R.IsCentral s := (P.letterCentral hs).1
  refine hc.2.2.2.2 _ (P.prod_mem hc.1 hs) ?_ ?_ ?_
  · rw [star_prod laws, hc.2.1, hss, prod_comm_of_central hsc]
  · rw [R.prod_assoc laws, ← R.prod_assoc laws s, prod_comm_of_central hsc c, R.prod_assoc laws c s s, hsi,
      ← R.prod_assoc laws, hc.2.2.1]
  · rw [← R.prod_assoc laws, hc.2.2.1]

/-- **An element below the product of a central idempotent with another element is below the idempotent.** -/
theorem prod_eq_of_prod_prod_eq (laws : R.Laws) {c z w : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z) (h : R.prod c (R.prod z w) = c) : R.prod c z = c := by
  conv_lhs => rw [← h]
  rw [R.prod_assoc laws, R.prod_assoc laws, prod_comm_of_central hz (R.prod w z), R.prod_assoc laws w z z, hzz,
    ← prod_comm_of_central hz w, h]

/-- **A cut of the reader of a piece, carried along an isometry, absorbing the action of a central element on the
left** is the cut of the reader by the product: when `φ† (c·rd) φ` absorbs the left action of `z`, `c·rd = (z c)·rd`. -/
theorem ocut_eq_of_unitLeft_conj {u w : List (Fin R.letters)} {φ : R.OMap u w} (hφ : R.OBimod laws φ)
    (hφi : ocomp laws (oadj laws φ) φ = oid laws u) {rd : R.OMap u u} (hrd : R.OBimod laws rd)
    {c z : R.Reg → L.K} (hc : R.IsCentral c) (hz : R.IsCentral z)
    (h : Chains.unitLeft (wordCentral laws hz) (⟨w⟩ : WordCat laws) ≫ wordRd laws (oadj laws φ) ≫
        wordRd laws (ocut R c rd) ≫ wordRd laws φ =
      wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) :
    ocut R c rd = ocut R (R.prod z c) rd := by
  have hcr := obimod_ocut hc hrd
  have hiso : wordRd laws φ ≫ wordRd laws (oadj laws φ) = 𝟙 _ := by
    have e := congrArg (wordRd laws) hφi
    rwa [wordRd_ocomp laws hφ (obimod_oadj laws hφ), wordRd_oid] at e
  have hiso' : ∀ {Z : WordCat laws} (g : (⟨u⟩ : WordCat laws) ⟶ Z),
      wordRd laws φ ≫ wordRd laws (oadj laws φ) ≫ g = g := fun g => by
    rw [← Category.assoc, hiso, Category.id_comp]
  have key : wordRd laws (ocut R c rd) =
      Chains.unitLeft (wordCentral laws hz) (⟨u⟩ : WordCat laws) ≫ wordRd laws (ocut R c rd) :=
    calc wordRd laws (ocut R c rd)
        = wordRd laws φ ≫ (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) ≫
            wordRd laws (oadj laws φ) := by
          simp only [Category.assoc, hiso', hiso, Category.comp_id]
      _ = wordRd laws φ ≫ (Chains.unitLeft (wordCentral laws hz) (⟨w⟩ : WordCat laws) ≫
            wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) ≫
            wordRd laws (oadj laws φ) := by rw [h]
      _ = (wordRd laws φ ≫ Chains.unitLeft (wordCentral laws hz) (⟨w⟩ : WordCat laws)) ≫
            wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ ≫
            wordRd laws (oadj laws φ) := by simp only [Category.assoc]
      _ = (Chains.unitLeft (wordCentral laws hz) (⟨u⟩ : WordCat laws) ≫ wordRd laws φ) ≫
            wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ ≫
            wordRd laws (oadj laws φ) := by rw [Chains.unitLeft_natural]
      _ = Chains.unitLeft (wordCentral laws hz) (⟨u⟩ : WordCat laws) ≫ wordRd laws (ocut R c rd) := by
          simp only [Category.assoc, hiso', hiso, Category.comp_id]
  rw [← wordRd_ocut laws hz hcr] at key
  rw [← ocut_ocut laws]
  exact wordRd_injective laws hcr (obimod_ocut hz hcr) key

namespace RecordVacua

variable (X : RecordVacua laws)

/-- **The unit of a block followed by its cut absorbs the action of the support of the block**, the block on the left
of a word. -/
theorem unitLeft_sW_unitQ_left (v : X.V) (k : X.ι v) {Y Z : WordCat laws} (F : X.rH v ⊗ Y ⟶ Z) :
    Chains.unitLeft (X.sW v k) Y ≫ (λ_ Y).inv ≫ ((X.rU v ≫ X.rQ v k) ▷ Y) ≫ F =
      (λ_ Y).inv ≫ ((X.rU v ≫ X.rQ v k) ▷ Y) ≫ F := by
  have hQ : Chains.unitLeft (X.sW v k) (X.rH v) ≫ X.rQ v k = X.rQ v k := by
    have h := congrArg (wordRd laws) (X.Q_s v k)
    rwa [wordRd_ocut laws (X.s_central v k) (X.obimod_Q v k)] at h
  have h1 : Chains.unitLeft (X.sW v k) Y ≫ (λ_ Y).inv =
      (λ_ Y).inv ≫ (Chains.unitLeft (X.sW v k) (𝟙_ (WordCat laws)) ▷ Y) := by
    rw [Chains.unitLeft_natural, unitLeft_tensor_word]
  have h2 : Chains.unitLeft (X.sW v k) (𝟙_ (WordCat laws)) ≫ X.rU v ≫ X.rQ v k = X.rU v ≫ X.rQ v k := by
    rw [← Category.assoc, Chains.unitLeft_natural, Category.assoc, hQ]
  rw [reassoc_of% h1, ← comp_whiskerRight_assoc, h2]

/-- **The unit of a block followed by its cut absorbs the action of the support of the block**, the block on the right
of a word. -/
theorem unitLeft_sW_unitQ_right (v : X.V) (k : X.ι v) {Y Z : WordCat laws} (F : Y ⊗ X.rH v ⟶ Z) :
    Chains.unitLeft (X.sW v k) Y ≫ (ρ_ Y).inv ≫ (Y ◁ (X.rU v ≫ X.rQ v k)) ≫ F =
      (ρ_ Y).inv ≫ (Y ◁ (X.rU v ≫ X.rQ v k)) ≫ F := by
  have hs : R.LetterCentral laws (X.s v k) := ⟨X.s_central v k, fun b _ => X.s_letter v k b⟩
  have hQ : Chains.unitRight (X.sW v k) (X.rH v) ≫ X.rQ v k = X.rQ v k := by
    have h := congrArg (wordRd laws) (X.Q_s v k)
    rw [wordRd_ocut laws (X.s_central v k) (X.obimod_Q v k)] at h
    rw [← unitLeft_eq_unitRight_of_letterCentral hs]
    exact h
  have htens : Chains.unitRight (X.sW v k) (Y ⊗ 𝟙_ (WordCat laws)) =
      Y ◁ Chains.unitRight (X.sW v k) (𝟙_ (WordCat laws)) := by
    unfold Chains.unitRight
    monoidal
  have h1 : Chains.unitLeft (X.sW v k) Y ≫ (ρ_ Y).inv =
      (ρ_ Y).inv ≫ (Y ◁ Chains.unitRight (X.sW v k) (𝟙_ (WordCat laws))) := by
    rw [unitLeft_eq_unitRight_of_letterCentral hs, Chains.unitRight_natural, htens]
  have h2 : Chains.unitRight (X.sW v k) (𝟙_ (WordCat laws)) ≫ X.rU v ≫ X.rQ v k = X.rU v ≫ X.rQ v k := by
    rw [← Category.assoc, Chains.unitRight_natural, Category.assoc, hQ]
  rw [reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc, h2]

variable {X}

/-- **A selected piece fixed by the cut unit of a block through a left action has the support of the block above the
atom** (Lemma 15.17): at an atom `c` of an algebra containing the support `s_k`, when the reader `rd` of
a piece is nonzero at `c` and its range, carried along the isometry `φ`, is fixed by the unit of the block `k`
followed by its cut and an action `F`, then `c s_k = c`. -/
theorem prod_s_of_diag_left {ls : Set (Fin R.letters)} {P : R.LetterAlgebra laws ls} {c : R.Reg → L.K}
    (hc : P.IsAtom c) (v : X.V) (k : X.ι v) (hsP : P.mem (X.s v k)) {u w : List (Fin R.letters)}
    {φ : R.OMap u w} (hφ : R.OBimod laws φ) (hφi : ocomp laws (oadj laws φ) φ = oid laws u) {rd : R.OMap u u}
    (hrd : R.OBimod laws rd) (hne : ocut R c rd ≠ 0) (F : X.rH v ⊗ (⟨w⟩ : WordCat laws) ⟶ ⟨w⟩)
    (hdiag : (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) ≫ (λ_ _).inv ≫
        ((X.rU v ≫ X.rQ v k) ▷ _) ≫ F = wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) :
    R.prod c (X.s v k) = c := by
  have hcc : R.IsCentral c := (P.letterCentral hc.1).1
  have hsc := X.s_central v k
  have habs : Chains.unitLeft (X.sW v k) (⟨w⟩ : WordCat laws) ≫ wordRd laws (oadj laws φ) ≫
      wordRd laws (ocut R c rd) ≫ wordRd laws φ =
      wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ := by
    conv_lhs => rw [← hdiag]
    rw [← Category.assoc (Chains.unitLeft _ _), Chains.unitLeft_natural, Category.assoc,
      X.unitLeft_sW_unitQ_left v k F, hdiag]
  have he := ocut_eq_of_unitLeft_conj hφ hφi hrd hcc hsc habs
  rw [prod_comm_of_central hsc] at he
  rcases LetterAlgebra.prod_atom_eq_zero_or hc hsP (X.s_star v k) (X.s_idem v k) with h0 | h1
  · rw [h0, ocut_zero_left] at he
    exact absurd he hne
  · exact h1

/-- **A selected piece fixed by the cut unit of a block through a right action has the support of the block above the
atom** (Lemma 15.17). -/
theorem prod_s_of_diag_right {ls : Set (Fin R.letters)} {P : R.LetterAlgebra laws ls} {c : R.Reg → L.K}
    (hc : P.IsAtom c) (v : X.V) (k : X.ι v) (hsP : P.mem (X.s v k)) {u w : List (Fin R.letters)}
    {φ : R.OMap u w} (hφ : R.OBimod laws φ) (hφi : ocomp laws (oadj laws φ) φ = oid laws u) {rd : R.OMap u u}
    (hrd : R.OBimod laws rd) (hne : ocut R c rd ≠ 0) (F : (⟨w⟩ : WordCat laws) ⊗ X.rH v ⟶ ⟨w⟩)
    (hdiag : (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) ≫ (ρ_ _).inv ≫
        (_ ◁ (X.rU v ≫ X.rQ v k)) ≫ F = wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ) :
    R.prod c (X.s v k) = c := by
  have hcc : R.IsCentral c := (P.letterCentral hc.1).1
  have hsc := X.s_central v k
  have habs : Chains.unitLeft (X.sW v k) (⟨w⟩ : WordCat laws) ≫ wordRd laws (oadj laws φ) ≫
      wordRd laws (ocut R c rd) ≫ wordRd laws φ =
      wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R c rd) ≫ wordRd laws φ := by
    conv_lhs => rw [← hdiag]
    rw [← Category.assoc (Chains.unitLeft _ _), Chains.unitLeft_natural, Category.assoc,
      X.unitLeft_sW_unitQ_right v k F, hdiag]
  have he := ocut_eq_of_unitLeft_conj hφ hφi hrd hcc hsc habs
  rw [prod_comm_of_central hsc] at he
  rcases LetterAlgebra.prod_atom_eq_zero_or hc hsP (X.s_star v k) (X.s_idem v k) with h0 | h1
  · rw [h0, ocut_zero_left] at he
    exact absurd he hne
  · exact h1

/-- **The supports of the blocks lie in the scalars of the whole lifts passing the letters of any set.** -/
theorem mem_scalarLetterAlgebra_s {W : R.WholeLifts laws} (hW : W.Laws) (ls : Set (Fin R.letters)) (v : X.V)
    (k : X.ι v) : (W.scalarLetterAlgebra hW ls).mem (X.s v k) :=
  WholeLifts.mem_scalarLetterAlgebra hW _ ⟨X.s_central v k, fun b _ => X.s_letter v k b⟩
    (WholeLifts.scalar_of_letterCentral hW ⟨X.s_central v k, fun b _ => X.s_letter v k b⟩)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

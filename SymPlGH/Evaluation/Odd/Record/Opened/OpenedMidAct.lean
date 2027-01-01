module

public import SymPlGH.Evaluation.Odd.Record.ChartCommOfSquare
public import SymPlGH.Evaluation.Odd.Record.StateActRightKron
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyRightColumns
public import SymPlGH.Evaluation.Odd.Record.OTensorOidChart
public import SymPlGH.Evaluation.Odd.Record.RecordChainRead

/-!
# The opened action of an element in the middle of a pair (Lemma 15.17)

Section 15 (the `C`-actions act on `W^v e` and `eW` in the middle), Lemma 15.17.

For an opened state `s : [] → x y`, an opened right action `f : d x → d` and an opened left action `g : y e → e`, the
opened map `omidAct s f g : d e → d e` inserts `s` between `d` and `e` and acts by `f ⊗ g`. It is an opened bimodule
map when `s`, `f` and `g` are (`obimod_omidAct`), its reading in the category of opened words is the middle action
`Structure.midAct` of the readings (`wordRd_omidAct`), and so it commutes, on the charts, with a left action on `d`
that commutes with `f` (`chartCommL_omidAct_pairL`). For a state `U(s) = Σ_i S_i ⊗ E_i` whose reference factors pass
`d` in Kronecker form, its value at the unit is `U(f ⊗ g) Σ_(i, t) B'_(i t) ⊗ (Q_(i t) ⊗ (E_i ⊗ 1))`, reindexed
(`unitValC_omidAct_kron`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The target of the insertion in the middle, regrouped. -/
theorem midIns_word (d x y e : List (Fin R.letters)) : d ++ ((x ++ y) ++ e) = (d ++ x) ++ (y ++ e) := by
  simp only [List.append_assoc]

/-- **The opened action of a state in the middle of a pair**: `s` inserted between `d` and `e`, then `f ⊗ g`. -/
def omidAct {d x y e : List (Fin R.letters)} (s : R.OMap [] (x ++ y)) (f : R.OMap (d ++ x) d)
    (g : R.OMap (y ++ e) e) : R.OMap (d ++ e) (d ++ e) :=
  ocomp laws (otensor laws f g)
    (ocast R rfl (midIns_word d x y e) (otensor laws (oid laws d) (otensor laws s (oid laws e))))

variable {laws}

/-- The opened middle action of bimodule maps is a bimodule map. -/
theorem obimod_omidAct {d x y e : List (Fin R.letters)} {s : R.OMap [] (x ++ y)} {f : R.OMap (d ++ x) d}
    {g : R.OMap (y ++ e) e} (hs : R.OBimod laws s) (hf : R.OBimod laws f) (hg : R.OBimod laws g) :
    R.OBimod laws (omidAct laws s f g) :=
  obimod_ocomp (obimod_otensor hf hg)
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws d) (obimod_otensor hs (obimod_oid laws e))))

variable (laws)

/-- **The reading of the opened middle action is the middle action of the readings.** -/
theorem wordRd_omidAct {d x y e : List (Fin R.letters)} {s : R.OMap [] (x ++ y)} {f : R.OMap (d ++ x) d}
    {g : R.OMap (y ++ e) e} (hs : R.OBimod laws s) (hf : R.OBimod laws f) (hg : R.OBimod laws g) :
    wordRd laws (omidAct laws s f g) =
      Structure.midAct (Md := (⟨d⟩ : WordCat laws)) (M := (⟨e⟩ : WordCat laws)) (X := (⟨x⟩ : WordCat laws))
        (Y := (⟨y⟩ : WordCat laws)) (wordRd laws s) (wordRd laws f) (wordRd laws g) := by
  have hm := obimod_otensor (obimod_oid laws d) (obimod_otensor hs (obimod_oid laws e))
  unfold omidAct
  rw [wordRd_ocomp laws (obimod_ocast _ _ hm) (obimod_otensor hf hg), wordRd_otensor laws hf hg,
    wordRd_ocast, wordRd_otensor laws (obimod_oid laws d) (obimod_otensor hs (obimod_oid laws e)),
    wordRd_otensor laws hs (obimod_oid laws e), wordRd_oid, wordRd_oid]
  unfold Structure.midAct
  simp only [eqToHom_refl, Category.id_comp, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    Category.assoc]
  have hl : (⟨d⟩ : WordCat laws) ◁ (λ_ (⟨e⟩ : WordCat laws)).inv = 𝟙 _ := by
    show (⟨d⟩ : WordCat laws) ◁ (Iso.refl (⟨e⟩ : WordCat laws)).inv = 𝟙 _
    rw [Iso.refl_inv, MonoidalCategory.whiskerLeft_id]
  rw [hl, Category.id_comp]
  congr 1
  rw [show (α_ (⟨x⟩ : WordCat laws) ⟨y⟩ ⟨e⟩).hom = eqToHom (WordCat.ext (List.append_assoc x y e)) from rfl,
    show (α_ (⟨d⟩ : WordCat laws) ⟨x⟩ ((⟨y⟩ : WordCat laws) ⊗ ⟨e⟩)).inv =
      eqToHom (WordCat.ext (List.append_assoc d x (y ++ e))).symm from rfl,
    MonoidalCategory.whiskerLeft_eqToHom, eqToHom_trans_assoc]

/-- **The opened middle action commutes, on the charts, with a left action on the first letter** (Lemma 15.17): for
opened bimodule maps `s`, `f`, `g` and a left action `A` of `h` on `d` commuting with the reading of `f`, the value at
the unit of `omidAct s f g` commutes with the chart of `pairL A e`. -/
theorem chartCommL_omidAct_pairL {h d x y e : List (Fin R.letters)} {s : R.OMap [] (x ++ y)}
    {f : R.OMap (d ++ x) d} {g : R.OMap (y ++ e) e} (hs : R.OBimod laws s) (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (A : (⟨h⟩ : WordCat laws) ⊗ (⟨d⟩ : WordCat laws) ⟶ ⟨d⟩)
    (hA : (α_ (⟨h⟩ : WordCat laws) ⟨d⟩ ⟨x⟩).inv ≫ (A ▷ (⟨x⟩ : WordCat laws)) ≫ wordRd laws f =
      ((⟨h⟩ : WordCat laws) ◁ wordRd laws f) ≫ A) :
    ChartCommL (wordMatChart laws (pairL A (⟨e⟩ : WordCat laws))) (R.wordPassC laws h)
      (appendEquiv R.letterDim h (d ++ e)) (R.unitValC laws (omidAct laws s f g)) :=
  chartCommL_midAct_pairL laws (wordRd laws s) (wordRd laws f) (wordRd laws g) A hA (obimod_omidAct hs hf hg)
    (wordRd_omidAct laws hs hf hg)

/-! ### The value at the unit of the middle action in Kronecker form -/

/-- The unit value of a target-transported map is the unit value reindexed along the word equality.
-/
theorem unitValC_ocast_target {u v v' : List (Fin R.letters)} (hv : v = v') (M : R.OMap u v) :
    R.unitValC laws (ocast R rfl hv M) =
      (R.unitValC laws M).submatrix (Equiv.prodCongr (Equiv.refl R.Reg)
        (Equiv.cast (congrArg (WordIdx R.letterDim) hv.symm))) id := by
  subst hv
  ext p q
  rfl

/-- A state beside the identity of a word, in Kronecker form. -/
theorem unitValC_otensor_oid_kron {x e : List (Fin R.letters)} (s : R.OMap [] x) {ι : Type} [Fintype ι]
    (S : ι → Matrix R.Reg R.Reg ℂ) (E : ι → Matrix (WordIdx R.letterDim x) (WordIdx R.letterDim []) ℂ)
    (hsS : R.unitValC laws s = ∑ i, S i ⊗ₖ E i) :
    R.unitValC laws (otensor laws s (oid laws e)) =
      ∑ i, S i ⊗ₖ ((E i ⊗ₖ (1 : Matrix (WordIdx R.letterDim e) (WordIdx R.letterDim e) ℂ)).submatrix
        (appendEquiv R.letterDim x e) (appendEquiv R.letterDim [] e)) := by
  rw [unitValC_otensor_oid, hsS]
  ext ⟨r, w⟩ ⟨r', w'⟩
  simp only [Matrix.submatrix_apply, openedSplitIdx, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul,
    mul_assoc]

/-- **The value at the unit of the middle action in Kronecker form** (Section 15): for a state
`U(s) = Σ_i S_i ⊗ E_i` whose reference factors pass `d` as `c⁻¹ (1 ⊗ S_i) c = Σ_t B'_(i t) ⊗ Q_(i t)`, the value at
the unit of `omidAct s f g` is `U(f ⊗ g) Σ_(i, t) B'_(i t) ⊗ (Q_(i t) ⊗ (E_i ⊗ 1_e))`, reindexed. -/
theorem unitValC_omidAct_kron {d x y e : List (Fin R.letters)} {s : R.OMap [] (x ++ y)} (f : R.OMap (d ++ x) d)
    (g : R.OMap (y ++ e) e) (hs : R.OBimod laws s) {ι : Type} [Fintype ι] (S : ι → Matrix R.Reg R.Reg ℂ)
    (E : ι → Matrix (WordIdx R.letterDim (x ++ y)) (WordIdx R.letterDim []) ℂ)
    (hsS : R.unitValC laws s = ∑ i, S i ⊗ₖ E i) {κ : ι → Type} [∀ i, Fintype (κ i)]
    (B' : ∀ i, κ i → Matrix R.Reg R.Reg ℂ) (Q : ∀ i, κ i → Matrix (WordIdx R.letterDim d) (WordIdx R.letterDim d) ℂ)
    (hB : ∀ i, rightCutMat (R.wordPassC laws d) (S i) = ∑ t, B' i t ⊗ₖ Q i t) :
    R.unitValC laws (omidAct laws s f g) = R.unitValC laws (otensor laws f g) *
      (∑ it : (Σ i, κ i), B' it.1 it.2 ⊗ₖ (Q it.1 it.2 ⊗ₖ
        (E it.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim e) (WordIdx R.letterDim e) ℂ)).submatrix
          (appendEquiv R.letterDim (x ++ y) e) (appendEquiv R.letterDim [] e))).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg)
          ((Equiv.cast (congrArg (WordIdx R.letterDim) (midIns_word d x y e).symm)).trans
            (appendEquiv R.letterDim d ((x ++ y) ++ e))))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim d ([] ++ e))) := by
  have hZ := obimod_otensor hs (obimod_oid laws e)
  rw [omidAct, unitValC_ocomp, unitValC_ocast_target, unitValC_oid_otensor_eq_chart (laws := laws) d hZ,
    wordMatChart_whiskerLeft_wordRd laws d hZ, unitValC_otensor_oid_kron laws s S E hsS,
    loopC_sum_kron_rect _ S _ B' Q hB]
  congr 1

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

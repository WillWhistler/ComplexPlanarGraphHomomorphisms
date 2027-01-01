module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireRealize
public import SymPlGH.Evaluation.Odd.Record.Expression

@[expose] public section

attribute [local simp] Function.swap

/-!
# Natural maps of record words as openings of natural maps of carriers

Lemmas 13.19, 15.16 and 15.17 (crossings extend to words by cabling).

A record word `u` is *tied* to an opened carrier `D` in coordinates `e` (`WordTie`) when the passage of the word, read
in `ℂ`, is the passage of the carrier in the coordinates `e`. A one-letter word whose record passage is the passage of
the carrier is tied (`wordTie_single`); the concatenation of tied words is tied to the opened tensor carrier, the record
passage of a concatenation being the cable and the passage of the tensor carrier the successive passage
(`wordTie_append`); the empty word is tied to an opened carrier with one coordinate passed literally
(`wordTie_nil`). A map of tied words natural for the record passages reads in `ℂ` as a map of the carriers natural for
their passages (`passNatural_of_record`). So, for the words of a family of opened carriers whose wires factor through
the carriers, the cut by the support of the opened completion of a natural map of the words is the reading of the
opening of the corresponding map of carriers (`creal_ocomplete`).

The words of zero, one and two letters have such factorizations: through the seed of an opened carrier with one
coordinate (`nilIso`), the right unitor (`singleIso`) and the comparison of the openings of a pair (`pairIso`), with
the pair words tied to the opened tensor carriers (`pair_tie`, coordinates `pairWordEquiv`). So the natural maps from the
empty word to a pair (the cups of the letters), from a pair to the empty word (the caps) and from a letter to a pair
(the reindexings of the fused letters) are readings of openings of maps of carriers (`realize_ocomplete_nil_pair`,
`realize_ocomplete_pair_nil`, `realize_ocomplete_single_pair`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {m : Matrix R.Reg (R.Reg × R.Reg) ℂ} {η : Matrix R.Reg Unit ℂ}
  {lawsC : SpecialDaggerFrobeniusMatrix m η 1}
  {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} {hV : CornerData (regularAlg m lawsC) V}
  {hp : V * Vᴴ ∈ regularAlg m lawsC} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}

/-- **A record word tied to an opened carrier**: the passage of the word, read in `ℂ`, is the passage of the carrier
in the coordinates `e`. -/
def WordTie (D : OpenedCarrierData lawsC std hV hp) {u : List (Fin R.letters)} (e : WordIdx R.letterDim u ≃ D.Y) :
    Prop :=
  ∀ y' v t y, (R.wordPassC laws u).c (y', v) (t, y) = D.c (e y', v) (t, e y)

/-- A one-letter word whose record passage is the passage of the carrier is tied to it. -/
theorem wordTie_single {D : OpenedCarrierData lawsC std hV hp} {w : Fin R.letters} {e : Fin (R.letterDim w) ≃ D.Y}
    (hpass : ∀ y' v u y, L.complexEmbedding (R.passage w (y', v) (u, y)) = D.c (e y', v) (u, e y)) :
    WordTie laws D (wordCarrierEquiv D w e) := by
  intro y' v t y
  have h := congrFun (congrFun (wordPassC_c_eq laws hpass) (y', v)) (t, y)
  rw [h]
  rfl

/-- **The concatenation of tied words is tied to the opened tensor carrier**: the record passage of `u₁ ++ u₂` is the
cable of the passages, the passage of the tensor carrier the successive passage. -/
theorem wordTie_append {D₁ D₂ : OpenedCarrierData lawsC std hV hp} {u₁ u₂ : List (Fin R.letters)}
    {e₁ : WordIdx R.letterDim u₁ ≃ D₁.Y} {e₂ : WordIdx R.letterDim u₂ ≃ D₂.Y}
    (h₁ : WordTie laws D₁ e₁) (h₂ : WordTie laws D₂ e₂) (c₃ hc passMul pass) :
    WordTie laws (OpenedCarrierData.tensor D₁ D₂ c₃ hc passMul pass)
      ((appendEquiv R.letterDim u₁ u₂).trans (Equiv.prodCongr e₁ e₂)) := by
  intro y' v t y
  have hw := congrFun (congrFun (Expr.wordPassage_append_c (R.refPassage laws) u₁ u₂) (y', v)) (t, y)
  change L.complexEmbedding ((wordPassage (R.refPassage laws) (u₁ ++ u₂)).c (y', v) (t, y)) =
    c₃ (((appendEquiv R.letterDim u₁ u₂).trans (Equiv.prodCongr e₁ e₂)) y', v)
      (t, ((appendEquiv R.letterDim u₁ u₂).trans (Equiv.prodCongr e₁ e₂)) y)
  rw [hw, hc, successiveCarrierPassage_eq_cable D₁.cu D₁.cu' D₂.cu D₂.cu']
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
    Equiv.coe_trans, Function.comp_apply]
  rw [RefPassage.cable_c_apply, RefPassage.cable_c_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul]
  exact congrArg₂ (· * ·) (h₁ _ _ _ _) (h₂ _ _ _ _)

/-- The empty word is tied to an opened carrier with one coordinate passed literally. -/
theorem wordTie_nil {D : OpenedCarrierData lawsC std hV hp} (e : WordIdx R.letterDim [] ≃ D.Y)
    (hlit : ∀ v t, D.c (e (), v) (t, e ()) = if v = t then 1 else 0) :
    WordTie laws D e := by
  rintro ⟨⟩ v t ⟨⟩
  rw [hlit]
  change L.complexEmbedding ((RefPassage.trivial R.Reg L.K).c ((), v) (t, ())) = _
  simp [RefPassage.trivial, apply_ite L.complexEmbedding]

/-- **A natural map of tied words reads as a natural map of the carriers** (Lemma 13.19). -/
theorem passNatural_of_record {u v : List (Fin R.letters)} {Da Db : OpenedCarrierData lawsC std hV hp}
    {ea : WordIdx R.letterDim u ≃ Da.Y} {eb : WordIdx R.letterDim v ≃ Db.Y}
    (ha : WordTie laws Da ea) (hb : WordTie laws Db eb)
    (g : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
    (hg : ∀ (q : WordIdx R.letterDim v × R.Reg) (p : R.Reg × WordIdx R.letterDim u),
      ∑ x, (wordPassage (R.refPassage laws) v).c q (p.1, x) * g x p.2 =
        ∑ y, g q.1 y * (wordPassage (R.refPassage laws) u).c (y, q.2) p) :
    OpenedCarrierData.PassNatural Da Db ((g.map L.complexEmbedding).submatrix eb.symm ea.symm) := by
  unfold OpenedCarrierData.PassNatural
  ext ⟨y', s⟩ ⟨t, y⟩
  have h := congrArg L.complexEmbedding (hg (eb.symm y', s) (t, ea.symm y))
  simp only [map_sum, map_mul] at h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Matrix.map_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hL : ∀ x, L.complexEmbedding ((wordPassage (R.refPassage laws) v).c (eb.symm y', s) (t, x)) =
      Db.c (y', s) (t, eb x) := by
    intro x
    have := hb (eb.symm y') s t x
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hR : ∀ x, L.complexEmbedding ((wordPassage (R.refPassage laws) u).c (x, s) (t, ea.symm y)) =
      Da.c (ea x, s) (t, y) := by
    intro x
    have := ha x s t (ea.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this
  simp only [hL, hR] at h
  rw [← Equiv.sum_comp eb, ← Equiv.sum_comp ea]
  simp only [Equiv.symm_apply_apply]
  rw [h]

variable (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b))
  {ι : Type} {D : ι → OpenedCarrierData lawsC std hV hp} {w : ι → Fin R.letters}
  {e : ∀ i, Fin (R.letterDim (w i)) ≃ (D i).Y}
  (hpass : ∀ i y' v u y, L.complexEmbedding (R.passage (w i) (y', v) (u, y)) = (D i).c (e i y', v) (u, e i y))
  (hη : ∀ i, η i () = R.unitVecC i) (hπ : Function.Surjective (openingStarHom laws lawsC hm hV))

/-- The coordinates of a pair word on the opened tensor carrier of its letters. -/
abbrev pairWordEquiv (i j : ι) : WordIdx R.letterDim [w i, w j] ≃ (D i).Y × (D j).Y :=
  (appendEquiv R.letterDim [w i] [w j]).trans
    (Equiv.prodCongr (wordCarrierEquiv (D i) (w i) (e i)) (wordCarrierEquiv (D j) (w j) (e j)))

include hpass in
/-- A pair word is tied to the opened tensor carrier of its letters. -/
theorem pair_tie (i j : ι) (c₃ hc passMul pass) :
    WordTie laws (OpenedCarrierData.tensor (D i) (D j) c₃ hc passMul pass) (pairWordEquiv (D := D) (w := w) (e := e) i j) :=
  wordTie_append laws (wordTie_single laws (hpass i)) (wordTie_single laws (hpass j)) c₃ hc passMul pass

/-- The chain word of the empty word as an opened carrier with one coordinate, through its seed. -/
def nilIso {Du : OpenedCarrierData lawsC std hV hp} (hcard : Fintype.card Du.Y = 1) {wu : Matrix Du.Y Unit ℂ}
    (hw : Du.PassesLiterally wu) (hn : (wuᴴ * wu) () () = 1) :
    (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [] ≅ Du.letter :=
  Du.unitIso hcard hw hn

/-- The chain word of a one-letter word as the opened carrier of the letter, through the right unitor. -/
def singleIso (i : ι) : (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [i] ≅ (D i).letter :=
  ρ_ (D i).letter

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

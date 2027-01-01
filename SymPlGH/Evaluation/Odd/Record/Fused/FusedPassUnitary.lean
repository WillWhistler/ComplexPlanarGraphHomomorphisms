module

public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHostNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage through a fused letter is unitary on the range of the projection

Lemma 15.17 (the passage through a fused letter is the transported cable of the passages through
its wire word), Lemma 15.17.

A cable of passages unitary up to an idempotent projection, carried along a unitary map, is unitary up to the projection
(`passAlong_unitary`), and a cut passage carried along a map is cut (`passAlong_supp`); so the passage of a host
through a fused letter is unitary and cut (`fusedPassO_unitary`, `fusedPassO_supp`), the inputs of the cup and cap laws
of the fused letter.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab cab_unitary whiskerRight_cab cab_whiskerLeft)

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (d : SymPlGH.MonoidalDagger C) {H K K' : C} {E : H ⟶ H}

/-- **A passage unitary up to a projection, carried along a unitary map, is unitary up to the projection.** -/
theorem passAlong_unitary {P : H ⊗ K ⟶ K ⊗ H} (hP : P ≫ d.adjoint P = E ▷ K) {φ : K' ⟶ K}
    (hφ : φ ≫ d.adjoint φ = 𝟙 K') (hφ' : d.adjoint φ ≫ φ = 𝟙 K) :
    passAlong d P φ ≫ d.adjoint (passAlong d P φ) = E ▷ K' := by
  unfold passAlong
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, hφ', MonoidalCategory.id_whiskerRight, Category.id_comp,
    reassoc_of% hP, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, hφ,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **A passage cut by a projection on both sides, carried along a map, is cut by it on both sides.** -/
theorem passAlong_supp {P : H ⊗ K ⟶ K ⊗ H} (hP : E ▷ K ≫ P ≫ K ◁ E = P) (φ : K' ⟶ K) :
    E ▷ K' ≫ passAlong d P φ ≫ K' ◁ E = passAlong d P φ := by
  unfold passAlong
  calc E ▷ K' ≫ (H ◁ φ ≫ P ≫ d.adjoint φ ▷ H) ≫ K' ◁ E
      = (E ▷ K' ≫ H ◁ φ) ≫ P ≫ (d.adjoint φ ▷ H ≫ K' ◁ E) := by simp only [Category.assoc]
    _ = (H ◁ φ ≫ E ▷ K) ≫ P ≫ (K ◁ E ≫ d.adjoint φ ▷ H) := by rw [whisker_exchange, whisker_exchange]
    _ = H ◁ φ ≫ (E ▷ K ≫ P ≫ K ◁ E) ≫ d.adjoint φ ▷ H := by simp only [Category.assoc]
    _ = H ◁ φ ≫ P ≫ d.adjoint φ ▷ H := by rw [hP]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {h : List (Fin R.letters)}
  {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}

/-- **The passage of a host through a fused letter is unitary on the range of its projection** (Lemma 15.17): the
passages through the two wire letters are, the projection is idempotent and cuts them, and the identification of the
letter with the wire word is unitary. -/
theorem fusedPassO_unitary (he : R.OBimod laws e) (hEE : ocomp laws e e = e) {x y c : Fin R.letters}
    (hp : ∀ c, R.OBimod laws (pass c))
    (hsx : ocomp laws (otensor laws (oid laws [x]) e) (ocomp laws (pass x) (otensor laws e (oid laws [x]))) = pass x)
    (hux : ocomp laws (oadj laws (pass x)) (pass x) = otensor laws e (oid laws [x]))
    (hux' : ocomp laws (pass x) (oadj laws (pass x)) = otensor laws (oid laws [x]) e)
    (huy : ocomp laws (oadj laws (pass y)) (pass y) = otensor laws e (oid laws [y]))
    {φ : R.OMap [c] [x, y]} (hφ : R.OBimod laws φ) (hφu : ocomp laws (oadj laws φ) φ = oid laws [c])
    (hφu' : ocomp laws φ (oadj laws φ) = oid laws [x, y]) :
    ocomp laws (oadj laws (fusedPassO laws (pass x) (pass y) φ)) (fusedPassO laws (pass x) (pass y) φ) =
      otensor laws e (oid laws [c]) := by
  have hpx := hp x
  have hpy := hp y
  have hf := obimod_fusedPassO laws hpx hpy hφ
  refine wordRd_injective laws (obimod_ocomp (obimod_oadj laws hf) hf)
    (obimod_otensor he (obimod_oid laws [c])) ?_
  rw [wordRd_ocomp laws hf (obimod_oadj laws hf), wordRd_oadj laws hf, wordRd_otensor_oid_right laws he,
    wordRd_fusedPassO laws hpx hpy hφ]
  have cE := wordRd_idem laws he hEE
  have hrd : ∀ {u v : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap v u} {k : R.OMap u u},
      R.OBimod laws f → R.OBimod laws g → R.OBimod laws k → ocomp laws g f = k →
        wordRd laws f ≫ wordRd laws g = wordRd laws k := fun hf' hg' _ hk => by
    rw [← wordRd_ocomp laws hf' hg', hk]
  have cx := hrd hpx (obimod_oadj laws hpx) (obimod_otensor he (obimod_oid laws [x])) hux
  have cx' := hrd (obimod_oadj laws hpx) hpx (obimod_otensor (obimod_oid laws [x]) he) hux'
  have cy := hrd hpy (obimod_oadj laws hpy) (obimod_otensor he (obimod_oid laws [y])) huy
  rw [wordRd_oadj laws hpx, wordRd_otensor_oid_right laws he] at cx
  rw [wordRd_oadj laws hpx, wordRd_otensor_oid_left laws [x] he] at cx'
  rw [wordRd_oadj laws hpy, wordRd_otensor_oid_right laws he] at cy
  have hφ1 : wordRd laws φ ≫ (wordDagger laws).adjoint (wordRd laws φ) = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws hφ (obimod_oadj laws hφ), hφu, wordRd_oid]
  have hφ2 : (wordDagger laws).adjoint (wordRd laws φ) ≫ wordRd laws φ = 𝟙 _ := by
    rw [← wordRd_oadj laws hφ, ← wordRd_ocomp laws (obimod_oadj laws hφ) hφ, hφu', wordRd_oid]
  exact passAlong_unitary (wordDagger laws)
    (cab_unitary cx cx' (pass_absorb_left cE (wordRd_pass_supp laws he hp hsx)) cy) hφ1 hφ2

/-- **The passage of a host through a fused letter is cut by its projection on both sides** (Lemma 15.17). -/
theorem fusedPassO_supp (he : R.OBimod laws e) (hEE : ocomp laws e e = e) (hp : ∀ c, R.OBimod laws (pass c))
    {x y c : Fin R.letters}
    (hsx : ocomp laws (otensor laws (oid laws [x]) e) (ocomp laws (pass x) (otensor laws e (oid laws [x]))) = pass x)
    (hsy : ocomp laws (otensor laws (oid laws [y]) e) (ocomp laws (pass y) (otensor laws e (oid laws [y]))) = pass y)
    {φ : R.OMap [c] [x, y]} (hφ : R.OBimod laws φ) :
    ocomp laws (otensor laws (oid laws [c]) e) (ocomp laws (fusedPassO laws (pass x) (pass y) φ)
      (otensor laws e (oid laws [c]))) = fusedPassO laws (pass x) (pass y) φ := by
  have hf := obimod_fusedPassO laws (hp x) (hp y) hφ
  refine wordRd_injective laws (obimod_ocomp (obimod_otensor (obimod_oid laws [c]) he)
    (obimod_ocomp hf (obimod_otensor he (obimod_oid laws [c])))) hf ?_
  rw [wordRd_ocomp laws (obimod_ocomp hf (obimod_otensor he (obimod_oid laws [c])))
      (obimod_otensor (obimod_oid laws [c]) he),
    wordRd_ocomp laws (obimod_otensor he (obimod_oid laws [c])) hf, wordRd_otensor_oid_right laws he,
    wordRd_otensor_oid_left laws [c] he, wordRd_fusedPassO laws (hp x) (hp y) hφ, Category.assoc]
  have cE := wordRd_idem laws he hEE
  have cx := wordRd_pass_supp laws he hp hsx
  have cy := wordRd_pass_supp laws he hp hsy
  refine passAlong_supp (wordDagger laws) ?_ _
  change wordRd laws e ▷ _ ≫ cab (wordRd laws (pass x)) (wordRd laws (pass y)) ≫ _ ◁ wordRd laws e =
    cab (wordRd laws (pass x)) (wordRd laws (pass y))
  rw [← Category.assoc, whiskerRight_cab, cab_whiskerLeft, pass_absorb_left cE cx, pass_absorb_right cE cy]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

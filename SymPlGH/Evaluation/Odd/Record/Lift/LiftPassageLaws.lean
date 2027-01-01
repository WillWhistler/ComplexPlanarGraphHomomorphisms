module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedHat
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Structure.Opened

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage laws of the letter algebras from the half-passages of their lifts

Lemma 15.17 (the bundles have actual half-passages through `V` and `V^v`, and the crossings are natural for the
structural arrows of Lemma 15.16 on a common slot, for their flattened algebra products, units and adjoints; the
passage of neutral objects through `Y` is the restriction of their passage through the whole pair), Lemma 15.16 (the
projection rule; the symmetry by cabling), Lemma 15.24.

The passage laws of the letter algebras on the ranges of projections (`PassageLaws`) are equations of opened bimodule
maps, so they hold when their readings as maps of bimodules over the reference hold (`HatPassageLaws`, with the
readings of the passages, projections and structure maps composed by the cables of `OpenedHat`):
`HatPassageLaws.passageLaws`.

The passages come from the lifts of the neutral ranges (`LiftPassageData`): for each piece `a` an object `X_a` of
`BimCat` with an isometric inclusion `ι_a` into the opened word `[a, a^v]` (its range is the neutral range
`Π_a = ι_a^* ι_a`), and a unitary half-passage `c_(a,b) : X_a ⊗ F(b) → F(b) ⊗ X_a` through every opened letter. The
passage of the neutral range is `ρ_(a,b) = (1 ⊗ ι_a) c_(a,b) (ι_a^* ⊗ 1)`: its proj and unitarity laws follow from the
unitarity of `c` and the isometry `ι` (`LiftPassageData.hat_proj`, `hat_unitary_left`, `hat_unitary_right`), and the
cup and naturality laws are the naturality of the half-passages for the cups and for the compressed products, units
and cabled symmetries (`LiftPassageData.Natural`). So any opened maps reading as `ρ` and `Π` satisfy the passage laws,
with `Π` a self-adjoint idempotent bimodule map (`LiftPassageData.passageLaws`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

/-- The opened map of the adjoint of a bimodule map is the adjoint of its opened map. -/
theorem openedHom_oadj' {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f)
    (h : R.OBimod laws (oadj laws f)) :
    R.openedHom laws (oadj laws f) h = Chains.BimCat.adj (R.openedHom laws f hf) :=
  R.openedHom_oadj laws hf

/-- The unit of a letter algebra is a bimodule map. -/
theorem obimod_letterUnit' (a : Fin p) : R.OBimod laws (letterUnit laws (base := base) a) :=
  obimod_ocast _ _ (obimod_ocup laws _)

/-- The symmetry built from bimodule passages is a bimodule map. -/
theorem obimod_symm' {π : R.Passages base} (hp : ∀ a b, R.OBimod laws (π a b)) (a c : Fin p) :
    R.OBimod laws (RecordDatum.symm laws π a c) :=
  obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (hp a _))
    (obimod_ocast _ _ (obimod_otensor (hp a _) (obimod_oid laws _))))

/-- Compressing a bimodule map by bimodule letter projections gives a bimodule map. -/
theorem obimod_compress' {Q : R.LetterProjections base} (hQ : ∀ a, R.OBimod laws (Q a)) {U V : List (Fin p)}
    {f : R.OMap (R.jflat base U) (R.jflat base V)} (hf : R.OBimod laws f) :
    R.OBimod laws (compress laws Q f) :=
  obimod_ocomp (obimod_projWord laws Q hQ V) (obimod_ocomp hf (obimod_projWord laws Q hQ U))

variable (laws) in
/-- **The passage laws read as maps of bimodules** (Section 15): for readings `ρ` of the
passages of the letter algebras and `Π` of their projections, the readings of the fields of `PassageLaws`. -/
structure HatPassageLaws (ρ : ∀ (a : Fin p) (b : Fin R.letters),
      R.openedObj laws ([base a, R.dual (base a)] ++ [b]) ⟶ R.openedObj laws ([b] ++ [base a, R.dual (base a)]))
    (P : ∀ a : Fin p, R.openedObj laws [base a, R.dual (base a)] ⟶ R.openedObj laws [base a, R.dual (base a)]) :
    Prop where
  proj : ∀ a b, ρ a b = ptmap laws (P a) (𝟙 (R.openedObj laws [b])) ≫ ρ a b
  unitary_left : ∀ a b, ρ a b ≫ Chains.BimCat.adj (ρ a b) = ptmap laws (P a) (𝟙 (R.openedObj laws [b]))
  unitary_right : ∀ a b, Chains.BimCat.adj (ρ a b) ≫ ρ a b = ptmap laws (𝟙 (R.openedObj laws [b])) (P a)
  cup : ∀ a c, ptmap laws (P a) (R.openedHom laws (ocup laws (base c)) (obimod_ocup laws _)) ≫
      hatPassLetter laws ρ c [a] = ptmap laws (R.openedHom laws (ocup laws (base c)) (obimod_ocup laws _)) (P a)
  natural_mul : ∀ a b,
    ptmap laws (hatCompress laws P (R.openedHom laws (letterMul laws a) (obimod_letterMul' laws a)))
        (𝟙 (R.openedObj laws [b])) ≫ hatPassWord laws ρ b [a] =
      hatPassWord laws ρ b [a, a] ≫
        ptmap laws (𝟙 (R.openedObj laws [b])) (hatCompress laws P (R.openedHom laws (letterMul laws a) (obimod_letterMul' laws a)))
  natural_unit : ∀ a b,
    ptmap laws (hatCompress laws P (U := []) (V := [a]) (R.openedHom laws (letterUnit laws a) (obimod_letterUnit' a)))
        (𝟙 (R.openedObj laws [b])) ≫ hatPassWord laws ρ b [a] =
      hatPassWord laws ρ b [] ≫ ptmap laws (𝟙 (R.openedObj laws [b]))
        (hatCompress laws P (U := []) (V := [a]) (R.openedHom laws (letterUnit laws a) (obimod_letterUnit' a)))
  natural_symm : ∀ a c b,
    ptmap laws (hatCompress laws P (hatSymm laws ρ a c)) (𝟙 (R.openedObj laws [b])) ≫ hatPassWord laws ρ b [c, a] =
      hatPassWord laws ρ b [a, c] ≫ ptmap laws (𝟙 (R.openedObj laws [b])) (hatCompress laws P (hatSymm laws ρ a c))

/-- **The passage laws from their readings** (Section 15): the reading is injective and carries the
operations of the opened calculus to those of `BimCat`. -/
theorem HatPassageLaws.passageLaws {ρ : R.Passages base} {P : R.LetterProjections base}
    (hρb : ∀ a b, R.OBimod laws (ρ a b)) (hPb : ∀ a, R.OBimod laws (P a))
    (H : HatPassageLaws laws (fun a b => R.openedHom laws (ρ a b) (hρb a b)) (fun a => R.openedHom laws (P a) (hPb a))) :
    PassageLaws laws ρ P where
  bimod := hρb
  proj a b := by
    apply R.openedHom_injective laws (hρb a b) (obimod_ocomp (hρb a b) (obimod_otensor (hPb a) (obimod_oid laws _)))
    rw [openedHom_ocomp' (obimod_otensor (hPb a) (obimod_oid laws _)) (hρb a b),
      openedHom_otensor'' (hPb a) (obimod_oid laws _), openedHom_oid']
    exact H.proj a b
  unitary_left a b := by
    apply R.openedHom_injective laws (obimod_ocomp (obimod_oadj laws (hρb a b)) (hρb a b))
      (obimod_otensor (hPb a) (obimod_oid laws _))
    rw [openedHom_ocomp' (hρb a b) (obimod_oadj laws (hρb a b)), openedHom_oadj' (hρb a b),
      openedHom_otensor'' (hPb a) (obimod_oid laws _), openedHom_oid']
    exact H.unitary_left a b
  unitary_right a b := by
    apply R.openedHom_injective laws (obimod_ocomp (hρb a b) (obimod_oadj laws (hρb a b)))
      (obimod_otensor (obimod_oid laws _) (hPb a))
    rw [openedHom_ocomp' (obimod_oadj laws (hρb a b)) (hρb a b), openedHom_oadj' (hρb a b),
      openedHom_otensor'' (obimod_oid laws _) (hPb a), openedHom_oid']
    exact H.unitary_right a b
  cup a c := by
    have hf := obimod_ocomp (obimod_passLetter ρ hρb c [a]) (obimod_otensor (hPb a) (obimod_ocup laws (base c)))
    have hg := obimod_otensor (obimod_ocup laws (base c)) (hPb a)
    refine R.openedHom_injective laws hf hg ?_
    have h1 := openedHom_ocomp' (obimod_otensor (hPb a) (obimod_ocup laws (base c))) (obimod_passLetter ρ hρb c [a]) hf
    have h2 : R.openedHom laws (otensor laws (P a) (ocup laws (base c)))
          (obimod_otensor (hPb a) (obimod_ocup laws (base c))) ≫
        R.openedHom laws (passLetter laws ρ c [a]) (obimod_passLetter ρ hρb c [a]) =
        ptmap laws (R.openedHom laws (P a) (hPb a)) (R.openedHom laws (ocup laws (base c)) (obimod_ocup laws _)) ≫
          R.openedHom laws (passLetter laws ρ c [a]) (obimod_passLetter ρ hρb c [a]) := by
      rw [openedHom_otensor'' (hPb a) (obimod_ocup laws (base c))]
    have h3 := congrArg (fun k => ptmap laws (R.openedHom laws (P a) (hPb a))
      (R.openedHom laws (ocup laws (base c)) (obimod_ocup laws _)) ≫ k)
      (openedHom_passLetter ρ hρb c [a] (obimod_passLetter ρ hρb c [a]))
    have h4 := (openedHom_otensor'' (obimod_ocup laws (base c)) (hPb a) hg).symm
    exact h1.trans (h2.trans (h3.trans ((H.cup a c).trans h4)))
  natural_mul a := by
    refine passNatural_of_hat ρ hρb (obimod_compress' hPb (obimod_letterMul' laws a)) fun b => ?_
    rw [openedHom_compress P hPb (obimod_letterMul' laws a)]
    exact H.natural_mul a b
  natural_unit a := by
    refine passNatural_of_hat ρ hρb (obimod_compress' hPb (U := []) (V := [a]) (obimod_letterUnit' a)) fun b => ?_
    rw [openedHom_compress P hPb (U := []) (V := [a]) (obimod_letterUnit' a)]
    exact H.natural_unit a b
  natural_symm a c := by
    refine passNatural_of_hat ρ hρb (obimod_compress' hPb (obimod_symm' hρb a c)) fun b => ?_
    rw [openedHom_compress P hPb (obimod_symm' hρb a c), openedHom_symm ρ hρb a c]
    exact H.natural_symm a c b

variable (laws base) in
/-- **The lifts of the neutral ranges of the letter algebras with their half-passages**
(Section 15): for each piece an object of `BimCat` over the reference, an isometric inclusion into the opened word of
the letter algebra (its range is the neutral range), and a unitary passage of the object through every opened
letter. -/
structure LiftPassageData where
  /-- The lift of the neutral range of the letter algebra of a piece. -/
  X : Fin p → Chains.BimCat (R.refFrobenius laws)
  /-- Its inclusion into the opened word `[a, a^v]`. -/
  incl : ∀ a, X a ⟶ R.openedObj laws [base a, R.dual (base a)]
  incl_iso : ∀ a, incl a ≫ Chains.BimCat.adj (incl a) = 𝟙 (X a)
  /-- The half-passage of the lift through an opened letter. -/
  pass : ∀ (a : Fin p) (b : Fin R.letters),
    Structure.Passage Chains.BimCat.bimMonoidalDagger (X a) (R.openedObj laws [b])

namespace LiftPassageData

variable (D : LiftPassageData laws base)

/-- **The passage of the neutral range of a letter algebra through a letter**: `(1 ⊗ ι) c (ι^* ⊗ 1)`, on the joined
opened words. -/
def ρhat (a : Fin p) (b : Fin R.letters) :
    R.openedObj laws ([base a, R.dual (base a)] ++ [b]) ⟶ R.openedObj laws ([b] ++ [base a, R.dual (base a)]) :=
  (R.openedTensorIso laws _ _).inv ≫ (Chains.BimCat.adj (D.incl a) ▷ R.openedObj laws [b]) ≫ (D.pass a b).map ≫
    (R.openedObj laws [b] ◁ D.incl a) ≫ (R.openedTensorIso laws _ _).hom

/-- **The neutral projection**: the range projection `ι^* ι` of the lift. -/
def Phat (a : Fin p) : R.openedObj laws [base a, R.dual (base a)] ⟶ R.openedObj laws [base a, R.dual (base a)] :=
  Chains.BimCat.adj (D.incl a) ≫ D.incl a

/-- The inclusion of a piece followed by its adjoint acts as the identity before any map out of the piece. -/
theorem incl_iso_assoc (a : Fin p) {Z : Chains.BimCat (R.refFrobenius laws)} (h : D.X a ⟶ Z) :
    D.incl a ≫ Chains.BimCat.adj (D.incl a) ≫ h = h := by
  rw [← Category.assoc, D.incl_iso, Category.id_comp]

/-- The adjoint of a left whiskering is the left whiskering of the adjoint. -/
theorem adj_whiskerLeft {X Y Z : Chains.BimCat (R.refFrobenius laws)} (f : Y ⟶ Z) :
    Chains.BimCat.adj (X ◁ f) = X ◁ Chains.BimCat.adj f :=
  Chains.BimCat.bimMonoidalDagger.adjoint_whiskerLeft X f

/-- The adjoint of a right whiskering is the right whiskering of the adjoint. -/
theorem adj_whiskerRight {X Y Z : Chains.BimCat (R.refFrobenius laws)} (f : X ⟶ Y) :
    Chains.BimCat.adj (f ▷ Z) = Chains.BimCat.adj f ▷ Z :=
  Chains.BimCat.bimMonoidalDagger.adjoint_whiskerRight f Z

/-- The adjoint of the half-passage of a lift is the opened inverse tensor comparison, the whiskered adjoint inclusion
and the adjoint passage, in that order. -/
theorem adj_ρhat (a : Fin p) (b : Fin R.letters) :
    Chains.BimCat.adj (D.ρhat a b) = (R.openedTensorIso laws _ _).inv ≫ (R.openedObj laws [b] ◁ Chains.BimCat.adj (D.incl a)) ≫
      Chains.BimCat.adj (D.pass a b).map ≫ (D.incl a ▷ R.openedObj laws [b]) ≫ (R.openedTensorIso laws _ _).hom := by
  have e1 : Chains.BimCat.adj (R.openedTensorIso laws [b] [base a, R.dual (base a)]).hom =
      (R.openedTensorIso laws [b] [base a, R.dual (base a)]).inv := rfl
  have e2 : Chains.BimCat.adj (R.openedTensorIso laws [base a, R.dual (base a)] [b]).inv =
      (R.openedTensorIso laws [base a, R.dual (base a)] [b]).hom := Chains.BimCat.adj_adj_host _
  unfold ρhat
  simp only [Chains.BimCat.adj_comp_bim', adj_whiskerLeft, adj_whiskerRight, Chains.BimCat.adj_adj_host,
    Category.assoc, e1, e2]

/-- The half-passage of a lift is fixed by the projection of the lift tensored with the letter. -/
theorem hat_proj (a : Fin p) (b : Fin R.letters) :
    D.ρhat a b = ptmap laws (D.Phat a) (𝟙 (R.openedObj laws [b])) ≫ D.ρhat a b := by
  unfold ρhat Phat ptmap
  rw [MonoidalCategory.tensorHom_id]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, D.incl_iso, Category.comp_id]

/-- The half-passage of a lift followed by its adjoint is the projection of the lift tensored with the letter. -/
theorem hat_unitary_left (a : Fin p) (b : Fin R.letters) :
    D.ρhat a b ≫ Chains.BimCat.adj (D.ρhat a b) = ptmap laws (D.Phat a) (𝟙 (R.openedObj laws [b])) := by
  rw [adj_ρhat]
  unfold ρhat Phat ptmap
  rw [MonoidalCategory.tensorHom_id]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, D.incl_iso, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hu : (D.pass a b).map ≫ Chains.BimCat.adj (D.pass a b).map = 𝟙 _ := (D.pass a b).unitary_left
  rw [reassoc_of% hu, ← MonoidalCategory.comp_whiskerRight_assoc]

/-- The adjoint of the half-passage of a lift followed by it is the letter tensored with the projection of the lift.
-/
theorem hat_unitary_right (a : Fin p) (b : Fin R.letters) :
    Chains.BimCat.adj (D.ρhat a b) ≫ D.ρhat a b = ptmap laws (𝟙 (R.openedObj laws [b])) (D.Phat a) := by
  rw [adj_ρhat]
  unfold ρhat Phat ptmap
  rw [MonoidalCategory.id_tensorHom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, D.incl_iso, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hu : Chains.BimCat.adj (D.pass a b).map ≫ (D.pass a b).map = 𝟙 _ := (D.pass a b).unitary_right
  rw [reassoc_of% hu, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- **The naturality of the half-passages** (Section 15), read on the opened words: the
passage of the neutral range carries the cups of the letters, and passes the compressed products, units and cabled
symmetries of the letter algebras. -/
structure Natural : Prop where
  cup : ∀ a c, ptmap laws (D.Phat a) (R.openedHom laws (ocup laws (base c)) (obimod_ocup laws _)) ≫
      hatPassLetter laws D.ρhat c [a] = ptmap laws (R.openedHom laws (ocup laws (base c)) (obimod_ocup laws _)) (D.Phat a)
  natural_mul : ∀ a b,
    ptmap laws (hatCompress laws D.Phat (R.openedHom laws (letterMul laws a) (obimod_letterMul' laws a)))
        (𝟙 (R.openedObj laws [b])) ≫ hatPassWord laws D.ρhat b [a] =
      hatPassWord laws D.ρhat b [a, a] ≫ ptmap laws (𝟙 (R.openedObj laws [b]))
        (hatCompress laws D.Phat (R.openedHom laws (letterMul laws a) (obimod_letterMul' laws a)))
  natural_unit : ∀ a b,
    ptmap laws (hatCompress laws D.Phat (U := []) (V := [a])
        (R.openedHom laws (letterUnit laws a) (obimod_letterUnit' a))) (𝟙 (R.openedObj laws [b])) ≫
      hatPassWord laws D.ρhat b [a] =
      hatPassWord laws D.ρhat b [] ≫ ptmap laws (𝟙 (R.openedObj laws [b]))
        (hatCompress laws D.Phat (U := []) (V := [a]) (R.openedHom laws (letterUnit laws a) (obimod_letterUnit' a)))
  natural_symm : ∀ a c b,
    ptmap laws (hatCompress laws D.Phat (hatSymm laws D.ρhat a c)) (𝟙 (R.openedObj laws [b])) ≫
        hatPassWord laws D.ρhat b [c, a] =
      hatPassWord laws D.ρhat b [a, c] ≫
        ptmap laws (𝟙 (R.openedObj laws [b])) (hatCompress laws D.Phat (hatSymm laws D.ρhat a c))

/-- The readings of the passage laws of the lifts. -/
theorem hat_laws (N : D.Natural) : HatPassageLaws laws D.ρhat D.Phat :=
  ⟨D.hat_proj, D.hat_unitary_left, D.hat_unitary_right, N.cup, N.natural_mul, N.natural_unit, N.natural_symm⟩

/-- **The passage laws of the letter algebras from the half-passages of the lifts of their neutral ranges**
(Section 15): opened maps `ρ`, `P` reading as the passages and projections of
the lifts satisfy the passage laws, and `P` is a self-adjoint idempotent. -/
theorem passageLaws (N : D.Natural) {ρ : R.Passages base} {P : R.LetterProjections base}
    (hρb : ∀ a b, R.OBimod laws (ρ a b)) (hPb : ∀ a, R.OBimod laws (P a))
    (hρ : ∀ a b, R.openedHom laws (ρ a b) (hρb a b) = D.ρhat a b)
    (hP : ∀ a, R.openedHom laws (P a) (hPb a) = D.Phat a) :
    PassageLaws laws ρ P ∧ (∀ a, oadj laws (P a) = P a) ∧ (∀ a, ocomp laws (P a) (P a) = P a) := by
  have e1 : (fun a b => R.openedHom laws (ρ a b) (hρb a b)) = D.ρhat := funext fun a => funext fun b => hρ a b
  have e2 : (fun a => R.openedHom laws (P a) (hPb a)) = D.Phat := funext hP
  refine ⟨HatPassageLaws.passageLaws hρb hPb (by rw [e1, e2]; exact D.hat_laws N), fun a => ?_, fun a => ?_⟩
  · apply R.openedHom_injective laws (obimod_oadj laws (hPb a)) (hPb a)
    rw [openedHom_oadj' (hPb a), hP]
    unfold Phat
    rw [Chains.BimCat.adj_comp_bim', Chains.BimCat.adj_adj_host]
  · apply R.openedHom_injective laws (obimod_ocomp (hPb a) (hPb a)) (hPb a)
    rw [openedHom_ocomp' (hPb a) (hPb a), hP]
    unfold Phat
    rw [Category.assoc, D.incl_iso_assoc]

end LiftPassageData

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

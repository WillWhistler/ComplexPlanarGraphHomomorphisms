module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorActions
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReaderTerms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPasses
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two exterior actions from two actions on a pair word, and their laws

Lemma 15.17 (a code on `C = S S^v` acts on the physical pair `V^v ⊗ V`: past `V^v` by its
half-passage, by the `C`-actions in the middle, the coefficient removed by the counit), Lemma 15.17 (the reader is the
orthogonal projection onto the selected piece), Lemma 15.16 (the crossings of the vacua and their passages).

Let the letter `c` of each piece be read on a pair word `[x, y]` through an isometry `φ`, with a left action `λ` of the
braided opposite of the first block on the pair and a right action `ρ` of that of the second block. The two exterior
actions `Θ φ^* λ (1 ⊗ φ)` and `Θ φ^* ρ (φ ⊗ 1)` (`RecordVacua.ExteriorActions.ofPairs`) are bimodule maps and realized
by members when `Θ`, `φ` and the two actions are (`obimod_ofPairs_lact`, `oRealized_ofPairs_lact` and their right
forms). Write `Π = φ^* Θ φ` for the reader carried to the pair. Their laws (`ExteriorActions.ofPairs_laws`) follow
from the laws on the pair (`ExteriorActions.PairLaws`): the module laws, the cuts and units of the blocks, `Π`
commuting with both actions, the two actions commuting, the squares of every vacuum passing the two actions, `φ` and
its adjoint natural for the passages of the vacua, an idempotent reader passing the vacua and lying in the incidence of
the type. The reader `Π` moves past the actions to meet `Θ φ^*`, where it is absorbed; the passages move through `φ`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws) {p : ℕ} {base : Fin p → Fin R.letters}

namespace ExteriorActions

/-- **The two exterior actions from two actions on a pair word** (Lemma 15.17): for each piece `a` of type
`ty a`, read on `[x a, y a]` through `φ a`, the left action `μL a` and the right action `μR a` of the vacuum on the
pair, carried along `φ a` and compressed by the reader. -/
def ofPairs (rd : R.PieceReaders base) (ty : Fin p → X.WT) {x y : Fin p → Fin R.letters}
    (φ : ∀ a, R.OMap [base a] [x a, y a]) (μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a])
    (μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]) : X.ExteriorActions rd where
  ty := ty
  lact a := ocomp laws (rd a) (ocomp laws (oadj laws (φ a))
    (ocomp laws (μL a) (otensor laws (oid laws (X.host (ty a).1)) (φ a))))
  ract a := ocomp laws (rd a) (ocomp laws (oadj laws (φ a))
    (ocomp laws (μR a) (otensor laws (φ a) (oid laws (X.host (ty a).1)))))

variable {X} {rd : R.PieceReaders base} {ty : Fin p → X.WT} {x y : Fin p → Fin R.letters}
  {φ : ∀ a, R.OMap [base a] [x a, y a]} {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
  {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]}

/-- The exterior data built from pairs have the given types. -/
theorem ofPairs_ty : (ofPairs X rd ty φ μL μR).ty = ty := rfl

/-- The left action from the pair is a bimodule map when the reader, the reading and the action on the pair are. -/
theorem obimod_ofPairs_lact (hrdb : ∀ a, R.OBimod laws (rd a)) (hφ : ∀ a, R.OBimod laws (φ a))
    (hμL : ∀ a, R.OBimod laws (μL a)) (a : Fin p) : R.OBimod laws ((ofPairs X rd ty φ μL μR).lact a) :=
  obimod_ocomp (hrdb a) (obimod_ocomp (obimod_oadj laws (hφ a))
    (obimod_ocomp (hμL a) (obimod_otensor (obimod_oid laws _) (hφ a))))

/-- The right action from the pair is a bimodule map when the reader, the reading and the action on the pair are. -/
theorem obimod_ofPairs_ract (hrdb : ∀ a, R.OBimod laws (rd a)) (hφ : ∀ a, R.OBimod laws (φ a))
    (hμR : ∀ a, R.OBimod laws (μR a)) (a : Fin p) : R.OBimod laws ((ofPairs X rd ty φ μL μR).ract a) :=
  obimod_ocomp (hrdb a) (obimod_ocomp (obimod_oadj laws (hφ a))
    (obimod_ocomp (hμR a) (obimod_otensor (hφ a) (obimod_oid laws _))))

/-- **The right action from the pair lands in the reader** when the reader is idempotent. -/
theorem ofPairs_ract_reader (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (a : Fin p) :
    ocomp laws (rd a) ((ofPairs X rd ty φ μL μR).ract a) = (ofPairs X rd ty φ μL μR).ract a := by
  dsimp only [ofPairs]
  rw [ocomp_assoc (h := rd a) (g := rd a), hri a]

section Realized

variable {P : Type} [Fintype P] [DecidableEq P] {sortP : P → R.sorts} {T : Type} [Fintype T] [DecidableEq T]
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lp : LinePlacement R sortP T (Rp := Rp)}
  {ι : Matrix T R.Reg ℂ} (h : Lp.RootPieces ι laws) (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed)
  (hrd : ∀ a, Lp.ORealized ι laws (rd a)) (hφ : ∀ a, Lp.ORealized ι laws (φ a))
include h hι adj hrd hφ

end Realized

variable (rd ty φ μL μR)

open scoped Notation.Ho Notation.Po Notation.bo_Φ_etc Notation.Θ_ML_etc Notation.Pc Notation.Wc

/-- **The laws of the two actions on the pair words** (Lemmas 15.16 and 15.17):
bimodule maps; an idempotent reader passing the vacua, in the incidence of the type; an isometric reading `φ` natural
with its adjoint for the passages of the vacua; the reader carried to the pair commuting with both actions; modules for
the braided-opposite products of the blocks, absorbing the block cuts, with the units of the blocks acting as the
reader; the two actions commuting; every vacuum passing both actions, its crossing with the host of the type replacing
its passage through the acting block. -/
structure PairLaws : Prop where
  obimod_rd : ∀ a, R.OBimod laws (rd a)
  obimod_φ : ∀ a, R.OBimod laws (φ a)
  obimod_μL : ∀ a, R.OBimod laws (μL a)
  obimod_μR : ∀ a, R.OBimod laws (μR a)
  rd_idem : ∀ a, ocomp laws (rd a) (rd a) = rd a
  readers : X.Readers rd
  inc : ∀ a, ocut R (X.z (ty a).1 (ty a).2.2.2) (rd a) = rd a
  iso : ∀ a, ocomp laws (oadj laws (φ a)) (φ a) = oid laws [base a]
  pass_φ : ∀ a w, (X.rH w ◁ Φ a) ≫ Wc w a = X.rP w (base a) ≫ (Φ a ▷ X.rH w)
  pass_φd : ∀ a w, (X.rH w ◁ Φd a) ≫ X.rP w (base a) = Wc w a ≫ (Φd a ▷ X.rH w)
  comm_μL : ∀ a, (Ho a ◁ Pc a) ≫ ML a = ML a ≫ Pc a
  comm_μR : ∀ a, (Pc a ▷ Ho a) ≫ MR a = MR a ≫ Pc a
  mul_μL : ∀ a, (ExteriorActions.rMop X (ty a).1 (ty a).2.1 ▷ Po a) ≫ ML a =
    (α_ _ _ _).hom ≫ (Ho a ◁ ML a) ≫ ML a
  mul_μR : ∀ a, (Po a ◁ ExteriorActions.rMop X (ty a).1 (ty a).2.2.1) ≫ MR a =
    (α_ _ _ _).inv ≫ (MR a ▷ Ho a) ≫ MR a
  cut_μL : ∀ a, (X.rQ (ty a).1 (ty a).2.1 ▷ Po a) ≫ ML a = ML a
  cut_μR : ∀ a, (Po a ◁ X.rQ (ty a).1 (ty a).2.2.1) ≫ MR a = MR a
  unit_μL : ∀ a, Φ a ≫ ((λ_ (Po a)).inv ≫ ((X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1) ▷ Po a) ≫ ML a) ≫
    Φd a ≫ Θ a = Θ a
  unit_μR : ∀ a, Φ a ≫ ((ρ_ (Po a)).inv ≫ (Po a ◁ (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1)) ≫ MR a) ≫
    Φd a ≫ Θ a = Θ a
  comm : ∀ a, (ML a ▷ Ho a) ≫ MR a = (α_ _ _ _).hom ≫ (Ho a ◁ MR a) ≫ ML a
  pass_μL : ∀ a w, (X.rH w ◁ ML a) ≫ Wc w a =
    (α_ _ _ _).inv ≫ (X.rX w (ty a).1 ▷ Po a) ≫ (α_ _ _ _).hom ≫ (Ho a ◁ Wc w a) ≫ (α_ _ _ _).inv ≫
      (ML a ▷ X.rH w)
  pass_μR : ∀ a w, (X.rH w ◁ MR a) ≫ Wc w a =
    (α_ _ _ _).inv ≫ (Wc w a ▷ Ho a) ≫ (α_ _ _ _).hom ≫ (Po a ◁ X.rX w (ty a).1) ≫ (α_ _ _ _).inv ≫
      (MR a ▷ X.rH w)

variable {rd ty φ μL μR}

/-- The left action from the pair read on the opened words: `Θ φ^* λ (1 ⊗ φ)`. -/
theorem wordRd_ofPairs_lact (hL : PairLaws rd ty φ μL μR) (a : Fin p) :
    (ofPairs X rd ty φ μL μR).rL a = (Ho a ◁ Φ a) ≫ ML a ≫ Φd a ≫ Θ a := by
  have h1 := obimod_otensor (obimod_oid laws (X.host (ty a).1)) (hL.obimod_φ a)
  have h3 := obimod_oadj laws (hL.obimod_φ a)
  change wordRd laws (ocomp laws (rd a) (ocomp laws (oadj laws (φ a))
    (ocomp laws (μL a) (otensor laws (oid laws (X.host (ty a).1)) (φ a))))) = _
  rw [wordRd_ocomp laws (obimod_ocomp h3 (obimod_ocomp (hL.obimod_μL a) h1)) (hL.obimod_rd a),
    wordRd_ocomp laws (obimod_ocomp (hL.obimod_μL a) h1) h3, wordRd_ocomp laws h1 (hL.obimod_μL a),
    wordRd_otensor laws (obimod_oid laws _) (hL.obimod_φ a), wordRd_oid, MonoidalCategory.id_tensorHom]
  simp only [Category.assoc]

/-- The right action from the pair read on the opened words: `Θ φ^* ρ (φ ⊗ 1)`. -/
theorem wordRd_ofPairs_ract (hL : PairLaws rd ty φ μL μR) (a : Fin p) :
    (ofPairs X rd ty φ μL μR).rR a = (Φ a ▷ Ho a) ≫ MR a ≫ Φd a ≫ Θ a := by
  have h1 := obimod_otensor (hL.obimod_φ a) (obimod_oid laws (X.host (ty a).1))
  have h3 := obimod_oadj laws (hL.obimod_φ a)
  change wordRd laws (ocomp laws (rd a) (ocomp laws (oadj laws (φ a))
    (ocomp laws (μR a) (otensor laws (φ a) (oid laws (X.host (ty a).1)))))) = _
  rw [wordRd_ocomp laws (obimod_ocomp h3 (obimod_ocomp (hL.obimod_μR a) h1)) (hL.obimod_rd a),
    wordRd_ocomp laws (obimod_ocomp (hL.obimod_μR a) h1) h3, wordRd_ocomp laws h1 (hL.obimod_μR a),
    wordRd_otensor laws (hL.obimod_φ a) (obimod_oid laws _), wordRd_oid, MonoidalCategory.tensorHom_id]
  simp only [Category.assoc]

section Helpers

variable (hL : PairLaws rd ty φ μL μR) (a : Fin p)
include hL

/-- The pair chart is an isometry. -/
theorem PairLaws.phi_iso : Φ a ≫ Φd a = 𝟙 (bo a) := by
  have h := congrArg (wordRd laws) (hL.iso a)
  rwa [wordRd_ocomp laws (hL.obimod_φ a) (obimod_oadj laws (hL.obimod_φ a)), wordRd_oid] at h

/-- The pair reader is idempotent. -/
theorem PairLaws.rd_idem' : Θ a ≫ Θ a = Θ a := by
  have h := congrArg (wordRd laws) (hL.rd_idem a)
  rwa [wordRd_ocomp laws (hL.obimod_rd a) (hL.obimod_rd a)] at h

/-- The reader moves through the reading: `Θ φ = φ Π`. -/
theorem PairLaws.rd_phi : Θ a ≫ Φ a = Φ a ≫ Φd a ≫ Θ a ≫ Φ a := by
  rw [← Category.assoc (Φ a), hL.phi_iso, Category.id_comp]

/-- The carried reader is absorbed by `Θ φ^*`. -/
theorem PairLaws.pi_rd : Φd a ≫ Θ a ≫ Φ a ≫ Φd a ≫ Θ a = Φd a ≫ Θ a := by
  rw [← Category.assoc (Φ a), hL.phi_iso, Category.id_comp, hL.rd_idem']

/-- The pair chart commutes with the left multiplication. -/
theorem PairLaws.comm_μL' : (Ho a ◁ Φd a) ≫ (Ho a ◁ Θ a) ≫ (Ho a ◁ Φ a) ≫ ML a = ML a ≫ Φd a ≫ Θ a ≫ Φ a := by
  have h := hL.comm_μL a
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using h

/-- The pair chart commutes with the right multiplication. -/
theorem PairLaws.comm_μR' : (Φd a ▷ Ho a) ≫ (Θ a ▷ Ho a) ≫ (Φ a ▷ Ho a) ≫ MR a = MR a ≫ Φd a ≫ Θ a ≫ Φ a := by
  have h := hL.comm_μR a
  simpa only [MonoidalCategory.comp_whiskerRight, Category.assoc] using h

/-- The reader on the left of the left action is absorbed after it. -/
theorem PairLaws.pi_lact : (Ho a ◁ Φd a) ≫ (Ho a ◁ Θ a) ≫ (Ho a ◁ Φ a) ≫ ML a ≫ Φd a ≫ Θ a =
    ML a ≫ Φd a ≫ Θ a := by
  rw [reassoc_of% (hL.comm_μL' a), hL.pi_rd]

/-- The reader on the left of the right action is absorbed after it. -/
theorem PairLaws.pi_ract : (Φd a ▷ Ho a) ≫ (Θ a ▷ Ho a) ≫ (Φ a ▷ Ho a) ≫ MR a ≫ Φd a ≫ Θ a =
    MR a ≫ Φd a ≫ Θ a := by
  rw [reassoc_of% (hL.comm_μR' a), hL.pi_rd]

/-- The reader passes every vacuum, on the opened words. -/
theorem PairLaws.pass_rd (w : X.V) :
    (X.rH w ◁ Θ a) ≫ X.rP w (base a) = X.rP w (base a) ≫ (Θ a ▷ X.rH w) := by
  have h := congrArg (wordRd laws) (hL.readers.reader w a)
  rwa [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) (hL.obimod_rd a)) (X.obimod_pass w (base a)),
    wordRd_ocomp laws (X.obimod_pass w (base a)) (obimod_otensor (hL.obimod_rd a) (obimod_oid laws _)),
    wordRd_otensor laws (obimod_oid laws _) (hL.obimod_rd a), wordRd_otensor laws (hL.obimod_rd a) (obimod_oid laws _),
    wordRd_oid, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] at h

end Helpers

/-- **The laws of the two exterior actions from the laws on the pair words** (Lemmas 15.16 and 15.17). -/
theorem ofPairs_laws (hL : PairLaws rd ty φ μL μR) : (ofPairs X rd ty φ μL μR).Laws := by
  have hl := wordRd_ofPairs_lact hL
  have hr := wordRd_ofPairs_ract hL
  refine
    { obimod_lact := obimod_ofPairs_lact hL.obimod_rd hL.obimod_φ hL.obimod_μL
      obimod_ract := obimod_ofPairs_ract hL.obimod_rd hL.obimod_φ hL.obimod_μR
      lact_reader := fun a => ?_
      reader_lact := fun a => ?_
      ract_reader := fun a => ?_
      reader_ract := fun a => ?_
      lact_mul := fun a => ?_
      lact_unit := fun a => ?_
      ract_mul := fun a => ?_
      ract_unit := fun a => ?_
      comm := fun a => ?_
      pass_lact := fun a w => ?_
      pass_ract := fun a w => ?_
      reader_inc := hL.inc }
  all_goals dsimp only [ofPairs_ty]
  · -- lact_reader
    rw [hl]
    simp only [Category.assoc]
    rw [hL.rd_idem']
  · -- reader_lact
    rw [hl, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hL.rd_phi]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hL.pi_lact, ← Category.assoc (X.rQ _ _ ▷ _), ← MonoidalCategory.whisker_exchange, Category.assoc,
      reassoc_of% (hL.cut_μL a)]
  · -- ract_reader
    rw [hr]
    simp only [Category.assoc]
    rw [hL.rd_idem']
  · -- reader_ract
    rw [hr, MonoidalCategory.tensorHom_def']
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hL.rd_phi]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [hL.pi_ract, ← Category.assoc (bo a ◁ X.rQ _ _), MonoidalCategory.whisker_exchange, Category.assoc,
      reassoc_of% (hL.cut_μR a)]
  · -- lact_mul
    rw [hl]
    calc (ExteriorActions.rMop X (ty a).1 (ty a).2.1 ▷ bo a) ≫ (Ho a ◁ Φ a) ≫ ML a ≫ Φd a ≫ Θ a
        = ((Ho a ⊗ Ho a) ◁ Φ a) ≫ ((ExteriorActions.rMop X (ty a).1 (ty a).2.1 ▷ Po a) ≫ ML a) ≫
          Φd a ≫ Θ a := by
          rw [← Category.assoc (ExteriorActions.rMop _ _ _ ▷ _), ← MonoidalCategory.whisker_exchange]
          simp only [Category.assoc]
      _ = ((Ho a ⊗ Ho a) ◁ Φ a) ≫ ((α_ _ _ _).hom ≫ (Ho a ◁ ML a) ≫ ML a) ≫ Φd a ≫ Θ a := by
          rw [hL.mul_μL]
      _ = (α_ _ _ _).hom ≫ (Ho a ◁ (Ho a ◁ Φ a)) ≫ (Ho a ◁ ML a) ≫ ML a ≫ Φd a ≫ Θ a := by monoidal
      _ = _ := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [hL.pi_lact]
  · -- lact_unit
    rw [hl]
    calc (λ_ (bo a)).inv ≫ ((X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1) ▷ bo a) ≫ (Ho a ◁ Φ a) ≫
          ML a ≫ Φd a ≫ Θ a
        = (λ_ (bo a)).inv ≫ (𝟙_ (WordCat laws) ◁ Φ a) ≫
          ((X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1) ▷ Po a) ≫ ML a ≫ Φd a ≫ Θ a := by
          rw [← Category.assoc ((X.rU _ ≫ _) ▷ _), ← MonoidalCategory.whisker_exchange, Category.assoc]
      _ = Φ a ≫ ((λ_ (Po a)).inv ≫ ((X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.1) ▷ Po a) ≫ ML a) ≫
          Φd a ≫ Θ a := by monoidal
      _ = _ := hL.unit_μL a
  · -- ract_mul
    rw [hr]
    calc (bo a ◁ ExteriorActions.rMop X (ty a).1 (ty a).2.2.1) ≫ (Φ a ▷ Ho a) ≫ MR a ≫ Φd a ≫ Θ a
        = (Φ a ▷ (Ho a ⊗ Ho a)) ≫ ((Po a ◁ ExteriorActions.rMop X (ty a).1 (ty a).2.2.1) ≫ MR a) ≫
          Φd a ≫ Θ a := by
          rw [← Category.assoc (_ ◁ ExteriorActions.rMop _ _ _), MonoidalCategory.whisker_exchange]
          simp only [Category.assoc]
      _ = (Φ a ▷ (Ho a ⊗ Ho a)) ≫ ((α_ _ _ _).inv ≫ (MR a ▷ Ho a) ≫ MR a) ≫ Φd a ≫ Θ a := by
          rw [hL.mul_μR]
      _ = (α_ _ _ _).inv ≫ ((Φ a ▷ Ho a) ▷ Ho a) ≫ (MR a ▷ Ho a) ≫ MR a ≫ Φd a ≫ Θ a := by monoidal
      _ = _ := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [hL.pi_ract]
  · -- ract_unit
    rw [hr]
    calc (ρ_ (bo a)).inv ≫ (bo a ◁ (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1)) ≫ (Φ a ▷ Ho a) ≫
          MR a ≫ Φd a ≫ Θ a
        = (ρ_ (bo a)).inv ≫ (Φ a ▷ 𝟙_ (WordCat laws)) ≫
          (Po a ◁ (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1)) ≫ MR a ≫ Φd a ≫ Θ a := by
          rw [← Category.assoc (_ ◁ (X.rU _ ≫ _)), MonoidalCategory.whisker_exchange, Category.assoc]
      _ = Φ a ≫ ((ρ_ (Po a)).inv ≫ (Po a ◁ (X.rU (ty a).1 ≫ X.rQ (ty a).1 (ty a).2.2.1)) ≫ MR a) ≫
          Φd a ≫ Θ a := by monoidal
      _ = _ := hL.unit_μR a
  · -- comm
    rw [hl, hr]
    calc (((Ho a ◁ Φ a) ≫ ML a ≫ Φd a ≫ Θ a) ▷ Ho a) ≫ (Φ a ▷ Ho a) ≫ MR a ≫ Φd a ≫ Θ a
        = ((Ho a ◁ Φ a) ▷ Ho a) ≫ ((ML a ▷ Ho a) ≫ MR a) ≫ Φd a ≫ Θ a := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [hL.pi_ract]
      _ = ((Ho a ◁ Φ a) ▷ Ho a) ≫ ((α_ _ _ _).hom ≫ (Ho a ◁ MR a) ≫ ML a) ≫ Φd a ≫ Θ a := by rw [hL.comm]
      _ = (α_ _ _ _).hom ≫ (Ho a ◁ (Φ a ▷ Ho a)) ≫ (Ho a ◁ MR a) ≫ ML a ≫ Φd a ≫ Θ a := by monoidal
      _ = _ := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [hL.pi_lact]
  · -- pass_lact
    rw [hl]
    calc (X.rH w ◁ ((Ho a ◁ Φ a) ≫ ML a ≫ Φd a ≫ Θ a)) ≫ X.rP w (base a)
        = (X.rH w ◁ (Ho a ◁ Φ a)) ≫ ((X.rH w ◁ ML a) ≫ Wc w a) ≫ (Φd a ▷ X.rH w) ≫ (Θ a ▷ X.rH w) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [hL.pass_rd a w, reassoc_of% (hL.pass_φd a w)]
      _ = (X.rH w ◁ (Ho a ◁ Φ a)) ≫ ((α_ _ _ _).inv ≫ (X.rX w (ty a).1 ▷ Po a) ≫ (α_ _ _ _).hom ≫
          (Ho a ◁ Wc w a) ≫ (α_ _ _ _).inv ≫ (ML a ▷ X.rH w)) ≫ (Φd a ▷ X.rH w) ≫ (Θ a ▷ X.rH w) := by
          rw [hL.pass_μL]
      _ = (α_ _ _ _).inv ≫ (((X.rH w ⊗ Ho a) ◁ Φ a) ≫ (X.rX w (ty a).1 ▷ Po a)) ≫ (α_ _ _ _).hom ≫
          (Ho a ◁ Wc w a) ≫ (α_ _ _ _).inv ≫ (ML a ▷ X.rH w) ≫ (Φd a ▷ X.rH w) ≫ (Θ a ▷ X.rH w) := by
          monoidal
      _ = (α_ _ _ _).inv ≫ ((X.rX w (ty a).1 ▷ bo a) ≫ ((Ho a ⊗ X.rH w) ◁ Φ a)) ≫ (α_ _ _ _).hom ≫
          (Ho a ◁ Wc w a) ≫ (α_ _ _ _).inv ≫ (ML a ▷ X.rH w) ≫ (Φd a ▷ X.rH w) ≫ (Θ a ▷ X.rH w) := by
          rw [MonoidalCategory.whisker_exchange]
      _ = (α_ _ _ _).inv ≫ (X.rX w (ty a).1 ▷ bo a) ≫ (α_ _ _ _).hom ≫
          (Ho a ◁ ((X.rH w ◁ Φ a) ≫ Wc w a)) ≫ (α_ _ _ _).inv ≫ (ML a ▷ X.rH w) ≫ (Φd a ▷ X.rH w) ≫
          (Θ a ▷ X.rH w) := by monoidal
      _ = (α_ _ _ _).inv ≫ (X.rX w (ty a).1 ▷ bo a) ≫ (α_ _ _ _).hom ≫
          (Ho a ◁ (X.rP w (base a) ≫ (Φ a ▷ X.rH w))) ≫ (α_ _ _ _).inv ≫ (ML a ▷ X.rH w) ≫
          (Φd a ▷ X.rH w) ≫ (Θ a ▷ X.rH w) := by rw [hL.pass_φ]
      _ = _ := by
          simp only [MonoidalCategory.comp_whiskerRight]
          monoidal
  · -- pass_ract
    rw [hr]
    calc (X.rH w ◁ ((Φ a ▷ Ho a) ≫ MR a ≫ Φd a ≫ Θ a)) ≫ X.rP w (base a)
        = (X.rH w ◁ (Φ a ▷ Ho a)) ≫ ((X.rH w ◁ MR a) ≫ Wc w a) ≫ (Φd a ▷ X.rH w) ≫ (Θ a ▷ X.rH w) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [hL.pass_rd a w, reassoc_of% (hL.pass_φd a w)]
      _ = (X.rH w ◁ (Φ a ▷ Ho a)) ≫ ((α_ _ _ _).inv ≫ (Wc w a ▷ Ho a) ≫ (α_ _ _ _).hom ≫
          (Po a ◁ X.rX w (ty a).1) ≫ (α_ _ _ _).inv ≫ (MR a ▷ X.rH w)) ≫ (Φd a ▷ X.rH w) ≫
          (Θ a ▷ X.rH w) := by rw [hL.pass_μR]
      _ = (α_ _ _ _).inv ≫ (((X.rH w ◁ Φ a) ≫ Wc w a) ▷ Ho a) ≫ (α_ _ _ _).hom ≫
          (Po a ◁ X.rX w (ty a).1) ≫ (α_ _ _ _).inv ≫ (MR a ▷ X.rH w) ≫ (Φd a ▷ X.rH w) ≫
          (Θ a ▷ X.rH w) := by monoidal
      _ = (α_ _ _ _).inv ≫ ((X.rP w (base a) ≫ (Φ a ▷ X.rH w)) ▷ Ho a) ≫ (α_ _ _ _).hom ≫
          (Po a ◁ X.rX w (ty a).1) ≫ (α_ _ _ _).inv ≫ (MR a ▷ X.rH w) ≫ (Φd a ▷ X.rH w) ≫
          (Θ a ▷ X.rH w) := by rw [hL.pass_φ]
      _ = (α_ _ _ _).inv ≫ (X.rP w (base a) ▷ Ho a) ≫ (α_ _ _ _).hom ≫
          ((Φ a ▷ (X.rH w ⊗ Ho a)) ≫ (Po a ◁ X.rX w (ty a).1)) ≫ (α_ _ _ _).inv ≫ (MR a ▷ X.rH w) ≫
          (Φd a ▷ X.rH w) ≫ (Θ a ▷ X.rH w) := by monoidal
      _ = (α_ _ _ _).inv ≫ (X.rP w (base a) ▷ Ho a) ≫ (α_ _ _ _).hom ≫
          ((bo a ◁ X.rX w (ty a).1) ≫ (Φ a ▷ (Ho a ⊗ X.rH w))) ≫ (α_ _ _ _).inv ≫ (MR a ▷ X.rH w) ≫
          (Φd a ▷ X.rH w) ≫ (Θ a ▷ X.rH w) := by rw [MonoidalCategory.whisker_exchange]
      _ = _ := by
          simp only [MonoidalCategory.comp_whiskerRight]
          monoidal

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

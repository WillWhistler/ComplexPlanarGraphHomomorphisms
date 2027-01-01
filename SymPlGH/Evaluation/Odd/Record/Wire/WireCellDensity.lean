module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHostNatural
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftDensity
public import SymPlGH.Evaluation.Odd.Structure.CableBraid

@[expose] public section

attribute [local simp] Function.swap

/-!
# The resolved densities of realized vacua through the letters read on wire words (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the passage of a word is the cable of the passages through its
letters), Lemmas 15.16 and 15.17 (the fused letters are identified with words of the wire
letters by unitaries, and the host passes a fused letter by its passages through the letters of that word).

In a monoidal dagger category the transport of a passage along the identity is the passage (`passAlong_id`), and the
transport of the cable of two passages along a tensor product is the cable of the transports (`passAlong_cab`). On
the opened words of a record, the cable of a family of passages through a juxtaposition is the cable of the cable
through the first word without the projection and the cable through the second (`wcable_append_one`); so when every
letter `c` is passed by the transport, along a map `Φ c : [c] → fl c`, of the cable through a word `fl c`, the cable
through every word `u` is the transport of the cable through the word `flatWord fl u` along the tensor product of the
maps (`wcable_flat`).

For realized vacua whose letters are read in this way on words of wire letters by unitary bimodule maps
(`RecordVacua.FusedLetters`), the cable of every vacuum through every word is the transport of its cable through a word
of wire letters (`RecordVacua.vcable_flat`). So the vacua pass the resolved densities of every word when they pass
those of the words of wire letters and the resolved states are carried by the readings
(`RecordVacua.densities_of_fused`): a resolved density `J` on `u` is carried to the resolved density `Φ J Φ^*` on the
word of wire letters. At the host of the cell, the whole lifts then satisfy the projection rule for the resolved
densities (`WireCell.lifts_densityLaws`), and the available projections are their scalars
(`WireCell.lifts_scalar_of_available`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure (cab cab_unit cab_assoc cab_unit_right)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### Transports of cables in a monoidal dagger category -/

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **A passage carried along the identity is itself.** -/
theorem passAlong_id {A K : C} (P : A ⊗ K ⟶ K ⊗ A) : passAlong d P (𝟙 K) = P := by
  simp only [passAlong, d.adjoint_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom_eq {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]
  exact (tensorHom_def' (d.adjoint f) (d.adjoint g)).symm

/-- **The transport of a cable along a tensor product is the cable of the transports.** -/
theorem passAlong_cab {A K₁ K₂ K₁' K₂' : C} (P₁ : A ⊗ K₁ ⟶ K₁ ⊗ A) (P₂ : A ⊗ K₂ ⟶ K₂ ⊗ A)
    (φ₁ : K₁' ⟶ K₁) (φ₂ : K₂' ⟶ K₂) :
    passAlong d (cab P₁ P₂) (φ₁ ⊗ₘ φ₂) = cab (passAlong d P₁ φ₁) (passAlong d P₂ φ₂) := by
  simp only [passAlong, cab]
  rw [adjoint_tensorHom_eq d]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc]
  calc _ = A ◁ φ₁ ▷ K₂' ⊗≫ ((A ⊗ K₁) ◁ φ₂ ≫ P₁ ▷ K₂) ⊗≫ K₁ ◁ P₂ ⊗≫
        (d.adjoint φ₁ ▷ (K₂ ⊗ A) ≫ K₁' ◁ d.adjoint φ₂ ▷ A) ⊗≫ 𝟙 _ := by monoidal
    _ = A ◁ φ₁ ▷ K₂' ⊗≫ (P₁ ▷ K₂' ≫ (K₁ ⊗ A) ◁ φ₂) ⊗≫ K₁ ◁ P₂ ⊗≫
        (d.adjoint φ₁ ▷ (K₂ ⊗ A) ≫ K₁' ◁ d.adjoint φ₂ ▷ A) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = A ◁ φ₁ ▷ K₂' ⊗≫ P₁ ▷ K₂' ⊗≫ (K₁ ◁ (A ◁ φ₂ ≫ P₂) ≫ d.adjoint φ₁ ▷ (K₂ ⊗ A)) ⊗≫
        K₁' ◁ d.adjoint φ₂ ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = A ◁ φ₁ ▷ K₂' ⊗≫ P₁ ▷ K₂' ⊗≫ (d.adjoint φ₁ ▷ (A ⊗ K₂') ≫ K₁' ◁ (A ◁ φ₂ ≫ P₂)) ⊗≫
        K₁' ◁ d.adjoint φ₂ ▷ A ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

end Generic

/-! ### Cables of the opened words through juxtapositions and flattenings -/

/-- **The word of a word read letter by letter on words**: the juxtaposition of the words of its letters. -/
def flatWord {α : Type} (fl : α → List α) : List α → List α
  | [] => []
  | c :: u => fl c ++ flatWord fl u

/-- The flat word of `c :: u` is the flat word of `c` followed by that of `u`. -/
theorem flatWord_cons {α : Type} (fl : α → List α) (c : α) (u : List α) :
    flatWord fl (c :: u) = fl c ++ flatWord fl u := rfl

/-- The letters of the flattened word are letters of the words of the letters. -/
theorem mem_flatWord {α : Type} {fl : α → List α} {P : α → Prop} (h : ∀ c, ∀ d ∈ fl c, P d) :
    ∀ u : List α, ∀ d ∈ flatWord fl u, P d
  | [], _, hd => absurd hd List.not_mem_nil
  | c :: u, d, hd => by
    rw [flatWord_cons, List.mem_append] at hd
    rcases hd with hd | hd
    · exact h c d hd
    · exact mem_flatWord h u d hd

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

section WordCables

variable {h : WordCat laws} (p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h)

/-- **The cable through a juxtaposition is the cable of the cable through the first word without the projection and
the cable through the second word.** -/
theorem wcable_append_one (E : h ⟶ h) : ∀ w w' : List (Fin R.letters),
    wcable laws E p (w ++ w') = cab (wcable laws (𝟙 h) p w) (wcable laws E p w')
  | [], w' => by
    change wcable laws E p w' = cab ((ρ_ h).hom ≫ 𝟙 h ≫ (λ_ h).inv) (wcable laws E p w')
    have e1 : (λ_ (⟨w'⟩ : WordCat laws)).hom = 𝟙 _ := rfl
    have e2 : (λ_ (⟨w'⟩ : WordCat laws)).inv = 𝟙 _ := rfl
    rw [cab_unit, e1, e2, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp, Category.comp_id]
  | c :: w, w' => by
    change cab (p c) (wcable laws E p (w ++ w')) = cab (cab (p c) (wcable laws (𝟙 h) p w)) (wcable laws E p w')
    have e1 : (α_ (⟨[c]⟩ : WordCat laws) ⟨w⟩ ⟨w'⟩).inv = 𝟙 _ := rfl
    have e2 : (α_ (⟨[c]⟩ : WordCat laws) ⟨w⟩ ⟨w'⟩).hom = 𝟙 _ := rfl
    rw [wcable_append_one E w w', cab_assoc, e1, e2, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The cable through one letter without the projection is the passage of the letter. -/
theorem wcable_one_single (c : Fin R.letters) : wcable laws (𝟙 h) p [c] = p c := by
  change cab (p c) ((ρ_ h).hom ≫ 𝟙 h ≫ (λ_ h).inv) = p c
  have e1 : (ρ_ (⟨[c]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
  have e2 : (ρ_ (⟨[c]⟩ : WordCat laws)).inv = 𝟙 _ := rfl
  rw [cab_unit_right, e1, e2, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id, Category.comp_id]

/-- The cable through two letters without the projection is the cable of their passages. -/
theorem wcable_one_pair (x y : Fin R.letters) :
    wcable laws (𝟙 h) p [x, y] = SymPlGH.Evaluation.Odd.Detectors.passCableMap (p x) (p y) := by
  change cab (p x) (wcable laws (𝟙 h) p [y]) = _
  rw [wcable_one_single]
  rfl

variable {fl : Fin R.letters → List (Fin R.letters)} (Φ : ∀ c, (⟨[c]⟩ : WordCat laws) ⟶ ⟨fl c⟩)

/-- The tensor product of the maps of the letters of a word onto their words. -/
def flatMapW : ∀ u : List (Fin R.letters), (⟨u⟩ : WordCat laws) ⟶ ⟨flatWord fl u⟩
  | [] => 𝟙 _
  | c :: u => Φ c ⊗ₘ flatMapW u

/-- The tensor product of isometries is an isometry. -/
theorem flatMapW_iso (hΦ : ∀ c, Φ c ≫ (wordDagger laws).adjoint (Φ c) = 𝟙 _) :
    ∀ u : List (Fin R.letters), flatMapW laws Φ u ≫ (wordDagger laws).adjoint (flatMapW laws Φ u) = 𝟙 _
  | [] => by
    change 𝟙 _ ≫ (wordDagger laws).adjoint (𝟙 _) = 𝟙 _
    rw [(wordDagger laws).adjoint_id, Category.id_comp]
  | c :: u => by
    change (Φ c ⊗ₘ flatMapW laws Φ u) ≫ (wordDagger laws).adjoint (Φ c ⊗ₘ flatMapW laws Φ u) = 𝟙 _
    rw [adjoint_tensorHom_eq, MonoidalCategory.tensorHom_comp_tensorHom, hΦ c, flatMapW_iso hΦ u,
      MonoidalCategory.id_tensorHom_id]

/-- **The cable through a word read letter by letter on words** (Lemma 15.17): when every letter is
passed by the transport of the cable through its word, the cable through every word is the transport of the cable
through its flattened word along the tensor product of the maps of its letters. -/
theorem wcable_flat (hp : ∀ c, p c = passAlong (wordDagger laws) (wcable laws (𝟙 h) p (fl c)) (Φ c)) (E : h ⟶ h) :
    ∀ u : List (Fin R.letters),
      wcable laws E p u = passAlong (wordDagger laws) (wcable laws E p (flatWord fl u)) (flatMapW laws Φ u)
  | [] => (passAlong_id (wordDagger laws) _).symm
  | c :: u => by
    change cab (p c) (wcable laws E p u) =
      passAlong (wordDagger laws) (wcable laws E p (fl c ++ flatWord fl u)) (Φ c ⊗ₘ flatMapW laws Φ u)
    rw [wcable_append_one laws p E (fl c) (flatWord fl u), passAlong_cab, ← hp c, ← wcable_flat hp E u]

end WordCables

namespace RecordVacua

variable {laws} (X : RecordVacua laws)

/-- **The letters read on words of wire letters** (Lemma 15.17): every letter `c` is read on a
word `fl c` of wire letters by a unitary bimodule map `φ c`, and every vacuum passes `c` by the cable of its passages
through the letters of `fl c`, transported along `φ c`. -/
structure FusedLetters where
  /-- The wire letters. -/
  wire : Fin R.letters → Prop
  /-- The word of wire letters of a letter. -/
  fl : Fin R.letters → List (Fin R.letters)
  fl_wire : ∀ c, ∀ d ∈ fl c, wire d
  /-- The reading of a letter on its word. -/
  φ : ∀ c, R.OMap [c] (fl c)
  obimod_φ : ∀ c, R.OBimod laws (φ c)
  φ_iso : ∀ c, ocomp laws (oadj laws (φ c)) (φ c) = oid laws [c]
  φ_coiso : ∀ c, ocomp laws (φ c) (oadj laws (φ c)) = oid laws (fl c)
  pass_fl : ∀ v c, wordRd laws (X.pass v c) =
    passAlong (wordDagger laws) (wcable laws (𝟙 (X.rH v)) (fun d => wordRd laws (X.pass v d)) (fl c))
      (wordRd laws (φ c))

variable {X}

/-- **A letter read on itself**: its passages satisfy the transport clause at the identity. -/
theorem FusedLetters.pass_fl_self (v : X.V) (c : Fin R.letters) :
    wordRd laws (X.pass v c) = passAlong (wordDagger laws)
      (wcable laws (𝟙 (X.rH v)) (fun d => wordRd laws (X.pass v d)) [c]) (wordRd laws (oid laws [c])) := by
  rw [wordRd_oid, passAlong_id, wcable_one_single]

/-- **A letter read on two letters and passed as in Lemma 15.17**: its passages satisfy the transport clause. -/
theorem FusedLetters.pass_fl_fusedPassO (v : X.V) {x y c : Fin R.letters} {φ : R.OMap [c] [x, y]}
    (hφ : R.OBimod laws φ) (hc : X.pass v c = fusedPassO laws (X.pass v x) (X.pass v y) φ) :
    wordRd laws (X.pass v c) = passAlong (wordDagger laws)
      (wcable laws (𝟙 (X.rH v)) (fun d => wordRd laws (X.pass v d)) [x, y]) (wordRd laws φ) := by
  rw [hc, wordRd_fusedPassO laws (X.obimod_pass v x) (X.obimod_pass v y) hφ, wcable_one_pair]

variable (F : X.FusedLetters)

/-- The word of wire letters of a word. -/
abbrev FusedLetters.flat (u : List (Fin R.letters)) : List (Fin R.letters) := flatWord F.fl u

/-- **The reading of a word on its word of wire letters**: the tensor product of the readings of its letters. -/
def FusedLetters.flatMap : ∀ u : List (Fin R.letters), R.OMap u (F.flat u)
  | [] => oid laws []
  | c :: u => otensor laws (F.φ c) (FusedLetters.flatMap u)

/-- Every letter of the flat word of the fused letters is a wire letter. -/
theorem FusedLetters.flat_wire (u : List (Fin R.letters)) : ∀ d ∈ F.flat u, F.wire d :=
  mem_flatWord F.fl_wire u

/-- The flat map of every word is a bimodule map. -/
theorem FusedLetters.obimod_flatMap : ∀ u : List (Fin R.letters), R.OBimod laws (F.flatMap u)
  | [] => obimod_oid laws []
  | c :: u => obimod_otensor (F.obimod_φ c) (FusedLetters.obimod_flatMap u)

/-- The word reading of the flat map is the flat map of the word readings. -/
theorem FusedLetters.wordRd_flatMap :
    ∀ u : List (Fin R.letters), wordRd laws (F.flatMap u) = flatMapW laws (fun c => wordRd laws (F.φ c)) u
  | [] => wordRd_oid laws []
  | c :: u => by
    change wordRd laws (otensor laws (F.φ c) (F.flatMap u)) =
      wordRd laws (F.φ c) ⊗ₘ flatMapW laws (fun c => wordRd laws (F.φ c)) u
    rw [wordRd_otensor laws (F.obimod_φ c) (F.obimod_flatMap u), FusedLetters.wordRd_flatMap u]

/-- The reading of a word followed by its adjoint is the identity, on the opened words. -/
theorem FusedLetters.wordRd_flatMap_iso (u : List (Fin R.letters)) :
    wordRd laws (F.flatMap u) ≫ (wordDagger laws).adjoint (wordRd laws (F.flatMap u)) = 𝟙 _ := by
  have h1 : ∀ c, wordRd laws (F.φ c) ≫ (wordDagger laws).adjoint (wordRd laws (F.φ c)) = 𝟙 _ := fun c => by
    have h := congrArg (wordRd laws) (F.φ_iso c)
    rwa [wordRd_ocomp laws (F.obimod_φ c) (obimod_oadj laws (F.obimod_φ c)), wordRd_oadj laws (F.obimod_φ c),
      wordRd_oid] at h
  rw [F.wordRd_flatMap u]
  exact flatMapW_iso laws _ h1 u

/-- A map of a word carried to the word of wire letters, on the opened words. -/
theorem FusedLetters.wordRd_conj {u : List (Fin R.letters)} {J : R.OMap u u} (hb : R.OBimod laws J) :
    wordRd laws (ocomp laws (F.flatMap u) (ocomp laws J (oadj laws (F.flatMap u)))) =
      (wordDagger laws).adjoint (wordRd laws (F.flatMap u)) ≫ wordRd laws J ≫ wordRd laws (F.flatMap u) := by
  have hΦ := F.obimod_flatMap u
  rw [wordRd_ocomp laws (obimod_ocomp hb (obimod_oadj laws hΦ)) hΦ, wordRd_ocomp laws (obimod_oadj laws hΦ) hb,
    wordRd_oadj laws hΦ, Category.assoc]

/-- **The cable of a vacuum through a word is the transport of its cable through the word of wire letters.** -/
theorem vcable_flat (v : X.V) (u : List (Fin R.letters)) :
    X.vcable v u = ocomp laws (otensor laws (oadj laws (F.flatMap u)) (oid laws (X.host v)))
      (ocomp laws (X.vcable v (F.flat u)) (otensor laws (oid laws (X.host v)) (F.flatMap u))) := by
  have hΦ := F.obimod_flatMap u
  refine wordRd_injective laws (X.obimod_vcable v u) (obimod_ocomp (obimod_otensor (obimod_oadj laws hΦ)
    (obimod_oid laws _)) (obimod_ocomp (X.obimod_vcable v _) (obimod_otensor (obimod_oid laws _) hΦ))) ?_
  rw [wordRd_ocomp laws (obimod_ocomp (X.obimod_vcable v _) (obimod_otensor (obimod_oid laws _) hΦ))
      (obimod_otensor (obimod_oadj laws hΦ) (obimod_oid laws _)),
    wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hΦ) (X.obimod_vcable v _),
    wordRd_otensor laws (obimod_oid laws _) hΦ, wordRd_otensor laws (obimod_oadj laws hΦ) (obimod_oid laws _),
    wordRd_oid, wordRd_oadj laws hΦ, wordRd_vcable, wordRd_vcable, MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_id, F.wordRd_flatMap u, Category.assoc]
  exact wcable_flat laws (fun d => wordRd laws (X.pass v d)) (fun c => wordRd laws (F.φ c)) (F.pass_fl v)
    (wordRd laws (X.e v)) u

end RecordVacua

/-! ### The host of the cell -/

namespace WireCell

variable {laws} {C : WireCell laws}

/-- **The available projections are scalars of the whole lifts of the host of the cell** (Lemma 15.16 at the empty
word, Lemma 15.17) when they act equally on both sides of its vacuum. -/
theorem lifts_scalar_of_available (hC : C.Laws) {Av : (R.Reg → L.K) → Prop} (hA : C.vacua.AvailableCuts Av)
    {h : R.Reg → L.K} (hh : Av h) (hc : R.IsCentral h) : (lifts C).Scalar h :=
  RecordVacua.wholeLifts_scalar_of_available (RecordVacua.vacuaOfLaws_laws (record_laws hC)) hA hh hc

end WireCell

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

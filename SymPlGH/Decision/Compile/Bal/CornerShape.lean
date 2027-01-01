module

public import SymPlGH.Decision.Compile.Bal.Ordinary
public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import SymPlGH.Decision.Spaces.Pair.SharpCups

/-!
# Shapes over a general reference from pair data with simple unit

Section 43, Lemma 43.6, Section 45 and Section 44 (every simple-unit
corner of `Tc` satisfies Lemma 43.6). A monoidal dagger category with scalar-simple unit realized in
the bimodules over a reference (`BimFunctor d F`) and carrying the data of the pair criterion gives
sharp data in its self-adjoint ranges (`pairSharpDataList`); read through the realization of the
ranges (`BimFunctor.ranges`) in the balanced word category of the realized letters they give a shape
with matrices passing its listed checks and its action checks (`pair_shapeData`), and the search
over shapes succeeds (`pair_complete`). When the unit of a category splits (Section 44: the unit `K`
may split into finitely many simple units),
this applies to the corner of a simple
unit `o`, realized over the corner of the reference by `cornerFunctor`.

The general part (`bim_shapeData`) needs only a realization `Gc` of any category in bimodules over
any reference, letters numbered by `lcode` with a zero object at the other numbers (`numW`), and
the sharp data. The hom spaces of a realized category are bounded by the sizes of the realized
objects (`finrank_hom_le`), the balanced product of bimodules is at most as large as the product
(`card_tensor_le`), so the states on the words in two letters grow at most geometrically when the
unit is scalar-simple (`exists_pow_bound_bim`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Compile
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Sizes of realized objects -/

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The balanced product is at most as large as the product.** -/
theorem card_tensor_le (M N : BimCat F) :
    Fintype.card (M ⊗ N).bim.ι ≤ Fintype.card M.bim.ι * Fintype.card N.bim.ι := by
  have h := card_le_of_mul_eq_one _ _ (bc M N).iso
  rw [Fintype.card_prod] at h
  exact h

/-- A bimodule whose identity vanishes is empty. -/
theorem card_eq_zero_of_id {M : BimCat F} (h : 𝟙 M = 0) : Fintype.card M.bim.ι = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun i => ?_⟩
  have h1 := congrArg (fun f : M ⟶ M => mat f i i) h
  simp at h1

end Bim

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The hom spaces of a realized category are bounded by the sizes of the realized objects.** -/
theorem finrank_hom_le (X Y : C) :
    Module.finrank ℂ (X ⟶ Y) ≤ Fintype.card (G.obj Y).bim.ι * Fintype.card (G.obj X).bim.ι := by
  let r : (X ⟶ Y) →ₗ[ℂ] Matrix (G.obj Y).bim.ι (G.obj X).bim.ι ℂ :=
    { toFun := fun f => mat (G.map f)
      map_add' := fun f g => by rw [map_add, mat_add]
      map_smul' := fun c f => by rw [map_smul, mat_smul]; rfl }
  have hr : Function.Injective r := fun f g h => G.injective (mat_injective h)
  calc Module.finrank ℂ (X ⟶ Y) ≤ Module.finrank ℂ (Matrix (G.obj Y).bim.ι (G.obj X).bim.ι ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hr
    _ = _ := by rw [Module.finrank_matrix, Module.finrank_self, mul_one]

/-- Isomorphic objects are realized with the same size. -/
theorem card_obj_eq {X Y : C} (e : X ≅ Y) :
    Fintype.card (G.obj X).bim.ι = Fintype.card (G.obj Y).bim.ι :=
  card_eq_of_iso
    { hom := G.map e.hom
      inv := G.map e.inv
      hom_inv_id := by rw [← G.map_comp, e.hom_inv_id, G.map_id]
      inv_hom_id := by rw [← G.map_comp, e.inv_hom_id, G.map_id] }

/-- An object with vanishing identity is realized with size zero. -/
theorem card_obj_eq_zero {X : C} (h : 𝟙 X = 0) : Fintype.card (G.obj X).bim.ι = 0 :=
  card_eq_zero_of_id (by rw [← G.map_id, h, map_zero])

/-- A word without letters is isomorphic to the unit. -/
theorem nonempty_iso_unit (D : Bool → C) : ∀ U : Word Bool, wlen U = 0 → Nonempty (real D U ≅ 𝟙_ C)
  | .empty, _ => ⟨Iso.refl _⟩
  | .letter _, h => absurd h (by simp [wlen])
  | .tensor U V, h => by
    have h' : wlen U + wlen V = 0 := h
    obtain ⟨e⟩ := nonempty_iso_unit D U (by omega)
    obtain ⟨f⟩ := nonempty_iso_unit D V (by omega)
    exact ⟨tensorIso e f ≪≫ λ_ _⟩

/-- **The realized words in two letters grow at most geometrically.** -/
theorem card_real_le (D : Bool → C) : ∀ U : Word Bool, 0 < wlen U →
    Fintype.card (G.obj (real D U)).bim.ι ≤
      max (Fintype.card (G.obj (D false)).bim.ι) (Fintype.card (G.obj (D true)).bim.ι) ^ wlen U
  | .empty, h => absurd h (by simp [wlen])
  | .letter a, _ => by
    cases a
    · simp only [wlen, pow_one, real]; exact le_max_left _ _
    · simp only [wlen, pow_one, real]; exact le_max_right _ _
  | .tensor U V, _ => by
    have hw : wlen (Word.tensor U V) = wlen U + wlen V := rfl
    have ht : Fintype.card (G.obj (real D (.tensor U V))).bim.ι ≤
        Fintype.card (G.obj (real D U)).bim.ι * Fintype.card (G.obj (real D V)).bim.ι := by
      rw [← card_eq_of_iso (G.μ (real D U) (real D V))]
      exact card_tensor_le _ _
    rcases Nat.eq_zero_or_pos (wlen U) with hU | hU
    · obtain ⟨e⟩ := nonempty_iso_unit D U hU
      rw [card_obj_eq G (show real D (.tensor U V) ≅ real D V from tensorIso e (Iso.refl _) ≪≫ λ_ _),
        hw, hU, zero_add]
      rcases Nat.eq_zero_or_pos (wlen V) with hV | hV
      · obtain ⟨f⟩ := nonempty_iso_unit D V hV
        exact absurd (show 0 < wlen (Word.tensor U V) by assumption) (by rw [hw]; omega)
      · exact card_real_le D V hV
    rcases Nat.eq_zero_or_pos (wlen V) with hV | hV
    · obtain ⟨f⟩ := nonempty_iso_unit D V hV
      rw [card_obj_eq G (show real D (.tensor U V) ≅ real D U from tensorIso (Iso.refl _) f ≪≫ ρ_ _),
        hw, hV, add_zero]
      exact card_real_le D U hU
    rw [hw, pow_add]
    exact ht.trans (Nat.mul_le_mul (card_real_le D U hU) (card_real_le D V hV))

include G in
/-- **The states on the words in two realized letters grow at most geometrically** when the unit
is scalar-simple. -/
theorem exists_pow_bound_bim (D : Bool → C) (hunit : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, f = c • 𝟙 _) :
    ∃ p : ℕ, ∀ U : Word Bool, Module.finrank ℂ (𝟙_ C ⟶ real D U) ≤ p ^ wlen U := by
  let pm := max (Fintype.card (G.obj (D false)).bim.ι) (Fintype.card (G.obj (D true)).bim.ι)
  let c := Fintype.card (G.obj (𝟙_ C)).bim.ι
  refine ⟨max 1 (pm * c), fun U => ?_⟩
  rcases Nat.eq_zero_or_pos (wlen U) with hU | hU
  · obtain ⟨e⟩ := nonempty_iso_unit D U hU
    rw [hU, pow_zero, ← LinearEquiv.finrank_eq (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) e).symm]
    exact finrank_le_one (𝟙 _) fun w => (hunit w).elim fun a ha => ⟨a, ha.symm⟩
  · calc Module.finrank ℂ (𝟙_ C ⟶ real D U) ≤ Fintype.card (G.obj (real D U)).bim.ι * c :=
          finrank_hom_le G _ _
      _ ≤ pm ^ wlen U * c := Nat.mul_le_mul_right _ (card_real_le G D U hU)
      _ ≤ (pm * c) ^ wlen U := by
          rw [mul_pow]
          rcases Nat.eq_zero_or_pos c with hc | hc
          · rw [hc, mul_zero]; exact Nat.zero_le _
          · exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) c)
      _ ≤ max 1 (pm * c) ^ wlen U := Nat.pow_le_pow_left (le_max_right _ _) _

/-! ### Numbered letters and the word functor of the balanced shape -/

variable {κ : Type} [Fintype κ]

variable (R : κ → C) (D : Bool → C) (z : C)

/-- The letters numbered by `lcode`, the object `z` at the other numbers. -/
def numW (g : ℕ) : C := (ldec (Fintype.equivFin κ) g).elim z (gl R D)

/-- The sizes of the realized numbered letters. -/
def bimDims : List ℕ :=
  (List.range (2 + Fintype.card κ)).map fun g => Fintype.card (G.obj (numW R D z g)).bim.ι

/-- The dimension list of the corner has two more entries than there are remainder letters. -/
theorem length_bimDims : (bimDims G R D z).length - 2 = Fintype.card κ := by simp [bimDims]

/-- The enumeration of the remainders. -/
def bimE : κ ≃ Fin ((bimDims G R D z).length - 2) :=
  (Fintype.equivFin κ).trans (finCongr (length_bimDims G R D z).symm)

/-- The letter codes of the bimodule enumeration are those of the standard enumeration. -/
theorem lcode_bimE (l : Bool ⊕ κ) : lcode (bimE G R D z) l = lcode (Fintype.equivFin κ) l := by
  cases l with
  | inl a => rfl
  | inr l => simp [lcode, bimE]

/-- The numbered letter of the code of a letter is the realized letter of the pair data. -/
theorem numW_bimE (l : Bool ⊕ κ) : numW R D z (lcode (bimE G R D z) l) = gl R D l := by
  rw [lcode_bimE, numW, ldec_lcode]; rfl

/-- The letters of the balanced shape: the realized numbered letters. -/
abbrev bimA : ℕ → BimCat F := (G.toWord (numW R D z)).letters

variable {R D z} in
/-- If `z` has zero identity, the `g`-th bimodule of the corner has the `g`-th listed dimension. -/
theorem bim_hcard (hz : 𝟙 z = 0) (g : ℕ) :
    Fintype.card (bimA G R D z g).bim.ι = (bimDims G R D z).getD g 0 := by
  by_cases hg : g < 2 + Fintype.card κ
  · rw [bimDims, List.getD_eq_getElem _ _ (by simpa using hg)]
    simp only [List.getElem_map, List.getElem_range]
    rfl
  · rw [List.getD_eq_default _ _ (by simp [bimDims]; omega)]
    have h : numW R D z g = z := by
      rw [numW, ldec_none _ (by omega)]; rfl
    show Fintype.card (G.obj (numW R D z g)).bim.ι = 0
    rw [h]
    exact card_obj_eq_zero G hz

/-- **The word functor of the balanced shape** of a realized category. -/
def bimΦ : WordFunctor d (BalObj.monoidalDagger (bimA G R D z)) (gl R D) (balW (bimA G R D z) (bimE G R D z)) :=
  wfPrecomp (σ := lcode (bimE G R D z)) (G.toWord (numW R D z)).strictify (numW_bimE G R D z)

variable {R D z} in
/-- The flat matrix of a map between words in the shape's reading. -/
def bimRead (hz : 𝟙 z = 0) {X Y : Word (Bool ⊕ κ)} (f : real (gl R D) X ⟶ real (gl R D) Y) : FM :=
  (balData (bimA G R D z) (bimDims G R D z) (bim_hcard G hz)).flatCat.read ((bimΦ G R D z).map f)

variable {R D z} in
/-- **Sharp data in a realized category give a passing shape over its reference** (Section 43 and
Theorem 45.2): `exists_balShapeData` for the balanced word category
of the realized numbered letters, with the conjugate cups listed first. -/
theorem bim_shapeData (hz : 𝟙 z = 0) (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D)
    (hbs : ∀ i j, Finite (bs.idx i j)) (E : Decompositions κ Bool R D)
    {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} (hc : ConjugateCups C d D r s)
    (hx : s ≫ Z.hb true (D false) = r) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
    (h : AppendChecks (fullSpaces D d) bs (centralPassages R Z) E (listGens (cupsList r s ++ sg)))
    (hH : ∀ i U j V, H (fullSpaces D d) bs i U j V = ⊤)
    (consts Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
    (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok)) :
    ∃ (s : Shape) (Am : ℕ → FM), (∀ k, Boxed (s.rows k) (s.cols k) (Am k)) ∧ s.ActionChecks Am ∧
      (∃ (Mo : Model s Am) (Da : Mo.WData), Da.Matches ∧ Mo.ListedChecksAt Da) ∧
      s.dims = bimDims G R D z ∧ s.kdim = F.k ∧ s.nsym = 2 ∧ s.extra = extra ∧
      (∀ n (hn : n < consts.length), s.litOf n = lit n ∧ Am n = bimRead G hz consts[n].2.2) ∧
      (∀ k, consts.length ≤ k → s.litOf k = none) ∧
      (∀ g ∈ Gs, ∃ c ∈ s.catGens, c.1 = gcodes (bimE G R D z) g.1 ∧
        c.2.1 = gcodes (bimE G R D z) g.2.1 ∧ Am c.2.2 = bimRead G hz g.2.2) ∧
      s.SymShapeOK ∧ s.SymChecks Am :=
  exists_balShapeData (bimDims G R D z) (bimE G R D z) (bimA G R D z) (bim_hcard G hz) (bimΦ G R D z)
    Z bs hbs E _ consts Gs lit extra rfl hc hx h hH

end Functor

/-! ### Pair data in a realized category with simple unit -/

section Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

variable (d) in
/-- **The zero range.** -/
def zeroRangeOf : TargetRanges d :=
  ⟨⟨𝟙_ C, 0, by simp⟩, by
    show d.adjoint (0 : 𝟙_ C ⟶ 𝟙_ C) = 0
    exact map_zero _⟩

/-- The zero range has zero identity. -/
theorem id_zeroRangeOf : 𝟙 (zeroRangeOf d) = 0 := rfl

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **Pair data in a category with simple unit realized in bimodules give passing shapes over the
reference** (Sections 43 and 45). The sharp data of the pair
criterion (`pairSharpDataList`) are read through the realization of the self-adjoint ranges
(`BimFunctor.ranges`) in the balanced word category of the realized letters; for any constant maps
and generators of the whole category of ranges the resulting shape has matrices fitting their
boxes, passing its listed checks in a model for data read from the shape and its action checks.
At a simple unit `o` of a category with split unit this applies to the corner `Corner d o`
realized over the corner of the reference (`cornerFunctor`), as in Section 44 (every
simple-unit corner of `Tc` satisfies Lemma 43.6). -/
theorem pair_shapeData (G : BimFunctor d F) {Λ : Type} {Zl : Λ → C} (U : PairSetup d Zl)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (sums : HasOrthSums d) (Pc : Γ → C)
    (hPD : PairData d Pc (fun p => Zl (lt p))) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (hunit : ScalarSimple (𝟙_ C)) :
    ∃ (D : Bool → TargetRanges d) (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d),
      (∀ p, ∃ (i : κ) (w : incl d (Pc p) ⟶ R i),
        IsUnitary (DaggerKaroubi.monoidalDagger d) w) ∧
      ∀ (consts Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
        (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok)),
        ∃ (s : Shape) (Am : ℕ → FM), (∀ k, Boxed (s.rows k) (s.cols k) (Am k)) ∧ s.ActionChecks Am ∧
          (∃ (Mo : Model s Am) (Da : Mo.WData), Da.Matches ∧ Mo.ListedChecksAt Da) ∧
          s.dims = bimDims G.ranges R D (zeroRangeOf d) ∧ s.kdim = F.k ∧ s.nsym = 2 ∧
          s.extra = extra ∧
          (∀ n (hn : n < consts.length), s.litOf n = lit n ∧
            Am n = bimRead G.ranges id_zeroRangeOf consts[n].2.2) ∧
          (∀ k, consts.length ≤ k → s.litOf k = none) ∧
          (∀ g ∈ Gs, ∃ c ∈ s.catGens,
            c.1 = gcodes (bimE G.ranges R D (zeroRangeOf d)) g.1 ∧
            c.2.1 = gcodes (bimE G.ranges R D (zeroRangeOf d)) g.2.1 ∧
            Am c.2.2 = bimRead G.ranges id_zeroRangeOf g.2.2) ∧
          s.SymShapeOK ∧ s.SymChecks Am := by
  obtain ⟨D, Z, r, s, κ, hκ, R, E, hc, hx, -, hP, h⟩ := pairSharpDataCups U lt sums Pc hPD selfDual hunit
  obtain ⟨p, hp⟩ := exists_pow_bound_bim G.ranges D (range_unit_scalarSimple d hunit).scalar
  obtain ⟨bs, sg, hbs, hA, hH⟩ := h p hp
  exact ⟨D, κ, hκ, R, hP, fun consts Gs lit extra =>
    bim_shapeData G.ranges id_zeroRangeOf Z bs hbs E hc hx sg hA hH consts Gs lit extra⟩

end Pair

end SymPlGH.Decision.Compile.Bal

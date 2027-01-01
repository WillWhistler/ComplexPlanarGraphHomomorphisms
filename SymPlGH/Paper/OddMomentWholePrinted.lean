module

public import SymPlGH.Paper.OddMomentWholeCut
public import SymPlGH.Paper.OddMomentWholeColumns
public import SymPlGH.Paper.OddMomentWholeEx
public import SymPlGH.Paper.OddMomentWholeWires
public import SymPlGH.Paper.OddMomentSquaresCorners

/-!
# Lemma 43.6, squares reduce, as printed, for the whole family

The family is the orthogonal sum of its corners at the central unit components (`exists_centralComponents`); every
range of the family is a range of the symmetric ranges of their sum, which is `1`. Over the whole family:

* (a) the wires `Z` and their duals with balanced cups (`wholeSetup`) have their even and odd parts, summed over the
  components (`wholeSigned`); the duals are glued from the balanced pairs of the corners; the wire
  `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` (`wholeEx_total`) and its dual (`wholeEx`) are exchangeable wires with the summed passages of
  the wires `Z` and their duals (`wholeExLetters`) and cups (`wholeExPair`), and finitely many further tensors give
  all maps of the family between their strings;
* (b) every wire is the range of a projection on a finite sum of standard strings, with the remainders `P_S (Y⁻)^ε`
  (`remSigned`, `exists_isometryList_wire`);
* (c) with these remainders, the passages, comparisons into at most `2^n` standard strings of at most `n + 2`
  wires `Ex` (`exists_decompositions_signed`) and listed maps, the memberships (H1) to (H3) hold and the spaces
  `ctx` consist of all maps between standard strings.

The conclusions over a signed alphabet are `SquaresReduceSigned` (`squares_reduce_signed`), and the lemma as printed
is `lemma_43_6_printed`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.IdempotentCompletion

universe u v

/-! ### The conclusions over a signed alphabet -/

section Signed

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]

/-- **The conclusions of Lemma 43.6** over a signed alphabet `Sa` (the letters `Z` and their duals with their even
and odd parts, `Ex = Sa.D`, the odd wire `Y⁻ = Sa.L`), the wire `Ex` and its dual `Ex` with passages `ZE` and cups
`r`, `s`, and the generating wires `P`:

* (a) each letter is the sum of its even and its odd part; `Ex` and its dual are exchangeable wires, and finitely
  many maps are further tensors with which the diagrams span all maps between strings of `Ex`;
* (b) every wire `P` is a remainder up to a unitary map, and every string of the wires `P` is the range of a
  projection on a finite sum of standard strings with the remainders `P_S (Y⁻)^ε`;
* (c) the comparisons are isometries into at most `2^n` standard strings of at most `n + 2` wires `Ex`, and with
  listed maps the memberships (H1) to (H3) hold and the spaces `ctx` consist of all maps between standard
  strings. -/
def SquaresReduceSigned (dd : MonoidalDagger K) {Ι : Type} (Sa : SignedAlphabet dd Ι) (Ex : Bool → K)
    (ZE : CentralLetters Ex dd) (r : 𝟙_ K ⟶ Ex false ⊗ Ex true) (s : 𝟙_ K ⟶ Ex true ⊗ Ex false)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (P : Γ → K) : Prop :=
  -- (a)
  (∀ i, dd.adjoint (Sa.posInc i) ≫ Sa.posInc i + dd.adjoint (Sa.negInc i) ≫ Sa.negInc i = 𝟙 (Sa.z i)) ∧
  Sa.D = Ex true ∧
  ConjugateCups K dd Ex r s ∧ s ≫ ZE.hb true (Ex false) = r ∧
  (∃ (ι : Type) (_ : Finite ι) (gs : ι → Σ X Y : Word Bool, real Ex X ⟶ real Ex Y),
    ∀ (V W : Word Bool) (f : real Ex V ⟶ real Ex W),
      f ∈ Submodule.span ℂ (Set.range (evalW ZE r s (finGenMap gs) : Diagram (Std (finGen gs)) V W → _))) ∧
  ∃ E : Decompositions (Finset Γ × Bool) Bool (remSigned Sa P) Ex,
    E.Isometric dd ∧
    -- (b)
    (∀ p, ∃ (i : Finset Γ × Bool) (w : P p ⟶ remSigned Sa P i), IsUnitary dd w) ∧
    (∀ w : List Γ, ∃ bl : List (Block (remSigned Sa P) Ex (listObj P w)), IsIsometryList dd bl) ∧
    -- (c)
    (∀ i l, (E.blocks i l).length ≤ 2 ^ Fintype.card Γ) ∧
    (∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ Fintype.card Γ + 2) ∧
    ∃ (bs : RemainderMaps (Finset Γ × Bool) Bool (remSigned Sa P) Ex) (ι : Type) (_ : Finite ι)
      (gs : ι → Σ X Y : Word Bool, real Ex X ⟶ real Ex Y),
      (∀ i j, Finite (bs.idx i j)) ∧
      AppendChecks (fullSpaces Ex dd) bs (centralPassages (remSigned Sa P) ZE) E
        (fun U' V => Set.range fun x : Std (finGen gs) U' V => evalW ZE r s (finGenMap gs) (.gen x)) ∧
      ∀ i U' j V, H (fullSpaces Ex dd) bs i U' j V = ⊤

/-- The conjugate pairs of the strings of the generating wires, the nested ones. -/
def listPairK {dd : MonoidalDagger K} {Γ : Type} {P : Γ → K} (Q : ∀ p, ConjugatePair dd (P p)) :
    ∀ w : List Γ, ConjugatePair dd (listObj P w)
  | [] => ConjugatePair.ofExactPairing (X := 𝟙_ K) (𝟙_ K)
  | p :: w => (Q p).tensorPair (listPairK Q w)

/-- The conjugate pairs of the powers of the odd wire. -/
def bufPairK {dd : MonoidalDagger K} {Ι : Type} (Sa : SignedAlphabet dd Ι) (QL : ConjugatePair dd Sa.L) :
    ∀ b, ConjugatePair dd (Sa.bufPow b)
  | false => ConjugatePair.ofExactPairing (X := 𝟙_ K) (𝟙_ K)
  | true => QL

/-- **The conjugate pairs of the remainders.** -/
def remPairK {dd : MonoidalDagger K} {Ι : Type} (Sa : SignedAlphabet dd Ι) (QL : ConjugatePair dd Sa.L)
    {Γ : Type} [LinearOrder Γ] {P : Γ → K} (Q : ∀ p, ConjugatePair dd (P p)) :
    ∀ i : Option (Finset Γ × Bool), ConjugatePair dd (rem (remSigned Sa P) i)
  | none => ConjugatePair.ofExactPairing (X := 𝟙_ K) (𝟙_ K)
  | some x => (listPairK Q (x.1.sort (· ≤ ·))).tensorPair (bufPairK Sa QL x.2)

/-- **Lemma 43.6 over a signed alphabet**: in a family closed under composition, juxtaposition, adjoints, linear
combinations and the ranges of its projections (`rows`, `fin`), for a signed alphabet `Sa` whose wire `Ex = Sa.D`
and its dual are exchanged-cup central letters (`hc`, `hx`) with geometric growth of their vectors (`hp`), with exact pairings (`e₁`, `e₂`), whose odd
wire has a conjugate pair (`QL`), and generating wires `P` with conjugate pairs (`Q`) and pair data with the letters
`e p` (`hPD`), the conclusions of Lemma 43.6 hold. -/
theorem squares_reduce_signed (dd : MonoidalDagger K) (rows : ∀ X : K, dd.toComplexDagger.RowState X)
    (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) {Ι : Type} (Sa : SignedAlphabet dd Ι) (Ex : Bool → K)
    (hD : Ex true = Sa.D) (ZE : CentralLetters Ex dd) (r : 𝟙_ K ⟶ Ex false ⊗ Ex true)
    (s : 𝟙_ K ⟶ Ex true ⊗ Ex false) (hc : ConjugateCups K dd Ex r s) (hx : s ≫ ZE.hb true (Ex false) = r)
    (e₁ : ExactPairing (Ex false) (Ex true)) (e₂ : ExactPairing (Ex true) (Ex false)) {p : ℕ}
    (hp : ∀ w : Word Bool, 0 < wlen w → Module.finrank ℂ (𝟙_ K ⟶ real Ex w) ≤ p ^ wlen w)
    (QL : ConjugatePair dd Sa.L) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (P : Γ → K)
    (Q : ∀ p, ConjugatePair dd (P p)) (e : Γ → Ι) (hPD : PairData dd P (fun p => Sa.z (e p))) :
    SquaresReduceSigned dd Sa Ex ZE r s P := by
  obtain ⟨J, -⟩ := SymPlGH.Decision.Bounded.exists_jointRead ZE rows fin hc hx hp
  have hgen := exists_symGenerators_joint fixedTensorsStatement J
  obtain ⟨E, hE, hw, hn⟩ := exists_decompositions_signed dd Sa Ex hD ZE P e hPD
  let pW : ∀ V : Word Bool, ExactPairing (real Ex (dualD V)) (real Ex V) :=
    wordPairs Ex e₁ e₂
  obtain ⟨bs, ι, hι, gs, hfin, hA, hH⟩ :=
    exists_sharpData_of_gens rows fin ZE hgen (fun i => (remPairK Sa QL Q i).dual)
      (fun i => (remPairK Sa QL Q i).dualPair.exactPairing) dualD pW E hE
  have hP : ∀ q, ∃ (i : Finset Γ × Bool) (w : P q ⟶ remSigned Sa P i), IsUnitary dd w :=
    fun q => ⟨({q}, false),
      (ρ_ _).inv ≫ eqToHom (congrArg (listObj P) (Finset.sort_singleton _ q).symm) ≫ (ρ_ _).inv,
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_rightUnitor_inv _)
        (LetterPassages.isUnitary_comp (isUnitary_eqToHom _) (LetterPassages.isUnitary_rightUnitor_inv _))⟩
  choose k u hu using hP
  refine ⟨fun i => Sa.split i, hD.symm, hc, hx, hgen, E, hE, fun q => ⟨k q, u q, hu q⟩,
    fun w => exists_isometryList_string _ (centralPassages (remSigned Sa P) ZE) E hA.unitary hE _ k u
      (fun q => (hu q).1) w, hn, hw, bs, ι, hι, gs, hfin, hA, hH⟩

end Signed

/-! ### The whole family -/

section Whole

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal
attribute [local instance] IdempotentCompletion.symmetric

/-- The maps from the unit of the symmetric ranges are at most as many as the size of the underlying object. -/
theorem finrank_sym_le (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B)) (sz : C → ℕ)
    (hhom : ∀ X : C, Module.finrank ℂ (𝟙_ C ⟶ X) ≤ sz X) (e : 𝟙_ C ⟶ 𝟙_ C) (X : SymRanges d e) :
    Module.finrank ℂ (𝟙_ (SymRanges d e) ⟶ X) ≤ sz X.obj.obj.X := by
  let φ : (𝟙_ (SymRanges d e) ⟶ X) →ₗ[ℂ] (𝟙_ C ⟶ X.obj.obj.X) :=
    { toFun := fun f => f.hom.hom.f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun f g h =>
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ h))
  have := fin (𝟙_ C) X.obj.obj.X
  exact (LinearMap.finrank_le_finrank_of_injective hφ).trans (hhom _)

/-- **Lemma 43.6, squares reduce, as printed.** Let a family of maps between strings be closed under composition,
juxtaposition, adjoints, linear combinations and the ranges of its projections (`rows`, `fin`, `ranges`, `sums`),
and let it be generated, as to its wires, by finitely many wires `P` (`Pc`, `hgen`), each dual to itself by cups of
the family that satisfy the two zigzag identities (`selfDual`), any two of which can be reordered by a unitary map.
For each `P` let there be a wire `Z_P` (`Zl (lt P)`) that every wire passes by unitary maps with which all maps of the
family commute, two of the wires `Z` passing each other twice trivially (`Z`), and an isometry `P P → Z_P P`
(`hPD`); the wires have sizes bounding their vectors (`sz`, the dimension). Let `Y` be the sum of the wires `Z_P`
and their duals, with balanced cups.

* On each central unit component `c` of the scalars, where every central scalar is a number, the clauses (a) to (c)
  hold in the corner of `c` (Lemma 43.6 on the components, `lemma_43_6`); there `Y` has signed coordinates on each
  minimal projection of the scalars.
* For the whole family: the unit is the orthogonal sum of finitely many central unit components `o_κ`, every range
  of the family is a range of the symmetric ranges of their sum, and with the corners `U κ` of the `o_κ` (the wires
  `Z_P` cut by `o_κ` and their duals with balanced cups, `wholeSetup`), the signed alphabet `Sa` of their sum
  (`wholeSigned`), the wire `Ex` of the sum and its dual (`wholeEx`) with the summed passages of the wires `Z` and
  their duals (`wholeExLetters`) and the summed cups (`wholeExPair`):
  - each `Z_P` is the letter `Sa.z (inl P)` up to a unitary map `w`, and `Sa.z (inr P)` is its dual: `Z_P` has
    balanced cups `Q` and `Sa.z (inl P)` balanced cups `Q'` with dual `Sa.z (inr P)`, carried into each other by
    `w` and a unitary map `w'` of the duals;
  - the even part `Sa.pos i` and the odd part `Sa.neg i` of each letter are the sums of the ranges of the projections
    `plus` (parity `0`) and `parity` (`plus` zero) of the corners, and `Y⁻ = Sa.L` is the sum of the odd wires of
    the corners;
  - `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻`: an isometry of the unit and the inclusions of the even parts and of the products of two odd
    parts into `Ex`, whose ranges sum to `1`;
  - (b) every wire of the family is the range of a projection on a finite sum of standard strings with the
    remainders `P_S (Y⁻)^ε`;
  - (a), (b) and (c) hold for the whole family with the generating wires `P` (`SquaresReduceSigned`): `Ex` and its
    dual are exchangeable wires with finitely many further tensors giving all maps between their strings; every
    string of the wires `P` is the range of a projection on a finite sum of standard strings; and with the passages
    of the wires `Z` and their duals, the comparisons into at most `2^n` standard strings of at most `n + 2` wires
    `Ex` and listed maps, the memberships (H1) to (H3) hold and the spaces `ctx` consist of all maps between
    standard strings. -/
theorem lemma_43_6_printed (rows : ∀ A : C, d.toComplexDagger.RowState A)
    (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B)) (ranges : HasProjectionRanges d.toComplexDagger)
    (sums : HasOrthSums d) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C)
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) (hgen : GeneratedByWires d Pc) {Λ : Type} {Zl : Λ → C}
    (Z : CentralLetters Zl d) (lt : Γ → Λ) (hPD : PairData d Pc (fun p => Zl (lt p))) (sz : C → ℕ)
    (hszt : ∀ X Y : C, sz (X ⊗ Y) ≤ sz X * sz Y) (hhom : ∀ X : C, Module.finrank ℂ (𝟙_ C ⟶ X) ≤ sz X) :
    (∀ (c : 𝟙_ C ⟶ 𝟙_ C) [Fact (UnitProj d c)] (hc : CentralUnit d c),
      ∃ S : StandardPairs (Corner.dagger (d := d) (o := c)),
        SquaresReducePrinted
          (genSetup (Corner.rowState rows) (Corner.finiteDimensional fin) (corner_unit_ne hc.ne_zero)
            (fun f hf => hc.corner_scalar f hf)
            (centralWithDuals (cmpLetters c (rangeLetters d Z)) S)
            (withDualsDuals (cmpLetters c (rangeLetters d Z)) S))
          (Sum.map lt lt) (corner_has_orth_sums sums) (fun p => cmp c (incl d (Pc p))) Sum.inl) ∧
    ∃ (n : ℕ) (o : Fin n → (𝟙_ C ⟶ 𝟙_ C)) (ho : ∀ κ, CentralUnit d (o κ)),
      (∀ κ κ', κ ≠ κ' → o κ ≫ o κ' = 0) ∧ ∑ κ, o κ = 𝟙 (𝟙_ C) ∧
      letI : ∀ κ, Fact (UnitProj d (o κ)) := fun κ => ⟨(ho κ).proj⟩
      ∃ (hsep : CornerSep o) (hall : ∀ X : TargetRanges d, SymRange d (oSum o) X),
        let U := fun κ => wholeSetup rows fin ranges sums Pc selfDual hgen Z (ho κ)
        let Sa := wholeSigned hsep sums U (Sum.map lt lt)
        -- (a): the letters `Z_P` and their duals with balanced cups
        (∀ p, ∃ (w : liftS (incl d (Zl (lt p))) (hall _) ⟶ Sa.z (.inl p))
            (Q : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (liftS (incl d (Zl (lt p))) (hall _)))
            (Q' : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (Sa.z (.inl p)))
            (w' : Q.dual ⟶ Q'.dual),
          IsUnitary (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) w ∧
          IsUnitary (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) w' ∧ Q'.dual = Sa.z (.inr p) ∧
          Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger d (oSum o))))
            (symRowState rows (𝟙_ (SymRanges d (oSum o))))) Q ∧
          Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger d (oSum o))))
            (symRowState rows (𝟙_ (SymRanges d (oSum o))))) Q' ∧
          Q.s ≫ (w ⊗ₘ w') = Q'.s ∧ Q.r ≫ (w' ⊗ₘ w) = Q'.r) ∧
        -- (a): the even and the odd parts, and the odd wire `Y⁻`
        (∀ i, Sa.pos i = wObj hsep sums (fun κ => realizeObj (U κ).Z ((U κ).posObj (Sum.map lt lt i))) ∧
          Sa.neg i = wObj hsep sums (fun κ => realizeObj (U κ).Z ((U κ).negObj (Sum.map lt lt i))) ∧
          ∀ κ, (letI := (U κ).rigid
            (U κ).setting.parity ((U κ).posObj (Sum.map lt lt i)) = 0 ∧
              (U κ).setting.plus ((U κ).negObj (Sum.map lt lt i)) = 0)) ∧
        Sa.L = wObj hsep sums (fun κ => (U κ).Lobj (Sum.map lt lt) (corner_has_orth_sums sums)) ∧
        -- (a): `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻`
        (∃ u : 𝟙_ (TargetRanges (symDagger d (oSum o))) ⟶ Sa.D,
          u ≫ (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint u = 𝟙 _ ∧
          (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint u ≫ u +
            ∑ i, (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint (Sa.posD i) ≫ Sa.posD i +
            ∑ i, ∑ j, (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint (Sa.nnD i j) ≫ Sa.nnD i j =
              𝟙 _) ∧
        -- (b): every wire
        (∀ X : TargetRanges (symDagger d (oSum o)),
          ∃ bl : List (Block (remSigned Sa fun p => liftS (incl d (Pc p)) (hall _)) (wholeEx hsep sums U (Sum.map lt lt)) X),
            IsIsometryList (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) bl) ∧
        -- (a) to (c) with the passages of the wires `Z` and their duals
        SquaresReduceSigned (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) Sa (wholeEx hsep sums U (Sum.map lt lt))
          (wholeExLetters hsep sums U (Sum.map lt lt)) (wholeExPair hsep sums U (Sum.map lt lt)).r
          (wholeExPair hsep sums U (Sum.map lt lt)).s
          (fun p => liftS (incl d (Pc p)) (hall _)) := by
  refine ⟨fun c _ hc => lemma_43_6 rows fin ranges sums hc Pc selfDual hgen Z lt hPD sz hszt hhom, ?_⟩
  obtain ⟨n, o, ho, horth, hsum⟩ := exists_centralComponents rows fin
  have : ∀ κ, Fact (UnitProj d (o κ)) := fun κ => ⟨(ho κ).proj⟩
  have hsep : CornerSep o := centralComponents_sep ho horth
  have hsum' : oSum o = 𝟙 (𝟙_ C) := hsum
  have : Fact (UnitProj d (oSum o)) := ⟨by rw [hsum']; exact ⟨Category.id_comp _, d.adjoint_id _⟩⟩
  have hcen : ∀ κ (X : TargetRanges d), SymRange d (o κ) X := fun κ X => by
    apply DaggerKaroubi.underlying_injective
    change (lact (unitK d (o κ)) X).hom.f = (ract (unitK d (o κ)) X).hom.f
    rw [lact_unitK_f, ract_unitK_f]
    exact congrArg (· ≫ X.obj.p) ((ho κ).central X.obj.X)
  have hall : ∀ X : TargetRanges d, SymRange d (oSum o) X := fun X => by
    apply DaggerKaroubi.underlying_injective
    change (lact (unitK d (oSum o)) X).hom.f = (ract (unitK d (oSum o)) X).hom.f
    rw [lact_unitK_f, ract_unitK_f, hsum']
    simp only [lact, ract, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.inv_hom_id]
  -- the corners, with the balanced cups of their wires
  have : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B) := fin
  let S : ∀ κ, StandardPairs (Corner.dagger (d := d) (o := o κ)) := fun κ =>
    wholeStd rows fin ranges sums Pc selfDual hgen (o κ)
  let U := fun κ => wholeSetup rows fin ranges sums Pc selfDual hgen Z (ho κ)
  let Sa := wholeSigned hsep sums U (Sum.map lt lt)
  let PE := wholeExPair hsep sums U (Sum.map lt lt)
  -- the family in the symmetric ranges of the sum
  let rowsK : ∀ X : TargetRanges (symDagger d (oSum o)),
      (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).toComplexDagger.RowState X :=
    fun X => rangeRowState X (symRowState rows X.obj.X)
  have finK := range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin)
  obtain ⟨p, hp⟩ := exists_pow_bound_pos_of_size (C := SymRanges d (oSum o)) (d := symDagger d (oSum o))
    (fun X => sz X.obj.obj.X) (fun X Y => hszt _ _) (finrank_sym_le fin sz hhom _) (sym_finiteDimensional fin)
    (wholeEx hsep sums U (Sum.map lt lt))
  let QL : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) Sa.L :=
    ConjugatePair.directSum
      (fun j => flatSPair hsep (cornerEnum (Fin n) j)
        ((U (cornerEnum (Fin n) j)).Lpair (Sum.map lt lt) (corner_has_orth_sums sums) true))
      (wDec hsep sums fun κ => (U κ).Lobj (Sum.map lt lt) (corner_has_orth_sums sums))
      (wDec hsep sums fun κ => ((U κ).Lpair (Sum.map lt lt) (corner_has_orth_sums sums) true).dual)
  let Q : ∀ q, ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (liftS (incl d (Pc q)) (hall _)) :=
    fun q =>
      letI := selfDual q
      inclPair (symPair (inclPair (ConjugatePair.ofExactPairing (d := d) (X := Pc q) (Pc q))) (hall _) (hall _))
  let v : ∀ q, liftS (incl d (Zl (lt q))) (hall _) ⟶ Sa.z (.inl q) := fun q =>
    bdMap (cutDecomp hsep hcen hsum' (incl d (Zl (lt q))) (hall _))
      (wDec hsep sums fun κ => (U κ).zObj (Sum.map lt lt) (.inl q)) fun j => 𝟙 _
  have hv : ∀ q, IsUnitary (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (v q) := fun q =>
    bdMap_id_unitary _ _
  have hPD' := pairData_congrZ (lift_pair_data (d := symDagger d (oSum o))
    (pairData_sym (e := oSum o) (lift_pair_data hPD) (fun _ => hall _) (fun _ => hall _))) v hv
  -- the duals of the wires `Z`: the balanced pairs of the corners, flattened and summed
  have := finK
  have hid : ∀ Y : TargetRanges (symDagger d (oSum o)),
      IsUnitary (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (𝟙 Y) := fun Y =>
    ⟨by rw [(DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint_id, Category.comp_id],
      by rw [(DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint_id, Category.comp_id]⟩
  let Pj : ∀ q (j : Fin (Fintype.card (Fin n))), ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
      (flatS o hsep (cornerEnum (Fin n) j) (incl (Corner.dagger (d := d) (o := o (cornerEnum (Fin n) j)))
        (cmp (o (cornerEnum (Fin n) j)) (incl d (Zl (lt q)))))) := fun q j =>
    flatSPair hsep (cornerEnum (Fin n) j)
      (inclPair (stdPair (Zl := fun a => cmp (o (cornerEnum (Fin n) j)) (rangeLetter d (Zl a)))
        (S (cornerEnum (Fin n) j)) (lt q)))
  have hPj : ∀ q j, Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger d (oSum o))))
      (symRowState rows (𝟙_ (SymRanges d (oSum o))))) (Pj q j) := fun q j =>
    sphericalAt_flatSPair rows hsep _ _ (sphericalAt_inclPair _ _
      (stdPair_std (Zl := fun a => cmp (o (cornerEnum (Fin n) j)) (rangeLetter d (Zl a)))
        (S (cornerEnum (Fin n) j)) (lt q)))
  let Db : ∀ q, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (Sa.z (.inr q)) _
      (fun j => (Pj q j).dual) := fun q =>
    wDec hsep sums fun κ => (U κ).zObj (Sum.map lt lt) (.inr q)
  have hvw : ∀ q, ∃ (w : liftS (incl d (Zl (lt q))) (hall _) ⟶ Sa.z (.inl q))
      (Q : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (liftS (incl d (Zl (lt q))) (hall _)))
      (Q' : ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (Sa.z (.inl q)))
      (w' : Q.dual ⟶ Q'.dual),
      IsUnitary (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) w ∧
      IsUnitary (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) w' ∧ Q'.dual = Sa.z (.inr q) ∧
      Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger d (oSum o))))
        (symRowState rows (𝟙_ (SymRanges d (oSum o))))) Q ∧
      Sph.SphericalAt (rangeRowState (𝟙_ (TargetRanges (symDagger d (oSum o))))
        (symRowState rows (𝟙_ (SymRanges d (oSum o))))) Q' ∧
      Q.s ≫ (w ⊗ₘ w') = Q'.s ∧ Q.r ≫ (w' ⊗ₘ w) = Q'.r := fun q =>
    ⟨v q, ConjugatePair.directSum (Pj q) (cutDecomp hsep hcen hsum' (incl d (Zl (lt q))) (hall _)) (Db q),
      ConjugatePair.directSum (Pj q) (wDec hsep sums fun κ => (U κ).zObj (Sum.map lt lt) (.inl q)) (Db q),
      𝟙 _, hv q,
      hid (Sa.z (.inr q)),
      rfl, Sph.sphericalAt_directSum _ _ _ _ (hPj q), Sph.sphericalAt_directSum _ _ _ _ (hPj q),
      directSum_s_bdMap _ _ _ _, directSum_r_bdMap _ _ _ _⟩
  have key : SquaresReduceSigned (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) Sa
      (wholeEx hsep sums U (Sum.map lt lt)) (wholeExLetters hsep sums U (Sum.map lt lt)) PE.r PE.s
      (fun q => liftS (incl d (Pc q)) (hall _)) :=
    squares_reduce_signed _ rowsK finK Sa _ (wholeSigned_D hsep sums U (Sum.map lt lt)).symm _ PE.r PE.s
      (wholeEx_conjugateCups hsep sums U (Sum.map lt lt)) (wholeEx_exchanged hsep sums U (Sum.map lt lt))
      PE.dualPair.exactPairing PE.exactPairing hp QL _ Q Sum.inl hPD'
  have hk := key
  obtain ⟨-, -, -, -, -, -, -, -, hstr, -⟩ := hk
  refine ⟨n, o, ho, horth, hsum, hsep, hall, ?_⟩
  intro U' Sa'
  exact ⟨hvw, fun i => ⟨rfl, rfl, fun κ => ⟨(U κ).parity_posObj _, (U κ).plus_negObj _⟩⟩, rfl,
    wholeEx_total hsep sums U (Sum.map lt lt) hsum', exists_isometryList_wire hall hgen hstr, key⟩

end Whole

end SymPlGH.Paper.OddMoment

module

public import SymPlGH.Paper.OddMomentSquaresRemainders
public import SymPlGH.Paper.OddMomentSquaresWire

/-!
# Lemma 43.6, squares reduce, as printed

In a setting of central wires `U` with orthogonal sums, for generating wires `P` (`Pc`) with isometries
`P P → Z_P P`, and the letters `lt : Ι → Λ` of the sum `Y` of the wires `Z_P` and their duals (`e p` the letter of
`Z_P`):

* (a) each letter is the sum of its even and its odd part; the wire `Ex = 1 ⊕ Y⁺ ⊕ Y⁻ Y⁻` and its dual are
  exchangeable wires (conjugate cups exchanged by the exchange), and finitely many maps of the family are further
  tensors for which every space `E(U, U')` is the space of all maps of the family from `U` to `U'`;
* (b) every string of generating wires is the range of a projection on a finite sum of standard strings, whose
  remainders are the products of subsets of the wires `P` in a fixed order, each followed or not by the wire `Y⁻`
  (`remObjSq`);
* (c) with these remainders, the passages of the wires `Z`, comparisons that are isometries into at most `2^n`
  standard strings of at most `n + 2` exchangeable wires each (`n` the number of generating wires), and listed maps,
  the memberships (H1) to (H3) hold and the spaces `ctx` consist of all maps of the family between standard strings.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The conclusions of Lemma 43.6 as printed**, for the setting `U`, the letters `lt` of the wires `Z_P` and
their duals, the generating wires `Pc` and the letter `e p` of `Z_P`. -/
def SquaresReducePrinted {Λ : Type} {Zl : Λ → C} (U : PairSetup d Zl) {Ι : Type} [Fintype Ι] (lt : Ι → Λ)
    (sums : HasOrthSums d) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C) (e : Γ → Ι) : Prop :=
  -- (a)
  (∀ i, letI := U.rigid
    U.setting.plus (U.letterObj (lt i)) + U.setting.parity (U.letterObj (lt i)) = 𝟙 _ ∧
      U.setting.plus (U.letterObj (lt i)) ≫ U.setting.parity (U.letterObj (lt i)) = 0) ∧
  ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) (U.letterEx lt sums)
    (U.letterExPair lt sums).r (U.letterExPair lt sums).s ∧
  (U.letterExPair lt sums).s ≫ (U.pairLettersEx lt sums).hb true (U.letterEx lt sums false) =
    (U.letterExPair lt sums).r ∧
  (∃ (ι : Type) (_ : Finite ι) (gs : ι → Σ X Y : Word Bool,
      real (U.letterEx lt sums) X ⟶ real (U.letterEx lt sums) Y),
    ∀ (V W : Word Bool) (f : real (U.letterEx lt sums) V ⟶ real (U.letterEx lt sums) W),
      f ∈ Submodule.span ℂ (Set.range (evalW (U.pairLettersEx lt sums) (U.letterExPair lt sums).r
        (U.letterExPair lt sums).s (finGenMap gs) : Diagram (Std (finGen gs)) V W → _))) ∧
  ∃ E : Decompositions (Finset Γ × Bool) Bool (U.remObjSq lt sums Pc) (U.letterEx lt sums),
    E.Isometric (DaggerKaroubi.monoidalDagger d) ∧
    -- (b)
    (∀ p, ∃ (i : Finset Γ × Bool) (w : incl d (Pc p) ⟶ U.remObjSq lt sums Pc i),
      IsUnitary (DaggerKaroubi.monoidalDagger d) w) ∧
    (∀ w : List Γ, ∃ bl : List (Block (U.remObjSq lt sums Pc) (U.letterEx lt sums)
        (listObj (fun p => incl d (Pc p)) w)),
      IsIsometryList (DaggerKaroubi.monoidalDagger d) bl) ∧
    -- (c)
    (∀ i l, (E.blocks i l).length ≤ 2 ^ Fintype.card Γ) ∧
    (∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ Fintype.card Γ + 2) ∧
    ∃ (bs : RemainderMaps (Finset Γ × Bool) Bool (U.remObjSq lt sums Pc) (U.letterEx lt sums)) (ι : Type)
      (_ : Finite ι) (gs : ι → Σ X Y : Word Bool, real (U.letterEx lt sums) X ⟶ real (U.letterEx lt sums) Y),
      (∀ i j, Finite (bs.idx i j)) ∧
      AppendChecks (fullSpaces (U.letterEx lt sums) (DaggerKaroubi.monoidalDagger d)) bs
        (centralPassages (U.remObjSq lt sums Pc) (U.pairLettersEx lt sums)) E
        (fun U' V => Set.range fun x : Std (finGen gs) U' V =>
          evalW (U.pairLettersEx lt sums) (U.letterExPair lt sums).r (U.letterExPair lt sums).s (finGenMap gs)
            (.gen x)) ∧
      ∀ i U' j V, H (fullSpaces (U.letterEx lt sums) (DaggerKaroubi.monoidalDagger d)) bs i U' j V = ⊤

/-- **Lemma 43.6, squares reduce, as printed**, in a setting of central wires `U` with orthogonal sums `sums`, whose
scalars may have several minimal projections, and a size of the objects bounding their vectors and
submultiplicative. The generating wires `P` are dual to themselves, any two reordered by a unitary map, with
isometries `P P → Z_P P` (`hPD`). -/
theorem squares_reduce_printed_of_setting {Λ : Type} {Zl : Λ → C} (U : PairSetup d Zl) {Ι : Type} [Fintype Ι]
    (lt : Ι → Λ) (sums : HasOrthSums d) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C) (e : Γ → Ι)
    (hPD : PairData d Pc (fun p => Zl (lt (e p)))) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (sz : C → ℕ)
    (hszt : ∀ X Y : C, sz (X ⊗ Y) ≤ sz X * sz Y) (hhom : ∀ X : C, Module.finrank ℂ (𝟙_ C ⟶ X) ≤ sz X) :
    SquaresReducePrinted U lt sums Pc e := by
  obtain ⟨hc, hx, hgen⟩ := letterEx_allMaps U lt sums sz hszt hhom
  obtain ⟨E, hE, hw, hn⟩ := U.exists_decompositionsSq lt sums Pc e hPD
  have hP : ∀ p, ∃ (i : Finset Γ × Bool) (w : incl d (Pc p) ⟶ U.remObjSq lt sums Pc i),
      IsUnitary (DaggerKaroubi.monoidalDagger d) w :=
    fun p => ⟨({p}, false),
      (ρ_ _).inv ≫ eqToHom (congrArg (listObj (fun p => incl d (Pc p))) (Finset.sort_singleton _ p).symm) ≫
        (ρ_ _).inv,
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_rightUnitor_inv _)
        (LetterPassages.isUnitary_comp (isUnitary_eqToHom _) (LetterPassages.isUnitary_rightUnitor_inv _))⟩
  have rows : ∀ X : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState X :=
    fun X => rangeRowState X (U.rows X.obj.X)
  have fin := range_finiteDimensional d.toComplexDagger U.fin
  obtain ⟨bs, ι, hι, gs, hfin, hA, hH⟩ :=
    exists_sharpData_of_gens rows fin (U.pairLettersEx lt sums) hgen (U.dualRemSq lt sums Pc selfDual)
      (U.pairRemSq lt sums Pc selfDual) dualD (U.pairDEx lt sums) E hE
  choose k u hu using hP
  exact ⟨fun i => letter_even_odd U (lt i), hc, hx, hgen, E, hE, fun q => ⟨k q, u q, hu q⟩,
    fun w => exists_isometryList_string _ (centralPassages (U.remObjSq lt sums Pc) (U.pairLettersEx lt sums)) E
      hA.unitary hE _ k u (fun q => (hu q).1) w,
    hn, hw, bs, ι, hι, gs, hfin, hA, hH⟩

end SymPlGH.Paper.OddMoment

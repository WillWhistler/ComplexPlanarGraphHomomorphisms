module

public import SymPlGH.Evaluation.Odd.Record.NativeStates
public import SymPlGH.Evaluation.Odd.Detectors.NativeLifts
public import SymPlGH.Decision.Compile.Bal.OddCol.NativeCorner

/-!
# The palette and the corner of native states on the words of the wires over the native span (Section 15)

Section 44 (every vector of the row spaces is in the span of native diagrams at the given
boundary, since `A` there is ambient and each column is a restricted actual map up to scale evaluated at the
unit of its line; the ambient arrows are the spans of the native diagrams).

For a family of native states of the realized words of a chain datum `D`, carried along by the realizations of the
actual maps of `D` and containing the columns of a table `Tl` on `D`, read on the native span of the actual class and
on the words of the wires of lifts over the native chain datum:

* `wire_native_palette`: **the columns of the table on the words of the wires are native states** (the field `palette`
  of the odd realization);
* `wire_native_corner`: **the realized natural maps between images of carrier words carry the native states along**
  (the field `corner` of the odd realization).

Both are stated at the data of the table of `D` and of the lifts, so that every instance reads them at the same terms
as the inputs of the odd columns.

* `native_projRule`: **the projection rule of Lemma 15.16 for the native lifts**, from the
projection rule for the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile.Bal (OddDetectorData)
open SymPlGH.Decision.Compile.Bal.OddCol (native_corner)
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {G : BimFunctor d F}
  {Pk : Type} {S : Pk → D.native.ProbeSide} [D.native.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk)

/-- **The columns of the table on the words of the wires over the native span are native states** (Section 44) when
the columns of the table of `D` are. -/
theorem wire_native_palette (Tl : TwistLines D G) {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i)))
    (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hpal : ∀ (g : Tl.Gl) (e : LineExpr (Tl.lineData m ll lw lst) g), mat e.ev *ᵥ unitVec F ∈ nat e.wd)
    (g : Tl.Gl)
    (e : LineExpr (((Tl.native (act := act)).toWireWords X kP kQ).lineData m ll lw
      (wireLeaves X kP kQ (Tl.native (act := act)) (Tl.nativeLeaves lst))) g) :
    mat e.ev *ᵥ unitVec F ∈ wireStates X kP kQ (G.native act) (nativeStates nat) e.wd :=
  wire_palette X kP kQ (G.native act) (Tl.native (act := act)) (Tl.nativeLeaves lst) (nativeStates nat)
    (Tl.native_palette nat hpal) g e

/-- **The realized natural maps between images of carrier words of the wires over the native span carry the native
states along** (Section 44) when the realizations of the actual maps of `D` carry the native states of `D`
along: the field `corner` of the odd realization, for any detector data of the ambient of the words. -/
theorem wire_native_corner (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hnat : ∀ {w w' : List Bool} (B : D.wordObj w ⟶ D.wordObj w'), B ∈ act.actual →
      ∀ x ∈ nat w, mat (G.map B) *ᵥ x ∈ nat w')
    (Od : OddDetectorData (aAmbientDagger (NativeSpan.dagger act) (lobj X))) :
    ∀ (Y Y' : List Bool) (h : (Mat_.embedding (AWords (lobj X))).obj ((wireWordsChainData X kP kQ).wordObj Y) ⟶
        (Mat_.embedding (AWords (lobj X))).obj ((wireWordsChainData X kP kQ).wordObj Y')),
      (∀ x, (Od.Xs x).Natural h) → ∀ v ∈ wireStates X kP kQ (G.native act) (nativeStates nat) Y,
        mat (((aWordsRealization (G.native act) (lobj X)).envelopeEmbeddingIso _).inv ≫
          (aAmbientRealization (G.native act) (lobj X)).map h ≫
            ((aWordsRealization (G.native act) (lobj X)).envelopeEmbeddingIso _).hom) *ᵥ v ∈
          wireStates X kP kQ (G.native act) (nativeStates nat) Y' :=
  native_corner (lobj X) (G.native act) Od (fun _ hg => ActualClass.mem_scaleClosure hg) (wireWordsChainData X kP kQ)
    (wireStates X kP kQ (G.native act) (nativeStates nat))
    (fun A hA v hv => wireStates_map X kP kQ (G.native act) (nativeStates nat)
      (fun B hB x hx => nativeStates_map nat hnat B hB x hx) A hA v hv)

section ProjRule

variable {D₀ : ChainData d act} {S₀ : Pk → D₀.ProbeSide} [D₀.FamilyLaws S₀] (X₀ : ∀ x, TotalZeroLift (S₀ (side x)))

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The projection rule of Lemma 15.16 for the native lifts**: the image of an actual idempotent of a word up to a
nonzero scale is natural for the native word passages when it is for the word passages of the lifts. -/
theorem native_projRule
    (hrule : ∀ (y : Ξ) (T : List Bool) (A : D₀.wordObj T ⟶ D₀.wordObj T) (c : ℂ), A ∈ act.actual → c ≠ 0 →
      (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A → WordNatural (X₀ y).wordPassage (c⁻¹ • A)) :
    ∀ (y : Ξ) (T : List Bool) (A : D₀.native.wordObj T ⟶ D₀.native.wordObj T) (c : ℂ),
      A ∈ (NativeSpan.nativeAct act).actual → c ≠ 0 → (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A →
        WordNatural (nativeLifts X₀ y).wordPassage (c⁻¹ • A) := by
  intro y T A c hA hc hidem
  rw [TotalZeroLift.native_wordNatural]
  exact hrule y T A.1 c hA hc (congrArg Subtype.val hidem)

end ProjRule

end SymPlGH.Evaluation.Odd.Detectors.Alpha

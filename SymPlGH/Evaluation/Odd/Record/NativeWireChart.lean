module

public import SymPlGH.Evaluation.Odd.Record.NativeEncodings
public import SymPlGH.Decision.Compile.Bal.OddCol.TestedDec

/-!
# The chart of the tested word on the words of the wires over the native span (Section 44)

Section 44 (the unit and its adjoint, the free presentations and the decoding are native on the ambient legs;
the tested pair `V_{L,0} V_{L,0}`, pulled back from `V^{2h}`).

The decoding of the tested word on colour lists (`testedDec_flat`) pairs a vector with the encoded literal states. Over
the words of the wires these are the encoded literal states of the chain datum read back through the unitary
`wireRead` (`wireLeafCol_wireEnc`), so:

* `wireEnc_inner`: the encoded literal states over the words of the wires pair with a vector as those of the chain
  datum pair with its reading through `wireRead`;
* `wire_chart`: **the chart field on the words of the wires**, from the decoded states of the chain datum;
* `wire_native_chart`: **the chart field of the odd realization on the words of the wires over the native span**, from
  the decoded native states of `D`, stated at the data of `D` so that every instance reads it at the same terms as the
  inputs of the odd columns.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
  SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Branch
  SymPlGH.Decision.Diagram
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData)
open scoped Matrix

universe u v

section Wires

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk) (G : BimFunctor d F)

/-- **The encoded literal states over the words of the wires pair with a vector as those of the chain datum pair with
its reading through `wireRead`**, `wireRead` being unitary. -/
theorem wireEnc_inner {n : ℕ} (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ) (T : List Bool) (σ : FM)
    (v : ((aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj T)).bim.ι → ℂ) :
    star (encVec (aWordsRealization G (lobj X)) (wireWordsChainData X kP kQ) (wireEnc X kP kQ G enc) T σ) ⬝ᵥ v =
      star (encVec G D enc T σ) ⬝ᵥ (mat (G.map (wireRead X kP kQ T)) *ᵥ v) := by
  have hiso : (mat (G.map (wireRead X kP kQ T)))ᴴ * mat (G.map (wireRead X kP kQ T)) = 1 := by
    rw [← mat_adj, ← G.map_adjoint, ← mat_comp, ← G.map_comp, wireRead_iso, G.map_id, mat_id]
  have keep : ∀ {m p : Type} [Fintype m] [Fintype p] [DecidableEq p] (A : Matrix m p ℂ), Aᴴ * A = 1 →
      ∀ a b : p → ℂ, star (A *ᵥ a) ⬝ᵥ (A *ᵥ b) = star a ⬝ᵥ b := by
    intro m p _ _ _ A hA a b
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  calc star (encVec (aWordsRealization G (lobj X)) (wireWordsChainData X kP kQ) (wireEnc X kP kQ G enc) T σ) ⬝ᵥ v
      = star (mat (G.map (wireRead X kP kQ T)) *ᵥ encVec (aWordsRealization G (lobj X))
            (wireWordsChainData X kP kQ) (wireEnc X kP kQ G enc) T σ) ⬝ᵥ
          (mat (G.map (wireRead X kP kQ T)) *ᵥ v) := (keep _ hiso _ _).symm
    _ = star (encVec G D enc T σ) ⬝ᵥ (mat (G.map (wireRead X kP kQ T)) *ᵥ v) :=
        congrArg (fun t => star t ⬝ᵥ (mat (G.map (wireRead X kP kQ T)) *ᵥ v)) (wireLeafCol_wireEnc X kP kQ G enc T σ)

variable (cc : CycCode) [NeZero cc.2.2.1] {P₀ : Presentation (litQ cc) (litQ cc)} {R₀ : ResiduePalette P₀}
  {Λ : Type} {Al : Alphabet Λ} {Dr : FramedProductData P₀ R₀} (Bk : BankLetters Al Dr.residuePalette) (Y : Word Λ)

/-- **The chart field on the words of the wires** (Section 44): every vector of the tested word of the wires whose
reading through `wireRead` lies in a family of states, decoded by the adjoint of the encoding and pulled back by
`ι_{L,0} ⊗ ι_{L,0}`, is the row-major chart of a generated state of `Y`, when every state of the family, decoded on the
lists of two colours by the encodings of the chain datum, is. -/
theorem wire_chart (enc : ∀ b, Fin (litQ cc) → (G.obj (D.letter b)).bim.ι → ℂ)
    (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hchart : ∀ u ∈ nat (List.replicate (2 * 2 ^ (cc.1 + 1)) false), ∃ φ ∈ Al.homSpan .empty Y,
      flat (C := litC cc) 2 0 (fun ys _ => star (encVec G D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
        fun r _ => if r = idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1 else 0) ⬝ᵥ u) =
      matFM (dim := fun _ => litQ cc) (X := .empty) (Y := Bk.realization.realize Y) (Bk.realization.chart Y * φ)) :
    ∀ v ∈ wireStates X kP kQ G nat (List.replicate (2 * 2 ^ (cc.1 + 1)) false), ∃ φ ∈ Al.homSpan .empty Y,
      fmul (litQ cc * litQ cc) (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length) 1
        (fadj (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length) (litQ cc * litQ cc)
          (testedPull cc (sortIota cc)))
        (fmul (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length)
          (Fintype.card ((aWordsRealization G (lobj X)).obj
            ((wireWordsChainData X kP kQ).wordObj (List.replicate (2 * 2 ^ (cc.1 + 1)) false))).bim.ι) 1
          (fadj (Fintype.card ((aWordsRealization G (lobj X)).obj
              ((wireWordsChainData X kP kQ).wordObj (List.replicate (2 * 2 ^ (cc.1 + 1)) false))).bim.ι)
            (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length)
            (wordEnc (aWordsRealization G (lobj X)) (wireWordsChainData X kP kQ) (wireEnc X kP kQ G enc)
              (List.replicate (2 * 2 ^ (cc.1 + 1)) false))) (vecFlat v)) =
      matFM (dim := fun _ => litQ cc) (X := .empty) (Y := Bk.realization.realize Y) (Bk.realization.chart Y * φ) := by
  intro v hv
  obtain ⟨φ, hφ, e⟩ := hchart (mat (G.map (wireRead X kP kQ _)) *ᵥ v) hv
  refine ⟨φ, hφ, ?_⟩
  rw [testedDec_flat cc (aWordsRealization G (lobj X)) (wireWordsChainData X kP kQ) (wireEnc X kP kQ G enc) v]
  refine Eq.trans ?_ e
  congr 1
  funext ys xs
  exact wireEnc_inner X kP kQ G enc _ _ v

end Wires

section Native

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {G : BimFunctor d F}
  {Pk : Type} {S : Pk → D.native.ProbeSide} [D.native.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk)
  (cc : CycCode) [NeZero cc.2.2.1] {P₀ : Presentation (litQ cc) (litQ cc)} {R₀ : ResiduePalette P₀}
  {Λ : Type} {Al : Alphabet Λ} {Dr : FramedProductData P₀ R₀} (Bk : BankLetters Al Dr.residuePalette) (Y : Word Λ)

/-- **The chart field of the odd realization on the words of the wires over the native span** (Section 44): every
state of the tested word of the wires, decoded by the adjoint of the encoding and pulled back by `ι_{L,0} ⊗ ι_{L,0}`, is
the row-major chart of a generated state of `Y`, when every native state of the tested word of `D`, decoded on the lists
of two colours by the encodings of `D`, is. -/
theorem wire_native_chart (enc : ∀ b, Fin (litQ cc) → (G.obj (D.letter b)).bim.ι → ℂ)
    (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hchart : ∀ u ∈ nat (List.replicate (2 * 2 ^ (cc.1 + 1)) false), ∃ φ ∈ Al.homSpan .empty Y,
      flat (C := litC cc) 2 0 (fun ys _ => star (encVec G D enc (List.replicate (2 * 2 ^ (cc.1 + 1)) false)
        fun r _ => if r = idx (ys.flatMap (List.replicate (2 ^ (cc.1 + 1)))) then 1 else 0) ⬝ᵥ u) =
      matFM (dim := fun _ => litQ cc) (X := .empty) (Y := Bk.realization.realize Y) (Bk.realization.chart Y * φ)) :
    ∀ v ∈ wireStates X kP kQ (G.native act) (nativeStates nat) (List.replicate (2 * 2 ^ (cc.1 + 1)) false),
      ∃ φ ∈ Al.homSpan .empty Y,
      fmul (litQ cc * litQ cc) (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length) 1
        (fadj (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length) (litQ cc * litQ cc)
          (testedPull cc (sortIota cc)))
        (fmul (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length)
          (Fintype.card ((aWordsRealization (G.native act) (lobj X)).obj
            ((wireWordsChainData X kP kQ).wordObj (List.replicate (2 * 2 ^ (cc.1 + 1)) false))).bim.ι) 1
          (fadj (Fintype.card ((aWordsRealization (G.native act) (lobj X)).obj
              ((wireWordsChainData X kP kQ).wordObj (List.replicate (2 * 2 ^ (cc.1 + 1)) false))).bim.ι)
            (litQ cc ^ (List.replicate (2 * 2 ^ (cc.1 + 1)) false).length)
            (wordEnc (aWordsRealization (G.native act) (lobj X)) (wireWordsChainData X kP kQ)
              (wireEnc X kP kQ (G.native act) (nativeEnc enc)) (List.replicate (2 * 2 ^ (cc.1 + 1)) false)))
          (vecFlat v)) =
      matFM (dim := fun _ => litQ cc) (X := .empty) (Y := Bk.realization.realize Y) (Bk.realization.chart Y * φ) := by
  -- The recursion of the words on a variable word unfolds only without smart unfolding.
  set_option smartUnfolding false in
  exact wire_chart X kP kQ (G.native act) cc Bk Y (nativeEnc enc) (nativeStates nat) hchart

end Native

end SymPlGH.Evaluation.Odd.Detectors.Alpha

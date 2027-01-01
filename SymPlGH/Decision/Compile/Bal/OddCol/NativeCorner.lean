module

public import SymPlGH.Decision.Compile.Bal.OddBranchB
public import SymPlGH.Evaluation.Odd.Record.NativeAWords
public import SymPlGH.Decision.Spaces.Pair.EnvelopeEmbeddingLaws
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WordsRealization

/-!
# The realized natural maps carry the native states along (Section 44)

Section 44: the ambient arrows are the spans of the native diagrams, the arrows of the
natural category are ambient arrows, and each column is a restricted actual map up to scale evaluated at the unit
of its line (Theorem 44.4).

For a family of subspaces of the realized words of a chain datum that the realizations of the actual maps carry along
(native states):

* `native_map_mem`: **the realization of a native map of words carries the family along**: a native map is a
  combination of actual maps;
* `corner_of_full`: **the corner field of the odd realization** when every map of the category of the words is native
  and the embedding of the words into the ambient is full: a realized natural map between images of carrier words is
  the realization of a map of the words, carried by the natural unitaries `ψ`;
* `native_corner`: **the corner field on the words over the native span** of an actual class, with the natural
  unitaries `envelopeEmbeddingIso`, for every actual class of the words containing their actual maps.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Cw : Type} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The realization of a native map of words carries a family of subspaces along** when the realizations of the
actual maps do: a native map is a combination of actual maps. -/
theorem native_map_mem (Gw : BimFunctor dw F) (D : ChainData dw act)
    (nat : ∀ T : List Bool, Submodule ℂ ((Gw.obj (D.wordObj T)).bim.ι → ℂ))
    (hnat : ∀ {X Y : List Bool} (A : D.wordObj X ⟶ D.wordObj Y), A ∈ act.actual →
      ∀ v ∈ nat X, mat (Gw.map A) *ᵥ v ∈ nat Y)
    {X Y : List Bool} {g : D.wordObj X ⟶ D.wordObj Y} (hg : g ∈ Submodule.span ℂ {f | f ∈ act.actual})
    {v : (Gw.obj (D.wordObj X)).bim.ι → ℂ} (hv : v ∈ nat X) :
    mat (Gw.map g) *ᵥ v ∈ nat Y := by
  induction hg using Submodule.span_induction with
  | mem f hf => exact hnat f hf v hv
  | zero =>
    have e : mat (Gw.map (0 : D.wordObj X ⟶ D.wordObj Y)) *ᵥ v = 0 := by
      rw [map_zero, mat_zero, Matrix.zero_mulVec]
    rw [e]
    exact Submodule.zero_mem _
  | add g g' _ _ h h' =>
    have e : mat (Gw.map (g + g')) *ᵥ v = mat (Gw.map g) *ᵥ v + mat (Gw.map g') *ᵥ v := by
      rw [map_add, mat_add, Matrix.add_mulVec]
    rw [e]
    exact Submodule.add_mem _ h h'
  | smul c g _ h =>
    have e : mat (Gw.map (c • g)) *ᵥ v = c • (mat (Gw.map g) *ᵥ v) := by
      rw [map_smul, mat_smul, Matrix.smul_mulVec]
    rw [e]
    exact Submodule.smul_mem _ c h

/-- **The corner field of the odd realization** (Section 44), for native states carried along by the
realizations of the actual maps, when every map of the words is native and the embedding of the words into the
ambient is full: a realized natural map between images of carrier words, carried by the natural unitaries `ψ`, is the
realization of a native map of the words. -/
theorem corner_of_full (G : BimFunctor d F) (Od : OddDetectorData d) (E : Cw ⥤ C) [E.Full] (D : ChainData dw act)
    (Gw : BimFunctor dw F) (ψ : ∀ X : Cw, G.obj (E.obj X) ≅ Gw.obj X)
    (ψ_natural : ∀ {X Y : Cw} (f : X ⟶ Y), G.map (E.map f) ≫ (ψ Y).hom = (ψ X).hom ≫ Gw.map f)
    (hspan : ∀ {X Y : Cw} (g : X ⟶ Y), g ∈ Submodule.span ℂ {f | f ∈ act.actual})
    (nat : ∀ T : List Bool, Submodule ℂ ((Gw.obj (D.wordObj T)).bim.ι → ℂ))
    (hnat : ∀ {X Y : List Bool} (A : D.wordObj X ⟶ D.wordObj Y), A ∈ act.actual →
      ∀ v ∈ nat X, mat (Gw.map A) *ᵥ v ∈ nat Y) :
    ∀ (X Y' : List Bool) (f : E.obj (D.wordObj X) ⟶ E.obj (D.wordObj Y')), (∀ x, (Od.Xs x).Natural f) →
      ∀ v ∈ nat X, mat ((ψ _).inv ≫ G.map f ≫ (ψ _).hom) *ᵥ v ∈ nat Y' := by
  intro X Y' f _ v hv
  obtain ⟨g, rfl⟩ : ∃ g, E.map g = f := ⟨E.preimage f, E.map_preimage f⟩
  rw [ψ_natural, Iso.inv_hom_id_assoc]
  exact native_map_mem Gw D nat hnat (hspan g) hv

section Native

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {d₀ : MonoidalDagger C₀} {act₀ : ActualClass d₀}

/-- **The corner field of the odd realization on the words over the native span** (Section 44): on the
words over an alphabet in the native span of an actual class, with an actual class containing the actual maps of the
words, every map of the words is native (`NativeSpan.aWords_mem_span`) and the embedding into the ambient is full, so a
realized natural map between images of carrier words carries along native states carried along by the realizations of
the actual maps (`corner_of_full`, with the natural unitaries `envelopeEmbeddingIso`). -/
theorem native_corner {L : Type} (f : L → NativeSpan act₀) (G : BimFunctor (NativeSpan.dagger act₀) F)
    (Od : OddDetectorData (aAmbientDagger (NativeSpan.dagger act₀) f))
    {act' : ActualClass (AWords.dagger (NativeSpan.dagger act₀) f)}
    (hact : ∀ {X Y : AWords f} (g : X ⟶ Y), g ∈ (aWordsAct (NativeSpan.nativeAct act₀) f).actual → g ∈ act'.actual)
    (D : ChainData (AWords.dagger (NativeSpan.dagger act₀) f) act')
    (nat : ∀ T : List Bool, Submodule ℂ (((aWordsRealization G f).obj (D.wordObj T)).bim.ι → ℂ))
    (hnat : ∀ {X Y : List Bool} (A : D.wordObj X ⟶ D.wordObj Y), A ∈ act'.actual →
      ∀ v ∈ nat X, mat ((aWordsRealization G f).map A) *ᵥ v ∈ nat Y) :
    ∀ (X Y' : List Bool) (h : (Mat_.embedding (AWords f)).obj (D.wordObj X) ⟶
        (Mat_.embedding (AWords f)).obj (D.wordObj Y')), (∀ x, (Od.Xs x).Natural h) →
      ∀ v ∈ nat X,
        mat (((aWordsRealization G f).envelopeEmbeddingIso _).inv ≫ (aAmbientRealization G f).map h ≫
          ((aWordsRealization G f).envelopeEmbeddingIso _).hom) *ᵥ v ∈ nat Y' :=
  corner_of_full (aAmbientRealization G f) Od (Mat_.embedding (AWords f)) D (aWordsRealization G f)
    (fun X => (aWordsRealization G f).envelopeEmbeddingIso X)
    (fun g => (aWordsRealization G f).envelopeEmbeddingIso_natural g)
    (fun g => Submodule.span_mono (fun k hk => hact k hk) (NativeSpan.aWords_mem_span f g)) nat hnat

end Native

end SymPlGH.Decision.Compile.Bal.OddCol

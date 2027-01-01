module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireLines
public import SymPlGH.Decision.Spaces.Pair.NativeLines

/-!
# Native states of the realized words, read on the native span and on the words of the wires (Section 44)

Section 44 (every vector of the row spaces is in the span of native diagrams at the given
boundary, since `A` there is ambient and each column is a restricted actual map up to scale evaluated at the
unit of its line; the ambient arrows are the spans of the native diagrams).

A family of subspaces of the realized words of a chain datum (native states) is carried from the table of the chain
datum to the table read on the native span and to the table on the words of the wires:

* `col_mem_of_sigma`, `TwistLines.native_palette`: **the columns of the native table are native states** when the
  columns of the table are, an expression of the native table having the word and the map of an expression of the
  table (`nativeExpr_sigma`); `TwistLines.nativeLeaves` are the leaves of the table read on the native span,
  `nativeStates` is the family read on the native span, and `nativeStates_map` carries along the realizations of the
  actual maps of the native span when the family carries along those of `D`;
* `wireStates`: the family on the words of the wires, the vectors whose reading through `wireRead` is a native state;
  `wire_palette`: **the columns of the table on the words of the wires are native states** when the columns of the
  table are (`exists_base_expr`); `wireStates_map`: **the realizations of the actual maps of the words of the wires, up
  to scale, carry the family along** when the realizations of the actual maps of `D` do (`wireRead` is unitary and
  actual).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {G : BimFunctor d F}

/-- **A column carried along an equality of words and maps stays in a family of subspaces of the words.** -/
theorem col_mem_of_sigma {a : K ≃⋆ₐ[ℂ] K} {w₁ w₂ : List Bool} {u₁ : lineObj F a ⟶ G.obj (D.wordObj w₁)}
    {u₂ : lineObj F a ⟶ G.obj (D.wordObj w₂)}
    (h : (⟨w₁, u₁⟩ : Σ w, lineObj F a ⟶ G.obj (D.wordObj w)) = ⟨w₂, u₂⟩)
    (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ)) (H : mat u₁ *ᵥ unitVec F ∈ nat w₁) :
    mat u₂ *ᵥ unitVec F ∈ nat w₂ := by
  cases h
  exact H

/-- **A column followed by the identification of equal words stays in a family of subspaces of the words.** -/
theorem col_mem_eqToHom {a : K ≃⋆ₐ[ℂ] K} {w₁ w₂ : List Bool} (h : w₁ = w₂)
    {u : lineObj F a ⟶ G.obj (D.wordObj w₁)}
    (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ)) (H : mat u *ᵥ unitVec F ∈ nat w₁) :
    mat (u ≫ eqToHom (congrArg (fun w => G.obj (D.wordObj w)) h)) *ᵥ unitVec F ∈ nat w₂ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact H

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **A family of subspaces of the realized words read on the native span**: the same subspaces, the realized words
of the native chain datum being those of `D`. -/
def nativeStates (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ)) :
    ∀ w : List Bool, Submodule ℂ (((G.native act).obj (D.native.wordObj w)).bim.ι → ℂ) :=
  nat

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The realizations of the actual maps of the native span carry the family along** when the realizations of the
actual maps of `D` do: an actual map of the native span is an actual map of `D` with the same realization. -/
theorem nativeStates_map (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hnat : ∀ {w w' : List Bool} (B : D.wordObj w ⟶ D.wordObj w'), B ∈ act.actual →
      ∀ x ∈ nat w, mat (G.map B) *ᵥ x ∈ nat w')
    {w w' : List Bool} (B : D.native.wordObj w ⟶ D.native.wordObj w') (hB : B ∈ (NativeSpan.nativeAct act).actual)
    (x : ((G.native act).obj (D.native.wordObj w)).bim.ι → ℂ) (hx : x ∈ nativeStates nat w) :
    mat ((G.native act).map B) *ᵥ x ∈ nativeStates nat w' :=
  hnat B.1 hB x hx

variable (Tl : TwistLines D G) {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
  {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))}

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The leaves of a table read on the native span**: the same maps, from the same lines into the same realized
words. -/
def TwistLines.nativeLeaves (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))) :
    ∀ i, lineObj F ((Tl.native (act := act)).aut (ll i)) ⟶ (G.native act).obj (D.native.wordObj (lw i)) :=
  lst

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The columns of the native table are native states** when the columns of the table are Section 44: an
expression of the native table has the word and the map of its expression of the table. -/
theorem TwistLines.native_palette (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hpal : ∀ (g : Tl.Gl) (e : LineExpr (Tl.lineData m ll lw lst) g), mat e.ev *ᵥ unitVec F ∈ nat e.wd)
    (g : Tl.Gl) (e : LineExpr (Tl.native.lineData m ll lw (Tl.nativeLeaves lst)) g) :
    mat e.ev *ᵥ unitVec F ∈ nativeStates nat e.wd :=
  col_mem_of_sigma (Tl.nativeExpr_sigma e) nat (hpal g (Tl.nativeExpr e))

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk) (G : BimFunctor d F)

/-- **The reading of the vectors of a word of the wires on the word of the chain datum**, through `wireRead`. -/
def wireReadLin (w : List Bool) :
    (((aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj w)).bim.ι → ℂ) →ₗ[ℂ]
      ((G.obj (D.wordObj w)).bim.ι → ℂ) :=
  Matrix.mulVecLin (mat (G.map (wireRead X kP kQ w)))

/-- **A family of subspaces of the realized words on the words of the wires**: the vectors whose reading through
`wireRead` lies in the family. -/
def wireStates (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ)) (w : List Bool) :
    Submodule ℂ (((aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj w)).bim.ι → ℂ) :=
  (nat w).comap (wireReadLin X kP kQ G w)

/-- **The columns of the table on the words of the wires are native states** when the columns of the table are
Section 44: every expression on the words of the wires is an expression of the chain datum read through `wireRead`
(`exists_base_expr`). -/
theorem wire_palette (Tl : TwistLines D G) {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i)))
    (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hpal : ∀ (g : Tl.Gl) (e : LineExpr (Tl.lineData m ll lw lst) g), mat e.ev *ᵥ unitVec F ∈ nat e.wd)
    (g : Tl.Gl) (e' : LineExpr ((Tl.toWireWords X kP kQ).lineData m ll lw (wireLeaves X kP kQ Tl lst)) g) :
    mat e'.ev *ᵥ unitVec F ∈ wireStates X kP kQ G nat e'.wd := by
  obtain ⟨e, h, he⟩ := exists_base_expr X kP kQ Tl lst e'
  have e1 : wireReadLin X kP kQ G e'.wd (mat e'.ev *ᵥ unitVec F) =
      mat (e'.ev ≫ G.map (wireRead X kP kQ e'.wd)) *ᵥ unitVec F :=
    Matrix.mulVec_mulVec (unitVec F) (mat (G.map (wireRead X kP kQ e'.wd))) (mat e'.ev)
  change wireReadLin X kP kQ G e'.wd (mat e'.ev *ᵥ unitVec F) ∈ nat e'.wd
  rw [e1, he]
  exact col_mem_eqToHom h nat (hpal g e)

/-- **The realizations of the actual maps of the words of the wires, up to scale, carry the family along** when the
realizations of the actual maps of the chain datum do: `wireRead` is actual and unitary, so the reading of the
realization of an actual map of the wires is the realization of the actual map `wireRead† ≫ A ≫ wireRead` of the chain
datum on the reading. -/
theorem wireStates_map (nat : ∀ w : List Bool, Submodule ℂ ((G.obj (D.wordObj w)).bim.ι → ℂ))
    (hnat : ∀ {w w' : List Bool} (B : D.wordObj w ⟶ D.wordObj w'), B ∈ act.actual →
      ∀ x ∈ nat w, mat (G.map B) *ᵥ x ∈ nat w')
    {w w' : List Bool} (A : (wireWordsChainData X kP kQ).wordObj w ⟶ (wireWordsChainData X kP kQ).wordObj w')
    (hA : A ∈ (aWordsAct act (lobj X)).scaleClosure.actual)
    (x : ((aWordsRealization G (lobj X)).obj ((wireWordsChainData X kP kQ).wordObj w)).bim.ι → ℂ)
    (hx : x ∈ wireStates X kP kQ G nat w) :
    mat ((aWordsRealization G (lobj X)).map A) *ᵥ x ∈ wireStates X kP kQ G nat w' := by
  rcases hA with rfl | ⟨c, A', hA', rfl⟩
  · rw [map_zero, mat_zero, Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  rw [map_smul, mat_smul, Matrix.smul_mulVec]
  refine Submodule.smul_mem _ c ?_
  have hB : d.adjoint (wireRead X kP kQ w) ≫ A'.hom ≫ wireRead X kP kQ w' ∈ act.actual :=
    act.comp_mem (act.adjoint_mem (wireRead_actual X kP kQ w))
      (act.comp_mem hA' (wireRead_actual X kP kQ w'))
  have key : wireReadLin X kP kQ G w' (mat ((aWordsRealization G (lobj X)).map A') *ᵥ x) =
      mat (G.map (d.adjoint (wireRead X kP kQ w) ≫ A'.hom ≫ wireRead X kP kQ w')) *ᵥ
        wireReadLin X kP kQ G w x := by
    have e : G.map (wireRead X kP kQ w) ≫ G.map (d.adjoint (wireRead X kP kQ w) ≫ A'.hom ≫ wireRead X kP kQ w') =
        G.map A'.hom ≫ G.map (wireRead X kP kQ w') := by
      rw [← G.map_comp, ← G.map_comp, ← Category.assoc, wireRead_iso, Category.id_comp]
    exact (Matrix.mulVec_mulVec x (mat (G.map (wireRead X kP kQ w'))) (mat (G.map A'.hom))).trans
      ((congrArg (fun M => M *ᵥ x) (congrArg mat e).symm).trans
        (Matrix.mulVec_mulVec x (mat (G.map (d.adjoint (wireRead X kP kQ w) ≫ A'.hom ≫ wireRead X kP kQ w')))
          (mat (G.map (wireRead X kP kQ w)))).symm)
  change wireReadLin X kP kQ G w' (mat ((aWordsRealization G (lobj X)).map A') *ᵥ x) ∈ nat w'
  rw [key]
  exact hnat _ hB _ hx

end SymPlGH.Evaluation.Odd.Detectors.Alpha

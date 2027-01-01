module

public import SymPlGH.Decision.Spaces.Pair.ColumnHypotheses
public import SymPlGH.Decision.Spaces.Pair.RealizedPassage
public import SymPlGH.Evaluation.Odd.Chains.BimLines
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized
public import SymPlGH.Evaluation.Odd.Detectors.PaddedProjection

@[expose] public section

attribute [local simp] Function.swap

/-!
# The table of columns on the twisted lines of a realized chain datum (Section 44)

See Theorem 44.4 (the slot permutations `g` within each sort give `L_g = ₁K_{α_g}` and
`π_g = m(1 ⊗ α_g)`, and the existence lemma of the table applies with the detectors of Section 44), Theorem 43.9
(the leaves, joins and bends of the expressions on lines) and Lemma 13.27 (the passage of a line through a
carrier).

For a chain datum `D` realized by a unitary monoidal functor `G` into the bimodules over a reference:

* `TwistLines D G`: **twisted lines over the realized chain datum**: star automorphisms `a_g` of the reference
  composing as the slot permutations, with a unitary of each realized letter twisted by each `a_g`; the cups of the two
  letters are those of the chain datum (`letterCup`);
* `TwistLines.lineData`: **the line data of the table** (Theorem 43.9): the lines `L_g` (`lineObj`), the words in `W`,
  `Wᵛ` realized by `G`, the given leaves, the joins (`joinWord`: the join of the lines followed by the tensorator and
  the concatenation of the words) and the bends at the two letters (`bendWord`: the realized cup of the letter, the
  passage of the line through the letter by its twisted unitary, `linePass`); `slotLeaf`: the leaf of a column at the
  line of `g`, its slot part for an element of `K ⊗ K` twisted by `a_g`;
* `TwistLines.wordPassages`: the realized passages of an object through the words (`BimFunctor.realizePassage`);
* `TwistLines.lineProj_of_real` (Lemma 15.16 and Theorem 44.4): **the projection hypothesis of the
  table** when the column
  projection `U U†` of every expression is a realized actual map up to scale, and each passage is natural for the
  idempotent nonzero multiples of the actual maps of the words;
* `TwistLines.lineGram_of_real` (Theorem 44.4 and Section 13): **the Gram hypothesis of the table** under the same
  realization of the column projections, the actual maps having finitely many rays.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd (Structure.Passage)
open scoped Matrix
open SymPlGH.Evaluation.Odd.Detectors.PaddingData (compPow compPow_actual)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The cups of the two letters of a chain datum**: `D.cup : K → Wᵛ W` at `Wᵛ`, the adjoint of `D.cap` at `W`. -/
def letterCup (D : ChainData d act) : ∀ b : Bool, 𝟙_ C ⟶ D.letter b ⊗ D.letter (!b)
  | false => d.adjoint D.cap
  | true => D.cup

/-- The cup of every letter of the chain data is an actual map. -/
theorem letterCup_actual (D : ChainData d act) : ∀ b : Bool, letterCup D b ∈ act.actual
  | false => act.adjoint_mem D.cap_actual
  | true => D.cup_actual

/-- **Twisted lines over a realized chain datum** (Lemma 13.27 and Theorem 44.4): star automorphisms `a_g` of the
reference composing as the slot permutations, with a unitary of each realized letter twisted by each `a_g`. -/
structure TwistLines (D : ChainData d act) (G : BimFunctor d F) where
  Gl : Type
  mul : Gl → Gl → Gl
  aut : Gl → (K ≃⋆ₐ[ℂ] K)
  aut_mul : ∀ g h, aut (mul g h) = (aut h).trans (aut g)
  twist : ∀ (g : Gl) (b : Bool), TwistIso (aut g) (G.obj (D.letter b)) (G.obj (D.letter b))

namespace TwistLines

variable {D : ChainData d act} {G : BimFunctor d F} (Tl : TwistLines D G)

/-- **The join of two maps from lines into realized words** (Theorem 43.9): the join of the lines,
then the tensorator and
the concatenation of the words, from the line of the product. -/
def joinWord {g g' : Tl.Gl} {a b : List Bool} (u : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj a))
    (u' : lineObj F (Tl.aut g') ⟶ G.obj (D.wordObj b)) :
    lineObj F (Tl.aut (Tl.mul g g')) ⟶ G.obj (D.wordObj (a ++ b)) :=
  eqToHom (congrArg (lineObj F) (Tl.aut_mul g g')) ≫ lineJoin u u' ≫ (G.μ _ _).hom ≫ G.map (D.appendIso a b).inv

variable (D G) in
/-- The realized cup of a letter. -/
def realCup (b : Bool) : 𝟙_ (BimCat F) ⟶ G.obj (D.letter b) ⊗ G.obj (D.letter (!b)) :=
  G.ε.hom ≫ G.map (letterCup D b) ≫ (G.μ _ _).inv

/-- **The bend of a map from a line at a letter** (Theorem 43.9 and Lemma 13.27): the realized cup
of the letter right of
the line, the line passed through the letter by its twisted unitary, the map on the middle leg, into the realized word
`b T !b`. -/
def bendWord (b : Bool) {g : Tl.Gl} {a : List Bool} (u : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj a)) :
    lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj (b :: (a ++ [!b]))) :=
  lineBend (realCup D G b) (linePass (Tl.twist g b)) u ≫
    (G.obj (D.letter b) ◁ ((G.μ _ _).hom ≫
      G.map ((D.wordObj a ◁ (ρ_ (D.letter (!b))).inv) ≫ (D.appendIso a [!b]).inv))) ≫ (G.μ _ _).hom

/-- **The line data of the table** (Theorems 43.9 and 44.4): the lines `L_g`, the realized words in `W`, `Wᵛ`, the given
leaves, the joins and the bends at the two letters. -/
abbrev lineData (m : ℕ) (ll : Fin m → Tl.Gl) (lw : Fin m → List Bool)
    (lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))) : LineData (BimCat F) where
  Gl := Tl.Gl
  Lo g := lineObj F (Tl.aut g)
  W := List Bool
  ob w := G.obj (D.wordObj w)
  m := m
  Y := Bool
  ll := ll
  lw := lw
  lst := lst
  jl := Tl.mul
  jw a b := a ++ b
  jst u u' := Tl.joinWord u u'
  bw y a := y :: (a ++ [!y])
  bst y _ _ u := Tl.bendWord y u

open TensorProduct in
/-- **The leaf of a column at the line of `g`** (Theorem 43.9 and Lemma 13.27): the slot part of the column for an
element of `K ⊗ K` twisted by `a_g` (as `π_g^* η`), as a map from the line. -/
def slotLeaf (g : Tl.Gl) {a : List Bool} (e : K ⊗[ℂ] K)
    (he : ∀ k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) e =
      TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id e)
    (v : (G.obj (D.wordObj a)).bim.ι → ℂ) : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj a) :=
  lineMap _ (Tl.aut g) (slotPart _ e *ᵥ v) (twistVec_slotPart _ he v)

/-- **The realized passages of an object through the words of the table** (Theorems 44.4 and 43.9). -/
def wordPassages {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
    {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))} {Xo : C}
    (r : ∀ T : List Bool, Structure.Passage d Xo (D.wordObj T)) :
    WordPassages BimCat.bimMonoidalDagger (Tl.lineData m ll lw lst) :=
  ⟨G.obj Xo, fun w => G.realizePassage (r w)⟩

section Hypotheses

variable {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
  {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))}

/-- **The column projections are realized actual maps up to scale** (Theorem 44.4). -/
def RealProj : Prop :=
  ∀ (g : Tl.Gl) (e : LineExpr (Tl.lineData m ll lw lst) g), ∃ (A : D.wordObj e.wd ⟶ D.wordObj e.wd) (c : ℂ),
    A ∈ act.actual ∧ adj e.ev ≫ e.ev = c • G.map A

/-- **The projection hypothesis of the table** (Lemma 15.16 and Theorem 44.4): every column projection `U U†` is natural
for the realized passages when it is a realized actual map up to scale and each passage is natural for the
idempotent nonzero multiples of the actual maps of the words. -/
theorem lineProj_of_real {Ξ : Type} {Xo : Ξ → C} (r : ∀ x T, Structure.Passage d (Xo x) (D.wordObj T))
    (rule : ∀ x T (A : D.wordObj T ⟶ D.wordObj T) (c : ℂ), A ∈ act.actual → c ≠ 0 →
      (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A → SymPlGH.Evaluation.Odd.Detectors.PassNatural (r x T) (r x T) (c⁻¹ • A))
    (hreal : Tl.RealProj (m := m) (ll := ll) (lw := lw) (lst := lst))
    (gram : LineGram BimCat.bimMonoidalDagger (Tl.lineData m ll lw lst))
    (pos : LinePos BimCat.bimMonoidalDagger (Tl.lineData m ll lw lst)) :
    WordPassages.LineProj (fun x => Tl.wordPassages (lst := lst) (r x)) := by
  intro g e x
  obtain ⟨c', h, hg, hh, -⟩ := gram g e
  obtain ⟨A, c, hA, he⟩ := hreal g e
  change SymPlGH.Evaluation.Odd.Detectors.PassNatural (G.realizePassage (r x e.wd)) (G.realizePassage (r x e.wd))
    (BimCat.bimMonoidalDagger.adjoint e.ev ≫ e.ev)
  change SymPlGH.Evaluation.Odd.Detectors.PassNatural (G.realizePassage (r x e.wd)) (G.realizePassage (r x e.wd))
    (adj e.ev ≫ e.ev)
  by_cases hc' : c' = 0
  · rw [pos g e c' h hg hc', Limits.comp_zero]
    exact SymPlGH.Evaluation.Odd.Detectors.PassNatural.zero
  by_cases hc : c = 0
  · rw [he, hc, zero_smul]
    exact SymPlGH.Evaluation.Odd.Detectors.PassNatural.zero
  -- the Gram makes `U U†` idempotent up to `c'`: `(U U†)² = c' U U†`
  have hsq : (adj e.ev ≫ e.ev) ≫ (adj e.ev ≫ e.ev) = c' • (adj e.ev ≫ e.ev) := by
    calc (adj e.ev ≫ e.ev) ≫ (adj e.ev ≫ e.ev) = adj e.ev ≫ (e.ev ≫ adj e.ev) ≫ e.ev := by
          simp only [Category.assoc]
      _ = c' • (adj e.ev ≫ e.ev) := by
          change adj e.ev ≫ (e.ev ≫ BimCat.bimMonoidalDagger.adjoint e.ev) ≫ e.ev = _
          rw [hg, Linear.smul_comp, Linear.comp_smul, hh]
  have hAA : A ≫ A = (c' / c) • A := by
    apply G.injective
    apply mat_injective
    have e1 : mat (adj e.ev ≫ e.ev) = c • mat (G.map A) := by rw [he]; rfl
    have e2 : mat (adj e.ev ≫ e.ev) * mat (adj e.ev ≫ e.ev) = c' • mat (adj e.ev ≫ e.ev) := congrArg mat hsq
    rw [e1, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at e2
    have e3 := congrArg (fun t => (c * c)⁻¹ • t) e2
    simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hc), one_smul] at e3
    have e4 : mat (G.map ((c' / c) • A)) = (c' / c) • mat (G.map A) := by rw [map_smul]; rfl
    rw [G.map_comp, mat_comp, e4, e3]
    congr 1
    field_simp
  have hcc : c' / c ≠ 0 := div_ne_zero hc' hc
  have hidem : ((c' / c)⁻¹ • A) ≫ ((c' / c)⁻¹ • A) = (c' / c)⁻¹ • A := by
    rw [Linear.smul_comp, Linear.comp_smul, hAA, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
  have hn := SymPlGH.Evaluation.Odd.Detectors.PassNatural.smul (c' / c) (rule x e.wd A (c' / c) hA hcc hidem)
  rw [smul_smul, mul_inv_cancel₀ hcc, one_smul] at hn
  rw [he]
  exact SymPlGH.Evaluation.Odd.Detectors.PassNatural.smul c (G.realizePassage_natural hn)

/-- **The positive powers of the Gram of a map into a realized word lie on finitely many rays** when its column
projection is a realized actual map up to scale and the actual maps have finitely many rays (Theorem 44.4 and
Section 13):
`(U†U)^(k+1) = c^k U† G(A^k) U`. -/
theorem finitePowerRays_of_real (hfin : ActualFiniteRays act) {L : BimCat F} {w : List Bool}
    (U : L ⟶ G.obj (D.wordObj w)) {A : D.wordObj w ⟶ D.wordObj w} (hA : A ∈ act.actual) {c : ℂ}
    (hU : adj U ≫ U = c • G.map A) : FinitePowerRays (mat (U ≫ adj U)) := by
  let Φ : (D.wordObj w ⟶ D.wordObj w) →ₗ[ℂ] Matrix L.bim.ι L.bim.ι ℂ :=
    { toFun := fun f => (mat U)ᴴ * mat (G.map f) * mat U
      map_add' := fun f f' => by
        change (mat U)ᴴ * mat (G.map (f + f')) * mat U =
          (mat U)ᴴ * mat (G.map f) * mat U + (mat U)ᴴ * mat (G.map f') * mat U
        rw [map_add, mat_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a f => by
        change (mat U)ᴴ * mat (G.map (a • f)) * mat U = a • ((mat U)ᴴ * mat (G.map f) * mat U)
        rw [map_smul, show mat (a • G.map f) = a • mat (G.map f) from rfl, Matrix.mul_smul, Matrix.smul_mul] }
  have hY : mat U * (mat U)ᴴ = c • mat (G.map A) := congrArg mat hU
  have hM : ∀ k, mat (G.map (compPow A k)) = mat (G.map A) ^ k := by
    intro k
    induction k with
    | zero => rw [compPow, G.map_id, mat_id, pow_zero]
    | succ k ih => rw [compPow, G.map_comp, mat_comp, ih, pow_succ']
  have hpow : ∀ k, ((mat U)ᴴ * mat U) ^ (k + 1) = (mat U)ᴴ * (mat U * (mat U)ᴴ) ^ k * mat U := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, pow_zero, Matrix.mul_one]
    | succ k ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
  have hk : ∀ k, (mat (U ≫ adj U)) ^ (k + 1) = c ^ k • Φ (compPow A k) := by
    intro k
    change ((mat U)ᴴ * mat U) ^ (k + 1) = c ^ k • ((mat U)ᴴ * mat (G.map (compPow A k)) * mat U)
    rw [hpow, hY, smul_pow, hM, Matrix.mul_smul, Matrix.smul_mul]
  unfold FinitePowerRays
  refine (((hfin _ _).image (Submodule.map Φ)).union (Set.finite_singleton ⊥)).subset ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [hk k]
  by_cases hck : c ^ k = 0
  · right
    rw [hck, zero_smul, SymPlGH.projectiveRay_zero]
    rfl
  · rw [SymPlGH.projectiveRay_smul_nonzero ℂ _ hck]
    by_cases hf : compPow A k = 0
    · right
      rw [hf, map_zero, SymPlGH.projectiveRay_zero]
      rfl
    · left
      exact ⟨ℂ ∙ compPow A k,
        ⟨compPow A k, compPow_actual hA k, hf, rfl⟩, by
          rw [Submodule.map_span, Set.image_singleton]
          rfl⟩

/-- **The Gram hypothesis of the table** (Theorem 44.4 and Section 13): `LineGram` when every column
projection is a realized
actual map up to scale and the actual maps have finitely many rays. -/
theorem lineGram_of_real (hfin : ActualFiniteRays act)
    (hreal : Tl.RealProj (m := m) (ll := ll) (lw := lw) (lst := lst)) :
    LineGram BimCat.bimMonoidalDagger (Tl.lineData m ll lw lst) :=
  lineGram_of_finitePowers _ fun g e => by
    obtain ⟨A, c, hA, he⟩ := hreal g e
    exact finitePowerRays_of_real hfin e.ev hA he

end Hypotheses

end TwistLines

end SymPlGH.Decision.Spaces.Pair

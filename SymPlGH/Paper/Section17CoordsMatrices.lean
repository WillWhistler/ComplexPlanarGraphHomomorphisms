module

public import SymPlGH.Evaluation.Symmetric.NeutralPointPass
public import SymPlGH.Evaluation.Symmetric.FermionQueerRange
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperGlue
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionVacGrade

/-!
# Section 17.6, Lemma 17.17

In a regular fibre the coordinate space of a word `W` between the face labels `a` and `b` is
`R.Idx W a b`, and the coordinates of a map `f` are the matrices `R.map f a b`; a word `X ⊗ Y` has
the coordinates of `X` and of `Y` joined over the face label between them through `R.J`. With the
fermion (the wire `o` of grade zero not isomorphic to the unit wire at the character), the fibre over
the pairs (`RegularFermionFibre.pairFibre`) has as its coordinate space between `a` and `b` the sum
of the even part and of the odd part, and its `J` passes the wire `o` of the first factor through
the second.

* (CR1) `coords_comp`, `coords_adjoint`: composition and adjoints;
* (CR2) `coords_juxtaposition`: `J` is a unitary from the sum over the face labels between onto the
  coordinate space of the juxtaposition, and carries the tensor product of the coordinates of `f`
  and `f'` to those of `f ⊗ f'`;
* (CR3) `coords_closed`: the coordinate space of the empty word is `ℂ` at equal face labels and zero
  otherwise, and a closed diagram has its number as coordinates;
* (CR4) `coords_injective`: a map with vanishing coordinates at all pairs of face labels is zero;
* (CR5), (CR5′) `passage_superComp`: the coordinates of a passage of the wire `N` through a word `Y`,
  passed by the even points literally and by the odd points with the half-braiding of the fermion,
  are the signed exchange `ξ ⊗ x ↦ (-1)^(|ξ||x|) x ⊗ ξ` on the coordinates `ξ` of homogeneous
  elements of the coordinate superalgebra of the points; for an even `ξ` it is the exchange;
* `range_off_zero`: **the coordinate space of a wire of grade zero between two different face labels
  is zero**: a vector of the fibre over the pairs fixed by the fibre of a projection resolved by the
  points vanishes between different labels.

At the fermionic cut (`cutFibreF`, the palette of the records assembly): `cut_coords_are_matrices`
gathers (CR1)–(CR4); `cut_passage_superPoints` is (CR5′) for the super points of the strand
(`CutSuperPoints`) at every crossing of the strand passed by its points; `cut_vac_off_zero` says
that the range of the vacuum of the strand between two different face labels is zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.CoordsMatrices

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Word
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)
open scoped Kronecker

/-! ## (CR1)–(CR4) in a regular fibre -/

section Fibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **(CR1) Composition**: the coordinates of a composite are the composite of the coordinates. -/
theorem coords_comp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) (a b : Lab) :
    R.map ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩ a b = R.map g a b * R.map f a b :=
  R.map_comp f g a b

/-- **(CR1) Adjoints**: the coordinates of `f*` are the adjoints of those of `f`. -/
theorem coords_adjoint {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    R.map ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b = (R.map f a b)ᴴ :=
  R.map_adjoint f a b

/-- **(CR2) Juxtaposition**: `J` is a unitary from `⊕_b C_{a,b}(X) ⊗ C_{b,c}(Y)` onto `C_{a,c}(X Y)`,
and it carries the tensor product of the coordinates of `f` and `g` to the coordinates of `f ⊗ g`. -/
theorem coords_juxtaposition (X Y : Word L) (a c : Lab) :
    ((R.J X Y a c)ᴴ * R.J X Y a c = 1 ∧ R.J X Y a c * (R.J X Y a c)ᴴ = 1) ∧
      ∀ {X' Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (b : Lab) (x : R.Idx X a b → ℂ)
        (y : R.Idx Y b c → ℂ),
        R.map ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
          R.J X' Y' a c *ᵥ relTensorVec b (R.map f a b *ᵥ x) (R.map g b c *ᵥ y) :=
  ⟨R.j_unitary X Y a c, fun f g b x y => R.j_natural f g a c b x y⟩

/-- **(CR3) Closed diagrams**: the coordinate space of the empty word between `a` and `b` is `ℂ` for
`a = b` and zero otherwise, and the coordinates of a closed diagram at a face label are its number. -/
theorem coords_closed :
    (∀ a b : Lab, Fintype.card (R.Idx .empty a b) = if a = b then 1 else 0) ∧
      ∀ (z : F.homSpan .empty .empty) (b : Lab), R.map z b b = z.1 () () • 1 :=
  ⟨R.unit_dim, R.closed⟩

/-- **(CR4) Injectivity**: a map whose coordinates vanish at all pairs of face labels is zero. -/
theorem coords_injective {X Y : Word L} (f : F.homSpan X Y) (h : ∀ a b, R.map f a b = 0) : f = 0 :=
  R.faithful f h

/-- **(CR1)–(CR4) together**: composition and adjoints, juxtaposition, closed diagrams, injectivity. -/
abbrev CoordsAreMatrices : Prop :=
  (∀ {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) (a b : Lab),
      R.map ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩ a b = R.map g a b * R.map f a b) ∧
    (∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab), R.map ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b = (R.map f a b)ᴴ) ∧
    (∀ (X Y : Word L) (a c : Lab),
      ((R.J X Y a c)ᴴ * R.J X Y a c = 1 ∧ R.J X Y a c * (R.J X Y a c)ᴴ = 1) ∧
      ∀ {X' Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (b : Lab) (x : R.Idx X a b → ℂ)
        (y : R.Idx Y b c → ℂ),
        R.map ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
          R.J X' Y' a c *ᵥ relTensorVec b (R.map f a b *ᵥ x) (R.map g b c *ᵥ y)) ∧
    ((∀ a b : Lab, Fintype.card (R.Idx .empty a b) = if a = b then 1 else 0) ∧
      ∀ (z : F.homSpan .empty .empty) (b : Lab), R.map z b b = z.1 () () • 1) ∧
    (∀ {X Y : Word L} (f : F.homSpan X Y), (∀ a b, R.map f a b = 0) → f = 0)

/-- (CR1)–(CR4) hold in every regular fibre. -/
theorem coordsAreMatrices : CoordsAreMatrices R :=
  ⟨fun f g a b => coords_comp R f g a b, fun f a b => coords_adjoint R f a b,
    fun X Y a c => coords_juxtaposition R X Y a c, coords_closed R, fun f h => coords_injective R f h⟩

end Fibre

/-! ## (CR5′) and the zero space between different face labels, in a reading -/

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

theorem relTensorVec_sum_smul_left {ι : Type} {I₁ I₂ : J₀ → Type} (b : J₀) (S : Finset ι) (t : ι → ℂ)
    (x : ι → I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (∑ k ∈ S, t k • x k) y = ∑ k ∈ S, t k • relTensorVec b (x k) y := by
  funext p
  simp only [relTensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp [Finset.sum_mul, mul_assoc]
  · simp

theorem relTensorVec_sum_smul_right {ι : Type} {I₁ I₂ : J₀ → Type} (b : J₀) (S : Finset ι) (t : ι → ℂ)
    (x : I₁ b → ℂ) (y : ι → I₂ b → ℂ) :
    relTensorVec b x (∑ k ∈ S, t k • y k) = ∑ k ∈ S, t k • relTensorVec b x (y k) := by
  funext p
  simp only [relTensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp [Finset.mul_sum, mul_left_comm]
  · simp

variable (B : FermionBraiding d f ε) {N Y : Word L} (c : F.homSpan (.tensor N Y) (.tensor Y N))
  {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N)) (V : Fin m' → (f ⟶ R.w N))
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

/-- **(CR5′) The passage of a wire of grade zero is the signed exchange**: when the even points pass
`c` literally and the odd points with the half-braiding of the fermion, the coordinates of `c` send
`ξ ⊗ z` to `(-1)^(|ξ||z|) z ⊗ ξ` for the coordinates `ξ` of a homogeneous element `x` of the coordinate
superalgebra, of parity `bx`, and every vector `z` of the coordinate space of `Y`; for an even `x`
they send `ξ ⊗ z` to `z ⊗ ξ` (CR5). -/
theorem passage_superComp (hU : ∀ i, R.PointPasses (U i) (R.G c))
    (hV : ∀ j, R.OddPointPasses B.toHalfBraiding (V j) (R.G c))
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (GeneratedReading.ptPar (m := m) (m' := m') k) * x (eqv k))
    (x : Fin A.N → ℂ) (bx : Bool) (hx : A.γ *ᵥ x = if bx then -x else x) (b e : J₀)
    (z : (R.fermionFibre Mv).pairFibre.Idx Y b e → ℂ) :
    (R.fermionFibre Mv).pairFibre.map c b e *ᵥ ((R.fermionFibre Mv).pairFibre.J N Y b e *ᵥ
        relTensorVec b (R.superComp Mv (B.leftFermion Mv) U V eqv s x b) z) =
      (R.fermionFibre Mv).pairFibre.J Y N b e *ᵥ relTensorVec e
        ((if bx then gradingOp ((R.fermionFibre Mv).pairPar Y b e) else 1) *ᵥ z)
        (R.superComp Mv (B.leftFermion Mv) U V eqv s x e) := by
  unfold GeneratedReading.superComp
  rw [relTensorVec_sum_smul_left, Matrix.mulVec_sum, Matrix.mulVec_sum, relTensorVec_sum_smul_right,
    Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
  by_cases hk : x (eqv k) = 0
  · rw [hk, mul_zero, zero_smul, zero_smul]
  · congr 1
    have h := hγ x k
    rw [hx] at h
    rcases k with i | j
    · have hb : bx = false := by
        cases bx
        · rfl
        · exfalso
          simp only [↓reduceIte, Pi.neg_apply, GeneratedReading.ptPar, Sum.elim_inl, sgn] at h
          exact hk (by linear_combination (-1 / 2 : ℂ) * h)
      subst hb
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mulVec]
      exact R.map_J_evenComp Mv c (hU i) b e z
    · have hb : bx = true := by
        cases bx
        · exfalso
          simp only [Bool.false_eq_true, ↓reduceIte, GeneratedReading.ptPar, Sum.elim_inr, sgn,
            show (1 : ZMod 2) ≠ 0 from by decide] at h
          exact hk (by linear_combination (1 / 2 : ℂ) * h)
        · rfl
      subst hb
      simp only [↓reduceIte]
      exact R.map_J_oddComp Mv B c (hV j) b e z

/-- **The coordinate space of a wire of grade zero between two different face labels is zero**: if
the projections of the even points `U` and of the odd points `V` add up to the endomorphism `p` of
`N`, a vector of the fibre over the pairs between two different labels `a ≠ b` that is fixed by the
fibre of `p` is zero. -/
theorem range_off_zero (Lf : LeftFermion Mv) (p : R.w N ⟶ R.w N)
    (hsum : ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j = p) {a b : J₀} (hab : a ≠ b)
    (x : (R.fermionFibre Mv).pairFibre.Idx N a b → ℂ)
    (hx : (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) a b *ᵥ x = x) : x = 0 := by
  funext ⟨t, i⟩
  have hxs : R.fibreMor P p (a, false) (b, t) *ᵥ (fun i => x ⟨t, i⟩) = fun i => x ⟨t, i⟩ := by
    have e := (R.fermionFibre Mv).liftPair_mulVec (fun a c => R.fibreMor P p a c) a b x t
    rw [hx] at e
    exact e.symm
  set h : P.obj (a, false) ⟶ R.w N ⊗ P.obj (b, t) :=
    ((P.rowState (a, false)).vector _).symm
      (GeneratedReading.decode (GeneratedReading.basis P R N (a, false) (b, t)) fun i => x ⟨t, i⟩)
  have hp : h ≫ (p ▷ P.obj (b, t)) = h := R.comp_whisker_of_fibreMor p _ hxs
  have ne : (a, false) ≠ (b, t) := fun e => hab (congrArg Prod.fst e)
  have ne' : (a, false) ≠ flipLabel (b, t) := fun e => hab (congrArg Prod.fst e)
  have hU0 : ∀ i, h ≫ (d.adjoint (U i) ▷ P.obj (b, t)) = 0 := fun i => P.unit_fibre_off ne _
  have hV0 : ∀ j, h ≫ (d.adjoint (V j) ▷ P.obj (b, t)) = 0 := fun j => by
    have h0 := P.off ne' (h ≫ (d.adjoint (V j) ▷ P.obj (b, t)) ≫ (Lf.l (b, t)).hom)
    simpa using congrArg (· ≫ (Lf.l (b, t)).inv) h0
  have h0 : h = 0 := by
    rw [← hp, ← hsum, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, sum_whiskerRight,
      sum_whiskerRight, Preadditive.comp_sum, Preadditive.comp_sum]
    have z1 : ∑ i, h ≫ (d.adjoint (U i) ≫ U i) ▷ P.obj (b, t) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [comp_whiskerRight, ← Category.assoc, hU0, Limits.zero_comp]
    have z2 : ∑ j, h ≫ (d.adjoint (V j) ≫ V j) ▷ P.obj (b, t) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [comp_whiskerRight, ← Category.assoc, hV0, Limits.zero_comp]
    rw [z1, z2, add_zero]
  have e : (fun i => x ⟨t, i⟩) = R.pcv Mv h := (R.pcv_decode Mv _).symm
  have e' := congrFun e i
  rw [h0] at e'
  refine e'.trans ?_
  exact congrFun (R.cv_zero (P := P)) i

end Reading

/-! ## At the fermionic cut -/

section Cut

open SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

/-- **(CR1)–(CR4) at the fermionic cut**: in the coordinates of the fibre over the pairs at the cut,
composites and adjoints are read as products and adjoints of matrices, `J` is unitary and carries
tensor products of coordinates to the coordinates of tensor products, the empty word has the
coordinate space `ℂ` at equal face labels and zero otherwise with closed diagrams read as their
numbers, and a map with vanishing coordinates is zero. -/
theorem cut_coords_are_matrices :
    (∀ {X Y Z : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (g : (cutPalB pd).homSpan Y Z) (a b : J₀),
      (cutFibreF pd R Mv).map ⟨g.1 * f.1, (cutPalB pd).comp_mem f.2 g.2⟩ a b =
        (cutFibreF pd R Mv).map g a b * (cutFibreF pd R Mv).map f a b) ∧
    (∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (a b : J₀),
      (cutFibreF pd R Mv).map ⟨f.1ᴴ, (cutPalB pd).adjoint_mem f.2⟩ a b = ((cutFibreF pd R Mv).map f a b)ᴴ) ∧
    (∀ (X Y : Word (PLetter Lf.period)) (a c : J₀),
      (((cutFibreF pd R Mv).J X Y a c)ᴴ * (cutFibreF pd R Mv).J X Y a c = 1 ∧
        (cutFibreF pd R Mv).J X Y a c * ((cutFibreF pd R Mv).J X Y a c)ᴴ = 1) ∧
      ∀ {X' Y' : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X X') (g : (cutPalB pd).homSpan Y Y') (b : J₀)
        (x : (cutFibreF pd R Mv).Idx X a b → ℂ) (y : (cutFibreF pd R Mv).Idx Y b c → ℂ),
        (cutFibreF pd R Mv).map ⟨f.1 ⊗ₖ g.1, (cutPalB pd).tensor_mem f.2 g.2⟩ a c *ᵥ
            ((cutFibreF pd R Mv).J X Y a c *ᵥ relTensorVec b x y) =
          (cutFibreF pd R Mv).J X' Y' a c *ᵥ
            relTensorVec b ((cutFibreF pd R Mv).map f a b *ᵥ x) ((cutFibreF pd R Mv).map g b c *ᵥ y)) ∧
    ((∀ a b : J₀, Fintype.card ((cutFibreF pd R Mv).Idx .empty a b) = if a = b then 1 else 0) ∧
      ∀ (z : (cutPalB pd).homSpan .empty .empty) (b : J₀), (cutFibreF pd R Mv).map z b b = z.1 () () • 1) ∧
    (∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y),
      (∀ a b, (cutFibreF pd R Mv).map f a b = 0) → f = 0) :=
  ⟨fun f g a b => coords_comp _ f g a b, fun f a b => coords_adjoint _ f a b,
    fun X Y a c => coords_juxtaposition _ X Y a c, coords_closed _, fun f h => coords_injective _ f h⟩

/-- The range of the vacuum of the strand on the fibre over the pairs, between two face labels. -/
abbrev cutVacAt
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (a b : J₀) :
    Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a b) ((cutFibreF pd R Mv).Idx (.letter qStrandL) a b) ℂ :=
  (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a b

theorem cutVacAt_eq_liftPair
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (a b : J₀) :
    cutVacAt pd R Mv Q₀ a b = (cutFermionFibre pd R Mv).liftPair
      (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (R.G Q₀)) b c) a b := by
  unfold cutVacAt
  rw [RegularFermionFibre.pairFibre_map]
  unfold RegularFermionFibre.liftPair
  congr 1
  funext s
  change (Palette.stateZReading pd.Z R).fibreMor Pl ((Palette.stateZReading pd.Z R).G
    (strandZ pd _ (cutL_eq .even) Q₀)) _ _ = _
  rw [stateZReading_G_strandZ]
  rfl

/-- **The coordinate space of the algebra of grade zero between two different face labels is zero**
at the fermionic cut: for super points of the strand resolving the range of the vacuum `Q₀`, a
vector of the fibre of the strand between `a ≠ b` fixed by the vacuum is zero. -/
theorem cut_vac_off_zero
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) {a b : J₀}
    (hab : a ≠ b) (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a b → ℂ) (hv : cutVacAt pd R Mv Q₀ a b *ᵥ v = v) :
    v = 0 :=
  range_off_zero Mv (cutReadingB pd R) Sp.U Sp.V (B.leftFermion Mv) _ Sp.points.total.symm hab v
    (by rw [← cutVacAt_eq_liftPair]; exact hv)

/-- **(CR5′) at the fermionic cut**: for super points of the strand and a map `c` from the strand
beside a word `Y` to `Y` beside the strand, passed by the even points literally and by the odd points
with the half-braiding of the fermion, the coordinates of `c` send `ξ ⊗ z` to `(-1)^(|ξ||z|) z ⊗ ξ` for
the components `ξ` of a homogeneous element of the coordinate superalgebra of the points. -/
theorem cut_passage_superPoints
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (Sp : CutSuperPoints pd R ε Q₀) (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    {Y : Word (PLetter Lf.period)} (c : (cutPalB pd).homSpan (.tensor (.letter qStrandL) Y) (.tensor Y (.letter qStrandL)))
    (hU : ∀ i, (cutReadingB pd R).PointPasses (Sp.U i) ((cutReadingB pd R).G c))
    (hV : ∀ j, (cutReadingB pd R).OddPointPasses B.toHalfBraiding (Sp.V j) ((cutReadingB pd R).G c))
    (x : Fin (CutSuperPoints.coordAlgebra Q₀ Sp).N → ℂ) (bx : Bool)
    (hx : (CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ x = if bx then -x else x) (b e : J₀)
    (z : (cutFibreF pd R Mv).Idx Y b e → ℂ) :
    (cutFibreF pd R Mv).map c b e *ᵥ ((cutFibreF pd R Mv).J (.letter qStrandL) Y b e *ᵥ
        relTensorVec b ((cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V
          (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s b x) z) =
      (cutFibreF pd R Mv).J Y (.letter qStrandL) b e *ᵥ relTensorVec e
        ((if bx then gradingOp ((cutFermionFibre pd R Mv).pairPar Y b e) else 1) *ᵥ z)
        ((cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s e x) :=
  passage_superComp Mv (cutReadingB pd R) B c Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hU hV
    (Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn) x bx hx b e z

end Cut

end SymPlGH.Paper.CoordsMatrices

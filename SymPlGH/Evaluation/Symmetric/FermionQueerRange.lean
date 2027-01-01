module

public import SymPlGH.Evaluation.Symmetric.FermionQueerFibre
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairShape
public import SymPlGH.Evaluation.Symmetric.ReadingFibreMor

/-!
# The odd central involution on the range of a projection of the neutral fibre

See Section 17 (the vacuum range `N`) and Lemmas 17.16 and 17.27 (type Q).

Let `p` be an endomorphism of the reading of a word `N` whose range is resolved by the projections of even and odd
points: every arrow `h` of a fibre of `N` with `h ≫ (p ▷ _) = h` satisfies `h ≫ (Σ u* u + Σ w* w) ▷ _ = h`. A vector
of the fibre over the pairs fixed by the fibre of `p` is a linear combination of the components of the points
(`comp_span_range`), hence a component of a coordinate vector (`exists_superComp_range`). So the component of a
central element of the coordinate algebra commutes with every vector of the range of `p` (`superComp_central_range`).
When the points resolve the whole fibre, `superComp_queer` gives the commutation with every vector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- The fibre of an endomorphism on the coordinates of an arrow is the coordinates of the arrow followed by it. -/
theorem fibreMor_mulVec_cv {W : Word L} (p : R.w W ⟶ R.w W) {a c : J₀ × Bool} (h : P.obj a ⟶ R.w W ⊗ P.obj c) :
    R.fibreMor P p a c *ᵥ R.cv h = R.cv (h ≫ (p ▷ P.obj c)) := by
  rw [fibreMor_mulVec, decode_cv]
  rfl

/-- **An arrow whose coordinates are fixed by the fibre of an endomorphism is fixed by the endomorphism.** -/
theorem comp_whisker_of_fibreMor {W : Word L} (p : R.w W ⟶ R.w W) {a c : J₀ × Bool}
    (x : P.Idx a (R.w W ⊗ P.obj c) → ℂ) (hx : R.fibreMor P p a c *ᵥ x = x) :
    ((P.rowState a).vector _).symm (decode (R.basis P W a c) x) ≫ (p ▷ P.obj c) =
      ((P.rowState a).vector _).symm (decode (R.basis P W a c) x) := by
  set h := ((P.rowState a).vector _).symm (decode (R.basis P W a c) x)
  have e : R.cv (h ≫ (p ▷ P.obj c)) = R.cv h := by
    rw [← fibreMor_mulVec_cv, cv_decode, hx]
  have e' := congrArg (decode (R.basis P W a c)) e
  rw [decode_cv, decode_cv] at e'
  exact ((P.rowState a).vector _).injective e'

/-- **A vector of the fibre over the pairs is fixed by a family read block by block** when its two parts are. -/
theorem liftPair_mulVec_fix {W : Word L}
    (H : ∀ a c : J₀ × Bool, Matrix ((R.fermionFibre Mv).Idx W a c) ((R.fermionFibre Mv).Idx W a c) ℂ) (b c : J₀)
    (x : (R.fermionFibre Mv).fermionIdx W b c → ℂ)
    (h : ∀ s, H (b, false) (c, s) *ᵥ (fun i => x ⟨s, i⟩) = fun i => x ⟨s, i⟩) :
    (R.fermionFibre Mv).liftPair H b c *ᵥ x = x := by
  funext ⟨s, i⟩
  rw [(R.fermionFibre Mv).liftPair_apply_mulVec, h s]

variable (Lf : LeftFermion Mv) {N : Word L} {m m' : ℕ} (u : Fin m → (𝟙_ Q ⟶ R.w N)) (w : Fin m' → (f ⟶ R.w N))

/-- **The components resolve the range of a projection at `(b, b)`** when the projections of the points resolve the
arrows of the fibres of `N` fixed by it at the labels of the pair. -/
theorem comp_span_range (p : R.w N ⟶ R.w N)
    (htot : ∀ (b : J₀) (s : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, s)), h ≫ (p ▷ P.obj (b, s)) = h →
      h ≫ ((∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (w j) ≫ w j) ▷ P.obj (b, s)) = h)
    (b : J₀) (x : (R.fermionFibre Mv).fermionIdx N b b → ℂ)
    (hx : (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ x = x) :
    ∃ (c : Fin m → ℂ) (c' : Fin m' → ℂ),
      x = ∑ i, c i • R.evenComp Mv (u i) b + ∑ j, c' j • R.oddComp Mv Lf (w j) b := by
  have hxs : ∀ s : Bool, R.fibreMor P p (b, false) (b, s) *ᵥ (fun i => x ⟨s, i⟩) = fun i => x ⟨s, i⟩ := fun s => by
    have e := (R.fermionFibre Mv).liftPair_mulVec (fun a c => R.fibreMor P p a c) b b x s
    rw [hx] at e
    exact e.symm
  set h₀ : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, false) :=
    ((P.rowState (b, false)).vector _).symm (decode (R.basis P N (b, false) (b, false)) fun i => x ⟨false, i⟩)
  set h₁ : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, true) :=
    ((P.rowState (b, false)).vector _).symm (decode (R.basis P N (b, false) (b, true)) fun i => x ⟨true, i⟩)
  have hp₀ : h₀ ≫ (p ▷ P.obj (b, false)) = h₀ := R.comp_whisker_of_fibreMor p _ (hxs false)
  have hp₁ : h₁ ≫ (p ▷ P.obj (b, true)) = h₁ := R.comp_whisker_of_fibreMor p _ (hxs true)
  have hx' : x = (R.fermionFibre Mv).pairMk (R.pcv Mv h₀) 0 + (R.fermionFibre Mv).pairMk 0 (R.pcv Mv h₁) := by
    rw [← (R.fermionFibre Mv).pairMk_add, add_zero, zero_add,
      show R.pcv Mv h₀ = fun i => x ⟨false, i⟩ from R.pcv_decode Mv _,
      show R.pcv Mv h₁ = fun i => x ⟨true, i⟩ from R.pcv_decode Mv _]
    exact ((R.fermionFibre Mv).pairMk_parts x).symm
  have ne : ∀ s : Bool, (b, s) ≠ flipLabel (b, s) := fun s h => by
    cases s <;> simp [flipLabel] at h
  have e₀ : ∀ j, h₀ ≫ (d.adjoint (w j) ▷ P.obj (b, false)) = 0 := fun j => by
    have h0 := P.off (ne false) (h₀ ≫ (d.adjoint (w j) ▷ P.obj (b, false)) ≫ (Lf.l (b, false)).hom)
    simpa using congrArg (· ≫ (Lf.l (b, false)).inv) h0
  have d₀ : h₀ = ∑ i, P.coeff (b, false) ((h₀ ≫ (d.adjoint (u i) ▷ P.obj (b, false))) ≫ (λ_ _).hom) •
      LeftFermion.evenHom (u i) (b, false) := by
    conv_lhs => rw [← htot b false h₀ hp₀]
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, sum_whiskerRight, sum_whiskerRight,
      Preadditive.comp_sum, Preadditive.comp_sum]
    have z : ∑ j, h₀ ≫ (d.adjoint (w j) ≫ w j) ▷ P.obj (b, false) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [comp_whiskerRight, ← Category.assoc, e₀, Limits.zero_comp]
    rw [z, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comp_whiskerRight, ← Category.assoc, evenHom_coeff]
  have e₁ : ∀ i, h₁ ≫ (d.adjoint (u i) ▷ P.obj (b, true)) = 0 := fun i =>
    P.unit_fibre_off (fun h => by simp at h) _
  have d₁ : h₁ = ∑ j, P.coeff (b, false) ((h₁ ≫ (d.adjoint (w j) ▷ P.obj (b, true))) ≫ (Lf.l (b, true)).hom) •
      Lf.oddHom (w j) b := by
    conv_lhs => rw [← htot b true h₁ hp₁]
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, sum_whiskerRight, sum_whiskerRight,
      Preadditive.comp_sum, Preadditive.comp_sum]
    have z : ∑ i, h₁ ≫ (d.adjoint (u i) ≫ u i) ▷ P.obj (b, true) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [comp_whiskerRight, ← Category.assoc, e₁, Limits.zero_comp]
    rw [z, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_whiskerRight, ← Category.assoc, oddHom_coeff]
  refine ⟨fun i => P.coeff (b, false) ((h₀ ≫ (d.adjoint (u i) ▷ P.obj (b, false))) ≫ (λ_ _).hom),
    fun j => P.coeff (b, false) ((h₁ ≫ (d.adjoint (w j) ▷ P.obj (b, true))) ≫ (Lf.l (b, true)).hom), ?_⟩
  rw [hx']
  congr 1
  · conv_lhs => rw [d₀]
    rw [pcv_sum_smul, RegularFermionFibre.pairMk_sum_smul_left]
    rfl
  · conv_lhs => rw [d₁]
    rw [pcv_sum_smul, RegularFermionFibre.pairMk_sum_smul_right]
    rfl

/-- **The points resolve the range of a projection equal to the sum of their projections.** -/
theorem htot_range_of_sum (p : R.w N ⟶ R.w N)
    (hsum : ∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (w j) ≫ w j = p)
    (b : J₀) (s : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, s)) (hh : h ≫ (p ▷ P.obj (b, s)) = h) :
    h ≫ ((∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (w j) ≫ w j) ▷ P.obj (b, s)) = h := by
  rw [hsum, hh]

variable {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

/-- **The component of an even point in the range of an endomorphism is fixed by its fibre.** -/
theorem evenComp_fix (p : R.w N ⟶ R.w N) (g : 𝟙_ Q ⟶ R.w N) (hg : g ≫ p = g) (b : J₀) :
    (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ R.evenComp Mv g b = R.evenComp Mv g b := by
  refine R.liftPair_mulVec_fix Mv _ b b _ fun s => ?_
  cases s
  · change R.fibreMor P p (b, false) (b, false) *ᵥ R.cv (LeftFermion.evenHom (P := P) g (b, false)) =
      R.cv (LeftFermion.evenHom (P := P) g (b, false))
    rw [fibreMor_mulVec_cv]
    congr 1
    unfold LeftFermion.evenHom
    rw [Category.assoc, ← comp_whiskerRight, hg]
  · exact Matrix.mulVec_zero _

/-- **The component of an odd point in the range of an endomorphism is fixed by its fibre.** -/
theorem oddComp_fix (p : R.w N ⟶ R.w N) (q : f ⟶ R.w N) (hq : q ≫ p = q) (b : J₀) :
    (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ R.oddComp Mv Lf q b =
      R.oddComp Mv Lf q b := by
  refine R.liftPair_mulVec_fix Mv _ b b _ fun s => ?_
  cases s
  · exact Matrix.mulVec_zero _
  · change R.fibreMor P p (b, false) (b, true) *ᵥ R.cv (Lf.oddHom q b) = R.cv (Lf.oddHom q b)
    rw [fibreMor_mulVec_cv]
    congr 1
    unfold LeftFermion.oddHom
    rw [Category.assoc, ← comp_whiskerRight, hq]


/-- **The component of a coordinate vector of points in the range of an endomorphism is fixed by its fibre.** -/
theorem superComp_fix (p : R.w N ⟶ R.w N) (hu : ∀ i, u i ≫ p = u i) (hw : ∀ j, w j ≫ p = w j)
    (x : Fin A.N → ℂ) (b : J₀) :
    (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ R.superComp Mv Lf u w eqv s x b =
      R.superComp Mv Lf u w eqv s x b := by
  unfold superComp
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_smul]
  congr 1
  rcases a with i | j
  · exact R.evenComp_fix Mv p (u i) (hu i) b
  · exact R.oddComp_fix Mv Lf p (w j) (hw j) b

/-- **Every vector of the range of a projection at a pair is a component** when the components of the points
resolve the range. -/
theorem exists_superComp_range (hs : s ≠ 0) (p : R.w N ⟶ R.w N)
    (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)), h ≫ (p ▷ P.obj (b, t)) = h →
      h ≫ ((∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (w j) ≫ w j) ▷ P.obj (b, t)) = h)
    (b : J₀) (v : (R.fermionFibre Mv).pairFibre.Idx N b b → ℂ)
    (hv : (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ v = v) :
    ∃ x : Fin A.N → ℂ, v = R.superComp Mv Lf u w eqv s x b := by
  obtain ⟨c, c', hv'⟩ := R.comp_span_range Mv Lf u w p htot b v hv
  refine ⟨fun k => Sum.elim (fun i => s⁻¹ * c i) (fun j => s⁻¹ * c' j) (eqv.symm k), ?_⟩
  rw [hv']
  unfold superComp
  rw [Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, basisComp]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

variable (μ : F.homSpan (.tensor N N) N) {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (u i ⊗ₘ u j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • u k)
  (heo : ∀ i j, (λ_ f).inv ≫ (u i ⊗ₘ w j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • w k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (w i ⊗ₘ u j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • w k)
  (hoo : ∀ i j, ε.inv ≫ (w i ⊗ₘ w j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • u k)
  (hshape : ∀ a b k, M a b k ≠ 0 → ptPar a + ptPar b = ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))

include hee heo hoe hoo hshape hmulA in
/-- **The component of a central coordinate vector commutes with every vector of the range of a projection**
resolved by the points (Section 17, the vacuum range `N`; Lemma 17.27, type Q). -/
theorem superComp_central_range (hs : s ≠ 0) (p : R.w N ⟶ R.w N)
    (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)), h ≫ (p ▷ P.obj (b, t)) = h →
      h ≫ ((∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (w j) ≫ w j) ▷ P.obj (b, t)) = h)
    {c : Fin A.N → ℂ} (hcc : A.Central c) (b : J₀) (v : (R.fermionFibre Mv).pairFibre.Idx N b b → ℂ)
    (hv : (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ v = v) :
    (R.fermionFibre Mv).pairFibre.leftMul μ (R.superComp Mv Lf u w eqv s c b) b v =
      (R.fermionFibre Mv).pairFibre.leftMul μ v b (R.superComp Mv Lf u w eqv s c b) := by
  obtain ⟨x, rfl⟩ := R.exists_superComp_range Mv Lf u w eqv s hs p htot b v hv
  rw [leftMul_superComp Mv R Lf μ u w hee heo hoe hoo hshape eqv s hmulA,
    leftMul_superComp Mv R Lf μ u w hee heo hoe hoo hshape eqv s hmulA, hcc x]

end GeneratedReading

end SymPlGH.Evaluation.Symmetric

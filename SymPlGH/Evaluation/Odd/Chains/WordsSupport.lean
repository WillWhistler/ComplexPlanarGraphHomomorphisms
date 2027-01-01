module

public import SymPlGH.Evaluation.Odd.Chains.ShoreWords
public import SymPlGH.Evaluation.Odd.Chains.FullSupport
public import SymPlGH.Evaluation.Odd.Chains.BimUnitEnd
public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.BimTwist

/-!
# The full support of the wires in the word category and in the bimodules (Section 15 and Theorem 44.3)

Theorem 44.3 (`z_c W b ≠ 0` for every block `b` of `K` under `z_d`, by the rank
statement of Section 15), Section 15 (every `z_c` is a full projection, of rank
`m d_α` in the block over `M_(d_α)`), Section 15 (the inputs read in the word category).

* `ReadWords.SupportPairPreCore.WireSupport` (`SupportPairPre.WireSupport` on the core of the inputs): for the inputs of Section 15 in
  an opened category, `z_c Y e ≠ 0` for `Y ∈ {W, Wᵛ}`, every position `c` and every nonzero self-adjoint idempotent
  `e` of the unit;
* `ReadWords.Shores.inputsCore_fullSupport`, `ReadWords.SupportPairPreCore.toWords_fullSupport` and their forms with the
  resolutions of the identity `ReadWords.Shores.inputs_fullSupport`, `ReadWords.r195ToWords_fullSupport`: it is the
  full support of the wires of the chain data of the inputs read in the word category (`ChainCore.FullSupport`),
  for any two shores of the words: the maps of the word category are those of the opened category;
* `BimCat.support_of_trace`: in the bimodules over a reference, a central element `z` with
  `Tr_W(l(z) r(k)) = a τ(k)` for every `k`, `a ≠ 0` (the rank statement of Section 15), has `z W e ≠ 0` for
  every nonzero self-adjoint idempotent `e` of the unit: `e` is multiplication by a central projection `k`
  (`exists_central_projection`), and `τ(k)` is the trace of the projection `e`, nonzero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Decision.Spaces.Pair
open scoped ComplexOrder

universe u v

namespace ReadWords

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act' : ActualClass d}

/-- **The full support of the wires of the inputs** (Section 15): `z_c Y e ≠ 0` for `Y ∈ {W, Wᵛ}`, every position
`c` and every nonzero self-adjoint idempotent `e` of the unit. -/
structure SupportPairPreCore.WireSupport (I : SupportPairPreCore d act') : Prop where
  W : ∀ (c : Fin I.hL × Fin I.hR) (e : 𝟙_ C ⟶ 𝟙_ C), e ≫ e = e → d.adjoint e = e → e ≠ 0 →
    lact (I.zL c.1 ≫ I.zR c.2) I.Wi.W ≫ ract e I.Wi.W ≠ 0
  Wd : ∀ (c : Fin I.hL × Fin I.hR) (e : 𝟙_ C ⟶ 𝟙_ C), e ≫ e = e → d.adjoint e = e → e ≠ 0 →
    lact (I.zL c.1 ≫ I.zR c.2) I.Wi.Wd ≫ ract e I.Wi.Wd ≠ 0

/-- **The full support of the wires of the inputs** (Section 15), read on their core. -/
abbrev SupportPairPre.WireSupport (I : SupportPairPre d act') : Prop := I.toSupportPairPreCore.WireSupport

/-- **The full support of the wires read in the words of shores, positions without the resolution of the
identity**: the chain datum of any two shores of the words has full support when the wire of `C` has it at the
positions (`z_c Y e ≠ 0`). -/
theorem Shores.inputsCore_fullSupport {σ : Type} (Sh : Shores act' σ) (act : ActualClass (dagger Sh.read d))
    (cup_actual : Sh.liftWire.cup ∈ act.actual) (cap_actual : Sh.liftWire.cap ∈ act.actual)
    (seed_actual : Sh.liftWire.seed ∈ act.actual) {hL hR : ℕ} {zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)}
    {zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)} (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (zL_actual : ∀ i, Sh.hmU (zL i) ∈ act.actual) (zR_actual : ∀ j, Sh.hmU (zR j) ∈ act.actual)
    (left : ShoreData act Sh.liftWire Sh.liftDim (fun i => Sh.hmU (zL i)) (fun j => Sh.hmU (zR j)))
    (right : ShoreData act Sh.liftWire Sh.liftDim (fun j => Sh.hmU (zR j)) (fun i => Sh.hmU (zL i)))
    (finite : ActualFiniteRays act)
    (hW : ∀ (c : Fin hL × Fin hR) (e : 𝟙_ C ⟶ 𝟙_ C), e ≫ e = e → d.adjoint e = e → e ≠ 0 →
      lact (zL c.1 ≫ zR c.2) Sh.Wi.W ≫ ract e Sh.Wi.W ≠ 0)
    (hWd : ∀ (c : Fin hL × Fin hR) (e : 𝟙_ C ⟶ 𝟙_ C), e ≫ e = e → d.adjoint e = e → e ≠ 0 →
      lact (zL c.1 ≫ zR c.2) Sh.Wi.Wd ≫ ract e Sh.Wi.Wd ≠ 0) :
    (Sh.inputsCore act cup_actual cap_actual seed_actual zL_idem zR_idem zL_actual zR_actual left right
      finite).chainCore.FullSupport where
  W c e he hs hne h0 :=
    hW c e.hom (congrArg InducedCategory.Hom.hom he) (congrArg InducedCategory.Hom.hom hs)
      (fun h' => hne (InducedCategory.hom_ext h')) (by have h' := congrArg InducedCategory.Hom.hom h0; exact h')
  Wd c e he hs hne h0 :=
    hWd c e.hom (congrArg InducedCategory.Hom.hom he) (congrArg InducedCategory.Hom.hom hs)
      (fun h' => hne (InducedCategory.hom_ext h')) (by have h' := congrArg InducedCategory.Hom.hom h0; exact h')

/-- **The full support of the wires read in the words of shores**: the chain datum of any two shores of the words
has full support when the wire of `C` has it at the positions (`z_c Y e ≠ 0`). -/
theorem Shores.inputs_fullSupport {σ : Type} (Sh : Shores act' σ) (act : ActualClass (dagger Sh.read d))
    (cup_actual : Sh.liftWire.cup ∈ act.actual) (cap_actual : Sh.liftWire.cap ∈ act.actual)
    (seed_actual : Sh.liftWire.seed ∈ act.actual) {hL hR : ℕ} {zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)}
    {zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)} (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ C)) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ C))
    (zL_actual : ∀ i, Sh.hmU (zL i) ∈ act.actual) (zR_actual : ∀ j, Sh.hmU (zR j) ∈ act.actual)
    (left : ShoreData act Sh.liftWire Sh.liftDim (fun i => Sh.hmU (zL i)) (fun j => Sh.hmU (zR j)))
    (right : ShoreData act Sh.liftWire Sh.liftDim (fun j => Sh.hmU (zR j)) (fun i => Sh.hmU (zL i)))
    (finite : ActualFiniteRays act)
    (hW : ∀ (c : Fin hL × Fin hR) (e : 𝟙_ C ⟶ 𝟙_ C), e ≫ e = e → d.adjoint e = e → e ≠ 0 →
      lact (zL c.1 ≫ zR c.2) Sh.Wi.W ≫ ract e Sh.Wi.W ≠ 0)
    (hWd : ∀ (c : Fin hL × Fin hR) (e : 𝟙_ C ⟶ 𝟙_ C), e ≫ e = e → d.adjoint e = e → e ≠ 0 →
      lact (zL c.1 ≫ zR c.2) Sh.Wi.Wd ≫ ract e Sh.Wi.Wd ≠ 0) :
    (Sh.inputs act cup_actual cap_actual seed_actual zL_idem zR_idem zL_sum zR_sum zL_actual zR_actual left right
      finite).chainData.FullSupport :=
  Sh.inputsCore_fullSupport act cup_actual cap_actual seed_actual zL_idem zR_idem zL_actual zR_actual left right
    finite hW hWd

/-- **The full support of the wires read in the word category, positions without the resolution of the
identity**: the chain data of the inputs read in the words have full support when the inputs do. -/
theorem SupportPairPreCore.toWords_fullSupport (J : SupportPairPreCore d act') (act : ActualClass (dagger J.toShores.read d))
    (cup_actual : J.toShores.liftWire.cup ∈ act.actual) (cap_actual : J.toShores.liftWire.cap ∈ act.actual)
    (seed_actual : J.toShores.liftWire.seed ∈ act.actual)
    (zL_actual : ∀ i, J.toShores.hmU (J.zL i) ∈ act.actual) (zR_actual : ∀ j, J.toShores.hmU (J.zR j) ∈ act.actual)
    (left : J.toShores.ShoreActual false act) (right : J.toShores.ShoreActual true act)
    (finite : ActualFiniteRays act) (h : J.WireSupport) :
    (J.toWords act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).chainCore.FullSupport :=
  J.toShores.inputsCore_fullSupport act cup_actual cap_actual seed_actual J.zL_idem J.zR_idem zL_actual zR_actual
    (J.toShores.shoreToWords false act left) (J.toShores.shoreToWords true act right) finite h.W h.Wd

end ReadWords

namespace BimCat

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}

/-- The trace of a self-adjoint idempotent map of the unit is nonzero when the map is. -/
theorem trace_ne_zero_of_projection (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (he : e ≫ e = e) (hs : adj e = e)
    (hne : e ≠ 0) : (mat e).trace ≠ 0 := by
  have h1 : (mat e)ᴴ * mat e = mat e := by
    have hs' := congrArg BimHom.mat hs
    have he' := congrArg BimHom.mat he
    change (mat e)ᴴ = mat e at hs'
    change mat e * mat e = mat e at he'
    rw [hs', he']
  intro h0
  apply hne
  apply mat_injective
  rw [← h1] at h0
  exact (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).1 h0

/-- The trace of the left multiplication by an element of the reference is its trace. -/
theorem trace_leftMat (x : A) : (F.leftMat x).trace = F.τ x :=
  RefFrobenius.trace_leftMat F x

/-- **Full support from the rank statement** (Section 15): if `Tr_W(l(z) r(k)) = a τ(k)` for every `k`, with
`a ≠ 0`, then `z W e ≠ 0` for every nonzero self-adjoint idempotent `e` of the unit. -/
theorem support_of_trace (W : BimCat F) (z : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (a : ℂ) (ha : a ≠ 0)
    (htr : ∀ k : A, (mat (unitLeft z W) * W.bim.right (op k)).trace = a * F.τ k)
    (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (he : e ≫ e = e) (hs : adj e = e) (hne : e ≠ 0) :
    lact z W ≫ ract e W ≠ 0 := by
  obtain ⟨k, hk, -, -, hkc⟩ := exists_central_projection F e he hs
  have he' : e = centralUnit k hkc := mat_injective (by rw [hk]; rfl)
  have hτ : F.τ k ≠ 0 := by
    rw [← trace_leftMat, ← hk]
    exact trace_ne_zero_of_projection e he hs hne
  intro h0
  have h1 := congrArg (fun f => (mat f).trace) h0
  change (mat (unitLeft z W ≫ unitRight e W)).trace = (mat (0 : W ⟶ W)).trace at h1
  rw [mat_comp, he', mat_unitRight, Matrix.trace_mul_comm, htr] at h1
  change a * F.τ k = (0 : Matrix W.bim.ι W.bim.ι ℂ).trace at h1
  rw [Matrix.trace_zero] at h1
  exact mul_ne_zero ha hτ h1

end BimCat

end SymPlGH.Evaluation.Odd.Chains

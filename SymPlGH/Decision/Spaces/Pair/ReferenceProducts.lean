module

public import SymPlGH.Decision.Spaces.Pair.ColumnBound
public import SymPlGH.Evaluation.Odd.Chains.ChainData

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tuple bound from one reference

Lemma 42.3 (the all-pairs product conditions reduced to joins with one reference and the
insertion), (Theorems 43.9 and 44.4).

For a family `T` of supported partial isometries with a common support, read on the common support with zero
extensions, the products `τ_u ≫ adj τ_v` of all pairs and the products `τ_u ≫ adj τ_0` with one reference `τ_0`
generate the same positive semigroup when an insertion `ι ≠ 0` is fixed by every one-reference product and the
one-reference words lie on finitely many rays (`tupleClosure_eq_referenceWords`): the insertion fixes the scale,
and finiteness makes the inverse on the common support a positive word. So multiplication alone carries field
representatives from the one-reference joins to the whole all-pairs closure (`tupleInputs_of_reference`), with
no compatibility of the field embedding with adjoints, even for a field whose image is not closed under
conjugation. For the rows of a line this gives the two final inputs of `lineTuples_of_dims` at every supported
key, with a separate case for the zero support (`rowTupleInputs_of_reference`; at passages through the words of the
table, `WordPassages.rowTupleInputs_of_reference`). One actual realization of each
one-reference generator, at a boundary whose readings respect serial joins, gives the finite rays
(`referenceWords_finite_of_actual`), and an arbitrary family of full transports satisfying the product
hypotheses with one reference is finite of bounded size (`ncard_le_of_reference`).
-/

set_option autoImplicit false
noncomputable section

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory SymPlGH.Decision.GroupBound

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {A B I : BimCat F} {K₀ : Type*} [Field K₀]

/-- Positive words in matrices read against the same reference. -/
def referenceWords (T : Set (A ⟶ B)) (r : A ⟶ B) :=
  Subsemigroup.closure ((fun t => mat (t ≫ adj r)) '' T)

private theorem referenceWords_fix (T : Set (A ⟶ B)) (r : A ⟶ B)
    (ι : I ⟶ A) (hι : ∀ t ∈ T, ι ≫ t ≫ adj r = ι) :
    ∀ y ∈ referenceWords T r, y * mat ι = mat ι := by
  intro y hy
  induction hy using Subsemigroup.closure_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    rw [← mat_comp, hι t ht]
  | mul x y _ _ hx hy => rw [Matrix.mul_assoc, hy, hx]

/-- **The all-pairs closure is the closure of the one-reference products**: no product involving adjoints has
to be realized in physical coordinates. -/
theorem tupleClosure_eq_referenceWords (T : Set (A ⟶ B)) {r : A ⟶ B} (hr : r ∈ T)
    {e : A ⟶ A} (he : ∀ t ∈ T, t ≫ adj t = e)
    {f : B ⟶ B} (hf : ∀ t ∈ T, adj t ≫ t = f) (htf : ∀ t ∈ T, t ≫ f = t)
    (ι : I ⟶ A) (hι : ∀ t ∈ T, ι ≫ t ≫ adj r = ι) (hn : ι ≠ 0)
    (hfin : (projectiveRay ℂ '' (referenceWords T r : Set (Matrix A.bim.ι A.bim.ι ℂ))).Finite) :
    Subsemigroup.closure (tupleProducts T) = referenceWords T r := by
  let P (s t : A ⟶ B) := mat (s ≫ adj t)
  let S := referenceWords T r
  have gen (s) (hs : s ∈ T) : P s r ∈ S := Subsemigroup.subset_closure ⟨s, hs, rfl⟩
  have mul (s) (hs : s ∈ T) (t) (ht : t ∈ T) (u) : P t u * P s t = P s u := by
    unfold P
    rw [← mat_comp, Category.assoc, ← Category.assoc (adj t), hf t ht,
      ← Category.assoc, htf s hs]
  have finite : (S : Set _).Finite := finite_of_fixed_rays hfin
    (show mat ι ≠ 0 from fun h => hn (mat_injective (by rw [h, mat_zero]))) (referenceWords_fix T r ι hι)
  apply le_antisymm
  · apply Subsemigroup.closure_le.mpr
    rintro _ ⟨s, hs, t, ht, rfl⟩
    have undo : ∀ y ∈ S, P r t * (P t r * y) = y := by
      intro y hy
      induction hy using Subsemigroup.closure_induction with
      | mem y hy =>
        obtain ⟨u, hu, rfl⟩ := hy
        change P r t * (P t r * P u r) = P u r
        have et : P t t = P r r := by unfold P; rw [he t ht, he r hr]
        rw [← Matrix.mul_assoc, mul t ht r hr t, et, mul u hu r hr r]
      | mul x y _ _ hx _ => rw [← Matrix.mul_assoc (P t r), ← Matrix.mul_assoc (P r t) (P t r * x), hx]
    have maps : Set.MapsTo (fun x => P t r * x) (S : Set _) S :=
      fun _ hx => S.mul_mem (gen t ht) hx
    have inj : Set.InjOn (fun x => P t r * x) (S : Set _) := by
      intro x hx y hy he
      exact (undo x hx).symm.trans ((congrArg (P r t * ·) he).trans (undo y hy))
    obtain ⟨y, hy, he⟩ := ((finite.injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn (gen s hs)
    have eq : y = P s t := (undo y hy).symm.trans
      ((congrArg (P r t * ·) he).trans (mul s hs r hr t))
    change P s t ∈ S
    rw [← eq]
    exact hy
  · apply Subsemigroup.closure_mono
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, r, hr, rfl⟩

/-- **The last two premises of the tuple bound from a single reference**: only its one-step generators need
field coordinates. -/
theorem tupleInputs_of_reference (φ : K₀ →+* ℂ) (T : Set (A ⟶ B)) {r : A ⟶ B} (hr : r ∈ T)
    {e : A ⟶ A} (he : ∀ t ∈ T, t ≫ adj t = e)
    {f : B ⟶ B} (hf : ∀ t ∈ T, adj t ≫ t = f) (htf : ∀ t ∈ T, t ≫ f = t)
    (ι : I ⟶ A) (hι : ∀ t ∈ T, ι ≫ t ≫ adj r = ι) (hn : ι ≠ 0)
    (hfin : (projectiveRay ℂ '' (referenceWords T r : Set (Matrix A.bim.ι A.bim.ι ℂ))).Finite)
    (hgen : ∀ t ∈ T, ∃ (W : Matrix A.bim.ι A.bim.ι K₀) (c : ℂ), mat (t ≫ adj r) = c • W.map φ) :
    (projectiveRay ℂ '' (Subsemigroup.closure (tupleProducts T) : Set (Matrix A.bim.ι A.bim.ι ℂ))).Finite ∧
    ∀ y ∈ Subsemigroup.closure (tupleProducts T),
      ∃ (W : Matrix A.bim.ι A.bim.ι K₀) (c : ℂ), y = c • W.map φ := by
  rw [tupleClosure_eq_referenceWords T hr he hf htf ι hι hn hfin]
  refine ⟨hfin, ?_⟩
  intro y hy
  induction hy using Subsemigroup.closure_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    exact hgen t ht
  | mul x y _ _ hx hy =>
    obtain ⟨X, c, rfl⟩ := hx
    obtain ⟨Y, d, rfl⟩ := hy
    exact ⟨X * Y, c * d, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul]⟩

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {K₀ : Type*} [Field K₀] {Ξ : Type}
  {Xs : Ξ → DetectorPassage (BimCat.bimMonoidalDagger (F := F))} {T : LineData (BimCat F)}

namespace WordPassages

variable {T' : LineData (BimCat F)} {Xs : Ξ → WordPassages (BimCat.bimMonoidalDagger (F := F)) T'}

/-- **The two final inputs of `WordPassages.lineTuples_of_dims` at an arbitrary supported key**, at passages through
the words; the geometric assumption is needed only for nonzero support. -/
theorem rowTupleInputs_of_reference (φ : K₀ →+* ℂ) (proj : LineProj Xs)
    (g : T'.Gl) (h : T'.Lo g ⟶ T'.Lo g) (x : Ξ) (hs : LineSupport T' g h)
    (ξ : 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ w : T'.W, ξ ▷ T'.ob w ≫ ((Xs x).pass w).map = (λ_ (T'.ob w)).hom ≫ (ρ_ (T'.ob w)).inv ≫ T'.ob w ◁ ξ)
    (hι0 : h ≠ 0 → h ≫ (λ_ (T'.Lo g)).inv ≫ ξ ▷ T'.Lo g ≠ 0)
    (hdata : h ≠ 0 → ∃ r ∈ rowTuples Xs g h x,
      (projectiveRay ℂ '' (BimCat.referenceWords (rowTuples Xs g h x) r :
        Set (Matrix ((Xs x).obj ⊗ T'.Lo g).bim.ι ((Xs x).obj ⊗ T'.Lo g).bim.ι ℂ))).Finite ∧
      ∀ t ∈ rowTuples Xs g h x, ∃ (W : Matrix ((Xs x).obj ⊗ T'.Lo g).bim.ι
          ((Xs x).obj ⊗ T'.Lo g).bim.ι K₀) (c : ℂ), BimCat.mat (t ≫ BimCat.adj r) = c • W.map φ) :
    (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)) :
      Set (Matrix ((Xs x).obj ⊗ T'.Lo g).bim.ι ((Xs x).obj ⊗ T'.Lo g).bim.ι ℂ))).Finite ∧
    ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)),
      ∃ (W : Matrix ((Xs x).obj ⊗ T'.Lo g).bim.ι ((Xs x).obj ⊗ T'.Lo g).bim.ι K₀) (c : ℂ), y = c • W.map φ := by
  by_cases h0 : h = 0
  · have zero : ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs g h x)), y = 0 := by
      intro y hy
      induction hy using Subsemigroup.closure_induction with
      | mem y hy =>
        obtain ⟨_, ⟨e, c, _, hfix, _, rfl⟩, t, _, rfl⟩ := hy
        have hzero : e.ev = 0 := by simpa [h0] using hfix.symm
        simp [WordPassages.lineTuple, passTuple, hzero, BimCat.mat_zero]
      | mul a b _ _ ha _ => rw [ha, zero_mul]
    refine ⟨Set.Finite.image _ ((Set.finite_singleton 0).subset fun y hy => zero y hy), ?_⟩
    exact fun y hy => ⟨0, 0, by rw [zero y hy, zero_smul]⟩
  obtain ⟨e, c, hu, hfix, hsa, hc⟩ := hs
  have hi := idem_of_gram hu hfix hc
  obtain ⟨r, hr, hfin, hgen⟩ := hdata h0
  have facts : ∀ t ∈ rowTuples Xs g h x, ∃ (u : LineExpr T' g) (a : ℂ),
      u.ev ≫ BimCat.adj u.ev = a • h ∧ h ≫ u.ev = u.ev ∧ a ≠ 0 ∧ (starRingEnd ℂ) a = a ∧
      t = a⁻¹ • (Xs x).lineTuple u.ev := by
    rintro _ ⟨u, a, hU, hh, ha, rfl⟩
    exact ⟨u, a, hU, hh, ha, star_eq_of_gram hU hsa h0, rfl⟩
  refine BimCat.tupleInputs_of_reference φ _ hr (e := (Xs x).obj ◁ h) ?_
    (f := h ▷ (Xs x).obj) ?_ ?_ _ ?_ (hι0 h0) hfin hgen
  · intro t ht
    obtain ⟨u, a, hU, _, ha, hreal, rfl⟩ := facts t ht
    exact smul_passTuple_comp_adjoint (d := BimCat.bimMonoidalDagger) (p := (Xs x).pass u.wd) hU hi ha hreal
      (proj g u x)
  · intro t ht
    obtain ⟨u, a, hU, _, ha, hreal, rfl⟩ := facts t ht
    exact adjoint_comp_smul_passTuple (d := BimCat.bimMonoidalDagger) (p := (Xs x).pass u.wd) hU hi ha hreal
      (proj g u x)
  · intro t ht
    obtain ⟨u, a, hU, hh, ha, hreal, rfl⟩ := facts t ht
    have hA := adjoint_comp_smul_passTuple (d := BimCat.bimMonoidalDagger) (p := (Xs x).pass u.wd) hU hi ha hreal
      (proj g u x)
    have ht' := passTuple_product_comp (d := BimCat.bimMonoidalDagger) (p := (Xs x).pass u.wd) (c := a) hA hh hsa
    rwa [Category.assoc, hA] at ht'
  · intro t ht
    obtain ⟨u, a, hU, _, ha, hreal, rfl⟩ := facts t ht
    obtain ⟨v, b, hV, _, hb, hreal', rfl⟩ := facts r hr
    exact insert_comp_passTuple_product (d := BimCat.bimMonoidalDagger) (p := (Xs x).pass u.wd)
      (p₀ := (Xs x).pass v.wd) hU hi ha hreal hV hb hreal' (proj g v x) (hξ _) (hξ _)

end WordPassages

/-- **The two final inputs of `lineTuples_of_dims` at an arbitrary supported key**; the geometric assumption is
needed only for nonzero support. -/
theorem rowTupleInputs_of_reference (φ : K₀ →+* ℂ) (proj : LineProj Xs T)
    (g : T.Gl) (h : T.Lo g ⟶ T.Lo g) (x : Ξ) (hs : LineSupport T g h)
    (ξ : 𝟙_ (BimCat F) ⟶ (Xs x).obj)
    (hξ : ∀ W : BimCat F, ξ ▷ W ≫ (Xs x).pass W = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ ξ)
    (hι0 : h ≠ 0 → h ≫ (λ_ (T.Lo g)).inv ≫ ξ ▷ T.Lo g ≠ 0)
    (hdata : h ≠ 0 → ∃ r ∈ rowTuples Xs T g h x,
      (projectiveRay ℂ '' (BimCat.referenceWords (rowTuples Xs T g h x) r :
        Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite ∧
      ∀ t ∈ rowTuples Xs T g h x, ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι
          ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), BimCat.mat (t ≫ BimCat.adj r) = c • W.map φ) :
    (projectiveRay ℂ '' (Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)) :
      Set (Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι ℂ))).Finite ∧
    ∀ y ∈ Subsemigroup.closure (BimCat.tupleProducts (rowTuples Xs T g h x)),
      ∃ (W : Matrix ((Xs x).obj ⊗ T.Lo g).bim.ι ((Xs x).obj ⊗ T.Lo g).bim.ι K₀) (c : ℂ), y = c • W.map φ :=
  WordPassages.rowTupleInputs_of_reference (Xs := fun x => (Xs x).atWords T) φ proj g h x hs ξ (fun w => hξ (T.ob w))
    hι0 hdata

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {A B : BimCat F}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C}

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Module

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {A B I : BimCat F} {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

/-- **The bound for an arbitrary family of full transports** (for instance only the lifts surviving restriction),
with every product hypothesis at one reference; the empty family needs no reference and no insertion. -/
theorem ncard_le_of_reference (φ : K₀ →+* ℂ) (T : Set (A ⟶ B))
    {e : A ⟶ A} (he : ∀ t ∈ T, t ≫ adj t = e)
    {f : B ⟶ B} (hf : ∀ t ∈ T, adj t ≫ t = f) (htf : ∀ t ∈ T, t ≫ f = t)
    (ι : I ⟶ A)
    (hdata : T.Nonempty → ι ≠ 0 ∧
      (∃ (W : Matrix A.bim.ι I.bim.ι K₀) (μ : ℂ), mat ι = μ • W.map φ) ∧
      ∃ r ∈ T, (∀ t ∈ T, ι ≫ t ≫ adj r = ι) ∧
        (projectiveRay ℂ '' (referenceWords T r : Set (Matrix A.bim.ι A.bim.ι ℂ))).Finite ∧
        ∀ t ∈ T, ∃ (W : Matrix A.bim.ι A.bim.ι K₀) (c : ℂ), mat (t ≫ adj r) = c • W.map φ) :
    T.Finite ∧ T.ncard ≤ 3 ^ (finrank ℚ K₀ * Fintype.card A.bim.ι ^ 2) := by
  rcases Set.eq_empty_or_nonempty T with h | h
  · rw [h, Set.ncard_empty]
    exact ⟨Set.finite_empty, Nat.zero_le _⟩
  obtain ⟨hn, ⟨W, μ, hw⟩, r, hr, hι, hfin, hgen⟩ := hdata h
  obtain ⟨hfinite, hrep⟩ := tupleInputs_of_reference φ T hr he hf htf ι hι hn hfin hgen
  refine ncard_le_of_tuples φ T e f he hf htf ?_ ι ?_ hn hfinite hrep hw
  · intro t ht
    rw [← he t ht, Category.assoc, hf t ht, htf t ht]
  · intro s hs t ht
    apply mat_injective
    rw [mat_comp]
    apply referenceWords_fix T r ι hι
    rw [← tupleClosure_eq_referenceWords T hr he hf htf ι hι hn hfin]
    exact Subsemigroup.subset_closure ⟨s, hs, t, ht, rfl⟩

end SymPlGH.Evaluation.Odd.Chains.BimCat

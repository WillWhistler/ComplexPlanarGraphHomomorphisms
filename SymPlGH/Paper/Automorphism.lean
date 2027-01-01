module

public import SymPlGH.Paper.Statement.LiftTransport
public import SymPlGH.Paper.NormalForm.TypesSheet

/-!
# Automorphisms of the algebraic numbers

A field automorphism `τ` of `ℂ` maps the algebraic numbers onto themselves, so it restricts to an
automorphism of `Qbar` along the fixed embedding (`exists_qbarEquiv_restrict`). Applying `τ` to
every entry keeps the ingredients of the classification:

* roots of unity go to roots of unity, and the Hadamard identity `∑ k, H a k * (H b k)⁻¹ = m δ a b`
  is an identity of field operations, so a twinned Hadamard matrix goes to a twinned Hadamard
  matrix, with `τ` of its core as core (`TwinnedHadamard.map`, `nonempty_twinnedHadamard_map_iff`);
* finite type is kept by every embedding of fields (`SymPlGH.Paper.finiteType_map_iff`), so it is
  kept by `τ` (`finiteType_qbarEquiv_iff`), and finite type over the field of a presentation is
  finite type of the matrix over `Qbar` (`hasFiniteType_iff`).

Two presentations with the same matrix code have fields isomorphic by an isomorphism carrying one
matrix to the other, and their matrices in `Qbar` differ by an automorphism
(`exists_qbarEquiv_of_matrixCode_eq`). Hence every property of matrices over `Qbar` that is kept by
automorphisms is a property of the code (`iff_of_matrixCode_eq`).
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

/-! ### Automorphisms of `Qbar` -/

/-- Every ring endomorphism of the algebraic numbers is bijective. -/
theorem qbarHom_bijective (g : Qbar →+* Qbar) : Function.Bijective g :=
  Algebra.IsAlgebraic.algHom_bijective g.toRatAlgHom

/-- Every ring endomorphism of the algebraic numbers, as an automorphism. -/
noncomputable def qbarEquivOfHom (g : Qbar →+* Qbar) : Qbar ≃+* Qbar :=
  RingEquiv.ofBijective g (qbarHom_bijective g)

@[simp] theorem qbarEquivOfHom_apply (g : Qbar →+* Qbar) (x : Qbar) : qbarEquivOfHom
    g x = g x := rfl

/-- Every embedding of the algebraic numbers into `ℂ` is the fixed embedding after an automorphism
of the algebraic numbers. -/
theorem exists_qbarEquiv_of_complex (φ : Qbar →+* ℂ) :
    ∃ τ : Qbar ≃+* Qbar, ∀ x, SymPlGH.Bridge.qbarComplexEmbedding (τ x) = φ x := by
  have alg : ∀ x : Qbar, IsAlgebraic ℚ (φ x) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic x).algHom φ.toRatAlgHom
  choose g hg using fun x => SymPlGH.Statement.qbarEmbed_surjective_on_algebraic
    SymPlGH.Bridge.qbarComplexEmbedding (φ x) (alg x)
  have inj := SymPlGH.Bridge.qbarComplexEmbedding.injective
  let G : Qbar →+* Qbar :=
    { toFun := g
      map_one' := inj (by rw [hg, map_one, map_one])
      map_mul' := fun x y => inj (by rw [hg, map_mul, map_mul, hg, hg])
      map_zero' := inj (by rw [hg, map_zero, map_zero])
      map_add' := fun x y => inj (by rw [hg, map_add, map_add, hg, hg]) }
  exact ⟨qbarEquivOfHom G, fun x => hg x⟩

/-- **An automorphism of `ℂ` restricts to the algebraic numbers**: along the fixed embedding of
`Qbar` into `ℂ` it is an automorphism of `Qbar`. -/
theorem exists_qbarEquiv_restrict (τ : ℂ ≃+* ℂ) :
    ∃ τ' : Qbar ≃+* Qbar, ∀ x, SymPlGH.Bridge.qbarComplexEmbedding (τ' x) =
      τ (SymPlGH.Bridge.qbarComplexEmbedding x) :=
  exists_qbarEquiv_of_complex ((τ : ℂ →+* ℂ).comp SymPlGH.Bridge.qbarComplexEmbedding)

/-- Two embeddings of an exact field into the algebraic numbers differ by an automorphism. -/
theorem exists_qbarEquiv_of_field (F : ExactFieldPresentation) (σ : F.K →+* Qbar) :
    ∃ τ : Qbar ≃+* Qbar, ∀ x, τ (F.intoQbar x) = σ x := by
  obtain ⟨φ, hφ⟩ := exists_qbar_complex F (SymPlGH.Bridge.qbarComplexEmbedding.comp σ)
  obtain ⟨τ, hτ⟩ := exists_qbarEquiv_of_complex φ
  exact ⟨τ, fun x => SymPlGH.Bridge.qbarComplexEmbedding.injective ((hτ _).trans (hφ x))⟩

/-! ### Roots of unity and Hadamard matrices -/

/-- An automorphism maps roots of unity exactly onto roots of unity. -/
theorem isRootOfUnity_map_iff (τ : Qbar ≃+* Qbar) {z : Qbar} :
    IsRootOfUnity (τ z) ↔ IsRootOfUnity z := by
  refine ⟨fun h => ?_, fun h => h.map_qbar (τ : Qbar →+* Qbar)⟩
  have := h.map_qbar (τ.symm : Qbar →+* Qbar)
  simpa using this

/-- An endomorphism of the algebraic numbers keeps complex Hadamard matrices with root-of-unity
entries. -/
theorem IsButsonHadamard.map_qbar (τ : Qbar →+* Qbar) {m : ℕ} {H : Matrix (Fin m) (Fin m) Qbar}
    (hH : IsButsonHadamard H) : IsButsonHadamard (H.map τ) := by
  refine ⟨fun a b => (hH.1 a b).map_qbar τ, fun a b => ?_⟩
  have h := congrArg τ (hH.2 a b)
  simp only [map_sum, map_mul, map_inv₀] at h
  simp only [Matrix.map_apply]
  rw [h]
  split_ifs <;> simp

/-- **A twinned Hadamard matrix goes to a twinned Hadamard matrix** under an endomorphism `τ` of the
algebraic numbers; its core is `τ` of the core, with the same twin classes. -/
def TwinnedHadamard.map {q : ℕ} {M : Fin q → Fin q → Qbar} (L : TwinnedHadamard M)
    (τ : Qbar →+* Qbar) : TwinnedHadamard fun x y => τ (M x y) where
  order := L.order
  order_pos := L.order_pos
  core := L.core.map τ
  core_hadamard := L.core_hadamard.map_qbar τ
  core_symmetric a b := by simp only [Matrix.map_apply, L.core_symmetric]
  twinClass := L.twinClass
  twinSize := L.twinSize
  twinSize_pos := L.twinSize_pos
  twinClass_card := L.twinClass_card
  scale := τ L.scale
  scale_ne_zero := (map_ne_zero τ).2 L.scale_ne_zero
  phase x := τ (L.phase x)
  phase_root x := (L.phase_root x).map_qbar τ
  entry x y := by rw [L.entry]; simp only [map_mul, Matrix.map_apply]

theorem TwinnedHadamard.map_core {q : ℕ} {M : Fin q → Fin q → Qbar} (L : TwinnedHadamard M)
    (τ : Qbar →+* Qbar) : (L.map τ).core = L.core.map τ := rfl

/-- **A twinned Hadamard block goes to a twinned Hadamard block** under an endomorphism `τ` of the
algebraic numbers; its core is `τ` of the core. -/
def TwinnedHadamardBlock.map {l r : ℕ} {B : Fin l → Fin r → Qbar} (L : TwinnedHadamardBlock B)
    (τ : Qbar →+* Qbar) : TwinnedHadamardBlock fun x y => τ (B x y) where
  order := L.order
  order_pos := L.order_pos
  core := L.core.map τ
  core_hadamard := L.core_hadamard.map_qbar τ
  rowClass := L.rowClass
  colClass := L.colClass
  rowSize := L.rowSize
  colSize := L.colSize
  rowSize_pos := L.rowSize_pos
  colSize_pos := L.colSize_pos
  rowClass_card := L.rowClass_card
  colClass_card := L.colClass_card
  scale := τ L.scale
  scale_ne_zero := (map_ne_zero τ).2 L.scale_ne_zero
  rowPhase x := τ (L.rowPhase x)
  colPhase y := τ (L.colPhase y)
  rowPhase_root x := (L.rowPhase_root x).map_qbar τ
  colPhase_root y := (L.colPhase_root y).map_qbar τ
  entry x y := by rw [L.entry]; simp only [map_mul, Matrix.map_apply]

theorem TwinnedHadamardBlock.map_core {l r : ℕ} {B : Fin l → Fin r → Qbar}
    (L : TwinnedHadamardBlock B) (τ : Qbar →+* Qbar) : (L.map τ).core = L.core.map τ := rfl

/-- A matrix is a twinned Hadamard matrix exactly when its image under an automorphism is. -/
theorem nonempty_twinnedHadamard_map_iff (τ : Qbar ≃+* Qbar) {q : ℕ} (M : Fin q → Fin q → Qbar) :
    Nonempty (TwinnedHadamard fun x y => τ (M x y)) ↔ Nonempty (TwinnedHadamard M) := by
  refine ⟨fun ⟨L⟩ => ?_, fun ⟨L⟩ => ⟨L.map (τ : Qbar →+* Qbar)⟩⟩
  have e : (fun x y => (τ.symm : Qbar →+* Qbar) (τ (M x y))) = M := by
    funext x y
    simp
  exact e ▸ ⟨L.map (τ.symm : Qbar →+* Qbar)⟩

/-- A rectangular block is a twinned Hadamard block exactly when its image under an automorphism is.
    -/
theorem nonempty_twinnedHadamardBlock_map_iff (τ : Qbar ≃+* Qbar) {l r : ℕ}
    (B : Fin l → Fin r → Qbar) :
    Nonempty (TwinnedHadamardBlock fun x y => τ (B x y)) ↔ Nonempty (TwinnedHadamardBlock B) := by
  refine ⟨fun ⟨L⟩ => ?_, fun ⟨L⟩ => ⟨L.map (τ : Qbar →+* Qbar)⟩⟩
  have e : (fun x y => (τ.symm : Qbar →+* Qbar) (τ (B x y))) = B := by
    funext x y
    simp
  exact e ▸ ⟨L.map (τ.symm : Qbar →+* Qbar)⟩

/-! ### Finite type under automorphisms -/

/-- **Finite type is invariant under automorphisms of the algebraic numbers.** -/
theorem finiteType_qbarEquiv_iff (τ : Qbar ≃+* Qbar) {C : Type} [Fintype C] (M : Matrix C C Qbar) :
    FiniteType (M.map τ) ↔ FiniteType M :=
  SymPlGH.Paper.finiteType_map_iff M (τ : Qbar →+* Qbar)

/-- **Finite type of a bipartite block is invariant under automorphisms of the algebraic numbers.**
    -/
theorem finiteTypeBlock_qbarEquiv_iff (τ : Qbar ≃+* Qbar) {L R : Type} [Fintype L] [Fintype R]
    (B : Matrix L R Qbar) : FiniteTypeBlock (B.map τ) ↔ FiniteTypeBlock B :=
  SymPlGH.Paper.finiteTypeBlock_map_iff B (τ : Qbar →+* Qbar)

/-- Finite type of a presentation, over its field, is finite type of its matrix over `Qbar`. -/
theorem hasFiniteType_iff {q : ℕ} (P : Presentation q) :
    HasFiniteType P ↔ FiniteType (Matrix.of P.denotation.table) :=
  (SymPlGH.Paper.finiteType_map_iff (Matrix.of P.interaction.table) P.field.intoQbar).symm

/-- Finite type of a block over an exact field is finite type of its image in `Qbar`. -/
theorem hasFiniteTypeBlock_iff {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    HasFiniteTypeBlock F B ↔ FiniteTypeBlock (Matrix.of fun x y => F.intoQbar (B x y)) :=
  (SymPlGH.Paper.finiteTypeBlock_map_iff (Matrix.of B) F.intoQbar).symm

/-! ### The matrix code determines the matrix up to an automorphism -/

theorem ratCode_injective : Function.Injective ratCode := by
  intro a b h
  simp only [ratCode, Prod.mk.injEq] at h
  exact Rat.ext h.1 h.2

theorem ofFn_eq_ofFn {α : Type} {m n : ℕ} {f : Fin m → α} {g : Fin n → α}
    (h : List.ofFn f = List.ofFn g) (hd : m = n) (k : Fin m) : g (finCongr hd k) = f k := by
  subst hd
  rw [List.ofFn_injective h]
  simp

/-- The coordinates of an element followed by the coordinate vectors. -/
theorem sum_coordinates_basis (F : ExactFieldPresentation) (x : F.K) :
    ∑ i, F.coordinates x i • basis F i = x := by
  apply F.coordinates.injective
  rw [map_sum]
  funext k
  simp [basis, Finset.sum_apply, Pi.single_apply]

/-- The `ℚ`-linear isomorphism between two exact fields of one dimension that matches coordinates.
    -/
noncomputable def coordinateEquiv (F G : ExactFieldPresentation) (hd : F.dimension = G.dimension) :
    F.K ≃ₗ[ℚ] G.K :=
  F.coordinates ≪≫ₗ LinearEquiv.funCongrLeft ℚ ℚ (finCongr hd).symm ≪≫ₗ G.coordinates.symm

theorem coordinates_coordinateEquiv (F G : ExactFieldPresentation) (hd : F.dimension = G.dimension)
    (x : F.K) (k : Fin F.dimension) :
    G.coordinates (coordinateEquiv F G hd x) (finCongr hd k) = F.coordinates x k := by
  simp [coordinateEquiv, LinearEquiv.funCongrLeft_apply]

theorem coordinateEquiv_eq_of_valueCode {F G : ExactFieldPresentation}
    (hd : F.dimension = G.dimension) {x : F.K} {y : G.K} (h : valueCode F x = valueCode G y) :
    coordinateEquiv F G hd x = y := by
  apply G.coordinates.injective
  funext k'
  obtain ⟨k, rfl⟩ := (finCongr hd).surjective k'
  rw [coordinates_coordinateEquiv]
  exact (ratCode_injective (ofFn_eq_ofFn h hd k)).symm

theorem coordinateEquiv_basis (F G : ExactFieldPresentation) (hd : F.dimension = G.dimension)
    (i : Fin F.dimension) : coordinateEquiv F G hd (basis F i) = basis G (finCongr hd i) := by
  apply G.coordinates.injective
  funext k'
  obtain ⟨k, rfl⟩ := (finCongr hd).surjective k'
  rw [coordinates_coordinateEquiv]
  simp only [basis, LinearEquiv.apply_symm_apply, Pi.single_apply, (finCongr hd).injective.eq_iff]

/-- **The matrix code determines the field and the matrix up to isomorphism**: two presentations
with one code have a field isomorphism carrying the entries of one to those of the other. -/
theorem exists_ringEquiv_of_matrixCode_eq {q : ℕ} (P Q : Presentation q)
    (h : matrixCode P = matrixCode Q) :
    ∃ e : P.field.K ≃+* Q.field.K, ∀ i j, e (P.interaction.table i j) =
      Q.interaction.table i j := by
  simp only [matrixCode, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hd : P.field.dimension = Q.field.dimension := by
    simpa [valueCode] using congrArg List.length h1
  let c := coordinateEquiv P.field Q.field hd
  have hb : ∀ i j, c (basis P.field i * basis P.field j) =
    c (basis P.field i) * c (basis P.field j) := by
    intro i j
    rw [coordinateEquiv_basis, coordinateEquiv_basis]
    apply coordinateEquiv_eq_of_valueCode
    have hi := ofFn_eq_ofFn h2 hd i
    exact (ofFn_eq_ofFn hi.symm hd j).symm
  have hmul : ∀ x y, c (x * y) = c x * c y := by
    intro x y
    rw [← sum_coordinates_basis P.field x, ← sum_coordinates_basis P.field y]
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm, map_sum, map_smul, hb]
  refine ⟨{ c.toEquiv with map_mul' := hmul, map_add' := c.map_add }, fun i j => ?_⟩
  apply coordinateEquiv_eq_of_valueCode
  have hi := congrFun (List.ofFn_injective h3) i
  exact congrFun (List.ofFn_injective hi) j

/-- **Two presentations with one matrix code have matrices in `Qbar` that differ by an automorphism
of the algebraic numbers.** -/
theorem exists_qbarEquiv_of_matrixCode_eq {q : ℕ} (P Q : Presentation q)
    (h : matrixCode P = matrixCode Q) :
    ∃ τ : Qbar ≃+* Qbar, ∀ i j, Q.denotation.table i j = τ (P.denotation.table i j) := by
  obtain ⟨e, he⟩ := exists_ringEquiv_of_matrixCode_eq P Q h
  obtain ⟨τ, hτ⟩ := exists_qbarEquiv_of_field P.field
    (Q.field.intoQbar.comp (e : P.field.K →+* Q.field.K))
  refine ⟨τ, fun i j => ?_⟩
  show Q.field.intoQbar (Q.interaction.table i j) = τ (P.field.intoQbar (P.interaction.table i j))
  rw [hτ, RingHom.comp_apply]
  exact congrArg Q.field.intoQbar (he i j).symm

/-- **A property of matrices kept by automorphisms of the algebraic numbers is a property of the
matrix code.** -/
theorem iff_of_matrixCode_eq {q : ℕ} (Φ : (Fin q → Fin q → Qbar) → Prop)
    (hΦ : ∀ (τ : Qbar ≃+* Qbar) (M : Fin q → Fin q → Qbar), Φ (fun x y => τ (M x y)) ↔ Φ M)
    {P Q : Presentation q} (h : matrixCode P = matrixCode Q) :
    Φ P.denotation.table ↔ Φ Q.denotation.table := by
  obtain ⟨τ, hτ⟩ := exists_qbarEquiv_of_matrixCode_eq P Q h
  have e : Q.denotation.table = fun x y => τ (P.denotation.table x y) :=
    funext fun x => funext (hτ x)
  rw [e, hΦ]

/-- Whether the matrix of a presentation is a twinned Hadamard matrix depends only on its code. -/
theorem isTwinnedHadamard_iff_of_matrixCode_eq {q : ℕ} {P Q : Presentation q}
    (h : matrixCode P = matrixCode Q) : IsTwinnedHadamard P ↔ IsTwinnedHadamard Q :=
  iff_of_matrixCode_eq (fun M => Nonempty (TwinnedHadamard M))
    (fun τ M => nonempty_twinnedHadamard_map_iff τ M) h

/-- Finite type of the matrix of a presentation depends only on its code. -/
theorem hasFiniteType_iff_of_matrixCode_eq {q : ℕ} {P Q : Presentation q}
    (h : matrixCode P = matrixCode Q) : HasFiniteType P ↔ HasFiniteType Q := by
  rw [hasFiniteType_iff, hasFiniteType_iff]
  exact iff_of_matrixCode_eq (fun M => FiniteType (Matrix.of M))
    (fun τ M => finiteType_qbarEquiv_iff τ (Matrix.of M)) h

end SymPlGH.Paper

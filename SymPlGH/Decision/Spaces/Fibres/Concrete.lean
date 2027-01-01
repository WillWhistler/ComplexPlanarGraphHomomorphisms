module

public import SymPlGH.Decision.Spaces.Fibres.Statement
public import SymPlGH.Decision.Spaces.Fibres.SwapSymmetry
public import SymPlGH.Decision.Spaces.JointCriterion
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order

/-!
# The concrete symmetric category of Lemma 43.1 and its ordinary reading

Lemma 43.1, a uniform finite computation for a symmetry, with the ordinary fibres and their sizes, for Hilbert
spaces (`K = ℂ`, so the unit is simple and
`k = 1`).

The concrete data read the generators of `Std G` on `p` coordinates per letter
(`cr`): the given maps, two cups `s : 1 → D D̄`, `r : 1 → D̄ D`, their caps and
the swaps of letters, as arbitrary matrices. `ConcreteChecks` are the checks of
Lemma 43.1: the swap checks (`SwapChecks`: unitary, involutive, every letter
slides through every generator, including the braid equations), the caps are
the adjoint cups, both snakes, and the swap carries one cup to the other.

The generated maps then form a symmetric category (`Fibres.swapSymmetric`)
satisfying the hypotheses of `OrdinaryFibreStatement`: finite-dimensional Hom
spaces, the trace as faithful positive functional (`traceRowState`), a
scalar-simple unit, unitary symmetry, and the size bound `p ^ wlen U` for the
states on a word (`finrank_states_le`). The ordinary fibre therefore gives an
ordinary reading `t` of the given maps in a dimension `n ≤ p` and an injective
linear map `Φ` on the generated maps with `Φ (D at cr) = D at t` for every
diagram (`exists_ordinaryReading`). As a consequence, a list of diagrams whose
ordinary values span all compatible maps at every reading of dimension at most
`p` spans the concrete generated maps (`homSpan_le_span`): this is the last
step of the uniform span lemma.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Fibres

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening
open Words Word OrderedCoordinateMatrix
open scoped Matrix Kronecker ComplexOrder

section GenericIso

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Conjugating a tensor of maps by tensors of isomorphisms is the tensor of the conjugated maps. -/
theorem conj_tensorIso {X X' Y Y' Z Z' W W' : C} (eX : X' ≅ X) (eY : Y' ≅ Y) (eZ : Z' ≅ Z)
    (eW : W' ≅ W) (f : X ⟶ Y) (g : Z ⟶ W) :
    (eX ⊗ᵢ eZ).hom ≫ (f ⊗ₘ g) ≫ (eY ⊗ᵢ eW).inv = (eX.hom ≫ f ≫ eY.inv) ⊗ₘ (eZ.hom ≫ g ≫ eW.inv) := by
  rw [tensorIso_hom, tensorIso_inv, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

/-- Conjugating the associator by tensors of isomorphisms gives the associator. -/
theorem conj_associator {X X' Y Y' Z Z' : C} (eX : X' ≅ X) (eY : Y' ≅ Y) (eZ : Z' ≅ Z) :
    ((eX ⊗ᵢ eY) ⊗ᵢ eZ).hom ≫ (α_ X Y Z).hom ≫ (eX ⊗ᵢ (eY ⊗ᵢ eZ)).inv = (α_ X' Y' Z').hom := by
  rw [tensorIso_hom, tensorIso_hom, associator_naturality_assoc, tensorIso_inv, tensorIso_inv,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp

/-- Conjugating the left unitor by an isomorphism gives the left unitor. -/
theorem conj_leftUnitor {X X' : C} (eX : X' ≅ X) :
    (Iso.refl (𝟙_ C) ⊗ᵢ eX).hom ≫ (λ_ X).hom ≫ eX.inv = (λ_ X').hom := by
  rw [tensorIso_hom, Iso.refl_hom, id_tensorHom, leftUnitor_naturality_assoc]
  simp

/-- Conjugating the right unitor by an isomorphism gives the right unitor. -/
theorem conj_rightUnitor {X X' : C} (eX : X' ≅ X) :
    (eX ⊗ᵢ Iso.refl (𝟙_ C)).hom ≫ (ρ_ X).hom ≫ eX.inv = (ρ_ X').hom := by
  rw [tensorIso_hom, Iso.refl_hom, tensorHom_id, rightUnitor_naturality_assoc]
  simp

/-- Conjugating by identities does nothing. -/
theorem conj_refl_tensor {A B Z : C} (f : Z ⟶ A ⊗ B) :
    (Iso.refl Z).hom ≫ f ≫ (Iso.refl A ⊗ᵢ Iso.refl B).inv = f := by
  simp

/-- Conjugating by tensors of identities does nothing. -/
theorem conj_refl_tensor₂ {A B A' B' : C} (f : A ⊗ B ⟶ A' ⊗ B') :
    (Iso.refl A ⊗ᵢ Iso.refl B).hom ≫ f ≫ (Iso.refl A' ⊗ᵢ Iso.refl B').inv = f := by
  simp

omit [MonoidalCategory C] in
/-- Conjugation by isomorphisms is compatible with composition. -/
theorem conj_comp {X X' Y Y' Z Z' : C} (eX : X' ≅ X) (eY : Y' ≅ Y) (eZ : Z' ≅ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    eX.hom ≫ (f ≫ g) ≫ eZ.inv = (eX.hom ≫ f ≫ eY.inv) ≫ (eY.hom ≫ g ≫ eZ.inv) := by
  simp

end GenericIso

/-- The conjugate transpose of the coevaluation matrix is the row of the diagonal delta. -/
theorem coevM_conjTranspose {n : ℕ} :
    (coevM (Equiv.refl (Fin n)))ᴴ =
      Matrix.of fun (_ : Unit) (q : Fin n × Fin n) => if q.1 = q.2 then (1 : ℂ) else 0 := by
  ext u q
  simp only [coevM, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.refl_apply]
  split_ifs with hq <;> simp [hq]

variable {G : Word Bool → Word Bool → Type} {p : ℕ}

/-- The concrete alphabet: the generators of `Std G` read on `p` coordinates per letter. -/
abbrev concrete (cr : ∀ {X Y : Word Bool}, Std G X Y → Mat (fun _ : Bool => p) X Y) :
    Alphabet Bool :=
  reading (Std G) cr

variable (cr : ∀ {X Y : Word Bool}, Std G X Y → Mat (fun _ : Bool => p) X Y)

/-- The letters `D = V true` and `D̄ = V false` among the generated maps. -/
abbrev letterObj (b : Bool) : Obj (concrete cr) := ⟨.letter b⟩

/-- The supplied swaps as generated maps. -/
def concreteSwap (a b : Bool) :
    (Obj.mk (.letter a) : Obj (concrete cr)) ⊗ (Obj.mk (.letter b) : Obj (concrete cr)) ⟶
      (Obj.mk (.letter b) : Obj (concrete cr)) ⊗ (Obj.mk (.letter a) : Obj (concrete cr)) :=
  Obj.ofMem (cr (Std.flip a b)) ((concrete cr).gen_mem (Std.flip a b))

/-- The supplied cup `s : 1 → D D̄`. -/
def cupS : 𝟙_ (Obj (concrete cr)) ⟶ letterObj cr true ⊗ letterObj cr false :=
  Obj.ofMem (cr (Std.coev true)) ((concrete cr).gen_mem (Std.coev true))

/-- The supplied cup `r : 1 → D̄ D`. -/
def cupR : 𝟙_ (Obj (concrete cr)) ⟶ letterObj cr false ⊗ letterObj cr true :=
  Obj.ofMem (cr (Std.coev false)) ((concrete cr).gen_mem (Std.coev false))

/-- **The checks of Lemma 43.1** on the concrete symmetry: the swap checks, the caps
are the adjoint cups, both snake equations, and the swap carries `s` to `r`. -/
structure ConcreteChecks : Prop where
  swaps : SwapChecks (concreteSwap cr)
  caps : ∀ b : Bool, cr (Std.ev b) = (cr (Std.coev (!b)))ᴴ
  cups : ConjugateCups (Obj (concrete cr)) (Obj.monoidalDagger (concrete cr)) (letterObj cr)
    (cupR cr) (cupS cr)
  exchanged : cupS cr ≫ concreteSwap cr true false = cupR cr

section Setting

variable {L : Type} (F : Alphabet L)

/-- `X ⟶ Y` is finite-dimensional over `ℂ`. -/
instance obj_finiteDimensional (X Y : Obj F) : FiniteDimensional ℂ (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional ℂ (F.homSpan X.word Y.word))

/-- **The trace** as faithful positive functional on the endomorphisms of a word. -/
def traceRowState (X : Obj F) : (Obj.monoidalDagger F).toComplexDagger.RowState X where
  functional :=
    { toFun := fun f => Matrix.trace (Obj.read f)
      map_add' := fun f g => Matrix.trace_add (Obj.read f) (Obj.read g)
      map_smul' := fun c f => Matrix.trace_smul c (Obj.read f) }
  hermitian a := Matrix.trace_conjTranspose (Obj.read a)
  positive Y f := by
    change 0 ≤ (Matrix.trace ((Obj.read f)ᴴ * Obj.read f)).re
    exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  faithful Y f hf := Obj.read_injective
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hf)

/-- The unit of the generated maps is scalar-simple. -/
theorem unit_scalarSimple : ScalarSimple (𝟙_ (Obj F)) where
  id_ne_zero h := by
    have := congrArg (fun f : 𝟙_ (Obj F) ⟶ 𝟙_ (Obj F) => Obj.read f () ()) h
    change (1 : Matrix Unit Unit ℂ) () () = (0 : Matrix Unit Unit ℂ) () () at this
    simp at this
  scalar f := ⟨Obj.read f () (), Obj.read_injective (by
    ext ⟨⟩ ⟨⟩
    change Obj.read f () () = (Obj.read f () () • (1 : Matrix Unit Unit ℂ)) () ()
    simp)⟩

end Setting

/-- The coordinates of a word in the letters `D, D̄`. -/
theorem card_index_real (U : Word Bool) :
    Fintype.card (Index (fun _ : Bool => p) (real (letterObj cr) U).word) = p ^ wlen U := by
  induction U with
  | empty => exact Fintype.card_unit
  | letter b => simp [wlen]
  | tensor X Y ihX ihY =>
    change Fintype.card (Index (fun _ : Bool => p) (real (letterObj cr) X).word ×
      Index (fun _ : Bool => p) (real (letterObj cr) Y).word) = p ^ wlen (.tensor X Y)
    rw [Fintype.card_prod, ihX, ihY, wlen, pow_add]

/-- **The size bound** (Section 13, the size in a concrete realization): the states
on a word of length `ℓ` span at most `p ^ ℓ` dimensions. -/
theorem finrank_states_le (U : Word Bool) :
    Module.finrank ℂ (𝟙_ (Obj (concrete cr)) ⟶ real (letterObj cr) U) ≤ p ^ wlen U := by
  change Module.finrank ℂ ((concrete cr).homSpan .empty (real (letterObj cr) U).word) ≤ _
  refine (Submodule.finrank_le _).trans ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_unit, mul_one,
    card_index_real]

/-- The comparison of the reading of a word with the word itself. -/
def wordIso : (U : Word Bool) → (real (letterObj cr) U ≅ (Obj.mk U : Obj (concrete cr)))
  | .empty => Iso.refl _
  | .letter _ => Iso.refl _
  | .tensor X Y => wordIso X ⊗ᵢ wordIso Y

local notation "dC" => Obj.monoidalDagger (concrete cr)

/-- The adjoint of the word identification is its inverse. -/
theorem adjoint_wordIso : ∀ U : Word Bool, (dC).adjoint (wordIso cr U).hom = (wordIso cr U).inv
  | .empty => (dC).adjoint_id _
  | .letter _ => (dC).adjoint_id _
  | .tensor X Y => by
    change (dC).adjoint ((wordIso cr X).hom ⊗ₘ (wordIso cr Y).hom) =
      (wordIso cr X).inv ⊗ₘ (wordIso cr Y).inv
    rw [ComplexDagger.DaggerKaroubi.adjoint_tensor, adjoint_wordIso X, adjoint_wordIso Y]

/-- Conjugation of a generated map between words by the comparisons. -/
def wordConj (U U' : Word Bool) :
    ((Obj.mk U : Obj (concrete cr)) ⟶ Obj.mk U') →ₗ[ℂ] (real (letterObj cr) U ⟶ real (letterObj cr) U') where
  toFun f := (wordIso cr U).hom ≫ f ≫ (wordIso cr U').inv
  map_add' f g := by simp
  map_smul' c f := by simp

/-- Conjugation by the word identifications commutes with adjoints. -/
theorem wordConj_adjoint {U U' : Word Bool} (f : (Obj.mk U : Obj (concrete cr)) ⟶ Obj.mk U') :
    wordConj cr U' U ((dC).adjoint f) = (dC).adjoint (wordConj cr U U' f) := by
  change _ = (dC).adjoint ((wordIso cr U).hom ≫ f ≫ (wordIso cr U').inv)
  rw [(dC).adjoint_comp, (dC).adjoint_comp, adjoint_wordIso,
    show (dC).adjoint (wordIso cr U').inv = (wordIso cr U').hom by
      rw [← adjoint_wordIso, (dC).adjoint_adjoint]]
  simp [wordConj]

/-- Conjugation by the word identifications is injective. -/
theorem wordConj_injective (U U' : Word Bool) : Function.Injective (wordConj cr U U') := by
  intro f g hfg
  have := congrArg (fun k => (wordIso cr U).inv ≫ k ≫ (wordIso cr U').hom) hfg
  simpa [wordConj] using this

variable {cr}

/-- **The ordinary reading of the concrete symmetry** (Lemma 43.1, the ordinary fibres
and their sizes, `K = ℂ`): an ordinary reading `t` of the given maps in dimension
`n ≤ p`, and an injective linear map on the generated maps carrying the value of
every diagram at the concrete data to its value at `t`. -/
theorem exists_ordinaryReading (hFib : OrdinaryFibreStatement.{0, 0}) (h : ConcreteChecks cr) :
    ∃ (n : ℕ) (_ : n ≤ p) (t : Reading G n)
      (Φ : ∀ U V : Word Bool, (concrete cr).homSpan U V →ₗ[ℂ] Mat (fun _ => n) U V),
      (∀ U V, Function.Injective (Φ U V)) ∧
      ∀ {U V : Word Bool} (D : Diagram (Std G) U V),
        Φ U V ⟨(concrete cr).read' D, (concrete cr).read_mem D⟩ = (ordinary n G t).read' D := by
  let _ : SymmetricCategory (Obj (concrete cr)) := swapSymmetric (concreteSwap cr) h.swaps
  obtain ⟨φ⟩ := hFib (Obj (concrete cr)) (dC) (swapSymmetric_unitary h.swaps)
    (obj_finiteDimensional _) (traceRowState _) (unit_scalarSimple _) (letterObj cr) (cupR cr)
    (cupS cr) h.cups h.exchanged p (finrank_states_le cr)
  let Φ : ∀ U V : Word Bool, (concrete cr).homSpan U V →ₗ[ℂ] Mat (fun _ => φ.n) U V :=
    fun U V => φ.map.comp (wordConj cr U V)
  let t : Reading G φ.n := fun g => Φ _ _ ⟨cr (Std.given g), (concrete cr).gen_mem (Std.given g)⟩
  refine ⟨φ.n, φ.n_le, t, Φ, fun U V => ?_, ?_⟩
  · exact φ.injective.comp (wordConj_injective cr U V)
  · intro U V D
    induction D with
    | gen x =>
      cases x with
      | given g => rfl
      | coev b =>
        cases b
        · change φ.map (wordConj cr _ _ (cupR cr)) = _
          rw [show wordConj cr _ _ (cupR cr) = cupR cr from conj_refl_tensor (cupR cr), φ.map_r]
          rfl
        · change φ.map (wordConj cr _ _ (cupS cr)) = _
          rw [show wordConj cr _ _ (cupS cr) = cupS cr from conj_refl_tensor (cupS cr), φ.map_s]
          rfl
      | ev b =>
        cases b
        · have e1 : (Obj.ofMem (cr (Std.ev false)) ((concrete cr).gen_mem _) :
              (Obj.mk (.tensor (.letter true) (.letter false)) : Obj (concrete cr)) ⟶ Obj.mk .empty) =
              (dC).adjoint (cupS cr) := Obj.read_injective (h.caps false)
          exact (congrArg φ.map ((congrArg (wordConj cr (.tensor (.letter true) (.letter false)) .empty)
            e1).trans (wordConj_adjoint cr (U := .empty) (U' := .tensor (.letter true) (.letter false))
              (cupS cr)))).trans ((φ.map_adjoint _).trans ((congrArg Matrix.conjTranspose
                ((congrArg φ.map (conj_refl_tensor (cupS cr))).trans φ.map_s)).trans
                  coevM_conjTranspose))
        · have e1 : (Obj.ofMem (cr (Std.ev true)) ((concrete cr).gen_mem _) :
              (Obj.mk (.tensor (.letter false) (.letter true)) : Obj (concrete cr)) ⟶ Obj.mk .empty) =
              (dC).adjoint (cupR cr) := Obj.read_injective (h.caps true)
          exact (congrArg φ.map ((congrArg (wordConj cr (.tensor (.letter false) (.letter true)) .empty)
            e1).trans (wordConj_adjoint cr (U := .empty) (U' := .tensor (.letter false) (.letter true))
              (cupR cr)))).trans ((φ.map_adjoint _).trans ((congrArg Matrix.conjTranspose
                ((congrArg φ.map (conj_refl_tensor (cupR cr))).trans φ.map_r)).trans
                  coevM_conjTranspose))
      | flip a b =>
        change φ.map (wordConj cr (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a))
          (concreteSwap cr a b)) = _
        rw [show wordConj cr (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a))
          (concreteSwap cr a b) = (β_ (letterObj cr a) (letterObj cr b)).hom from
            (conj_refl_tensor₂ (concreteSwap cr a b)).trans
              (swapSymmetric_braiding_letter h.swaps a b).symm]
        exact φ.map_braiding a b
    | id X =>
      change φ.map (wordConj cr X X (𝟙 _)) = 1
      rw [show wordConj cr X X (𝟙 _) = 𝟙 _ by simp [wordConj], φ.map_id]
    | assoc X Y Z =>
      change φ.map (wordConj cr _ _ (α_ (Obj.mk X : Obj (concrete cr)) (Obj.mk Y) (Obj.mk Z)).hom) = _
      rw [show wordConj cr _ _ (α_ (Obj.mk X : Obj (concrete cr)) (Obj.mk Y) (Obj.mk Z)).hom =
        (α_ (real (letterObj cr) X) (real (letterObj cr) Y) (real (letterObj cr) Z)).hom from
          conj_associator (wordIso cr X) (wordIso cr Y) (wordIso cr Z)]
      exact φ.map_assoc X Y Z
    | unitL X =>
      change φ.map (wordConj cr _ _ (λ_ (Obj.mk X : Obj (concrete cr))).hom) = _
      rw [show wordConj cr _ _ (λ_ (Obj.mk X : Obj (concrete cr))).hom =
        (λ_ (real (letterObj cr) X)).hom from conj_leftUnitor (wordIso cr X)]
      exact φ.map_leftUnitor X
    | unitR X =>
      change φ.map (wordConj cr _ _ (ρ_ (Obj.mk X : Obj (concrete cr))).hom) = _
      rw [show wordConj cr _ _ (ρ_ (Obj.mk X : Obj (concrete cr))).hom =
        (ρ_ (real (letterObj cr) X)).hom from conj_rightUnitor (wordIso cr X)]
      exact φ.map_rightUnitor X
    | @comp X Y Z g k ihg ihk =>
      change φ.map (wordConj cr X Z ((Obj.ofMem _ ((concrete cr).read_mem g) :
        (Obj.mk X : Obj (concrete cr)) ⟶ Obj.mk Y) ≫ Obj.ofMem _ ((concrete cr).read_mem k))) = _
      rw [show wordConj cr X Z ((Obj.ofMem _ ((concrete cr).read_mem g) :
          (Obj.mk X : Obj (concrete cr)) ⟶ Obj.mk Y) ≫ Obj.ofMem _ ((concrete cr).read_mem k)) =
        wordConj cr X Y (Obj.ofMem _ ((concrete cr).read_mem g)) ≫
          wordConj cr Y Z (Obj.ofMem _ ((concrete cr).read_mem k)) from conj_comp (wordIso cr X) (wordIso cr Y) (wordIso cr Z) _ _,
        φ.map_comp]
      exact congrArg₂ (· * ·) ihk ihg
    | @tensor X Y Z W g k ihg ihk =>
      change φ.map (wordConj cr (.tensor X Z) (.tensor Y W)
        ((Obj.ofMem _ ((concrete cr).read_mem g) : (Obj.mk X : Obj (concrete cr)) ⟶ Obj.mk Y) ⊗ₘ
          (Obj.ofMem _ ((concrete cr).read_mem k) : (Obj.mk Z : Obj (concrete cr)) ⟶ Obj.mk W))) = _
      rw [show wordConj cr (.tensor X Z) (.tensor Y W)
          ((Obj.ofMem _ ((concrete cr).read_mem g) : (Obj.mk X : Obj (concrete cr)) ⟶ Obj.mk Y) ⊗ₘ
            (Obj.ofMem _ ((concrete cr).read_mem k) : (Obj.mk Z : Obj (concrete cr)) ⟶ Obj.mk W)) =
        wordConj cr X Y (Obj.ofMem _ ((concrete cr).read_mem g)) ⊗ₘ
          wordConj cr Z W (Obj.ofMem _ ((concrete cr).read_mem k)) from conj_tensorIso (wordIso cr X) (wordIso cr Y) (wordIso cr Z) (wordIso cr W) _ _,
        φ.map_tensor]
      exact congrArg₂ (· ⊗ₖ ·) ihg ihk
    | @adjoint X Y g ih =>
      change φ.map (wordConj cr Y X ((dC).adjoint
        (Obj.ofMem _ ((concrete cr).read_mem g) : (Obj.mk X : Obj (concrete cr)) ⟶ Obj.mk Y))) = _
      rw [wordConj_adjoint, φ.map_adjoint]
      exact congrArg Matrix.conjTranspose ih

/-- **The last step of the uniform span lemma** (Lemma 43.1, `K = ℂ`): if the ordinary
values of a set of diagrams span every map compatible with the reading, at every
ordinary reading of dimension at most `p`, then their concrete values span the
concrete generated maps. -/
theorem homSpan_le_span (hFib : OrdinaryFibreStatement.{0, 0}) (h : ConcreteChecks cr)
    {U V : Word Bool} (S : Set (Diagram (Std G) U V))
    (hS : ∀ n ≤ p, ∀ (t : Reading G n) (w : Mat (fun _ => n) U V),
      (∀ u ∈ Matrix.unitaryGroup (Fin n) ℂ, Carries (pos := id) u G t t →
        act id u V * w = w * act id u U) →
      w ∈ Submodule.span ℂ ((ordinary n G t).read' '' S)) :
    (concrete cr).homSpan U V ≤ Submodule.span ℂ ((concrete cr).read' '' S) := by
  obtain ⟨n, hn, t, Φ, hinj, hΦ⟩ := exists_ordinaryReading hFib h
  let s : Set ((concrete cr).homSpan U V) :=
    (fun E => ⟨(concrete cr).read' E, (concrete cr).read_mem E⟩) '' S
  have himage : Φ U V '' s = (ordinary n G t).read' '' S := by
    rw [← Set.image_comp]
    exact Set.image_congr fun E _ => hΦ E
  have hsub : Submodule.subtype _ '' s = (concrete cr).read' '' S := by
    rw [← Set.image_comp]
    rfl
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, rfl⟩
  have hw := hS n hn t _ fun u hu hc => homSpan_carries' hu hc ((ordinary n G t).read_mem D)
  have hw' : (ordinary n G t).read' D ∈ (Submodule.span ℂ s).map (Φ U V) := by
    rw [Submodule.map_span, himage]; exact hw
  obtain ⟨y, hy, hyD⟩ := hw'
  rw [← hΦ D] at hyD
  have hyeq := hinj U V hyD
  have hle : (Submodule.span ℂ s).map (Submodule.subtype _) ≤
      Submodule.span ℂ ((concrete cr).read' '' S) := by
    rw [Submodule.map_span, hsub]
  exact hle ⟨y, hy, by rw [hyeq]; rfl⟩

end SymPlGH.Decision.Spaces.Fibres

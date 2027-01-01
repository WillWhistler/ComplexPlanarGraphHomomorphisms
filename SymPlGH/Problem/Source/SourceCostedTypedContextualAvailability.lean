/-
The structure and closure argument adapt the typed contextual source from
`planar-homomorphisms-lean/PlanarHom/TypedContextualMatrixAvailability.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedRealPresentationBatch
public import PlanarHom.TypedContextualMatrixAvailability

/-! Costed contextual matrix access retains the actual typed input promise,
exact field encodings, and machine programs through finite closure. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {q dt s : ℕ}

/-- Bit encoding of a planar mixed graph with fixed domains and policies. -/
abbrev typedSourceEncoding {bt ut : ℕ}
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T)

/-- Exact fixed-field answer encoding of a real language. -/
abbrev typedFieldEncoding {bt ut : ℕ} (L : RealLanguage q bt ut) :=
  (numberFieldEncoding L.basis).toFinEncoding

/-- The exact value of a typed planar mixed graph in a real language. -/
abbrev typedSourceValue {bt ut : ℕ}
    (L : RealLanguage q bt ut)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop) :=
  fun g : {g : MixedCode // EncodedGraph B T g} =>
    totalEvaluation L.matricesK (extendedUnaries L.unariesK D)
      L.weightsK g.val

/-- A matrix is costedly available when every retained typed language
containing the generators can eliminate one appended occurrence by a
planar, bit-costed finite-query reduction. -/
structure CostedTypedContextuallyAvailable
    (D : Fin dt → Set (Fin q))
    (F : Fin s → Matrix (Fin q) (Fin q) ℝ)
    (FB : Fin s → Fin dt → Fin dt → Prop)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (NB : Fin dt → Fin dt → Prop) : Prop where
  algebraic : ∀ i j, IsAlgebraic ℚ (N i j)
  reduction : ∀ {bt ut} (L : RealLanguage q bt ut)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop),
    (∀ i, L.weights i = 1) → L.ContainsTypedMatrices B F FB →
    Nonempty (StructuredFiniteQuery
      (typedSourceEncoding (appendOne B NB) T) (typedSourceEncoding B T)
      (typedFieldEncoding (L.appendBinary N algebraic)) (typedFieldEncoding L)
      (typedSourceValue (L.appendBinary N algebraic) D (appendOne B NB) T)
      (typedSourceValue L D B T))

/-- Each Hermitian generator of a typed source lies in the costed contextual family. -/
theorem costed_typed_contextual_generator
    (D : Fin dt → Set (Fin q))
    (F : Fin s → Matrix (Fin q) (Fin q) ℝ)
    (FB : Fin s → Fin dt → Fin dt → Prop)
    (hF : ∀ l i j, IsAlgebraic ℚ (F l i j))
    (l : Fin s) :
    CostedTypedContextuallyAvailable D F FB (F l) (FB l) := by
  refine ⟨hF l, ?_⟩
  intro bt ut L B T _ hcontains
  obtain ⟨index, hi⟩ := hcontains
  refine ⟨typedRelabelStructuredFiniteQuery
    (L.appendBinary (F l) (hF l)) L D
    (appendOne B (FB l)) B T T (aliasAux (index l)) id ?_ (by intros; assumption) ?_
    (fun _ _ => rfl) (fun _ => rfl)⟩
  · intro k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · intro x y h
      simpa only [appendOne_old, aliasAux_old] using h
    · intro x y h
      simpa only [appendOne, aliasAux, Fin.addCases_right, (hi l).2] using h
  · intro k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · simp only [appendBinary, appendOne_old, aliasAux_old, implies_true]
    · simpa only [appendBinary, appendOne, aliasAux, Fin.addCases_right] using
        (fun i j => congrFun (congrFun (hi l).1.symm i) j)


/-- A finite family of costedly available matrices can be appended and
eliminated by a certified sequence of typed planar batches. -/
theorem costed_typed_contextual_family_reduction
    (D : Fin dt → Set (Fin q))
    (F : Fin s → Matrix (Fin q) (Fin q) ℝ)
    (FB : Fin s → Fin dt → Fin dt → Prop)
    {bt ut n : ℕ}
    (L : RealLanguage q bt ut)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (hF : L.ContainsTypedMatrices B F FB)
    (N : Fin n → Matrix (Fin q) (Fin q) ℝ)
    (NB : Fin n → Fin dt → Fin dt → Prop)
    (hN : ∀ l, CostedTypedContextuallyAvailable D F FB (N l) (NB l)) :
    Nonempty (StructuredFiniteQuery
      (typedSourceEncoding (appendFamily B NB) T) (typedSourceEncoding B T)
      (typedFieldEncoding (L.appendMatrices N (fun l => (hN l).algebraic))) (typedFieldEncoding L)
      (typedSourceValue (L.appendMatrices N (fun l => (hN l).algebraic)) D
        (appendFamily B NB) T)
      (typedSourceValue L D B T)) := by
  induction n with
  | zero =>
    refine ⟨typedRelabelStructuredFiniteQuery _ L D
      (appendFamily B NB) B T T id id ?_ (by intros; assumption)
      ?_ (fun _ _ => rfl) (fun _ => rfl)⟩
    · intro l x y h
      simpa only [appendFamily_zero, id_eq] using h
    · intro l i j
      exact congrFun (congrFun (congrFun (appendFamily_zero L.matrices N) l) i) j
  | succ n ih =>
    let V := L.appendMatrices (fun i : Fin n => N i.castSucc)
      (fun l => (hN l.castSucc).algebraic)
    let BV := appendFamily B (fun i : Fin n => NB i.castSucc)
    obtain ⟨prev⟩ := ih
      (fun i : Fin n => N i.castSucc)
      (fun i : Fin n => NB i.castSucc)
      (fun i => hN i.castSucc)
    obtain ⟨last⟩ := (hN (Fin.last n)).reduction V BV T hunit
      (L.containsTypedMatrices_append B F FB hF _ _ _)
    have reorder := typedRelabelStructuredFiniteQuery
      (L.appendMatrices N (fun l => (hN l).algebraic))
      (V.appendBinary (N (Fin.last n)) (hN (Fin.last n)).algebraic) D
      (appendFamily B NB) (appendOne BV (NB (Fin.last n))) T T id id
      (fun l x y h => by simpa only [id_eq, appendFamily_succ, BV] using h)
      (by intros; assumption)
      (fun l i j => congrFun (congrFun (congrFun
        (appendFamily_succ L.matrices N) l) i) j)
      (fun _ _ => rfl) (fun _ => rfl)
    exact ⟨prev.comp (last.comp reorder)⟩


/-- Close costed contextual availability under a supplied typed operation.
The intermediate finite family is appended literally, then eliminated by
certified planar batches. -/
theorem costed_typed_contextual_operation
    (D : Fin dt → Set (Fin q))
    (F : Fin s → Matrix (Fin q) (Fin q) ℝ)
    (FB : Fin s → Fin dt → Fin dt → Prop)
    {n : ℕ}
    (A : Fin n → Matrix (Fin q) (Fin q) ℝ)
    (AB : Fin n → Fin dt → Fin dt → Prop)
    (hA : ∀ l, CostedTypedContextuallyAvailable D F FB (A l) (AB l))
    (N : Matrix (Fin q) (Fin q) ℝ)
    (NB : Fin dt → Fin dt → Prop)
    (hN : ∀ i j, IsAlgebraic ℚ (N i j))
    (operation : ∀ {bt ut} (L : RealLanguage q bt ut)
      (B : Fin bt → Fin dt → Fin dt → Prop)
      (T : Fin ut → Fin dt → Prop),
      (∀ i, L.weights i = 1) →
      ∀ index : Fin n → Fin bt,
      (∀ l, L.matrices (index l) = A l ∧ B (index l) = AB l) →
      Nonempty (StructuredFiniteQuery
        (typedSourceEncoding (appendOne B NB) T) (typedSourceEncoding B T)
        (typedFieldEncoding (L.appendBinary N hN)) (typedFieldEncoding L)
        (typedSourceValue (L.appendBinary N hN) D (appendOne B NB) T)
        (typedSourceValue L D B T))) :
    CostedTypedContextuallyAvailable D F FB N NB := by
  refine ⟨hN, ?_⟩
  intro bt ut L B T hunit hF
  let V := L.appendMatrices A (fun l => (hA l).algebraic)
  let BV := appendFamily B AB
  obtain ⟨prior⟩ := costed_typed_contextual_family_reduction
    D F FB L B T hunit hF A AB hA
  obtain ⟨op⟩ := operation V BV T hunit (Fin.natAdd bt)
    (fun l => ⟨appendFamily_new L.matrices A l, appendFamily_new B AB l⟩)
  let index : Fin (bt + 1) → Fin (bt + n + 1) :=
    Fin.addCases (fun l => Fin.castAdd 1 (Fin.castAdd n l))
      (fun _ => Fin.last (bt + n))
  have embed := typedRelabelStructuredFiniteQuery
    (L.appendBinary N hN) (V.appendBinary N hN) D
    (appendOne B NB) (appendOne BV NB) T T index id
    (by
      intro l
      refine Fin.addCases (fun k => ?_) (fun k => ?_) l
      · intro x y h
        simpa only [index, Fin.addCases_left, appendOne_old,
          BV, appendFamily_old] using h
      · intro x y h
        simp only [appendOne, Fin.addCases_right] at h
        simp only [index, Fin.addCases_right, appendOne_aux]
        exact h)
    (by intros; assumption)
    (by
      intro l
      refine Fin.addCases (fun k => ?_) (fun k => ?_) l
      · simp only [index, Fin.addCases_left, appendBinary,
          appendOne_old, V, appendMatrices, appendFamily_old]
        exact fun _ _ => True.intro
      · intro i j
        have hleft : appendOne L.matrices N (Fin.natAdd bt k) = N := by
          simp only [appendOne, Fin.addCases_right]
        simp only [appendBinary, hleft, index, Fin.addCases_right,
          appendOne_aux])
    (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨prior.comp (op.comp embed)⟩

end PlanarHom.AlgebraicProductInterpolation.RealLanguage

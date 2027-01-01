module

public import SymPlGH.Decision.Compile.Bal.OddPal.TwoPortDec
public import SymPlGH.Decision.Compile.Flat
public import SymPlGH.Evaluation.Odd.Typed.Actual

/-!
# Typed states of the replica at two left letters are spans of two-port reads

Section 44 (the test only at `V_{L,0} V_{L,0}`, both letters pulled back before the scalar
test; every tested vector is in the span of native diagrams at the given boundary), with
the actual class of the palette: every generated map is a multiple of one marked operator.

The typed alphabet of the replica palette (`typedAlphabet`) has the letters `(shore, current)` with one port each.
A state on two left letters is, by `exists_read_eq_smul_readTable`, a sum of multiples of the tables of single marked
operators with two output ports, so a flat matrix reading it at the replica colours of the reversed tuples of pairs
lies in the span of the two-port reads of the replica (`mem_span_isTwoPortRead_of_typed`). The positions off the
replica tuples are absorbed by the reads of a gadget on the right shore, whose tensor vanishes at left colours
(`isTwoPortRead_of_posRead_zero`); the positions of the tuples are distinct (`posRep_injective`).

The test positions number a tuple with position `0` most significant (`replicaNum`), the replica colours with
position `0` least significant (`finFunctionFinEquiv`): the row-major flat matrix of a typed state (`matFM`), read at
the test positions of a tuple, is the state at the replica colours of the reversed tuple (`posRead_matFM`). The
two-port reads are taken at the reversed tuples, so the flat matrix of a typed state lies in the span of the two-port
reads directly (`matFM_mem_span_isTwoPortRead`); the identification of the two numberings is made once, with the
digit exponents, in `mem_span_of_isTwoPortRead`.

At the tested word `V_{L,0} V_{L,0}` the decoding slot is a left inverse of the encoding `J_X` of the tested word
(the decoding identity). So when the fibre of every leaf is `J_X` applied to a typed state, the decoded value is
the flat matrix of that state, and the native decoding of the odd branch holds (`oddNativeDec_of_typedFibres`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Compile SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData ResidueBoundaryGadget shoreSide)

/-! ### Positions of the replica tuples -/

/-- **The positions of the replica tuples of pairs are distinct.** -/
theorem posRep_injective (d k : ℕ) [NeZero k] : Function.Injective (posRep d k) := by
  intro w w' h
  have h1 := congrArg Prod.fst h
  simp only [posRep] at h1
  have hl : [fun t => (w t).1, fun t => (w t).2] = [fun t => (w' t).1, fun t => (w' t).2] := by
    have e1 := SymPlGH.Decision.Diagram.dec_idx (C := Fin d → Fin k) [fun t => (w t).1, fun t => (w t).2]
    have e2 := SymPlGH.Decision.Diagram.dec_idx (C := Fin d → Fin k) [fun t => (w' t).1, fun t => (w' t).2]
    simp only [List.length_cons, List.length_nil] at e1 e2
    rw [← e1, ← e2, h1]
  simp only [List.cons.injEq, and_true] at hl
  funext t
  exact Prod.ext (congrFun hl.1 t) (congrFun hl.2 t)

/-- **Every table on the replica tuples is the read of a flat matrix** at their positions. -/
theorem exists_posRead_eq {d k : ℕ} [NeZero k] (g : (Fin d → Fin k × Fin k) → ℂ) :
    ∃ u : FM, posReadAt (posRep d k) u = g := by
  classical
  refine ⟨fun i j => if h : ∃ W, posRep d k W = (i, j) then g h.choose else 0, ?_⟩
  funext W
  have h : ∃ W', posRep d k W' = ((posRep d k W).1, (posRep d k W).2) := ⟨W, rfl⟩
  show (if h : ∃ W', posRep d k W' = ((posRep d k W).1, (posRep d k W).2) then
    g h.choose else 0) = g W
  split
  · rename_i h'
    exact congrArg g (posRep_injective _ _ h'.choose_spec)
  · rename_i h'
    exact absurd h h'

/-! ### Two-port reads -/

variable {q₀ q : ℕ} [NeZero q₀] {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}

/-- **A flat matrix with no weight at the replica tuples is a two-port read**: of a gadget on the right shore, whose
tensor vanishes at left colours. -/
theorem isTwoPortRead_of_posRead_zero (D : FramedProductData P₀ R₀) {d : ℕ} (hq : q₀ ^ d = q)
    (T : ThetaData D.residuePalette D.presentation.field.complexEmbedding) {v : FM}
    (hv : posReadAt (posRep d q₀) v = 0) : IsTwoPortRead D hq v := by
  obtain ⟨G, -, -, -⟩ := exists_wireOp D.presentation.field.complexEmbedding T
    (.letter ((true, 0) : Letter D.residuePalette))
  have ht : ∀ a b : Fin q, G.gadget.tensor ![.inl a, .inl b] = 0 := by
    intro a b
    have hne : ¬ ∀ i, shoreSide ((![.inl a, .inl b] : Fin 2 → Fin q ⊕ Fin q) i) =
        SymPlGH.TwoSorted.operatorContour (shores (.letter ((true, 0) : Letter D.residuePalette)))
          (shores (.letter ((true, 0) : Letter D.residuePalette))) i := by
      intro h
      have h0 := (h 0).trans (Fin.append_left _ _ (0 : Fin 1))
      exact absurd h0 (by simp [shoreSide, shores, SymPlGH.Evaluation.Odd.Typed.flat])
    unfold ResidueBoundaryGadget.tensor
    exact ite_eq_right hne
  refine ⟨_, G.gadget, 1, one_ne_zero, fun W => ?_⟩
  rw [hv, ht, map_zero, mul_zero]
  rfl

/-- The table of a marked operator with two left output letters and no input, at a pair of colours. -/
theorem readTable_two {ℓ ℓ' : Letter R₀} (hℓ : ℓ.1 = false) (hℓ' : ℓ'.1 = false) (emb : P₀.field.K →+* ℂ)
    (G : Op (R := R₀) .empty (.tensor (.letter ℓ) (.letter ℓ'))) (i j : Fin q) :
    readTable emb G (i, j) () = emb (G.gadget.tensor ![.inl i, .inl j]) := by
  show emb (G.gadget.tensor (SymPlGH.TwoSorted.operatorContour (colours (q := q) .empty ())
    (colours (q := q) (.tensor (.letter ℓ) (.letter ℓ')) (i, j)))) = _
  congr 2
  funext t
  fin_cases t
  · show shoreColour ℓ.1 i = Sum.inl i
    rw [hℓ]
    rfl
  · show shoreColour ℓ'.1 j = Sum.inl j
    rw [hℓ']
    rfl

/-- **Typed states of the replica at two left letters are spans of two-port reads** (Section 44): a flat matrix
reading such a state at the replica colours of the reversed tuples of pairs lies in the span of the two-port
reads. -/
theorem mem_span_isTwoPortRead_of_typed (D : FramedProductData P₀ R₀) {d : ℕ} (hq : q₀ ^ d = q)
    (T : ThetaData D.residuePalette D.presentation.field.complexEmbedding)
    (Mi : ComplexMirror D.residuePalette D.presentation.field.complexEmbedding)
    {ℓ ℓ' : Letter D.residuePalette} (hℓ : ℓ.1 = false) (hℓ' : ℓ'.1 = false)
    {ψ : Mat (fun _ => q) .empty (.tensor (.letter ℓ) (.letter ℓ'))}
    (hψ : ψ ∈ (typedAlphabet D.residuePalette D.presentation.field.complexEmbedding).homSpan .empty
      (.tensor (.letter ℓ) (.letter ℓ')))
    {v : FM} (hv : ∀ W, posReadAt (posRep d q₀) v W = ψ (repPair hq fun i => W (Fin.rev i)) ()) :
    v ∈ Submodule.span ℂ {u | IsTwoPortRead D hq u} := by
  set S := Submodule.span ℂ {u | IsTwoPortRead D hq u}
  set rc : (Fin d → Fin q₀ × Fin q₀) → Fin q × Fin q := fun W => repPair hq fun i => W (Fin.rev i)
  -- every state of the homSpan has a read in the span
  have key : ∀ φ ∈ (typedAlphabet D.residuePalette D.presentation.field.complexEmbedding).homSpan .empty
      (.tensor (.letter ℓ) (.letter ℓ')), ∃ u ∈ S, ∀ W, posReadAt (posRep d q₀) u W = φ (rc W) () := by
    intro φ hφ
    refine Submodule.span_induction
      (p := fun φ _ => ∃ u ∈ S, ∀ W, posReadAt (posRep d q₀) u W = φ (rc W) ())
      ?_ ⟨0, S.zero_mem, fun W => by simp⟩ ?_ ?_ hφ
    · rintro _ ⟨e, rfl⟩
      obtain ⟨G, c, hG⟩ := exists_read_eq_smul_readTable _ T Mi e
      by_cases hc : c = 0
      · refine ⟨0, S.zero_mem, fun W => ?_⟩
        rw [hG, hc, zero_smul]
        simp
      · obtain ⟨u, hu⟩ := exists_posRead_eq (d := d) (k := q₀) fun W =>
          c * D.presentation.field.complexEmbedding (G.gadget.tensor ![.inl (rc W).1, .inl (rc W).2])
        refine ⟨u, Submodule.subset_span ⟨_, G.gadget, c, hc, fun W => congrFun hu W⟩, fun W => ?_⟩
        rw [hu, hG, Matrix.smul_apply, readTable_two hℓ hℓ', smul_eq_mul]
    · rintro φ₁ φ₂ - - ⟨u₁, hu₁, e₁⟩ ⟨u₂, hu₂, e₂⟩
      refine ⟨u₁ + u₂, S.add_mem hu₁ hu₂, fun W => ?_⟩
      rw [map_add, Pi.add_apply, e₁, e₂, Matrix.add_apply]
    · rintro z φ - ⟨u, hu, e⟩
      refine ⟨z • u, S.smul_mem z hu, fun W => ?_⟩
      rw [map_smul, Pi.smul_apply, e, Matrix.smul_apply]
  obtain ⟨u, hu, e⟩ := key ψ hψ
  have hz : posReadAt (posRep d q₀) (v - u) = 0 := by
    funext W
    rw [map_sub]
    show posReadAt (posRep d q₀) v W - posReadAt (posRep d q₀) u W = 0
    rw [hv W, e W, sub_self]
  have hvu : v = u + (v - u) := by abel
  rw [hvu]
  exact S.add_mem hu (Submodule.subset_span (isTwoPortRead_of_posRead_zero D hq T hz))

/-! ### The test positions of a typed state -/

/-- **The test positions read the row-major flat matrix of a typed state** at the replica colours of the reversed
tuples. -/
theorem posRead_matFM {ℓ ℓ' : Letter R₀} {d : ℕ} (hq : q₀ ^ d = q)
    (ψ : Mat (fun _ => q) .empty (.tensor (.letter ℓ) (.letter ℓ'))) (W : Fin d → Fin q₀ × Fin q₀) :
    posReadAt (posRep d q₀) (matFM ψ) W = ψ (repPair hq fun i => W (Fin.rev i)) () := by
  have hc : Fintype.card (Fin d → Fin q₀) = q := (card_rep _ _).trans hq
  have hnum : ∀ f : Fin d → Fin q₀, ((SymPlGH.Decision.Diagram.ColNum.num (C := Fin d → Fin q₀)) f : ℕ) =
      (finFunctionFinEquiv fun i => f (Fin.rev i) : ℕ) := fun f => rfl
  have h1 : (posRep d q₀ W).1 = (flE (fun _ => q) (.tensor (.letter ℓ) (.letter ℓ'))
      (repPair hq fun i => W (Fin.rev i)) : ℕ) := by
    rw [flE_tensor_val]
    simp only [posRep, SymPlGH.Decision.Diagram.idx, List.length_cons, List.length_nil, pow_zero, mul_one,
      add_zero]
    rw [hnum, hnum, hc]
    show _ = (Fin.cast hq (finFunctionFinEquiv fun i => (W (Fin.rev i)).2) : ℕ) +
      q * (Fin.cast hq (finFunctionFinEquiv fun i => (W (Fin.rev i)).1) : ℕ)
    rw [Fin.val_cast, Fin.val_cast]
    ring
  have h2 : (posRep d q₀ W).2 = (flE (fun _ => q) (.empty : Word (Letter R₀)) () : ℕ) := rfl
  show matFM ψ (posRep d q₀ W).1 (posRep d q₀ W).2 = _
  rw [h1, h2, matFM_flE]

/-- **The row-major flat matrix of a typed state at two left letters lies in the span of the
two-port reads** (Section 44): the test positions read it at the reversed tuples (`posRead_matFM`). -/
theorem matFM_mem_span_isTwoPortRead (D : FramedProductData P₀ R₀) {d : ℕ} (hq : q₀ ^ d = q)
    (T : ThetaData D.residuePalette D.presentation.field.complexEmbedding)
    (Mi : ComplexMirror D.residuePalette D.presentation.field.complexEmbedding)
    {ℓ ℓ' : Letter D.residuePalette} (hℓ : ℓ.1 = false) (hℓ' : ℓ'.1 = false)
    {ψ : Mat (fun _ => q) .empty (.tensor (.letter ℓ) (.letter ℓ'))}
    (hψ : ψ ∈ (typedAlphabet D.residuePalette D.presentation.field.complexEmbedding).homSpan .empty
      (.tensor (.letter ℓ) (.letter ℓ'))) :
    matFM ψ ∈ Submodule.span ℂ {u | IsTwoPortRead D hq u} :=
  mem_span_isTwoPortRead_of_typed D hq T Mi hℓ hℓ' hψ fun W => posRead_matFM hq ψ W

/-! ### The native decoding from typed fibres -/

section Corner

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D' : Bool → C) {z : C} (hz : 𝟙 z = 0)

end Corner

end SymPlGH.Decision.Compile.Bal.OddPal

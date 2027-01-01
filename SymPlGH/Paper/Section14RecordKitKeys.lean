module

public import SymPlGH.Paper.Section14RecordKitRoute
public import SymPlGH.Even.Direct.Seed.SeedSelector

/-!
# The keys of the entrance at the matrix of the datum

A vertex of an instance enters the diagram of Lemma 14.21 through its key, its shore, the classes of its marks and the
grade of its half-degree, from a fixed finite list (`vertexKeys`). At each key a vertex state of the entrance and a
recorded scalar `λ` are chosen (`routeKeyState`); the scalar of the key, `λ / c` with `c` the constant of the box `B_f`
of the state, is a fixed scalar of the kit (`keyScalar`, at the index `keyScalarIdx`), and so is the inverse of the
constant of the box of an edge (at `edgeScalar`).

Lemma 14.21 and the proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open scoped Classical

/-- The index of the scalar `e⁻¹` of the boxes of the edges. -/
def edgeScalar : ℕ := 4 * 0 + 2

/-- The index of the scalar of the `i`-th key of the entrance. -/
def keyScalarIdx (i : ℕ) : ℕ := 4 * (i + 1) + 2

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The vertex state and the recorded scalar `λ` chosen at a key of the entrance, for the root order `r`. -/
abbrev routeKeyState (r : ℕ) (k : Bool × List ℕ × ℕ) : ℕ × D.presentation.field.K :=
  keyState (routeEnt X) (framedFieldsOf D) (framedLegal D) r (routeEnt_spec X).2.2.2.2.1 k

/-- **The scalar of a key of the entrance**: `λ_k / c_k`, the inverse of the constant of the box `B_f` of the state
chosen at the key times the inverse of its recorded scalar. -/
def keyScalar (r : ℕ) (k : Bool × List ℕ × ℕ) : ℂ :=
  D.presentation.field.complexEmbedding (routeKeyState X r k).2 *
    (D.presentation.field.complexEmbedding ((routeEnt X).vconst k.1 (routeKeyState X r k).1))⁻¹

theorem routeKeyState_ne (r : ℕ) (k : Bool × List ℕ × ℕ) : (routeKeyState X r k).2 ≠ 0 := by
  show (keyStateAt (routeEnt X) (framedFieldsOf D) (framedLegal D) r _ k.1 k.2.1 k.2.2).2 ≠ 0
  unfold keyStateAt
  split_ifs with h
  · exact (Classical.choose_spec (Classical.choose_spec ((routeEnt_spec X).2.2.2.2.1 k.1 _ _
      (Classical.choose_spec (Classical.choose_spec h)).1)).2.2).1
  · exact one_ne_zero

theorem keyScalar_ne (r : ℕ) (k : Bool × List ℕ × ℕ) : keyScalar X r k ≠ 0 := by
  have inj := D.presentation.field.complexEmbedding.injective
  refine mul_ne_zero (fun h => routeKeyState_ne X r k ((map_eq_zero_iff _ inj).1 h)) (inv_ne_zero fun h => ?_)
  exact (routeEnt X).vconst_ne _ _ ((map_eq_zero_iff _ inj).1 h)

end Route

end SymPlGH.Paper.Section14RecordKit

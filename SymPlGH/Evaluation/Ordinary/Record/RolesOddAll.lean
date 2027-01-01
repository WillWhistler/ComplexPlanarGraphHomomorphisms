module

public import SymPlGH.Evaluation.Ordinary.Record.RolesOddCups
public import SymPlGH.Evaluation.Ordinary.Record.RolesFields

/-!
# Every odd, line and exchange role of correct parity is passed by the code

See Section 17. The physical
coupons of the split, the cups, the edges, the caps, the weights, the odd leaves, the exchanges and
the swaps of lines (`physRole_*`) are passed by the code (`projPasses_*`): the weights are restrictions
of COPY and the presented strands along the field states of their lines, the exchanges are exchanges
of charged states (Lemma 17.16). With the commutation of the charges of the lines and 4.4 for those charges
at the strand (`LineStrandNatural`), all roles of correct parity other than the root, COPY, the
counit and the blocks are passed (`rolesPassOdd_code`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

local notation "cc" => physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field
local notation "UU" => liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1
local notation "WT" => liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)

/-- The physical split role. -/
theorem physRole_split (o : Bool) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.split o) =
      Matrix.of fun z x => ∑ C, sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C z.1 *
        (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ .even C z.2.1 * 1) *
        star (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C x.1 * 1) := by
  ext ⟨z₁, z₂, u⟩ ⟨x₁, v⟩
  refine (presentedRole_split_apply cc UU WT o _ _ _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [physCoordsP_sort P, physCoordsP_sort P, physCoordsP_sort P]

/-- The physical cup role. -/
theorem physRole_cup (o : Bool) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.cup o) =
      Matrix.of fun z x => ∑ C, sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C z.1 *
        (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd (!o)) C z.2.1 * 1) *
        star (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ .even C x.1 * 1) := by
  ext ⟨z₁, z₂, u⟩ ⟨x₁, v⟩
  refine (presentedRole_cup_apply cc UU WT o _ _ _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [physCoordsP_sort P, physCoordsP_sort P, physCoordsP_sort P]

/-- The physical edge role. -/
theorem physRole_edge (o : Bool) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.edge o) =
      Matrix.of fun z x => ∑ C, (∑ D, UU D C *
        (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) D z.1 * 1)) *
        star (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C x.1 * 1) := by
  ext ⟨z₁, u⟩ ⟨x₁, v⟩
  refine (presentedRole_edge_apply cc UU WT o _ _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [physCoordsP_sort P]

/-- The physical cap role. -/
theorem physRole_cap (o : Bool) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.cap o) =
      Matrix.of fun _ x => ∑ p : Fin Lf.order × Fin Lf.order, (if p.1 = p.2 then (1 : ℂ) else 0) *
        star (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) p.1 x.1 *
          (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd (!o)) p.2 x.2.1 * 1)) := by
  ext u ⟨x₁, x₂, v⟩
  refine (presentedRole_cap_apply cc UU WT o u _ _).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [physCoordsP_sort P, physCoordsP_sort P]

/-- The physical even field role. -/
theorem physRole_evenField (r : Fin N) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.evenField r) =
      Matrix.of fun z x => ∑ C, WT (r, false) C *
        (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ .even C z.1 * 1) *
        star (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, false) x.1 *
          (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ .even C x.2.1 * 1)) := by
  ext ⟨z₁, u⟩ ⟨x₁, x₂, v⟩
  refine (presentedRole_evenField_apply cc UU WT r _ _ _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [physCoordsP_sort P, physCoordsP_sort P, physCoordsP_line P]

/-- The physical odd field role. -/
theorem physRole_oddField (r : Fin N) (o : Bool) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.oddField r o) =
      Matrix.of fun z x => ∑ C, WT (r, !o) C *
        (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C z.1 * 1) *
        star (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, !o) x.1 *
          (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ .even C x.2.1 * 1)) := by
  ext ⟨z₁, u⟩ ⟨x₁, x₂, v⟩
  refine (presentedRole_oddField_apply cc UU WT r o _ _ _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [physCoordsP_sort P, physCoordsP_sort P, physCoordsP_line P]

/-- The physical odd leaf role. -/
theorem physRole_oddLeaf (r : Fin N) (o : Bool) :
    physRole P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) (.oddLeaf r o) =
      Matrix.of fun _ x => ∑ C, WT (r, o) C *
        star (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, o) x.1 *
          (sortVec P Lf hdiag scale frt hr₀ hrh₀ hW₀ (.odd o) C x.2.1 * 1)) := by
  ext u ⟨x₁, x₂, v⟩
  refine (presentedRole_oddLeaf_apply cc UU WT r o u _ _).trans ?_
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [physCoordsP_sort P, physCoordsP_line P]

end SymPlGH.Evaluation.Ordinary.TypedRecord

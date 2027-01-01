module

public import SymPlGH.Evaluation.Ordinary.Record.PhysCoords
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueSplit
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIdentity

/-!
# The value identity in physical coordinates

See Section 17. On the tables of single
lines, with the physical class coordinates of an ordinary sheet in normal form and the presented
role matrices (`roleMatP`), the role laws hold (`phys_role_laws`) with the edge matrix and the weights of
the lift; so the value of every nonempty connected input is the compiled scalar (one, or `q / n` for
the single vertex) times the value of its compiled expression with single-line blocks
(`physValueIdentity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The physical coupon of a role**: its presented matrix in the physical class coordinates, with
the edge matrix and the weights of the lift. -/
def roleMatP (c : Fin (lineTables P.field N).signature.coupons) :
    Matrix (WordIdx (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lineTables P.field N).signature.output c))
      (WordIdx (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) ((lineTables P.field N).signature.input c)) ℂ :=
  presentedRole (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
    (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1)
    (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) ((compiledRoleIdx N).symm c)

/-- The physical role matrix of a cast coupon. -/
theorem roleMatP_cast (c : Fin (lineTables P.field N).signature.coupons) (k : CompiledRole N (LineLetter N))
    (h : (compiledRoleIdx N).symm c = k)
    (hu : (lineTables P.field N).signature.input c = (CompiledRole.input k).map (lineRoles P.field N).letter)
    (hv : (lineTables P.field N).signature.output c =
      (CompiledRole.output (lineRoles P.field N).words k).map (lineRoles P.field N).letter) :
    Expr.value (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (castExpr hu hv (Expr.coupon c)) =
      presentedRole (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
        (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1)
        (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) k := by
  subst h
  rfl

/-- The physical value of a role is its physical role matrix. -/
theorem roleMatP_role (k : CompiledRole N (LineLetter N)) :
    roleValue (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀) k =
      presentedRole (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
        (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1)
        (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) k :=
  roleMatP_cast P Lf hdiag scale frt hr₀ hrh₀ hW₀ _ k ((compiledRoleIdx N).symm_apply_apply k) _ _

/-- **The role laws in physical coordinates.** -/
theorem phys_role_laws :
    RoleLaws (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (liftU P P.field.complexEmbedding P.field.complexEmbedding Lf 1)
      (liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1)) :=
  roleLaws_of_presented _ _ (physCoordsP_orthonormal Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) _
    (roleMatP_role P Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- The single-vertex scalar `q / n`. -/
def physSingle : P.field.K := (q : P.field.K) / (Lf.order : P.field.K)

/-- **The value identity in physical coordinates** (Section 17): with single-line blocks, the
value of every nonempty connected input is the compiled scalar times the value of its compiled
expression over the physical coupons. -/
theorem physValueIdentity (hN : 0 < N) (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G)) :
    CompiledValueIdentity P
      (fun G => compiledExprOf (lineRoles P.field N) hN (fun l => some l) (code G))
      (fun G => compiledScalar hN (fun l => some l) (1 : P.field.K) (physSingle P Lf) (fun _ => 1) (code G))
      P.field.complexEmbedding P.field.complexEmbedding
      (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀) := by
  have hn : (Lf.order : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Lf.order_pos.ne'
  refine compiledValueIdentity P (lineRoles P.field N) P.field.complexEmbedding P.field.complexEmbedding
    hN (fun l => some l) (fun occ bs h => ?_) code hcode 1 (physSingle P Lf) (fun _ => 1)
    (physDimP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field) (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀)
    Lf.order_pos (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
    (phys_role_laws P Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physicalLink_of_lift P P.field.complexEmbedding P.field.complexEmbedding Lf 1 (physSingle P Lf)
      (fun _ => 1) (by simp) (fun _ => by simp) hper ?_) (fun G h => by simp at h)
  · simp only [Option.some.injEq] at h
    subst h
    show (List.flatMap (fun ℓ => [ℓ]) _).Perm _
    simp
  · simp only [physSingle, map_div₀, map_natCast]
    field_simp

end SymPlGH.Evaluation.Ordinary.TypedRecord

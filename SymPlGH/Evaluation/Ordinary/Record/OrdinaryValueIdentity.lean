module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCollect
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueLift
public import SymPlGH.Evaluation.Ordinary.Record.ClassRoleLaws

/-!
# The value identity of the typed-parity record tables

Theorem 17.23 (the record and the scalar: `ι(Z(G)) = c(G) · value(e(G))`),
Section 3 (the ordinary lift `M(x, y) = a β_x β_y H(C x, C y)`), Lemma 17.9
(the zero case and the role matrices in class coordinates). For record tables whose coupon values,
read in `ℂ`, are the presented role matrices of orthonormal class coordinates with the edge matrix and the
weights of an ordinary lift of the interaction, the value of every nonempty connected input is the
compiled scalar times the value of the compiled expression, in the record field
(`ordinaryValueIdentity`), given the zero case of inputs of nontrivial total charge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly

/-- The value of an expression read through a ring map is the map of its value. -/
theorem exprValue_map {n : ℕ} {S : CouponSignature n} {𝕜 𝕜' : Type} [CommRing 𝕜] [CommRing 𝕜'] (f : 𝕜 →+* 𝕜')
    (dim : Fin n → ℕ) (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      Expr.value dim (fun k => (mat k).map f) e = (Expr.value dim mat e).map f
  | _, _, .coupon k => rfl
  | _, _, .id _ => by simp [Expr.value]
  | _, _, .read _ => by simp [Expr.value]
  | _, _, .comp g h => by
      simp only [Expr.value, exprValue_map f dim mat g, exprValue_map f dim mat h, Matrix.map_mul]
  | _, _, .tensor g h => by
      simp only [Expr.value, exprValue_map f dim mat g, exprValue_map f dim mat h]
      ext a b
      simp [Matrix.kroneckerMap_apply]

variable {N : ℕ} {Gc : Type} [CommGroup Gc] [Fintype Gc] [DecidableEq Gc] (charge : LineLetter N → Gc)
  {q : ℕ} (P : Presentation q) {L : ExactFieldPresentation} (ι : P.field.K →ₐ[ℚ] L.K)
  {T : TypedRecordTables L} (ρ : CompiledRoles T N (LineBlock charge))

/-- The complex reading of the input values through `ι`. -/
abbrev ordEmb : P.field.K →+* ℂ := L.complexEmbedding.comp ι.toRingHom

/-- **The value identity of the record tables** (Theorem 17.23, for the typed-parity tables): for
coupon values whose complex readings are the presented role matrices of orthonormal class coordinates
(`hon`, `hmat`) with the edge matrix and the weights of an ordinary lift `Lf` of the interaction read
through `ι`, nonzero normalizations `s`, `κ`, a common period `N` of the phases, the single-vertex
scalar, and the zero case of inputs of nontrivial total charge (`hzero`, Lemma 17.9):
`ι(Z(G)) = c(G) · value(e(G))` for every nonempty connected input. -/
theorem ordinaryValueIdentity (hN : 0 < N) (hwords : ∀ b, ρ.words b = b.val)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
    (Lf : OrdinaryLift fun x y => ordEmb P ι (P.interaction.table x y))
    (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    (s single : L.K) (κ : LineLetter N → L.K) (hs : L.complexEmbedding s ≠ 0)
    (hκ : ∀ ℓ, L.complexEmbedding (κ ℓ) ≠ 0)
    (hsingle : L.complexEmbedding single * (Lf.order : ℂ) = (q : ℂ))
    (cc : ClassCoords ρ (𝕜 := ℂ) T.dim Lf.order) (hon : cc.Orthonormal)
    (hmat : ∀ k, roleValue (fun k => (T.mat k).map L.complexEmbedding) k =
      presentedRole cc (liftU P (ordEmb P ι) L.complexEmbedding Lf s)
        (liftWt P (ordEmb P ι) L.complexEmbedding Lf κ) k)
    (hzero : ∀ G', chargeOf charge (consumedLines hN (code G').2.1) ≠ 1 → value P G'.val.val = 0) :
    ∀ G, ι (value P G.val.val) =
      compiledScalar hN (collectBlocks charge) s single κ (code G) *
        T.value (compiledExprOf ρ hN (collectBlocks charge) (code G)) := by
  intro G
  have hid := compiledValueIdentity_collectBlocks charge P ρ (ordEmb P ι) L.complexEmbedding hN hwords code
    hcode s single κ T.dim (fun k => (T.mat k).map L.complexEmbedding) Lf.order_pos cc
    (roleLaws_of_presented _ _ hon _ hmat)
    (physicalLink_of_lift P (ordEmb P ι) L.complexEmbedding Lf s single κ hs hκ hper hsingle) hzero G
  apply L.complexEmbedding.injective
  rw [map_mul]
  refine hid.trans ?_
  rw [exprValue_map]
  rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord

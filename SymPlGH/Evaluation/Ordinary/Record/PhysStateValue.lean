module

public import SymPlGH.Evaluation.Ordinary.Record.PhysStateRanges
public import SymPlGH.Evaluation.Ordinary.Record.StateGens
public import SymPlGH.Evaluation.Ordinary.Record.OrdinaryValueIdentity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledCouponParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledParity
public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgIdentity

/-!
# The value of the compiled expression over the state maps of the physical coupons

See Theorem 17.23.

When every coupon of an expression maps the chart range of its input word into the chart range of its output word,
the value of the expression with every coupon compressed by the charts of its words is the compression of its value
(`exprValue_compress`); on a closed expression the two values agree (`exprValue_compress_closed`).

The map of the state palette of a coupon of correct parity of the physical record tables is the compression of its
matrix by the charts of its words (`physMat_stateCouponGen`), and the chart range of the output word fixes the matrix
(`physMatC_range`). So the value of the compiled expression of an input over the state maps of the coupons is the
value of the physical record tables, read in `ℂ` (`physValue_stateCouponGen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PaletteData PLetter letterWordL rL lineExtAlph RoleParity statePalette)
open Matrix
open scoped Matrix Kronecker

/-! ## Compression of the coupons by isometric charts -/

section Compress

variable {n : ℕ} {S : CouponSignature n} {dW dS : Fin n → ℕ} {ι : ∀ x, Matrix (Fin (dW x)) (Fin (dS x)) ℂ}

/-- **The value of an expression with its coupons compressed by the charts** is the compression of its value, when
every coupon of the expression maps the chart range of its input word into the chart range of its output word; the
value then maps the chart range of its input word into the chart range of its output word. -/
theorem exprValue_compress (hiso : ∀ x, (ι x)ᴴ * ι x = 1)
    (M : ∀ k, Matrix (WordIdx dW (S.output k)) (WordIdx dW (S.input k)) ℂ) {p : Fin S.coupons → Prop}
    (h : ∀ k, p k →
      wordIsoRange ι (S.output k) * M k * wordIsoRange ι (S.input k) = M k * wordIsoRange ι (S.input k)) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), CouponsIn p e →
      (wordIsoChart ι v)ᴴ * Expr.value dW M e * wordIsoChart ι u =
          Expr.value dS (fun k => (wordIsoChart ι (S.output k))ᴴ * M k * wordIsoChart ι (S.input k)) e ∧
        wordIsoRange ι v * Expr.value dW M e * wordIsoRange ι u = Expr.value dW M e * wordIsoRange ι u
  | _, _, .coupon k, hk => ⟨rfl, h k hk⟩
  | _, _, .id w, _ => by
    refine ⟨?_, ?_⟩
    · show (wordIsoChart ι w)ᴴ * 1 * wordIsoChart ι w = 1
      rw [Matrix.mul_one, wordIsoChart_iso hiso w]
    · show wordIsoRange ι w * 1 * wordIsoRange ι w = 1 * wordIsoRange ι w
      rw [Matrix.mul_one, Matrix.one_mul, wordIsoRange_idem hiso w]
  | _, _, .read a, _ => by
    refine ⟨?_, ?_⟩
    · show (wordIsoChart ι [a])ᴴ * 1 * wordIsoChart ι [a] = 1
      rw [Matrix.mul_one, wordIsoChart_iso hiso [a]]
    · show wordIsoRange ι [a] * 1 * wordIsoRange ι [a] = 1 * wordIsoRange ι [a]
      rw [Matrix.mul_one, Matrix.one_mul, wordIsoRange_idem hiso [a]]
  | _, _, .comp (u := u) (v := v) (w := w) f g, hfg => by
    obtain ⟨hf1, hf2⟩ := exprValue_compress hiso M h f hfg.1
    obtain ⟨hg1, hg2⟩ := exprValue_compress hiso M h g hfg.2
    have hkey : Expr.value dW M f * wordIsoChart ι u =
        wordIsoChart ι v * ((wordIsoChart ι v)ᴴ * Expr.value dW M f * wordIsoChart ι u) := by
      calc Expr.value dW M f * wordIsoChart ι u
          = Expr.value dW M f * wordIsoRange ι u * wordIsoChart ι u := by
            rw [Matrix.mul_assoc, wordIsoRange_mul_chart hiso u]
        _ = wordIsoRange ι v * Expr.value dW M f * wordIsoRange ι u * wordIsoChart ι u := by rw [hf2]
        _ = wordIsoRange ι v * Expr.value dW M f * wordIsoChart ι u := by
            rw [Matrix.mul_assoc _ (wordIsoRange ι u), wordIsoRange_mul_chart hiso u]
        _ = wordIsoChart ι v * ((wordIsoChart ι v)ᴴ * Expr.value dW M f * wordIsoChart ι u) := by
            simp only [wordIsoRange, Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · show (wordIsoChart ι w)ᴴ * (Expr.value dW M g * Expr.value dW M f) * wordIsoChart ι u =
        Expr.value dS _ g * Expr.value dS _ f
      rw [← hg1, ← hf1, Matrix.mul_assoc _ (Expr.value dW M g * Expr.value dW M f), Matrix.mul_assoc
        (Expr.value dW M g), hkey]
      simp only [Matrix.mul_assoc]
    · show wordIsoRange ι w * (Expr.value dW M g * Expr.value dW M f) * wordIsoRange ι u =
        Expr.value dW M g * Expr.value dW M f * wordIsoRange ι u
      calc wordIsoRange ι w * (Expr.value dW M g * Expr.value dW M f) * wordIsoRange ι u
          = wordIsoRange ι w * Expr.value dW M g * (Expr.value dW M f * wordIsoRange ι u) := by
            simp only [Matrix.mul_assoc]
        _ = wordIsoRange ι w * Expr.value dW M g * (wordIsoRange ι v * Expr.value dW M f * wordIsoRange ι u) := by
            rw [hf2]
        _ = wordIsoRange ι w * Expr.value dW M g * wordIsoRange ι v * Expr.value dW M f * wordIsoRange ι u := by
            simp only [Matrix.mul_assoc]
        _ = Expr.value dW M g * wordIsoRange ι v * Expr.value dW M f * wordIsoRange ι u := by rw [hg2]
        _ = Expr.value dW M g * (wordIsoRange ι v * Expr.value dW M f * wordIsoRange ι u) := by
            simp only [Matrix.mul_assoc]
        _ = Expr.value dW M g * Expr.value dW M f * wordIsoRange ι u := by rw [hf2, Matrix.mul_assoc]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, hfg => by
    obtain ⟨hf1, hf2⟩ := exprValue_compress hiso M h f hfg.1
    obtain ⟨hg1, hg2⟩ := exprValue_compress hiso M h g hfg.2
    refine ⟨?_, ?_⟩
    · show (wordIsoChart ι (v ++ v'))ᴴ * (Expr.value dW M f ⊗ₖ Expr.value dW M g).submatrix (appendEquiv dW v v')
          (appendEquiv dW u u') * wordIsoChart ι (u ++ u') =
        (Expr.value dS _ f ⊗ₖ Expr.value dS _ g).submatrix (appendEquiv dS v v') (appendEquiv dS u u')
      rw [wordIsoChart_append v v', wordIsoChart_append u u', conjTranspose_submatrix, submatrix_mul_equiv,
        submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hf1, hg1]
    · show wordIsoRange ι (v ++ v') * (Expr.value dW M f ⊗ₖ Expr.value dW M g).submatrix (appendEquiv dW v v')
          (appendEquiv dW u u') * wordIsoRange ι (u ++ u') =
        (Expr.value dW M f ⊗ₖ Expr.value dW M g).submatrix (appendEquiv dW v v') (appendEquiv dW u u') *
          wordIsoRange ι (u ++ u')
      rw [wordIsoRange_append v v', wordIsoRange_append u u', submatrix_mul_equiv, submatrix_mul_equiv,
        submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, hf2, hg2]

/-- **On a closed expression the compressed coupons have the same value**, when every coupon of the expression maps
the chart range of its input word into the chart range of its output word. -/
theorem exprValue_compress_closed (hiso : ∀ x, (ι x)ᴴ * ι x = 1)
    (M : ∀ k, Matrix (WordIdx dW (S.output k)) (WordIdx dW (S.input k)) ℂ) {p : Fin S.coupons → Prop}
    (h : ∀ k, p k →
      wordIsoRange ι (S.output k) * M k * wordIsoRange ι (S.input k) = M k * wordIsoRange ι (S.input k))
    (e : Expr S [] []) (he : CouponsIn p e) :
    Expr.value dS (fun k => (wordIsoChart ι (S.output k))ᴴ * M k * wordIsoChart ι (S.input k)) e =
      Expr.value dW M e := by
  rw [← (exprValue_compress hiso M h e he).1]
  show (1 : Matrix Unit Unit ℂ)ᴴ * Expr.value dW M e * 1 = Expr.value dW M e
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

end Compress

/-! ## The state maps of the physical coupons -/

namespace Ribbon

section Tables

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

/-- **The maps of the state palette of the coupons of the physical record tables** (`stateAtomGen`). -/
abbrev physStateCouponGen : ∀ c : Fin (physTables T R).signature.coupons,
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)) :=
  stateAtomGen (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R) (inp := (physTables T R).signature.input)
    (out := (physTables T R).signature.output) (physMatC T R)

/-- **The state map of a coupon of correct parity is the compression of its matrix** by the charts of its words. -/
theorem physMat_stateCouponGen (c : Fin (physTables T R).signature.coupons) (hc : RoleParity (physRoleOf T R c)) :
    physMat (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
        (someL (physLetterT T R)) (physStateCouponGen T R) c =
      (wordIsoChart (physChart T R) ((physTables T R).signature.output c))ᴴ * physMatC T R c *
        wordIsoChart (physChart T R) ((physTables T R).signature.input c) := by
  refine physMatP_stateAtomGen (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R)
    (inp := (physTables T R).signature.input) (out := (physTables T R).signature.output) (physMatC T R) c ?_
  show (physMatC T R c).submatrix _ _ ∈ _
  rw [physMatC, physTables_mat_map T R c]
  exact physPres_real_mem Lf hdiag scale frt hr₀ hrh₀ hW₀ (physRoleOf T R c) hc

/-- **The value of the compiled expression over the state maps of the coupons is the value of the physical record
tables** (Lemma 17.19): the state maps are the compressions of
the coupon matrices by the charts of their words, and the chart range of the output word fixes every coupon matrix. -/
theorem physValue_stateCouponGen (G : NonemptyConnectedPublicGraphInput) :
    Expr.value (physDim (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) (someL (physLetterT T R)))
      (physMat (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
        (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)) (someL (physLetterT T R)) (physStateCouponGen T R))
      (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) () () =
    R.L.complexEmbedding ((physTables T R).value
      (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) := by
  have hok : CouponsIn (fun c => RoleParity (physRoleOf T R c))
      (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) :=
    couponsIn_compiledExpr (physRoles T R) (physRoleOf T R) (physRoles_roleOf_coupon T R) _
      (roleParity_compiledGroupsOf Lf.toPeriodicLift.period_pos (lift_period_even Lf) (physRoles T R).words physCollect
        (recordTreeCode_correct mapContourProgram G) legsOne_fst_all)
  have hiso := stateChart_iso (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀) (someL (physLetterT T R)) (physTables T R).dim (physLetterIdxT T R)
  rw [value_congr_couponsIn _ _ (CouponsIn.mono (fun c hc => physMat_stateCouponGen T R c hc) _ hok),
    exprValue_compress_closed hiso (physMatC T R) (fun c _ => by rw [physMatC_range T R c]) _ hok]
  exact congrFun (congrFun (exprValue_map R.L.complexEmbedding (physTables T R).dim (physTables T R).mat
    (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) ()) ()

end Tables

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

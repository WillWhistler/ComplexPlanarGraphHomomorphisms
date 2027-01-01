module

public import SymPlGH.Problem.Paid.PaidClassReturnMaskPalette
public import SymPlGH.Problem.Source.SourceDomainFieldBatch
public import SymPlGH.Problem.Twin.TwinChargedFieldChange

/-!
# Transport of a paid class return palette

Changing the field leaves every tag and label in place. Enlarging
the roster keeps the declared indices of the original tables, the
charged pair, the normalized return and the component mask.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum

open PlanarCounting.Statement
open SymPlGH.SheetSelector
open PlanarHom.Complexity.MixedCode
open scoped Classical Matrix

variable {Q W I : Type} {q m b u dt : ℕ} {P : Presentation q}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}
variable {D : TwinSplitDatum P m}
variable {M : Fin b → Matrix (Fin q) (Fin q) P.field.K} {U : Fin u → Fin q → P.field.K}
variable {domains : Fin dt → Set (Fin q)} {B : Fin b → Fin dt → Fin dt → Prop}
variable {T : Fin u → Fin dt → Prop} {tag : Fin dt} {t : ℕ}
variable {V mate : Matrix (Fin m) (Fin m) P.field.K} {part : Fin m → I}

/-- The normalized class return commutes with field maps. -/
theorem normalizedClassReturn_mapField (F : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] F.K)
    (G : Matrix (Fin m) (Fin m) P.field.K) :
    (normalizedClassReturn (P := P) G).map φ =
      normalizedClassReturn (P := P.mapField F φ) (G.map φ) := by
  ext i j
  simp only [normalizedClassReturn,Matrix.map_apply,map_div₀,map_mul]
  rfl

namespace ClassReturnMaskPalette

/-- Embedding all coefficients preserves the paid class palette
with exact recovery in the new rational coordinate basis. -/
def mapField
    (pal : ClassReturnMaskPalette D M U domains B T tag t V mate part qbits wbits oracle)
    (F : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] F.K) :
    ClassReturnMaskPalette (D.mapField F φ) (fun i => (M i).map φ)
      (fun l i => φ (U l i)) domains B T tag t (V.map φ) (mate.map φ) part qbits wbits oracle where
  size := pal.size
  tables i := (pal.tables i).map φ
  rules := pal.rules
  keep := pal.keep
  forward := pal.forward
  mate := pal.mate
  normal := pal.normal
  mask := pal.mask
  retained i := ⟨congrArg (fun A : Matrix (Fin q) (Fin q) P.field.K => A.map φ) (pal.retained i).1,
    (pal.retained i).2⟩
  forwardRead := by
    exact (congrArg (fun A : Matrix (Fin q) (Fin q) P.field.K => A.map φ) pal.forwardRead).trans
      (D.mapField_chargedEdge F φ t V).symm
  mateRead := by
    exact (congrArg (fun A : Matrix (Fin q) (Fin q) P.field.K => A.map φ) pal.mateRead).trans
      (D.mapField_chargedEdge F φ t mate).symm
  normalRead := by
    change (pal.tables pal.normal).map φ =
      (normalizedClassReturn (P := P.mapField F φ) (V.map φ * mate.map φ)).submatrix D.classOf D.classOf
    have product : (V * mate).map φ = V.map φ * mate.map φ := Matrix.map_mul
    have normalized := (normalizedClassReturn_mapField F φ (V * mate)).trans
      (congrArg (normalizedClassReturn (P := P.mapField F φ)) product)
    rw [pal.normalRead]
    exact congrArg (fun A : Matrix (Fin m) (Fin m) F.K => A.submatrix D.classOf D.classOf) normalized
  maskRead := by
    rw [pal.maskRead]
    ext i j
    change φ (if part (D.classOf i) = part (D.classOf j) then 1 else 0) = _
    change _ = if part (D.classOf i) = part (D.classOf j) then 1 else 0
    split_ifs <;> simp only [map_one,map_zero] <;> rfl
  forwardAt := pal.forwardAt
  mateAt := pal.mateAt
  normalAt := pal.normalAt
  maskAt := pal.maskAt
  access := by
    change DomainProductQuery F.planarHomBasis (fun l i j => φ (pal.tables l i j))
      (fun l i => φ (U l i)) (fun _ => 1) domains pal.rules T qbits wbits oracle
    simpa only [map_one] using pal.access.comp
      (domainFieldMapStructuredFiniteQuery P.field.planarHomBasis F.planarHomBasis
        φ pal.tables U (fun _ => 1) domains pal.rules T)

end ClassReturnMaskPalette

end SymPlGH.GHStatement.TwinSplitDatum

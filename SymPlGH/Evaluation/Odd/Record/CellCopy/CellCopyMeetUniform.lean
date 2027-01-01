module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyMeetCoords
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeUniform
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinRule
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The transported projection of the meet word is uniform in the pairs outside the bundle (Section 15)

Lemmas 13.27, 15.16 and 15.17.

* `conj_ofEquiv_cast`, `rtensorMat_submatrix_prod`: matrix identities of the reindexings;
* `copyTransportE_projAt`: the transport of the range projection of `u` read on the realization word of `w` is the
  transport of the identity of `u` read through the cast of the coordinates;
* `cellPin_projAt_tensor`: **on the coordinates of the cell word beside `V`, the transported projection of the copy
  word `u_c` of `Sw''` beside the carried `V` is the transport of the identity of `u_c` read through the cast `θ_c`,
  beside the identity of the coordinates of `V`**;
* `cellPin_projAt_uniform`: **at the pairs `(cB, cD)`, these projections form a uniform family in `cD`**, when the
  cell words of `Sw''` at the points of `P` transport their identities to `1` and the others read only the slots of
  the cell (`cellCopy_id_uniform_sorted`), the casts `θ_c` agreeing at all pairs (`cellCopyEquiv_heq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Reindex

variable {K A B Z Z' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']

/-- A matrix between the matrices of a bijection and of its inverse is the reindexed matrix. -/
theorem conj_ofEquiv_cast {Mb M : Matrix (K × B) (K × B) ℂ} {Tw : Matrix (K × A) (K × A) ℂ}
    {Lm : Matrix (K × A) (K × B) ℂ} {Rm : Matrix (K × B) (K × A) ℂ} (γ : A ≃ B) (hT : Tw = Lm * Mb * Rm) (hM : Mb = M)
    (hL : Lm = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv γ.symm) (hR : Rm = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv γ) :
    Tw = M.submatrix (Prod.map id γ) (Prod.map id γ) := by
  subst hT hM hL hR
  rw [← ofEquiv_refl, ofEquiv_prod, ofEquiv_prod, ofEquiv_mul, mul_ofEquiv]
  rfl

/-- A property of a family holds for a pointwise equal family. -/
theorem prop_of_pointwise {α β : Type*} {p : (α → β) → Prop} {X X' : α → β} (hX : p X') (h : ∀ a, X a = X' a) :
    p X :=
  (funext h : X = X') ▸ hX

/-- A matrix read on the inverse of a reindexing, read back. -/
theorem eq_submatrix_of_submatrix {M : Matrix (K × B) (K × B) ℂ} {R : Matrix (K × A) (K × A) ℂ} (e : B ≃ A)
    (h : M.submatrix ((Equiv.refl K).prodCongr e.symm) ((Equiv.refl K).prodCongr e.symm) = R) :
    M = R.submatrix (Prod.map id e) (Prod.map id e) := by
  subst h
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp

/-- **The reading of a reindexed right tensor rule through a splitting bijection.** -/
theorem submatrix_rtensor_chain {Bw Bu Bu₁ Q₁ Q₂ : Type} [Fintype Bw] [DecidableEq Bw] [Fintype Bu] [DecidableEq Bu]
    [Fintype Bu₁] [DecidableEq Bu₁] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    {X : Matrix (K × Bw) (K × Bw) ℂ} {Y' : Matrix (K × Bu) (K × Bu) ℂ} {M : Matrix (K × Bu₁) (K × Bu₁) ℂ}
    (γ : Bw ≃ Bu) (Aq : Bu ≃ Bu₁ × Z) (φ : Bw ≃ Q₁ × Q₂) (θ : Q₁ → Bu₁) (g : Q₂ ≃ Z)
    (ha : X = Y'.submatrix (Prod.map id γ) (Prod.map id γ))
    (hb : Y' = (Fine.rtensorMat M Z).submatrix (Prod.map id Aq) (Prod.map id Aq))
    (hk : ∀ z, Aq (γ (φ.symm z)) = (θ z.1, g z.2)) :
    X.submatrix (Prod.map id φ.symm) (Prod.map id φ.symm) =
      Fine.rtensorMat (M.submatrix (Prod.map id θ) (Prod.map id θ)) Q₂ := by
  subst ha hb
  ext ⟨i, a, z⟩ ⟨j, b, z'⟩
  simp only [Matrix.submatrix_apply, Prod.map, id, hk, Fine.rtensorMat, Matrix.of_apply, Matrix.one_apply,
    g.injective.eq_iff]

/-- A reindexed matrix read through a map into the reindexed coordinates. -/
theorem submatrix_symm_submatrix {M : Matrix (K × B) (K × B) ℂ} (ψ : B ≃ A) (θ : Z → A) (θ₁ : Z → B)
    (h : ∀ t, ψ.symm (θ t) = θ₁ t) :
    (M.submatrix ((Equiv.refl K).prodCongr ψ.symm) ((Equiv.refl K).prodCongr ψ.symm)).submatrix (Prod.map id θ)
      (Prod.map id θ) = M.submatrix (Prod.map id θ₁) (Prod.map id θ₁) := by
  ext ⟨i, t⟩ ⟨j, t'⟩
  simp [h]

end Reindex

namespace RNatCell


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.FId Notation.LObjY
  Notation.AlphY Notation.CTY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CBaseY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.bw Notation.EActY Notation.VacY
  Notation.Xc Notation.Wv Notation.SSY Notation.GW

/-- The transport of the identity of a word, with the identity taken in either spelling of the category. -/
theorem copyTransport_id_copyWords (U : Detectors.Alpha.AWords (FObjY)) :
    copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U) = (FCTY) FId[U] :=
  ((show copyTransport Y (@CategoryStruct.id (CopyWords Y) _ U) = copyTransportE Y ((FAlphY).realize
      (InducedCategory.Hom.hom (@CategoryStruct.id (CopyWords Y) _ U))) from rfl).trans
    (congrArg (copyTransportE Y) ((FAlphY).realize_id U))).trans (copyTransport_id_eq Y U).symm

/-- **The transport of the range projection of `u` read on the realization word of `w`** is the transport of the
identity of `u` read through the cast of the coordinates. -/
theorem copyTransportE_projAt (w u : Detectors.Alpha.AWords (FObjY)) (h' : (FAlphY).rword w = (FAlphY).rword u) :
    copyTransportE Y ((FAlphY).projAt w u h') =
      ((FCTY) (𝟙 u)).submatrix (Prod.map id (Equiv.cast (congrArg (GW) h')))
        (Prod.map id (Equiv.cast (congrArg (GW) h'))) := by
  have c1 := copyTransportE_comp Y (eqToHom (congrArg (FExtY).wordObj h'))
    ((FAlphY).rproj u ≫ eqToHom (congrArg (FExtY).wordObj h').symm)
  have c2 := copyTransportE_comp Y ((FAlphY).rproj u) (eqToHom (congrArg (FExtY).wordObj h').symm)
  have q := copyTransport_id_eq Y u
  have E₁ := copyTransportE_eqToHom Y h' (congrArg (FExtY).wordObj h')
  have E₂ := copyTransportE_eqToHom_symm Y h' (congrArg (FExtY).wordObj h').symm
  exact conj_ofEquiv_cast _ (c1.trans (congrArg (· * _) c2)) q.symm E₂ E₁

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw Sw'' : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2 Notation.V0

/-- **The coordinates of the copy word of `Sw''` at the coordinates of the copy word of `Sw` beside a carried word**:
the cast of the coordinates through the equal realization words splits as the cast of the copy words beside the
coordinates of the carried word. -/
theorem cellPin_cast_split (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw'' (newPairs Y N c)))
    (z : (TAY) × Wv V) :
    copyAppendEquiv Y (copyCellWord Y Sw'' (newPairs Y N c)) (V0)
        (Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·) hr rfl)) ((cellPinEquiv Y N Sw c V).symm z)) =
      (Equiv.cast (congrArg (GW) hr) ((cellCopyEquiv Y N Sw c).symm z.1),
        (copyBaseEquiv Y (cellPair₀ Y) V).symm z.2) := by
  have k := copyWireAppend_heq Y hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))
    (cast_heq (congrArg (GW) (congrArg₂ (· ++ ·) hr rfl)) ((cellPinEquiv Y N Sw c V).symm z)).symm
  have e : copyAppendEquiv Y (copyCellWord Y Sw (newPairs Y N c)) (V0) ((cellPinEquiv Y N Sw c V).symm z) =
      ((cellCopyEquiv Y N Sw c).symm z.1, (copyBaseEquiv Y (cellPair₀ Y) V).symm z.2) := by
    apply ((cellCopyEquiv Y N Sw c).prodCongr (copyBaseEquiv Y (cellPair₀ Y) V)).injective
    exact ((cellPinEquiv Y N Sw c V).apply_symm_apply z).trans
      (((cellCopyEquiv Y N Sw c).prodCongr (copyBaseEquiv Y (cellPair₀ Y) V)).apply_symm_apply z).symm
  refine Prod.ext (eq_of_heq ?_) ?_
  · exact k.1.symm.trans ((heq_of_eq (congrArg Prod.fst e)).trans (cast_heq _ _).symm)
  · exact (eq_of_heq k.2).symm.trans (congrArg Prod.snd e)

/-- **On the coordinates of the cell word beside `V`, the transported projection of the copy word of `Sw''` beside the
carried `V` is the transport of the identity of the copy word of `Sw''` read through the cast `θ_c`, beside the
identity of the coordinates of `V`.** -/
theorem cellPin_projAt_tensor (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hr : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw'' (newPairs Y N c)))
    (hV0 : (FCTY) FId[V0] = 1) :
    (copyTransportE Y ((FAlphY).projAt (copyCellWord Y Sw (newPairs Y N c) ⊗ V0)
        (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0) (congrArg₂ (· ++ ·) hr rfl))).submatrix
        (Prod.map id (cellPinEquiv Y N Sw c V).symm) (Prod.map id (cellPinEquiv Y N Sw c V).symm) =
      Fine.rtensorMat (((FCTY) FId[copyCellWord Y Sw'' (newPairs Y N c)]).submatrix
        (Prod.map id fun t => Equiv.cast (congrArg (GW) hr) ((cellCopyEquiv Y N Sw c).symm t))
        (Prod.map id fun t => Equiv.cast (congrArg (GW) hr) ((cellCopyEquiv Y N Sw c).symm t))) (Wv V) := by
  have c1 := copyTransportE_comp Y (eqToHom (congrArg (FExtY).wordObj
      (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))))
    ((FAlphY).rproj (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0) ≫ eqToHom (congrArg (FExtY).wordObj
      (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))).symm)
  have c2 := copyTransportE_comp Y ((FAlphY).rproj (copyCellWord Y Sw'' (newPairs Y N c) ⊗ V0))
    (eqToHom (congrArg (FExtY).wordObj
      (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))).symm)
  have q := copyRproj_tensor Y (copyCellWord Y Sw'' (newPairs Y N c)) (V0)
  have E₁ := copyTransportE_eqToHom Y (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))
    (congrArg (FExtY).wordObj (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0))))
  have E₂ := copyTransportE_eqToHom_symm Y (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))
    (congrArg (FExtY).wordObj (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))).symm
  have a := conj_ofEquiv_cast _ (c1.trans (congrArg (· * _) c2)) q E₂ E₁
  have b := copyTransport_id_tensor Y (copyCellWord Y Sw'' (newPairs Y N c)) (V0) hV0
  have b' := eq_submatrix_of_submatrix _ b
  exact submatrix_rtensor_chain
    (Equiv.cast (congrArg (GW) (congrArg₂ (· ++ ·) hr (rfl : (FAlphY).rword (V0) = (FAlphY).rword (V0)))))
    (copyAppendEquiv Y (copyCellWord Y Sw'' (newPairs Y N c)) (V0)) (cellPinEquiv Y N Sw c V)
    (fun t => Equiv.cast (congrArg (GW) hr) ((cellCopyEquiv Y N Sw c).symm t))
    (copyBaseEquiv Y (cellPair₀ Y) V).symm a b' (cellPin_cast_split Y N Sw Sw'' V c hr)

/-- The coordinates of the copy words at two position pairs, read back from the same coordinates of the cell word,
are heterogeneously equal. -/
theorem cellCopyEquiv_symm_heq (c c' : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (t : TAY) :
    HEq ((cellCopyEquiv Y N Sw c).symm t) ((cellCopyEquiv Y N Sw c').symm t) := by
  have e := cellCopyEquiv_heq Y N Sw c' c (Equiv.cast (congrArg (GW) (copyCellWord_rword_pairs Y N Sw c c'))
    ((cellCopyEquiv Y N Sw c).symm t)) ((cellCopyEquiv Y N Sw c).symm t) (cast_heq _ _)
  have e' := (Equiv.eq_symm_apply (cellCopyEquiv Y N Sw c')).mpr (e.trans ((cellCopyEquiv Y N Sw c).apply_symm_apply t))
  exact (cast_heq _ _).symm.trans (heq_of_eq e')

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record

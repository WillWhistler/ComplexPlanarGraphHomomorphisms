module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldMeet
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCoordHEq
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The copy of the single-lift cable through a meet of words, on the coordinates of the cell word (Section 15)

See Section 15.

* `meet_reindex`: a compression `Ow = ((Π E′) ⊗ 1) Ow′ (1 ⊗ (E Π))` through the matrices `E`, `E′` of a bijection `γ`
  of the coordinates, read on coordinates `φ` of `Ow` and `κ` of `Ow′` with `φ ∘ γ⁻¹ = κ`, is the compression of
  the read `Ow′` by the read `Π`;
* `copyTransportE_eqToHom`, `copyTransportE_eqToHom_symm`: the transports of the identifications of equal
  realization words are the matrices of the casts of the coordinates;
* `cellPinCopy_meet`: **the copy at `c` of the single-lift cable through the cell word and a word `V` is the old
  cable through a word `W′ ⊗ V` read on coordinates `κ`, compressed by the transported projection of a word `u ⊗ V`
  read on the coordinates of the cell word**, when the copy word at `c` beside `V` lies in the range of `W′ ⊗ V` with
  range projection the product of those of `W′ ⊗ V` and `u ⊗ V`, and `κ` agrees with `cellPinEquiv` through the cast.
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

section MeetReindex

variable {K Bw Bw' Q Lx Lq : Type} [Fintype K] [DecidableEq K] [Fintype Bw] [DecidableEq Bw] [Fintype Bw']
  [DecidableEq Bw'] [Fintype Q] [DecidableEq Q] [Fintype Lx] [DecidableEq Lx] [Fintype Lq] [DecidableEq Lq]

/-- **A compression through the matrices of a bijection of the coordinates, read on compatible coordinates.** -/
theorem meet_reindex {Ow : Matrix ((K × Bw) × Lx) (Lx × (K × Bw)) ℂ}
    {Ow' : Matrix ((K × Bw') × Lx) (Lx × (K × Bw')) ℂ} {Pu : Matrix (K × Bw) (K × Bw) ℂ}
    {E : Matrix (K × Bw') (K × Bw) ℂ} {E' : Matrix (K × Bw) (K × Bw') ℂ}
    (h : Ow = ((Pu * E') ⊗ₖ (1 : Matrix Lx Lx ℂ)) * Ow' * ((1 : Matrix Lx Lx ℂ) ⊗ₖ (E * Pu)))
    (γ : Bw ≃ Bw') (hE : E = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv γ) (hE' : E' = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv γ.symm)
    (φ : Bw ≃ Q) (κ : Bw' ≃ Q) (hκ : ∀ z, φ (γ.symm z) = κ z) (lq : Lx ≃ Lq) :
    Ow.submatrix (Prod.map (Prod.map id φ.symm) lq.symm) (Prod.map lq.symm (Prod.map id φ.symm)) =
      ((Pu.submatrix (Prod.map id φ.symm) (Prod.map id φ.symm)) ⊗ₖ (1 : Matrix Lq Lq ℂ)) *
        Ow'.submatrix (Prod.map (Prod.map id κ.symm) lq.symm) (Prod.map lq.symm (Prod.map id κ.symm)) *
        ((1 : Matrix Lq Lq ℂ) ⊗ₖ Pu.submatrix (Prod.map id φ.symm) (Prod.map id φ.symm)) := by
  have h' : ∀ z, γ.symm (κ.symm z) = φ.symm z := fun z => by
    rw [Equiv.eq_symm_apply, hκ, Equiv.apply_symm_apply]
  have hE₁ : E' = ofEquiv ((Equiv.refl K).prodCongr γ.symm) := by
    rw [hE', ← ofEquiv_refl, ofEquiv_prod]
  have hE₂ : E = ofEquiv ((Equiv.refl K).prodCongr γ) := by
    rw [hE, ← ofEquiv_refl, ofEquiv_prod]
  rw [hE₁, mul_ofEquiv] at h
  rw [hE₂, ofEquiv_mul] at h
  subst h
  rw [← Matrix.submatrix_mul_equiv _ _ _ (lq.symm.prodCongr ((Equiv.refl K).prodCongr κ.symm)) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (((Equiv.refl K).prodCongr κ.symm).prodCongr lq.symm) _]
  congr 2
  · ext ⟨⟨i, a⟩, l⟩ ⟨⟨j, b⟩, l'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h']
  · ext ⟨l, ⟨i, a⟩⟩ ⟨l', ⟨j, b⟩⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h']

/-- The matrix of a cast along a proof of `A = A`, beside the identity, is the identity. -/
theorem one_kron_ofEquiv_cast (p : Bw = Bw) :
    (1 : Matrix K K ℂ) ⊗ₖ ofEquiv (Equiv.cast p) = 1 := by
  rw [Equiv.cast_refl, ofEquiv_refl, Matrix.one_kronecker_one]

/-- The matrix of the inverse of a cast along a proof of `A = A`, beside the identity, is the identity. -/
theorem one_kron_ofEquiv_cast_symm (p : Bw = Bw) :
    (1 : Matrix K K ℂ) ⊗ₖ ofEquiv (Equiv.cast p).symm = 1 := by
  rw [Equiv.cast_refl, Equiv.refl_symm, ofEquiv_refl, Matrix.one_kronecker_one]

end MeetReindex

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
  Notation.Xc Notation.Wv


/-- **The transport of the identification of equal realization words is the matrix of the cast of the
coordinates.** -/
theorem copyTransportE_eqToHom {T T' : List Bool} (h : T = T') (p : (FExtY).wordObj T = (FExtY).wordObj T') :
    copyTransportE Y (eqToHom p) = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      ofEquiv (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T))) h)) := by
  subst h
  exact ((congrArg (copyTransportE Y) (eqToHom_refl _ _)).trans
    (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y T))).trans (one_kron_ofEquiv_cast _).symm

/-- The transport of the inverse identification of equal realization words is the matrix of the inverse cast. -/
theorem copyTransportE_eqToHom_symm {T T' : List Bool} (h : T = T') (p : (FExtY).wordObj T' = (FExtY).wordObj T) :
    copyTransportE Y (eqToHom p) = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      ofEquiv (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T))) h)).symm := by
  subst h
  exact ((congrArg (copyTransportE Y) (eqToHom_refl _ _)).trans
    (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y T))).trans (one_kron_ofEquiv_cast_symm _).symm

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → Detectors.Alpha.AWords (LObjY))

open scoped Notation.TAY_2

/-- **The copy at `c` of the single-lift cable through a meet of words, on the coordinates of the cell word**: when
the copy word `w` at `c` beside the carried `V` lies in the range of `W′ ⊗ V` with range projection the product of
those of `W′ ⊗ V` and `u ⊗ V`, the copy is the old cable through `W′ ⊗ V` read on coordinates `κ` compressed by the
transported projection of `u ⊗ V` read through `cellPinEquiv`, for any `κ` agreeing with `cellPinEquiv` through the
cast of the coordinates. -/
theorem strandPinCopy_meet (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (W' u : Detectors.Alpha.AWords (FObjY))
    (hGV : strandGV Y A V (g V) =
      (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) V).symm.prodCongr
          (eZ).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((eZ).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) V).symm)))
    (htens : CopyPassesTensor Y (Z := Z) (p))
    (hrange : ∀ (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w'),
      (FAlphY).RangeIn w w' h → p w = (Z ◁ rwordCmp Y w w' h) ≫
        p w' ≫ (rwordCmp Y w' w h.symm ▷ Z))
    (hV : (FCTY) FId[cellWordAtPair Y.M Y.O (cellPair₀ Y) V] = 1)
    (h : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) =
      (FAlphY).rword (W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V))
    (h' : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) =
      (FAlphY).rword (u ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V))
    (hl : (FAlphY).RangeIn (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)
      (W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) h)
    (m : (FAlphY).ProjMeet (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)
      (W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) (u ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) h h')
    (κ : FYw[W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V] ≃ (TAY) × Wv V)
    (hκ : ∀ z, cellPinEquiv Y N Sw c V ((Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T)))
      h)).symm z) = κ z) :
    liftWordCable (S.outer.compPass (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd
        (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι) (strandGV Y A V (g V)) (strandOldCopy Y N Sw A Z eZ p c) =
      (((copyTransportE Y ((FAlphY).projAt _ _ h')).submatrix (Prod.map id (cellPinEquiv Y N Sw c V).symm)
          (Prod.map id (cellPinEquiv Y N Sw c V).symm)) ⊗ₖ (1 : Matrix (Wv A) (Wv A) ℂ)) *
        (strandCopyOld Y Z p (W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)).submatrix
          (Prod.map (Prod.map id κ.symm) (eZ).symm) (Prod.map (eZ).symm
            (Prod.map id κ.symm)) *
        ((1 : Matrix (Wv A) (Wv A) ℂ) ⊗ₖ ((copyTransportE Y ((FAlphY).projAt _ _ h')).submatrix
          (Prod.map id (cellPinEquiv Y N Sw c V).symm) (Prod.map id (cellPinEquiv Y N Sw c V).symm))) := by
  have hA0 := strandPinCopy_eq_copyOld Y N Sw A g Z eZ p V c hGV htens hV
  have B := strandCopyOld_meet Y Z p _ _ _ h h' hl m (hrange _ _ h hl)
  have E₁ := copyTransportE_eqToHom Y h (congrArg (FExtY).wordObj h)
  have E₂ := copyTransportE_eqToHom_symm Y h (congrArg (FExtY).wordObj h).symm
  have R := meet_reindex B _ E₁ E₂ (cellPinEquiv Y N Sw c V) κ hκ (eZ)
  rw [hA0]
  kernel_exact R

/-- **The copy at `c` of the single-lift cable through a meet of words, on the coordinates of the cell word**: when
the copy word `w` at `c` beside the carried `V` lies in the range of `W′ ⊗ V` with range projection the product of
those of `W′ ⊗ V` and `u ⊗ V`, the copy is the old cable through `W′ ⊗ V` read on coordinates `κ` compressed by the
transported projection of `u ⊗ V` read through `cellPinEquiv`, for any `κ` agreeing with `cellPinEquiv` through the
cast of the coordinates. -/
theorem cellPinCopy_meet (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (W' u : Detectors.Alpha.AWords (FObjY))
    (hII : CarriedAt Y (cellPair₀ Y) ((StrandY x).pass V) (copyStrandPassF Y x (copyWordAt Y (cellPair₀ Y) V)))
    (hV : (FCTY) FId[cellWordAtPair Y.M Y.O (cellPair₀ Y) V] = 1)
    (h : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) =
      (FAlphY).rword (W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V))
    (h' : (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) =
      (FAlphY).rword (u ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V))
    (hl : (FAlphY).RangeIn (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)
      (W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) h)
    (m : (FAlphY).ProjMeet (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)
      (W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) (u ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V) h h')
    (κ : FYw[W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V] ≃ (TAY) × Wv V)
    (hκ : ∀ z, cellPinEquiv Y N Sw c V ((Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T)))
      h)).symm z) = κ z) :
    liftWordCable (S.outer.compPass (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd
        (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι) (cellLiftGV Y x V) (cellOldCopy Y N Sw x c) =
      (((copyTransportE Y ((FAlphY).projAt _ _ h')).submatrix (Prod.map id (cellPinEquiv Y N Sw c V).symm)
          (Prod.map id (cellPinEquiv Y N Sw c V).symm)) ⊗ₖ (1 : Matrix (Xc x) (Xc x) ℂ)) *
        (copyOld Y x (W' ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)).submatrix
          (Prod.map (Prod.map id κ.symm) (liftBaseEquiv Y x).symm) (Prod.map (liftBaseEquiv Y x).symm
            (Prod.map id κ.symm)) *
        ((1 : Matrix (Xc x) (Xc x) ℂ) ⊗ₖ ((copyTransportE Y ((FAlphY).projAt _ _ h')).submatrix
          (Prod.map id (cellPinEquiv Y N Sw c V).symm) (Prod.map id (cellPinEquiv Y N Sw c V).symm))) :=
  by kernel_exact strandPinCopy_meet (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (V := V) (c := c) (W' := W') (u := u) (hV := hV) (h := h) (h' := h') (hl := hl) (m := m) (κ := κ) (hκ := hκ) (hGV := cellLiftGV_of_carried Y x V hII) (htens := vacStrand_copyPassesTensor Y x) (hrange := copyStrandPassF_rangeIn Y x) (N := N) (Sw := Sw) ..

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsCompare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandAdjNat
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCutPairLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation


/-!
# The carried adjoint strand passage is natural along a carried word with a slot conjugate (hC of the comparison)
(Lemmas 15.17 and 15.16)

See Lemmas 15.17 and 15.16.

* `cab_natural` (generic): a passage beside `L`, carried to `T` along maps `T ⟶ L`, `L ⟶ T`, stays natural;
* `kron_conj_submatrix` (matrix algebra): the `α ⊗ 1` conjugate commutes with reindexings of the second coordinates;
* `strandCabT`: **the adjoint strand passage of the vacuum lift `x` through `U`, carried to the word in the wire of
  the realization list of the lift** along its inclusion; `strandCabT_natural`, `strandCabT_transport_natural`: it is
  natural for every map natural for the lift;
* `strandCab_carry`: **hC of the carried-code comparison**: the read carried passage of `c'` after the `α_g`-conjugate
  of the read carried word `w_o ▷ T` is the `α_g`-conjugate of `T ◁ w_o` after the read carried passage of `c`, when
  `w_o` has a slot conjugate under `g` natural for the lift;
* `codeLifts_inl`: the code lift `inl x` is the vacuum lift `x`.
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
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section GenericCab

variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc]

/-- A passage beside `L`, carried to `T` along `a : T ⟶ L` and `h : L ⟶ T`, stays natural. -/
theorem cab_natural {L T U U' : Cc} (a : T ⟶ L) (h : L ⟶ T) (f : U ⟶ U') (PU : U ⊗ L ⟶ L ⊗ U)
    (PU' : U' ⊗ L ⟶ L ⊗ U') (n : (f ▷ L) ≫ PU' = PU ≫ (L ◁ f)) :
    (f ▷ T) ≫ ((U' ◁ a) ≫ PU' ≫ (h ▷ U')) = ((U ◁ a) ≫ PU ≫ (h ▷ U)) ≫ (T ◁ f) := by
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% n, whisker_exchange]

/-- The `α ⊗ 1` conjugate of a matrix read through reindexings of the second coordinates is the read conjugate. -/
theorem kron_conj_submatrix {K Y Y' X X' : Type} [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
    (α : Matrix K K ℂ) (M : Matrix (K × Y) (K × X) ℂ) (f : Y' ≃ Y) (g : X' ≃ X) (r : K × Y' ≃ K × Y)
    (s : K × X' ≃ K × X) (hr : ∀ p, r p = (p.1, f p.2)) (hs : ∀ p, s p = (p.1, g p.2)) :
    (α ⊗ₖ (1 : Matrix Y' Y' ℂ)) * M.submatrix r s * (αᴴ ⊗ₖ (1 : Matrix X' X' ℂ)) =
      (kronConj α M).submatrix r s := by
  have er : r = (Equiv.refl K).prodCongr f := Equiv.ext hr
  have es : s = (Equiv.refl K).prodCongr g := Equiv.ext hs
  subst er es
  have hf : (α ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix ((Equiv.refl K).prodCongr f) ((Equiv.refl K).prodCongr f) =
      α ⊗ₖ (1 : Matrix Y' Y' ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, f.injective.eq_iff]
  have hg : ((α ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix ((Equiv.refl K).prodCongr g) ((Equiv.refl K).prodCongr g) =
      αᴴ ⊗ₖ (1 : Matrix X' X' ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, g.injective.eq_iff, Matrix.conjTranspose_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, Ne.symm hab]
  unfold kronConj
  rw [← hf, ← hg, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end GenericCab

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc
  Notation.HLx

/-- **The adjoint strand passage of the lift `x` through `U`, carried to the word in the wire of the realization
list of the lift**: the adjoint of the inclusion of the lift, the adjoint passage, the inclusion. -/
def strandCabT (x : Bool) (U : Detectors.Alpha.AWords (LObjY)) : U ⊗ TxW x ⟶ TxW x ⊗ U :=
  (U ◁ (AWY).adjoint (HLx x)) ≫ detectorPassAdj (StrandY x) U ≫ ((HLx x) ▷ U)

/-- The carried adjoint strand passage is natural along a word-natural map. -/
theorem strandCabT_natural (x : Bool) {U U' : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ U')
    (hf : Detectors.WordNatural ((LiftsY) x).wordPassage ((AlphY).realize f.hom)) :
    (f ▷ TxW x) ≫ strandCabT Y x U' = strandCabT Y x U ≫ (TxW x ◁ f) := by
  have n := strandAdj_natural Y x f hf
  exact cab_natural _ _ f _ _ n

open scoped Notation.RHc

set_option maxHeartbeats 800000 in
/-- **The transported carried adjoint strand passage is natural** for every map natural for the lift. -/
theorem strandCabT_transport_natural (x : Bool) {U U' : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ U')
    (hf : Detectors.WordNatural ((LiftsY) x).wordPassage ((AlphY).realize f.hom)) :
    (CTY) (strandCabT Y x U') * (CTY) (f ▷ TxW x) = (CTY) (TxW x ◁ f) * (CTY) (strandCabT Y x U) := by
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f ▷ TxW x) (strandCabT Y x U')
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (strandCabT Y x U) (TxW x ◁ f)
  exact k1.symm.trans ((congrArg (CTY) (strandCabT_natural Y x f hf)).trans k2)

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC

set_option maxHeartbeats 1600000 in
/-- **hC of the carried-code comparison**: the read carried adjoint strand passage of `c'` after the `α`-conjugate of
the read carried word `w_o ▷ T` is the `α`-conjugate of `T ◁ w_o` after that of `c`, when `w_o` has a slot conjugate
natural for the lift. -/
theorem strandCab_carry (x : Bool) (g : SlotPerm (S.outer.slotCount Y.O.sort))
    (wo ψ : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c')).obj) (hs : Y.SlotConj g wo ψ)
    (hψ : Detectors.WordNatural ((LiftsY) x).wordPassage ((AlphY).realize ψ.hom)) :
    ((CTY) (strandCabT Y x ((RY).wire (Y.sortList c')).obj)).submatrix (CCc c' x) (RHc c' x) *
        ((Y.O.res.α g ⊗ₖ (1 : Matrix (WuC c' × BXc x) (WuC c' × BXc x) ℂ)) *
          ((CTY) (wo ▷ TxW x)).submatrix (RHc c' x) (RHc c x) *
          ((Y.O.res.α g)ᴴ ⊗ₖ (1 : Matrix (WuC c × BXc x) (WuC c × BXc x) ℂ))) =
      ((Y.O.res.α g ⊗ₖ (1 : Matrix (BXc x × WuC c') (BXc x × WuC c') ℂ)) *
          ((CTY) (TxW x ◁ wo)).submatrix (CCc c' x) (CCc c x) *
          ((Y.O.res.α g)ᴴ ⊗ₖ (1 : Matrix (BXc x × WuC c) (BXc x × WuC c) ℂ))) *
        ((CTY) (strandCabT Y x ((RY).wire (Y.sortList c)).obj)).submatrix (CCc c x) (RHc c x) := by
  have sr := SlotConj.whiskerRight (Z := TxW x) (wireListWord_wire Y _) hs
  have sl := SlotConj.whiskerLeft (Z := TxW x) (wireListWord_wire Y _) hs
  have n := strandCabT_transport_natural Y x ψ hψ
  have ir := kron_conj_submatrix (Y.O.res.α g) ((CTY) (wo ▷ TxW x)) _ _ (RHc c' x) (RHc c x)
    (fun _ => rfl) (fun _ => rfl)
  have il := kron_conj_submatrix (Y.O.res.α g) ((CTY) (TxW x ◁ wo)) _ _ (CCc c' x) (CCc c x)
    (fun _ => rfl) (fun _ => rfl)
  have m1 := Matrix.submatrix_mul_equiv ((CTY) (strandCabT Y x ((RY).wire (Y.sortList c')).obj))
    ((CTY) (ψ ▷ TxW x)) (CCc c' x) (RHc c' x) (RHc c x)
  have m2 := Matrix.submatrix_mul_equiv ((CTY) (TxW x ◁ ψ))
    ((CTY) (strandCabT Y x ((RY).wire (Y.sortList c)).obj)) (CCc c' x) (CCc c x) (RHc c x)
  have a1 := congrArg (fun M => ((CTY) (strandCabT Y x ((RY).wire (Y.sortList c')).obj)).submatrix (CCc c' x)
    (RHc c' x) * M) (ir.trans (congrArg (fun M => M.submatrix (RHc c' x) (RHc c x)) sr.symm))
  have a2 := congrArg (fun M => M * ((CTY) (strandCabT Y x ((RY).wire (Y.sortList c)).obj)).submatrix (CCc c x)
    (RHc c x)) (il.trans (congrArg (fun M => M.submatrix (CCc c' x) (CCc c x)) sl.symm))
  have t1 := a1.trans m1
  have t2 := t1.trans (congrArg (fun M => M.submatrix (CCc c' x) (RHc c x)) n)
  have t3 := t2.trans m2.symm
  exact t3.trans a2.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record

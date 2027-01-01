module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortHostLiftMat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossCentreAlgebra
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The comparison at independent positions on the joint range of a cable, and for a code carried from another code
(Lemma 15.17)

See Lemma 15.17.

* `cross_of_range` (matrix algebra): `G A = H A` and `H`, `K` both equal to a cable `C` on `A D` give
  `G A D = K A D` (the centre and the grade);
* `cross_of_transport` (matrix algebra): **the comparison for a code carried along `V`**: from `G A = H A`,
  `H = V_o H_g W`, the adjoint strand passage `K` on `A D` being the cable `C`, `C V = V_o C_g`, `V W A = A`,
  `C_g R_g = H_g R_g` and `R_g W A = W A`, `G A D = K A D`;
* `form_eq_submatrix`, `form_comp3`, `conj_mul3`: the reindexed adjoint form of a product of three matrices and its
  conjugation by a unitary `α ⊗ 1`;
* `hostForm_transport`, `hostAt_transport`: **the reindexed transported passage of the lift word of a code whose
  passage is that of another code carried along word maps `w_o`, `w_i`** is the carried passage, at the pair of the
  cell and after the conjugation by `α`;
* `hostAt_code_lift`: the host cable after the code projection is the passage of the lift word after it, after the
  conjugation by `α` (`sortG1_lift_mat`, `conj_mul_conj_of`);
* `codeAt_carry`: the carried words fix the projection of a code they fix as maps of words.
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

section Algebra

/-- **The comparison on the joint range of a cable**: `G A = H A`, and `H` and `K` both equal to the cable `C` on
`A D`, give `G A D = K A D`. -/
theorem cross_of_range {M N : Type} [Fintype M] (G H K C : Matrix N M ℂ) (A Dm : Matrix M M ℂ)
    (hGA : G * A = H * A) (hH : H * (A * Dm) = C * (A * Dm)) (hK : K * (A * Dm) = C * (A * Dm)) :
    G * A * Dm = K * A * Dm := by
  rw [hGA, Matrix.mul_assoc, hH, ← hK, ← Matrix.mul_assoc]

/-- The reindexed adjoint form of a matrix is the matrix read on the reindexings. -/
theorem form_eq_submatrix {a e a' e' s : Type} (M : Matrix a e ℂ) (C : a' → a) (R : e' → e) (S : s → e') :
    (Mᴴ.submatrix R C)ᴴ.submatrix id S = M.submatrix C (R ∘ S) := by
  ext i j
  simp

/-- **The reindexed adjoint form of a product of three matrices** is the product of the outer factors read on the
reindexings and the form of the middle factor. -/
theorem form_comp3 {a b c e a' b' c' e' s s' : Type} [Fintype b] [Fintype c] [Fintype b'] [Fintype s']
    (M3 : Matrix a b ℂ) (M2 : Matrix b c ℂ) (M1 : Matrix c e ℂ) (CJ : a' → a) (RJ : e' → e) (S : s → e')
    (Cg : b' ≃ b) (Rg : c' ≃ c) (Sg : s' ≃ c') :
    ((M3 * M2 * M1)ᴴ.submatrix RJ CJ)ᴴ.submatrix id S =
      M3.submatrix CJ Cg * (M2ᴴ.submatrix Rg Cg)ᴴ.submatrix id Sg * M1.submatrix (Sg.trans Rg) (RJ ∘ S) := by
  rw [form_eq_submatrix, form_eq_submatrix]
  exact (Matrix.submatrix_mul_equiv (M3 * M2) M1 CJ (Sg.trans Rg) (RJ ∘ S)).symm.trans
    (congrArg (· * M1.submatrix (Sg.trans Rg) (RJ ∘ S)) (Matrix.submatrix_mul_equiv M3 M2 CJ Cg (Sg.trans Rg)).symm)

/-- **The conjugate by a unitary `α ⊗ 1` of a product of three matrices** is the product of the conjugates. -/
theorem conj_mul3 {k m n p o : Type} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype o] [DecidableEq o] (α : Matrix k k ℂ) (hα : αᴴ * α = 1)
    (A : Matrix (k × m) (k × n) ℂ) (B : Matrix (k × n) (k × p) ℂ) (Cm : Matrix (k × p) (k × o) ℂ) :
    (α ⊗ₖ (1 : Matrix m m ℂ)) * (A * B * Cm) * (αᴴ ⊗ₖ (1 : Matrix o o ℂ)) =
      (α ⊗ₖ (1 : Matrix m m ℂ)) * A * (αᴴ ⊗ₖ (1 : Matrix n n ℂ)) *
        ((α ⊗ₖ (1 : Matrix n n ℂ)) * B * (αᴴ ⊗ₖ (1 : Matrix p p ℂ))) *
          ((α ⊗ₖ (1 : Matrix p p ℂ)) * Cm * (αᴴ ⊗ₖ (1 : Matrix o o ℂ))) := by
  have hk : ∀ (q : Type) [Fintype q] [DecidableEq q],
      (αᴴ ⊗ₖ (1 : Matrix q q ℂ)) * (α ⊗ₖ (1 : Matrix q q ℂ)) = 1 := fun q _ _ => by
    rw [← mul_kronecker_mul, hα, Matrix.one_mul, one_kronecker_one]
  have hn := hk n
  have hp := hk p
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (αᴴ ⊗ₖ (1 : Matrix p p ℂ)) (α ⊗ₖ (1 : Matrix p p ℂ)), hp, Matrix.one_mul,
    ← Matrix.mul_assoc (αᴴ ⊗ₖ (1 : Matrix n n ℂ)) (α ⊗ₖ (1 : Matrix n n ℂ)), hn, Matrix.one_mul]

/-- A product of three matrices fixing the last one, read on bijections of the middle coordinates. -/
theorem sub3_of_eq {m n p m' n' : Type} [Fintype n] [Fintype m] [Fintype n'] [Fintype m']
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) (Cm : Matrix m p ℂ) (r : m' ≃ m) (s : n' ≃ n) {p' : Type} (t : p' → p)
    (h : A * B * Cm = Cm) : A.submatrix r s * B.submatrix s r * Cm.submatrix r t = Cm.submatrix r t := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

end Algebra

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

variable {c c' : Y.CellSortCode}

set_option maxHeartbeats 1600000 in
/-- **The reindexed transported passage of the lift word of a code carried from another code**: if the passage of
the lift word of `c'` is that of `c` carried along word maps `w_i` (in front) and `w_o` (behind), its reindexed
transport is the reindexed transport of the passage of `c` between the reindexed transports of the carried words. -/
theorem hostForm_transport (x : Bool) (Lg : Y.CellLiftData c) (LJ : Y.CellLiftData c')
    (wo : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c')).obj)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (h : (LJ.U (TT x)).hom = (wi ▷ TxW x) ≫ (Lg.U (TT x)).hom ≫ (TxW x ◁ wo)) :
    (((CTY) ((LJ.U (TT x)).hom))ᴴ.submatrix (RRc c' x) (CCc c' x))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm =
      ((CTY) (TxW x ◁ wo)).submatrix (CCc c' x) (CCc c x) *
        (((CTY) ((Lg.U (TT x)).hom))ᴴ.submatrix (RRc c x) (CCc c x))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm *
          ((CTY) (wi ▷ TxW x)).submatrix ((Equiv.prodAssoc _ _ _).symm.trans (RRc c x))
            ((Equiv.prodAssoc _ _ _).symm.trans (RRc c' x)) := by
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (wi ▷ TxW x) ((Lg.U (TT x)).hom ≫ (TxW x ◁ wo))
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Lg.U (TT x)).hom (TxW x ◁ wo)
  have e := (congrArg (CTY) h).trans (k1.trans (congrArg (· * (CTY) (wi ▷ TxW x)) k2))
  exact (congrArg (fun M => (Mᴴ.submatrix (RRc c' x) (CCc c' x))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm) e).trans
    (form_comp3 _ _ _ _ _ _ _ _ _)

open scoped Notation.WuC Notation.HFc Notation.LtSc Notation.ALc Notation.ARc

set_option maxHeartbeats 1600000 in
/-- **The carried passage after the conjugation by `α`**: `hostForm_transport` conjugated by a unitary `α ⊗ 1`. -/
theorem hostAt_transport (x : Bool) (Lg : Y.CellLiftData c) (LJ : Y.CellLiftData c')
    (wo : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c')).obj)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (h : (LJ.U (TT x)).hom = (wi ▷ TxW x) ≫ (Lg.U (TT x)).hom ≫ (TxW x ◁ wo))
    (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) (hα : αᴴ * α = 1) :
    (ALc α (BXc x × WuC c')) * HFc LJ c' x * (ARc α (WuC c' × BXc x)) =
      ((ALc α (BXc x × WuC c')) * ((CTY) (TxW x ◁ wo)).submatrix (CCc c' x) (CCc c x) *
        (ARc α (BXc x × WuC c))) * ((ALc α (BXc x × WuC c)) * HFc Lg c x * (ARc α (WuC c × BXc x))) *
        ((ALc α (WuC c × BXc x)) * ((CTY) (wi ▷ TxW x)).submatrix ((Equiv.prodAssoc _ _ _).symm.trans (RRc c x))
          ((Equiv.prodAssoc _ _ _).symm.trans (RRc c' x)) * (ARc α (WuC c' × BXc x))) :=
  (congrArg (fun M => (ALc α (BXc x × WuC c')) * M * (ARc α (WuC c' × BXc x)))
    (hostForm_transport Y x Lg LJ wo wi h)).trans (conj_mul3 α hα _ _ _)

set_option maxHeartbeats 1600000 in
/-- **The host cable after the code projection is the passage of the lift word after it, conjugated by `α`**
(at a position pair). -/
theorem hostAt_code_lift (x : Bool) (L : Y.CellLiftData c) (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ)
    (hα : αᴴ * α = 1) :
    (ALc α (BXc x × WuC c)) * LtSc c x * (ARc α (WuC c × BXc x)) *
        ((ALc α (WuC c × BXc x)) * openWhiskerRight (BXc x) ((CTY) c.e) * (ARc α (WuC c × BXc x))) =
      (ALc α (BXc x × WuC c)) * HFc L c x * (ARc α (WuC c × BXc x)) *
        ((ALc α (WuC c × BXc x)) * openWhiskerRight (BXc x) ((CTY) c.e) * (ARc α (WuC c × BXc x))) :=
  conj_mul_conj_of α hα _ _ _ (sortG1_lift_mat Y L x)

set_option maxHeartbeats 1600000 in
/-- **Carried words fixing the projection of a code fix its transported projection beside the lift**, after the
conjugation by `α`: if `P w_i w_o = P` for the projection `P` of `c'`, then `V W A = A`. -/
theorem codeAt_carry (x : Bool)
    (wo : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c')).obj)
    (wi : ((RY).wire (Y.sortList c')).obj ⟶ ((RY).wire (Y.sortList c)).obj)
    (hp : (Y.sortProj c').hom ≫ wi ≫ wo = (Y.sortProj c').hom)
    (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) (hα : αᴴ * α = 1) :
    (ALc α (WuC c' × BXc x)) * ((CTY) (wo ▷ TxW x)).submatrix ((Equiv.prodAssoc _ _ _).symm.trans (RRc c' x))
        ((Equiv.prodAssoc _ _ _).symm.trans (RRc c x)) * (ARc α (WuC c × BXc x)) *
      ((ALc α (WuC c × BXc x)) * ((CTY) (wi ▷ TxW x)).submatrix ((Equiv.prodAssoc _ _ _).symm.trans (RRc c x))
        ((Equiv.prodAssoc _ _ _).symm.trans (RRc c' x)) * (ARc α (WuC c' × BXc x))) *
      ((ALc α (WuC c' × BXc x)) * openWhiskerRight (BXc x) ((CTY) c'.e) * (ARc α (WuC c' × BXc x))) =
    (ALc α (WuC c' × BXc x)) * openWhiskerRight (BXc x) ((CTY) c'.e) * (ARc α (WuC c' × BXc x)) := by
  have hw : ((Y.sortProj c').hom ▷ TxW x) ≫ (wi ▷ TxW x) ≫ (wo ▷ TxW x) = (Y.sortProj c').hom ▷ TxW x := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hp]
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c').hom ▷ TxW x) ((wi ▷ TxW x) ≫ (wo ▷ TxW x))
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wi ▷ TxW x) (wo ▷ TxW x)
  have e := ((congrArg (· * (CTY) ((Y.sortProj c').hom ▷ TxW x)) k2).symm.trans k1.symm).trans (congrArg (CTY) hw)
  have h0 := sub3_of_eq _ _ _ ((Equiv.prodAssoc _ _ _).symm.trans (RRc c' x))
    ((Equiv.prodAssoc _ _ _).symm.trans (RRc c x)) ((Equiv.prodAssoc _ _ _).symm.trans (RRc c' x)) e
  have hr := sortProjT_read Y (c := c') x
  have h1 := (congrArg (HMul.hMul (_ * _)) hr).symm.trans (h0.trans hr)
  exact (conj_mul3 α hα _ _ _).symm.trans (congrArg (fun M => (ALc α (WuC c' × BXc x)) * M *
    (ARc α (WuC c' × BXc x))) h1)

end RNatCell

end SymPlGH.Evaluation.Odd.Record

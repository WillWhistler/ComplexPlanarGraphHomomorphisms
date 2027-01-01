module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandCodeLift
public import SymPlGH.Evaluation.Odd.Record.RecordChainWhisker
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinIdent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The right rule of the transported identity of a code word at a position pair, and the adjoint strand passage on
pairs of coordinates (Lemma 15.17)

Lemma 15.17 (at independent slots the crossing is the restriction to the realization of the
second object of the passage of the first through the physical word), Lemma 15.17 (the copies over the position pairs).

* `rtensorMat_sub_eq_owr`, `rtensor_sub_eq_owr`, `kron_one_eq_openWhiskerRight`, `rule_fix_conj` (matrix
  algebra): the right rule of a matrix read on split coordinates is its reading beside the second factor; a
  projection carried by a unitary `a` fixes the `a`-conjugate of every matrix it fixes, beside a spectator;
* `RNatCell.rtd_fix_conj`: **the right rule of the transported identity of a cell word carried to the pair `d`
  fixes the slot conjugate at `d` of the transported image, beside the lift, of every endomorphism of the cell word**
  (the identity is carried to `d` with the slot exchange, `carriedAt_id_word`);
* `RNatCell.pairsRead_strand_adj`: **the adjoint of the transported passage of the strand through the code word at
  `d`, read on the pairs of coordinates, is the transported adjoint passage read through `copyRowsAt` and the split
  columns**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Algebra

variable {K Wu Xu Wt Xc : Type} [Fintype K] [DecidableEq K] [Fintype Wu] [DecidableEq Wu] [Fintype Xu]
  [DecidableEq Xu] [Fintype Wt] [DecidableEq Wt] [Fintype Xc] [DecidableEq Xc]

/-- **The right rule of a matrix, read on split coordinates, is its reading beside the second factor.** -/
theorem rtensorMat_sub_eq_owr (g : Matrix (K × Wu) (K × Wu) ℂ) (eU : Wt ≃ Wu) (l : Xc ≃ Xu) :
    (rtensorMat g Xu).submatrix ((Equiv.refl K).prodCongr (eU.prodCongr l))
        ((Equiv.refl K).prodCongr (eU.prodCongr l)) =
      openWhiskerRight Xc (g.submatrix ((Equiv.refl K).prodCongr eU) ((Equiv.refl K).prodCongr eU)) := by
  ext ⟨a, u, t⟩ ⟨a', u', t'⟩
  simp only [rtensorMat, openWhiskerRight, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, l.apply_eq_iff_eq]

/-- A slot action beside two spectators is the reading beside the second of the slot action beside the first. -/
theorem kron_one_eq_openWhiskerRight {Xs Ws Ts : Type} [Fintype Xs] [DecidableEq Xs] [Fintype Ws] [DecidableEq Ws]
    [Fintype Ts] [DecidableEq Ts] (a : Matrix Xs Xs ℂ) :
    a ⊗ₖ (1 : Matrix (Ws × Ts) (Ws × Ts) ℂ) = openWhiskerRight Ts (a ⊗ₖ (1 : Matrix Ws Ws ℂ)) := by
  ext ⟨p, u, l⟩ ⟨p', u', l'⟩
  simp only [openWhiskerRight, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **A projection carried by a unitary fixes the conjugates of the matrices it fixes, beside a spectator**: if `R`
is `Tc` beside `Xc`, `Tc = (a ⊗ 1) I (a ⊗ 1)ᴴ` with `aᴴ a = 1` and `I E = E`, then `R` fixes
`(a ⊗ 1) (E ⊗ 1) (aᴴ ⊗ 1)`. -/
theorem rule_fix_conj (R : Matrix (K × (Wt × Xc)) (K × (Wt × Xc)) ℂ) (Tc : Matrix (K × Wt) (K × Wt) ℂ)
    (a : Matrix K K ℂ) (I E : Matrix (K × Wt) (K × Wt) ℂ) (hR : R = openWhiskerRight Xc Tc)
    (hC : Tc = (a ⊗ₖ (1 : Matrix Wt Wt ℂ)) * I * (a ⊗ₖ (1 : Matrix Wt Wt ℂ))ᴴ)
    (hu : aᴴ * a = 1) (hIE : I * E = E) :
    R * ((a ⊗ₖ (1 : Matrix (Wt × Xc) (Wt × Xc) ℂ)) * openWhiskerRight Xc E *
        (aᴴ ⊗ₖ (1 : Matrix (Wt × Xc) (Wt × Xc) ℂ))) =
      (a ⊗ₖ (1 : Matrix (Wt × Xc) (Wt × Xc) ℂ)) * openWhiskerRight Xc E *
        (aᴴ ⊗ₖ (1 : Matrix (Wt × Xc) (Wt × Xc) ℂ)) := by
  have hk : (a ⊗ₖ (1 : Matrix Wt Wt ℂ))ᴴ = aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have hkk : (aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) * (a ⊗ₖ (1 : Matrix Wt Wt ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one]
  have h : (a ⊗ₖ (1 : Matrix Wt Wt ℂ)) * I * (aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
      ((a ⊗ₖ (1 : Matrix Wt Wt ℂ)) * E * (aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ))) =
      (a ⊗ₖ (1 : Matrix Wt Wt ℂ)) * E * (aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) := by
    calc (a ⊗ₖ (1 : Matrix Wt Wt ℂ)) * I * (aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
          ((a ⊗ₖ (1 : Matrix Wt Wt ℂ)) * E * (aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ))) =
          (a ⊗ₖ (1 : Matrix Wt Wt ℂ)) * (I * ((aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) * (a ⊗ₖ (1 : Matrix Wt Wt ℂ))) * E) *
            (aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) := by simp only [Matrix.mul_assoc]
      _ = (a ⊗ₖ (1 : Matrix Wt Wt ℂ)) * E * (aᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) := by
        rw [hkk, Matrix.mul_one, hIE]
  rw [hR, hC, hk, kron_one_eq_openWhiskerRight a (Ws := Wt) (Ts := Xc),
    kron_one_eq_openWhiskerRight aᴴ (Ws := Wt) (Ts := Xc), ← openWhiskerRight_mul, ← openWhiskerRight_mul,
    ← openWhiskerRight_mul, h]

/-- **The right rule of a matrix of a word beside a word, read on split coordinates, is its reading beside the
second factor.** -/
theorem rtensor_sub_eq_owr {L : Type} {Yw : L → Type} [∀ a, Fintype (Yw a)] [∀ a, DecidableEq (Yw a)] {k : ℕ}
    {u : Word L} (w : Word L) (g : Matrix (Fin k × wordTy Yw u) (Fin k × wordTy Yw u) ℂ) (eU : Wt ≃ wordTy Yw u)
    (l : Xc ≃ wordTy Yw w) :
    (Fine.rtensor w g).submatrix ((Equiv.refl (Fin k)).prodCongr (eU.prodCongr l))
        ((Equiv.refl (Fin k)).prodCongr (eU.prodCongr l)) =
      openWhiskerRight Xc (g.submatrix ((Equiv.refl (Fin k)).prodCongr eU) ((Equiv.refl (Fin k)).prodCongr eU)) := by
  rw [Fine.rtensor_eq_rtensorMat]
  exact rtensorMat_sub_eq_owr g eU l

end Algebra

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.CBaseY Notation.LObjY Notation.CTY

section CodeLift

variable (x : Bool) (d : PositionPair S.outer Y.O) (w : Detectors.Alpha.AWords (LObjY))

open scoped Notation.UD_WD_etc Notation.XC Notation.AXD

/-- **The right rule of the transported identity of the code word at `d` fixes the slot conjugate at `d` of the
transported image of every endomorphism of the cell word, beside the lift** (Lemma 15.17): the identity of the cell
word is carried to `d` with the slot exchange (`carriedAt_id_word`). -/
theorem rtd_fix_conj (e : w ⟶ w) :
    (RTD) * ((AXD ⊗ₖ (1 : Matrix (WD × XC) (WD × XC) ℂ)) * openWhiskerRight (XC) ((CTY) e) *
        ((AXD)ᴴ ⊗ₖ (1 : Matrix (WD × XC) (WD × XC) ℂ))) =
      (AXD ⊗ₖ (1 : Matrix (WD × XC) (WD × XC) ℂ)) * openWhiskerRight (XC) ((CTY) e) *
        ((AXD)ᴴ ⊗ₖ (1 : Matrix (WD × XC) (WD × XC) ℂ)) := by
  have hC := carriedAt_id_word Y d w
  unfold CarriedAt at hC
  have hid := (cellTransport_comp (g := e) (h := @CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ w)).symm.trans
    (congrArg (CTY) (Category.comp_id e))
  have hR := rtensor_sub_eq_owr (copyBase Y (copyLiftLetter Y x)) (copyTransport Y (𝟙 UD))
    (copyBaseEquiv Y d w).symm (liftBaseEquiv Y x).symm
  exact rule_fix_conj _ _ _ _ _ hR hC (alpha_cellExch_adj_mul Y d) hid

/-- The adjoint of a matrix read twice through maps of coordinates. -/
theorem conjTranspose_submatrix_submatrix {α β γ δ ε ζ : Type} (M : Matrix α β ℂ) (r₀ : γ → α) (c₀ : δ → β)
    (r : ε → γ) (c : ζ → δ) : ((M.submatrix r₀ c₀).submatrix r c)ᴴ = Mᴴ.submatrix (c₀ ∘ c) (r₀ ∘ r) := by
  ext i j
  rfl

/-- A matrix equal to the adjoint of `M`, read through maps of coordinates, is the adjoint of `M` read twice. -/
theorem adj_read_eq {α β γ δ ε ζ : Type} {M : Matrix α β ℂ} {N : Matrix β α ℂ} (h : N = Mᴴ) (r₀ : γ → α)
    (c₀ : δ → β) (r : ε → γ) (c : ζ → δ) (r' : ζ → β) (c' : ε → α) (hr : r' = c₀ ∘ c) (hc : c' = r₀ ∘ r) :
    ((M.submatrix r₀ c₀).submatrix r c)ᴴ = N.submatrix r' c' := by
  subst h hr hc
  exact conjTranspose_submatrix_submatrix M r₀ c₀ r c

/-- **The adjoint of the transported passage of the strand through the code word at `d`, read on the pairs of
coordinates, is the transported adjoint passage read through `copyRowsAt` and the split columns.** -/
theorem pairsRead_strand_adj :
    ((pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
        (copyStrandPassF Y x UD)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr (liftBaseEquiv Y x).symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((liftBaseEquiv Y x).symm.prodCongr (copyBaseEquiv Y d w).symm)))ᴴ =
      (copyTransport Y (copyStrandPassFAdj Y x UD)).submatrix (ROWSD) (COLSD) := by
  exact adj_read_eq (copyTransport_strandAdj Y x UD) _ _ _ _ _ _ (funext fun _ => rfl) (funext fun _ => rfl)

end CodeLift

end RNatCell

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.PhysElemLawsAt

/-!
# The corner rule of the passage coefficients

Lemma 15.24 (receiving projections are right-linear, so they commute through the extraction; the return to
columns).

For an opened action `Wa` and an actual state `D` of a receiving word `U` whose action the restricted passage of a
letter carries past it (`(A_D ⊗ 1) rpass = rpass (1 ⊗ A_D)`):

* `PhaseWire.passCoeff_comm_of`: a map of the receiving word commuting with the passage of a mover commutes with its
  passage coefficients; `PhaseWire.stIn_ocomp`: a bimodule map of the receiving word passes the mover placed beside it;
* `PhaseWire.passCoeff_comm_stateMat`: **the passage coefficients commute with the matrix of `D`**;
* `PhaseWire.stateMat_renew_passCoeff`, `PhaseWire.stateMat_renew_sPi`: **the corner rule**: a right-linear vector
  fixed by the matrix of `D` has renewed passage coefficient columns fixed by it, the field `corner` of the element
  laws;
* `WholeLifts.phaseWire_rpass_act`: at the whole lifts the restricted passage carries the action of an actual state of
  an atom, before any cut (the passage of the readers commutes with the neutral states), so the corner rule holds at
  the members of the atoms (`WholeLifts.phaseWire_stateMat_renew_sPi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A)

/-- **A map of the receiving word commuting with the passage of a mover commutes with its passage coefficients**: if
`(rpass ∘ stIn g) ∘ s = (s ⊗ 1) ∘ rpass ∘ stIn g`, then `Π_t s = s Π_t`. -/
theorem passCoeff_comm_of (ν : List (Fin V.pieces)) (a : Fin V.pieces) (g : A.St [a])
    (t : WordIdx R.letterDim (A.nw [a])) (s : R.OMap (ν.map V.base) (ν.map V.base))
    (h : ocomp laws (ocomp laws (Wa.rpass ν [a]) (A.stIn ν g)) s =
      ocomp laws (otensor laws s (oid laws (A.nw [a]))) (ocomp laws (Wa.rpass ν [a]) (A.stIn ν g))) :
    Wa.passCoeff ν a g t * atUnit (R.regAlgebra laws) s = atUnit (R.regAlgebra laws) s * Wa.passCoeff ν a g t := by
  have h' : atUnit (R.regAlgebra laws) (ocomp laws (Wa.rpass ν [a]) (A.stIn ν g)) * atUnit (R.regAlgebra laws) s =
      atUnit (R.regAlgebra laws) (otensor laws s (oid laws (A.nw [a]))) *
        atUnit (R.regAlgebra laws) (ocomp laws (Wa.rpass ν [a]) (A.stIn ν g)) :=
    ((atUnit_compNode _ _ _).symm.trans (congrArg (atUnit (R.regAlgebra laws)) h)).trans (atUnit_compNode _ _ _)
  have hrow := RightLinVec.submatrix_mul_row
    (atUnit (R.regAlgebra laws) (ocomp laws (Wa.rpass ν [a]) (A.stIn ν g))) (atUnit (R.regAlgebra laws) s)
    (fun p : R.Reg × WordIdx R.letterDim (ν.map V.base) =>
      (p.1, (appendEquiv R.letterDim (ν.map V.base) (A.nw [a])).symm (p.2, t)))
  exact hrow.trans ((congrArg (fun M => M.submatrix (fun p : R.Reg × WordIdx R.letterDim (ν.map V.base) =>
      (p.1, (appendEquiv R.letterDim (ν.map V.base) (A.nw [a])).symm (p.2, t))) id) h').trans
    (atUnit_otensor_oid_mul_slice laws s t _))

omit Wa in
/-- **A bimodule map of the receiving word passes an open-end mover placed beside it**:
`stIn g ∘ s = (1 ⊗ s) ∘ stIn g`. -/
theorem stIn_ocomp (ν : List (Fin V.pieces)) {μ : List (Fin V.pieces)} (g : A.St μ) (hg : A.IsOE μ g)
    (s : R.OMap (ν.map V.base) (ν.map V.base)) (hs : R.OBimod laws s) :
    ocomp laws (A.stIn ν g) s = ocomp laws (otensor laws (oid laws (A.nw μ)) s) (A.stIn ν g) := by
  unfold PhaseAction.stIn
  have key : ∀ (n : List (Fin R.letters)) (hn : n = []) (g' : R.OMap n (A.nw μ)), R.LeftLinear g' →
      R.OLin laws g' → ∀ e : n ++ ν.map V.base = ν.map V.base,
      ocomp laws (ocast R e rfl (otensor laws g' (oid laws (ν.map V.base)))) s =
        ocomp laws (otensor laws (oid laws (A.nw μ)) s)
          (ocast R e rfl (otensor laws g' (oid laws (ν.map V.base)))) := by
    intro n hn
    subst hn
    intro g' hl ho e
    show ocomp laws (otensor laws g' (oid laws (ν.map V.base))) s =
      ocomp laws (otensor laws (oid laws (A.nw μ)) s) (otensor laws g' (oid laws (ν.map V.base)))
    have h1 : ocomp laws (otensor laws g' (oid laws (ν.map V.base))) s = otensor laws g' s := by
      conv_lhs => rw [← oid_nil_otensor laws s hs.1]
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws s hs.1]
    have h2 : ocomp laws (otensor laws (oid laws (A.nw μ)) s) (otensor laws g' (oid laws (ν.map V.base))) =
        otensor laws g' s := by
      rw [otensor_ocomp laws _ _ _ _ ho hs.2.1, ocomp_oid_right, ocomp_oid_left laws g' hl]
    rw [h1, h2]
  exact key _ A.nw_nil g hg.1 hg.2.1 _

variable {Wa}

/-- **The passage coefficients commute with the matrix of an actual state** `D` of the receiving word whose action the
restricted passage of the letter carries past it. -/
theorem passCoeff_comm_stateMat (hA : A.Laws) {C : PhaseComp A} {U : List (Fin V.pieces)} (a : Fin V.pieces)
    (D : C.NMor [] U) {g : A.St [a]} (hg : A.IsOE [a] g)
    (hnat : ocomp laws (otensor laws (A.act U D.1) (oid laws (A.nw [a]))) (Wa.rpass U [a]) =
      ocomp laws (Wa.rpass U [a]) (otensor laws (oid laws (A.nw [a])) (A.act U D.1)))
    (t : WordIdx R.letterDim (A.nw [a])) :
    Wa.passCoeff U a g t * PhaseComp.stateMat U D = PhaseComp.stateMat U D * Wa.passCoeff U a g t := by
  have hs := hA.obimod_act U D.1 (C.actual_bimodule D.1 D.2)
  refine Wa.passCoeff_comm_of U a g t (A.act U D.1) ?_
  rw [← ocomp_assoc, stIn_ocomp U g hg _ hs, ocomp_assoc, ← hnat, ← ocomp_assoc]

/-- **The corner rule** (Lemma 15.24, the return to columns): for an actual state `D` of the receiving word whose
action the restricted passage of the letter carries past it and a vector `v` fixed by its matrix, the renewed passage
coefficient columns `N(Π_t v)` are fixed by it. -/
theorem stateMat_renew_passCoeff (hA : A.Laws) {C : PhaseComp A} {U : List (Fin V.pieces)} (a : Fin V.pieces)
    (D : C.NMor [] U) {g : A.St [a]} (hg : A.IsOE [a] g)
    (hnat : ocomp laws (otensor laws (A.act U D.1) (oid laws (A.nw [a]))) (Wa.rpass U [a]) =
      ocomp laws (Wa.rpass U [a]) (otensor laws (oid laws (A.nw [a])) (A.act U D.1)))
    (t : WordIdx R.letterDim (A.nw [a])) (v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hDv : PhaseComp.stateMat U D * v = v) :
    PhaseComp.stateMat U D * renew laws (U.map V.base) (Wa.passCoeff U a g t * v) =
      renew laws (U.map V.base) (Wa.passCoeff U a g t * v) := by
  have hSr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (U.map V.base))
      (wordPassage (R.refPassage laws) (U.map V.base)) (PhaseComp.stateMat U D) :=
    (hA.obimod_act U D.1 (C.actual_bimodule D.1 D.2)).2.2
  rw [renew_mul laws hSr, ← Matrix.mul_assoc, ← passCoeff_comm_stateMat hA a D hg hnat t, Matrix.mul_assoc, hDv]

/-- **The corner rule for the passage coefficients of a letter family** (`sPi`): the field `corner` of the element
laws, for an actual state whose action every restricted passage of a letter carries past it. -/
theorem stateMat_renew_sPi (hA : A.Laws) {C : PhaseComp A} {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → A.St [b])
    (hxs : ∀ b g, A.IsOE [b] (xs b g)) {U : List (Fin V.pieces)} (D : C.NMor [] U)
    (hnat : ∀ a, ocomp laws (otensor laws (A.act U D.1) (oid laws (A.nw [a]))) (Wa.rpass U [a]) =
      ocomp laws (Wa.rpass U [a]) (otensor laws (oid laws (A.nw [a])) (A.act U D.1)))
    (a : Fin V.pieces) (k g : Fin d) (v : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hDv : PhaseComp.stateMat U D * v = v) :
    PhaseComp.stateMat U D * renew laws (U.map V.base) (Wa.sPi xs U a k g * v) =
      renew laws (U.map V.base) (Wa.sPi xs U a k g * v) := by
  unfold sPi
  split
  · rename_i t _
    exact stateMat_renew_passCoeff hA a D (hxs a g) (hnat a) t v hDv
  · rw [Matrix.zero_mul, PhaseComp.renew_zero', Matrix.mul_zero]

end PhaseWire

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {V : VerShared R laws} {rd₀ : R.PieceReaders V.base}
  {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K}

section Laws

variable (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
  (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
include hW hC

/-- **The restricted passage at the whole lifts carries the action of an actual state of an atom**, before any cut:
the passage of the readers of the charts commutes with the neutral states (`rpassWord_proj_act`). -/
theorem phaseWire_rpass_act (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (snake : R.Snake) (i : AtomsBelow W c₀)
    (ν μ : List (Fin V.pieces)) (D : ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i).NMor [] ν) :
    ocomp laws (otensor laws ((phaseAction V Ch c₀).act ν D.1)
        (oid laws ((phaseAction V Ch c₀).nw μ))) ((phaseWire V Ch c₀).rpass ν μ) =
      ocomp laws ((phaseWire V Ch c₀).rpass ν μ)
        (otensor laws (oid laws ((phaseAction V Ch c₀).nw μ)) ((phaseAction V Ch c₀).act ν D.1)) := by
  have hD : W.NeutralAt i.1 (U := []) D.1 := D.2
  rw [phaseWire_rpass hW hC hrb snake]
  exact rpassWord_proj_act hW hC hrb hR hri snake ν hD.1 (μ.map Ch.ty)

end Laws

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record

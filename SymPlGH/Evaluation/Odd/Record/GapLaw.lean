module

public import SymPlGH.Evaluation.Odd.Record.RecordFamily
public import SymPlGH.Evaluation.Odd.Record.GapDensity
public import SymPlGH.Evaluation.Odd.Record.GapJuxtGeneral
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Record.RouteCompose
public import SymPlGH.Evaluation.Odd.Record.NeutralWord
public import SymPlGH.Evaluation.Odd.Record.PlacedCycle
public import SymPlGH.Evaluation.Odd.Record.DensityKron
public import SymPlGH.Evaluation.Odd.Record.BlockDiagram
public import SymPlGH.Evaluation.Odd.Record.MoveLeftPassage

/-!
# The gap form of the juxtaposition at the members of a family

Theorem 15.20 (an operator `1_(T_1) (x) J (x) 1_(T_2)` acts on the factors of an interval;
the density of a tree state is the product of the block densities, ordered by the super flip), Lemma 15.17 (the
transport of the supports through a piece, `h Y = Y k`), Lemma 15.24 (the
product of the neutral algebra of a word acts by composition).

A state `y` on `Wl Wr` at the member `i` and a neutral state `B` on `Um` give the state
`y' = (1 ⊗ u ⊗ 1) y · e_i (u ⊗ B ⊗ u)` of the neutral algebra of `Wl Um Wr` at `i`, `u` the unit states.
* The action is multiplicative (`actMul`), the second factor acts as `e_i (Θ_l ⊗ act B ⊗ Θ_r)` after the readers, and
  through the projection onto the pieces at `i` the cut `e_i` becomes the cut `e_j` in the gap, `j` the member reached
  after `Wl` (`gapMap_comp_outer`): `act(y') = act((1 ⊗ u ⊗ 1) y) (1 ⊗ act(e_j B) ⊗ 1)` when the action of
  `(1 ⊗ u ⊗ 1) y` is fixed by that projection (`act_gapMap_cut`, `act_cutGapTensor`).
* In the fibre at `i` the unit in the gap reads as the operator put in the gap of `1` (`ω_gapIns_mul_apply`), the
  second factor as `1 ⊗ Y ⊗ 1` with `Y` the operator of `e_i B` at `i`, and the product as the operator `Y` put in the
  gap (`gapOp_one_mul_midOp`, `gapLaw_member`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx siteAppendEquiv wordParity sgn)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData
open VerShared (idxParity opCoords opCoords_one siteKron_opCoords)

variable (V : VerificationData R laws)

/-! ## The cut in the gap -/

/-! ## The second factor: the state of the gap at the member reached -/

/-! ## The first factor: the unit in the gap -/

/-- **The insertion of a state in the gap** of a word, `1_{Wl} ⊗ s ⊗ 1_{Wr}`, as an actual neutral map. -/
def gapIns (Wl Um Wr : List (Fin V.pieces)) (s : V.NMor [] Um) : V.NMor (Wl ++ Wr) (Wl ++ Um ++ Wr) :=
  (NMor.castSrc V (List.append_nil Wl).symm ((NMor.id V Wl).tensor s)).tensor (NMor.id V Wr)

/-- **The unit states and an even operator between them**, in operator coordinates. -/
theorem siteKron_stateDiag_opCoords (Wl Um Wr : List (Fin V.pieces)) (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ)
    (hY : ∀ r c, Y r c ≠ 0 → idxParity r = idxParity c) :
    siteKron (siteKron (V.stateDiag Wl) (opCoords Um Y)) (V.stateDiag Wr) =
      opCoords (Wl ++ Um ++ Wr) (midOp Wl Wr Um Y) := by
  have h1 : ∀ (U : List (Fin V.pieces)) (r c : WordIdx V.spin U),
      (1 : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) r c ≠ 0 → idxParity r = idxParity c := by
    intro U r c h
    rw [Matrix.one_apply] at h
    split_ifs at h with hrc
    · rw [hrc]
    · exact absurd rfl h
  rw [← opCoords_one, ← opCoords_one, siteKron_opCoords Wl Um _ _ hY, siteKron_opCoords (Wl ++ Um) Wr _ _ (h1 Wr)]
  rfl

end VerificationData

namespace VerShared

variable (V : VerShared R laws)

/-- **An even operator in coordinates is even**: the nonzero entries of `Y` join basis tuples of one parity when the
coordinates of `Y` are even. -/
theorem heven_of_siteEven_opCoords (U : List (Fin V.pieces)) (Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ)
    (hev : SiteEven (opCoords U Y)) (r c : WordIdx V.spin U) (h : Y r c ≠ 0) : idxParity r = idxParity c := by
  have hne : opCoords U Y (siteOf r c) () ≠ 0 := by
    simp only [opCoords, Matrix.of_apply, rowOf_siteOf, colOf_siteOf]
    refine mul_ne_zero ?_ h
    unfold sgn; split_ifs <;> norm_num
  have := hev _ _ hne
  rw [wordParity_eq_idxParity, rowOf_siteOf, colOf_siteOf] at this
  have h0 : ∀ z : WordSiteIdx (pieceSites V.spin V.parity) [], wordParity (pieceSites V.spin V.parity) z = 0 :=
    fun z => by cases z; rfl
  rw [h0] at this
  have : idxParity r = -idxParity c := eq_neg_of_add_eq_zero_left this
  rw [this, ZModModule.neg_eq_self]

end VerShared

namespace VerificationData
open VerShared (heven_of_siteEven_opCoords idxParity opCoords)

variable (V : VerificationData R laws)

end VerificationData

/-! ## At the members of a family -/

section Indep

variable {G : VGens R} {ei ej : R.Reg → L.K}
  {ωi ωj : ∀ U V : List (Fin G.pieces),
    R.OMapC (R.jflat G.base U) (R.jflat G.base V) →ₗ[ℂ] SiteMatrix ℂ (pieceSites G.spin G.parity) U V}
  (hωi : ∀ U V (d : VDiag G U V), ωi U V (cplx (d.phys laws ei)) = d.omega)
  (hωj : ∀ U V (d : VDiag G U V), ωj U V (cplx (d.phys laws ej)) = d.omega)
  (hpi : ∀ {U V} (d : VDiag G U V), d.phys laws ei = ocut R ei (d.phys laws R.unit))
  (hpj : ∀ {U V} (d : VDiag G U V), d.phys laws ej = ocut R ej (d.phys laws R.unit))
include hωi hωj hpi hpj

end Indep


namespace VerificationInput

variable {I : VerificationInput R laws} (P : I.FamilyInput) (hfinite : ∀ i : {e // P.Mem e}, I.FiniteTypeAt i.1)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record

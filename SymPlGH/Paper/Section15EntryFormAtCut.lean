module

public import SymPlGH.Paper.Section15EntryFormTwist
public import SymPlGH.Paper.Section15EntryFormTransport
public import SymPlGH.Paper.Section15TwistDensity
public import SymPlGH.Paper.Section15TwistPassingCorner
public import SymPlGH.Evaluation.Odd.Record.PhysElemLawsAtomAt
public import SymPlGH.Evaluation.Odd.Record.HullDensities
public import SymPlGH.Evaluation.Odd.Record.HullIndexCoords
public import SymPlGH.Evaluation.Odd.Record.BlockTransport
public import SymPlGH.Evaluation.Odd.Overlap.SignSquare
public import SymPlGH.Evaluation.Odd.Record.HullMarginals
public import SymPlGH.Evaluation.Odd.Record.HullMarginalTest
public import SymPlGH.Evaluation.Odd.Record.HullRankOne
public import SymPlGH.Evaluation.Odd.Record.DensitySlotMove
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut
public import SymPlGH.Evaluation.Odd.Record.HullTermsTree
public import SymPlGH.Evaluation.Odd.Record.RootTermTwisted
public import SymPlGH.Evaluation.Odd.Record.Bent.BentNeutralAct
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSpineWindows
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotTable
public import SymPlGH.Evaluation.Odd.Record.HullTables
public import SymPlGH.Evaluation.Odd.Record.TermSlotMove
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTraceSelect
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit
public import SymPlGH.Evaluation.Odd.Record.TermNodeResolve
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSlotShared
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMapLaws
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap
public import SymPlGH.Evaluation.Odd.Record.HullCapTerms
public import SymPlGH.Evaluation.Odd.Record.HullTreeForm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPhysical
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeNormSrc
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom

/-!
# The form of one entry read at every cut (Section 15, Theorem 15.20)

Theorem 15.20 reads the projection of a tree map, cut by a cut `e` under `h`, in the signed
coordinates fixed at `e`, as a scalar times the graded projection of a product of listed vectors.
Every atom `e` of the scalars of the whole lifts is a slot translate `e = α_g e'` of an atom `e'`
below the atom `c₀` read as one (`EntryRouteClassInputs.exists_slot_cut`), and the slot twist by
`g` is an isomorphism of the calculus at `e'` onto that at `e`, carrying the readers of the pieces to
the twisted readers and the cut by `e'` to the cut by `e`. The signed coordinates at `e` are those
fixed at `e'` carried by the twist: a physical operator `D` on a word of pieces at `e` is read as

`Ω_e(U, D) = ω_{e'}(e' · bend_U (α_g⁻¹ D))`,

the reading at `e'` of the neutral state of the untwisted operator (`chartAt`).

* `cutStateDensity`, `cutCostateDensity`: the densities of a state and of a costate cut by a
  central element and compressed by the projections of a word of pieces;
* `cutStateDensity_moved`, `cutCostateDensity_moved`: at `e = α_g e'` with the twisted readers, the
  densities of an input are the twists of those of the input moved by `g⁻¹` at `e'`;
* `chartAt_otwist_act_live`, `chartAt_otwist_act_dead`: the reading at `e` of the twist of the action
  of a neutral state at `e'` is the reading of the state when the path is live at `e'`, zero when
  it fails;
* `unitBlock_of_atBlock`, `nsq_blockSpinor`: a block stored at an atom is a homogeneous unit vector, and the
  product vector of homogeneous unit blocks on a built family has norm one;
* `trace_act_smul`: the trace of the action of `c y`, for a neutral state `y` read as a unit projection, is `c`
  times the trace of the atom, so the scalar of the form is the trace of the density over the trace of the cut;
* `EntryRouteClassInputs.entryForm_atEveryCut`: the form of one entry at every cut, read at the cut
  itself, with one finite list of homogeneous unit vectors;
* `entryForm_atEveryCut`: the same at every record frame of the codes of the verification component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

section Densities

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **The density of a state cut by `z`**, compressed by the projections onto the pieces of a word:
`P_U (z t t^*) P_U`. -/
def cutStateDensity (V : VerShared R laws) (z : R.Reg → L.K) (U : List (Fin V.pieces))
    (t : R.OMap [] (U.map V.base)) : R.OMap (U.map V.base) (U.map V.base) :=
  ocomp laws (pieceProj laws V.reader z U) (ocomp laws (ocut R z (ocomp laws t (oadj laws t))) (pieceProj laws V.reader z U))

variable (laws) in
/-- **The density of a costate cut by `z`**, compressed by the projections onto the pieces of a word:
`P_U (z c^* c) P_U`. -/
def cutCostateDensity (V : VerShared R laws) (z : R.Reg → L.K) (U : List (Fin V.pieces))
    (c : R.OMap (U.map V.base) []) : R.OMap (U.map V.base) (U.map V.base) :=
  ocomp laws (pieceProj laws V.reader z U) (ocomp laws (ocut R z (ocomp laws (oadj laws c) c)) (pieceProj laws V.reader z U))

/-- The density of a state at a member of the phase calculation is its density cut by the component. -/
theorem PhaseComp.stateDensity_eq_cut {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)
    (U : List (Fin V.pieces)) (t : R.OMap [] (U.map V.base)) :
    C.stateDensity U t = cutStateDensity laws V C.comp U t :=
  rfl

/-- The density of a costate at a member of the phase calculation is its density cut by the component. -/
theorem PhaseComp.costateDensity_eq_cut {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)
    (U : List (Fin V.pieces)) (c : R.OMap (U.map V.base) []) :
    C.costateDensity U c = cutCostateDensity laws V C.comp U c :=
  rfl

/-- **The density of a twisted state at `α_g z` with the twisted readers is the twisted density.** -/
theorem cutStateDensity_twist (V : VerShared R laws) (g : R.Perms) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (U : List (Fin V.pieces)) {t : R.OMap [] (U.map V.base)} (ht : R.LeftLinear t) :
    cutStateDensity laws (V.slotTwist g) (R.slotAction g *ᵥ z) U (otwist laws g t) =
      otwist laws g (cutStateDensity laws V z U t) := by
  show ocomp laws (pieceProj laws (twistReaders laws g V.reader) (R.slotAction g *ᵥ z) U)
      (ocomp laws (ocut R (R.slotAction g *ᵥ z) (ocomp laws (otwist laws g t) (oadj laws (otwist laws g t))))
        (pieceProj laws (twistReaders laws g V.reader) (R.slotAction g *ᵥ z) U)) = _
  rw [← otwist_oadj, ← otwist_ocomp laws g ht]
  exact compress_twistReaders laws g V.reader hz U (leftLinear_ocomp_of_left laws ht _)

/-- **The density of a twisted costate at `α_g z` with the twisted readers is the twisted density.** -/
theorem cutCostateDensity_twist (V : VerShared R laws) (g : R.Perms) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (U : List (Fin V.pieces)) (c : R.OMap (U.map V.base) []) :
    cutCostateDensity laws (V.slotTwist g) (R.slotAction g *ᵥ z) U (otwist laws g c) =
      otwist laws g (cutCostateDensity laws V z U c) := by
  show ocomp laws (pieceProj laws (twistReaders laws g V.reader) (R.slotAction g *ᵥ z) U)
      (ocomp laws (ocut R (R.slotAction g *ᵥ z) (ocomp laws (oadj laws (otwist laws g c)) (otwist laws g c)))
        (pieceProj laws (twistReaders laws g V.reader) (R.slotAction g *ᵥ z) U)) = _
  rw [← otwist_oadj, ← otwist_ocomp laws g (leftLinear_oadj laws c)]
  exact compress_twistReaders laws g V.reader hz U (leftLinear_ocomp_of_left laws (leftLinear_oadj laws c) _)

/-- **The tree density at `α_g z` with the twisted readers is the twist of the tree density at `z` of
the input moved by `g⁻¹`.** -/
theorem cutStateDensity_moved (V : VerShared R laws) (g : R.Perms) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    cutStateDensity laws (V.slotTwist g) (R.slotAction g *ᵥ z) U
        (ocast R rfl hU.symm (Record.termOf R laws x.tree x.treeLabels)) =
      otwist laws g (cutStateDensity laws V z U
        (ocast R rfl hU.symm (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels))) := by
  have h : ocast R rfl hU.symm (Record.termOf R laws x.tree x.treeLabels) =
      otwist laws g (ocast R rfl hU.symm (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) := by
    rw [otwist_ocast]
    exact congrArg _ (termOf_eq_otwist_movedLabels_inv laws g x.tree x.treeLabels)
  exact (congrArg (cutStateDensity laws (V.slotTwist g) (R.slotAction g *ᵥ z) U) h).trans
    (cutStateDensity_twist V g hz U (leftLinear_ocast _ _ (leftLinear_termOf' laws _ _)))

/-- **The cap density at `α_g z` with the twisted readers is the twist of the cap density at `z` of
the input moved by `g⁻¹`.** -/
theorem cutCostateDensity_moved (V : VerShared R laws) (g : R.Perms) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    cutCostateDensity laws (V.slotTwist g) (R.slotAction g *ᵥ z) U
        (ocast R hU.symm rfl (Record.termOf R laws x.caps x.capLabels)) =
      otwist laws g (cutCostateDensity laws V z U
        (ocast R hU.symm rfl (Record.termOf R laws (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels))) := by
  have h : ocast R hU.symm rfl (Record.termOf R laws x.caps x.capLabels) =
      otwist laws g (ocast R hU.symm rfl (Record.termOf R laws (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels)) := by
    rw [otwist_ocast]
    exact congrArg _ (termOf_eq_otwist_movedLabels_inv laws g x.caps x.capLabels)
  exact (congrArg (cutCostateDensity laws (V.slotTwist g) (R.slotAction g *ᵥ z) U) h).trans
    (cutCostateDensity_twist V g hz U _)

end Densities

section Chart

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}

/-- **The signed coordinates at `α_g e'` carried from `e'`**: a physical operator `D` on the word of
pieces `U` is read as the reading at `e'` of the neutral state of `α_g⁻¹ D` cut by `e'`,
`Ω(U, D) = ω_{e'}(e' · bend_U (α_g⁻¹ D))`. -/
def chartAt (Ch : W.LocalCharts rd) {e' : W.Atom} (ρ : W.AtomReading Ch.ty sp par e') (g : R.Perms)
    (U : List (Fin p)) (D : R.OMap (U.map base) (U.map base)) : Matrix (WordIdx sp U) (WordIdx sp U) ℂ :=
  ρ.op U (ocut R e'.1 (W.bend Ch U (otwist laws g⁻¹ D)))

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake)
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

include hW hC hrb snake hri in
/-- **The twist of the action of a neutral state reads as the state** at `α_g e'`, when the path of the
word is live at `e'`. -/
theorem chartAt_otwist_act_live
    (hlsupp : ∀ (a : Fin p) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    {e' k : W.Atom} (ρ : W.AtomReading Ch.ty sp par e') (g : R.Perms) (U : List (Fin p))
    (he : W.trm rd e' U = some k) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralAt e' (U := []) x) :
    chartAt Ch ρ g U (otwist laws g (W.act Ch U x)) = ρ.op U x := by
  unfold chartAt
  rw [otwist_inv_otwist laws g (leftLinear_act U x), bend_act_live hW hC hrb snake hri hlsupp U he hx.1]
  exact congrArg (ρ.op U) hx.2

include hW hC hrb snake hri in
/-- **The twist of the action of a neutral state reads as zero** at `α_g e'`, when the path of the word
fails at `e'`. -/
theorem chartAt_otwist_act_dead
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {e' : W.Atom} (ρ : W.AtomReading Ch.ty sp par e') (g : R.Perms) (U : List (Fin p))
    (he : W.trm rd e' U = none) {x : R.OMap [] (W.wword (U.map Ch.ty))} (hx : W.NeutralMap (U := []) x) :
    chartAt Ch ρ g U (otwist laws g (W.act Ch U x)) = 0 := by
  unfold chartAt
  rw [otwist_inv_otwist laws g (leftLinear_act U x), bend_act_dead hW hC hrb snake hri hreach U he hx]
  exact AtomReading.op_zero ρ U

end Chart

section Corner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws}

/-- The readers of shared data are idempotent. -/
theorem VerShared.reader_idem' (S : VerShared R laws) (a : Fin S.pieces) :
    ocomp laws (S.reader a) (S.reader a) = S.reader a := by
  rw [S.reader_slotOf a]
  exact readerOfSlot_idem laws _

/-- The readers cut by a corner passing them are idempotent. -/
theorem PassingCorner.rd_idem (K : W.PassingCorner S) (a : Fin S.pieces) :
    ocomp laws (K.rd a) (K.rd a) = K.rd a := by
  rw [K.hrd a]
  exact cutReaders_idem K.hc K.hci S.obimod_reader (VerShared.reader_idem' S) a

/-- **The projection onto a word of pieces vanishes at an atom below the corner from which the word
fails.** -/
theorem PassingCorner.pieceProj_eq_zero (K : W.PassingCorner S) {e : W.Atom} (hK : R.prod e.1 K.c = e.1)
    (U : List (Fin S.pieces)) (he : W.trm K.rd e U = none) : pieceProj laws S.reader e.1 U = 0 := by
  have hrd : K.rd = cutReaders R K.c S.reader := funext K.hrd
  unfold pieceProj
  rw [← ocut_readerWord_cutReaders K.hc K.hci S.obimod_reader K.hpass hK U, ← hrd]
  exact ocut_readerWord_of_trm_none K.obimod_rd K.hreach e U he

/-- **The projection onto a word of pieces vanishes at an atom below the corner at which the cut readers of the
word vanish.** -/
theorem PassingCorner.pieceProj_eq_zero_of_readers (K : W.PassingCorner S) {e : W.Atom} (hK : R.prod e.1 K.c = e.1)
    (U : List (Fin S.pieces)) (h0 : ocut R e.1 (readerWord laws K.rd U) = 0) : pieceProj laws S.reader e.1 U = 0 := by
  have hrd : K.rd = cutReaders R K.c S.reader := funext K.hrd
  unfold pieceProj
  rw [← ocut_readerWord_cutReaders K.hc K.hci S.obimod_reader K.hpass hK U, ← hrd]
  exact h0

/-- The readers cut by a corner passing them are self-adjoint. -/
theorem PassingCorner.rd_adj (K : W.PassingCorner S) (a : Fin S.pieces) : oadj laws (K.rd a) = K.rd a := by
  rw [K.hrd a]
  exact cutReaders_adj K.hc S.obimod_reader K.hcs S.oadj_reader a

end Corner

section Norm

open HullProduct
open SymPlGH.Evaluation.Odd.Overlap (sgn sgn_mul_self_eq_one)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The product vector of a block list** on a word of pieces: the signed product of the listed block
spinors at their positions. -/
abbrev blockSpinor (S : VerShared R laws) (U : List (Fin S.pieces)) (bl : List (Fin S.blockCount × List ℕ)) :
    WordIdx S.spin U → ℂ :=
  fun s => blockProductC S.parity S.blockCoeff U bl (wordIdxNats s)

theorem star_sgn_mul_mul_sgn (k : ZMod 2) (z : ℂ) : star (sgn ℂ k * z) * (sgn ℂ k * z) = star z * z := by
  unfold sgn
  split_ifs <;> simp

/-- The squared norm of a block product does not depend on the order of the blocks reversed. -/
theorem nsq_blkProd_reverse {p : ℕ} (spin : Fin p → ℕ) (b : List (Fin p)) (P : ℕ → ℕ → ZMod 2)
    (tl : List ((List ℕ → ℂ) × List ℕ)) : nsq spin b (blkProd P tl.reverse) = nsq spin b (blkProd P tl) := by
  unfold nsq
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold blkProd
  rw [star_sgn_mul_mul_sgn, star_sgn_mul_mul_sgn, List.map_reverse, List.prod_reverse]

/-- **The product vector of a block list of homogeneous unit blocks has norm one**, when the positions of the
blocks, in their order or reversed, are a built family on the word. -/
theorem nsq_blockSpinor (S : VerShared R laws) (U : List (Fin S.pieces)) (bl : List (Fin S.blockCount × List ℕ))
    {ps : List (List ℕ)} (hB : Built U.length ps) (hps : bl.map Prod.snd = ps ∨ (bl.map Prod.snd).reverse = ps)
    (hfit : ∀ kp ∈ bl, kp.2.map (fun q => U[q]?) = (S.blockSites kp.1).map some)
    (hhom : ∀ kp ∈ bl, Spinor.Homogeneous S.parity
      (fun s : WordIdx S.spin (S.blockSites kp.1) => S.blockCoeff kp.1 (wordIdxNats s)))
    (hunit : ∀ kp ∈ bl, ∑ s : WordIdx S.spin (S.blockSites kp.1),
      star (S.blockCoeff kp.1 (wordIdxNats s)) * S.blockCoeff kp.1 (wordIdxNats s) = 1) :
    ∑ s : WordIdx S.spin U, star (blockSpinor S U bl s) * blockSpinor S U bl s = 1 := by
  let G := S.gensWith (fun _ => 0) (fun _ _ => 0)
  set tl := bl.map fun b => (S.blockCoeff b.1, b.2) with htl
  have hsnd : tl.map Prod.snd = bl.map Prod.snd := by rw [htl, List.map_map]; rfl
  have hmem : ∀ B ∈ tl, ∃ kp ∈ bl, B = (S.blockCoeff kp.1, kp.2) := fun B hB' => by
    obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hB'
    exact ⟨kp, hkp, rfl⟩
  have hinps : ∀ kp ∈ bl, kp.2 ∈ ps := fun kp hkp => by
    rcases hps with h | h
    · rw [← h]; exact List.mem_map_of_mem hkp
    · rw [← h, List.mem_reverse]; exact List.mem_map_of_mem hkp
  have hlet : ∀ kp ∈ bl, lettersAt (G := G) U kp.2 = S.blockSites kp.1 := fun kp hkp =>
    VerShared.lettersAt_eq_of_fit S _ _ U kp.2 _ (hfit kp hkp)
  have hH : ∀ B ∈ tl, HomogAt G.spin G.parity U B.2 B.1 := fun B hB' => by
    obtain ⟨kp, hkp, rfl⟩ := hmem B hB'
    refine homogAt_of_homogeneous (G := G) U kp.2 (fun q hq => hB.lt _ (hinps kp hkp) q hq) _ ?_
    show Spinor.Homogeneous S.parity (fun w : WordIdx S.spin (lettersAt (G := G) U kp.2) =>
      S.blockCoeff kp.1 (wordIdxNats w))
    rw [hlet kp hkp]
    exact hhom kp hkp
  have hN : ∀ B ∈ tl, nsq G.spin (lettersAt (G := G) U B.2) B.1 = 1 := fun B hB' => by
    obtain ⟨kp, hkp, rfl⟩ := hmem B hB'
    show nsq S.spin (lettersAt (G := G) U kp.2) (S.blockCoeff kp.1) = 1
    rw [hlet kp hkp]
    exact hunit kp hkp
  have key : nsq S.spin U (blkProd (wordProfile S.parity U) tl) = 1 := by
    rcases hps with h | h
    · exact nsq_blkProd_of_unit (G := G) S.spin_pos hB U rfl tl (hsnd.trans h) hH hN
    · rw [← nsq_blkProd_reverse]
      refine nsq_blkProd_of_unit (G := G) S.spin_pos hB U rfl tl.reverse ?_
        (fun B hB' => hH B (List.mem_reverse.mp hB')) (fun B hB' => hN B (List.mem_reverse.mp hB'))
      rw [List.map_reverse, hsnd, h]
  rw [← key]
  unfold nsq
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [blockSpinor, blockProductC_eq_blkProd, htl]

end Norm

section Form

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **Homogeneous unit block**: the vector of a block on the word of its sites has definite parity and norm one. -/
def UnitBlock (S : VerShared R laws) (k : Fin S.blockCount) : Prop :=
  Spinor.Homogeneous S.parity (fun s : WordIdx S.spin (S.blockSites k) => S.blockCoeff k (wordIdxNats s)) ∧
    ∑ s : WordIdx S.spin (S.blockSites k), star (S.blockCoeff k (wordIdxNats s)) * S.blockCoeff k (wordIdxNats s) = 1

/-- **The form of one entry at a cut**, in the coordinates carried by the slot twist `g` from the atom
of a reading `ρ`: the blocks of the list sit at their positions of the word `U`, and the physical
density `D` on `U` is read as a scalar times the graded projection `ψ ψ^*` of the product vector `ψ`
of the blocks, the scalar vanishing only with `D`; when `D` is not zero, every block of the list is a
homogeneous unit vector of the list (`Listed`), `ψ` has norm one and the scalar is the trace of `D`
divided by the trace of the cut `z`. -/
def FormAt (S : VerShared R laws) {rd : R.PieceReaders S.base} (Ch : W.LocalCharts rd) {e' : W.Atom}
    (ρ : W.AtomReading Ch.ty S.spin S.parity e') (g : R.Perms) (z : R.Reg → L.K) (U : List (Fin S.pieces))
    (D : R.OMap (U.map S.base) (U.map S.base)) (bl : List (Fin S.blockCount × List ℕ))
    (Listed : Fin S.blockCount → Prop) : Prop :=
  (∀ kp ∈ bl, kp.2.map (fun q => U[q]?) = (S.blockSites kp.1).map some) ∧
    ∃ μ : ℂ, (μ = 0 → D = 0) ∧
      chartAt Ch ρ g U D = μ • vecMulVec (blockSpinor S U bl) (star (blockSpinor S U bl)) ∧
      (D ≠ 0 → (∀ kp ∈ bl, Listed kp.1 ∧ UnitBlock S kp.1) ∧
        ∑ s : WordIdx S.spin U, star (blockSpinor S U bl s) * blockSpinor S U bl s = 1 ∧
        ∃ c : L.K, μ = L.complexEmbedding c ∧
          Matrix.trace (atUnit (R.regAlgebra laws) D) = c * Matrix.trace (R.leftMul z))

variable (hW : W.Laws) {S : VerShared R laws} (K : W.PassingCorner S) {e' : W.Atom} (hK : R.prod e'.1 K.c = e'.1)
  (snake : R.Snake)

/-- The product vector of a block list with a block of zero coefficients is zero. -/
theorem blockSpinor_eq_zero (S : VerShared R laws) (U : List (Fin S.pieces)) (bl : List (Fin S.blockCount × List ℕ))
    {kp : Fin S.blockCount × List ℕ} (hkp : kp ∈ bl) (hz : ∀ l, S.blockCoeff kp.1 l = 0) :
    blockSpinor S U bl = 0 := by
  funext s
  show blockProductC S.parity S.blockCoeff U bl (wordIdxNats s) = 0
  rw [blockProductC_eq_blkProd]
  unfold blkProd
  exact mul_eq_zero_of_right _
    (List.prod_eq_zero (List.mem_map.2 ⟨(S.blockCoeff kp.1, kp.2), List.mem_map_of_mem hkp, hz _⟩))

include hW snake in
/-- **The trace of the action of a multiple of a neutral state read as a unit projection** is the multiple
times the trace of the atom: the unit trace of the state is one. -/
theorem trace_act_smul (hb : R.StandardBends) (ρ : W.AtomReading K.Ch.ty S.spin S.parity e') (hρ : ρ.Laws)
    (U : List (Fin S.pieces)) {y : R.OMap [] (W.wword (U.map K.Ch.ty))} (hy : W.NeutralAt e' (U := []) y)
    (ψ : WordIdx S.spin U → ℂ) (hop : ρ.op U y = vecMulVec ψ (star ψ)) (hψ : ∑ s, star (ψ s) * ψ s = 1)
    (hΘ : ocut R e'.1 (readerWord laws K.rd U) ≠ 0) (c : L.K) :
    Matrix.trace (atUnit (R.regAlgebra laws) (W.act K.Ch U (c • y))) = c * Matrix.trace (R.leftMul e'.1) := by
  have hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach K.rd a e ≠ none →
      R.prod e.1 (K.Ch.leftSupp a) = e.1 :=
    fun a e h => prod_leftSupp_of_reach_ne hW K.hCh snake K.hR K.obimod_rd a e h
  have htr : (ρ.op U y).trace = 1 := by
    have h := trace_smul_vecMulVec 1 ψ
    rw [one_smul, one_mul, hψ, ← hop] at h
    exact h
  have h1N : W.NeutralAt e' (U := []) (U' := []) (ocut R e'.1 (oid laws [])) :=
    ⟨neutralMap_ocut hW e'.2.1 (neutralMap_oid_nil hW), ocut_ocut_atom e' _⟩
  have hua := obimod_oadj laws (W.obimod_unitWord hW (U.map K.Ch.ty))
  have huN : W.NeutralAt e' (U := []) (U' := []) (ocomp laws (oadj laws (W.unitWord (U.map K.Ch.ty))) y) :=
    ⟨neutralMap_ocomp hW hy.1 (W.neutralMap_oadj hW (W.neutralMap_unitWord hW _)),
      (ocomp_ocut_right laws e'.2.1.1 _ _ hua.1 hua.2.1).symm.trans (congrArg _ hy.2)⟩
  have hu : ocomp laws (oadj laws (W.unitWord (U.map K.Ch.ty))) y = ocut R e'.1 (oid laws []) :=
    hρ.omega_injective (U := []) (V := []) huN h1N (siteMatrix_nil_ext ((omega_unitTrace hW hρ hy).trans (htr.trans
      ((congrFun (congrFun (omega_cutOne hρ) ()) ()).trans (Matrix.one_apply_eq _)).symm)))
  have hcy : W.NeutralAt e' (U := []) (c • y) := (neutralAtSpan e' [] (U.map K.Ch.ty)).smul_mem c hy
  rw [act_trace_at hW K.hCh K.obimod_rd (PassingCorner.rd_idem K) snake hlsupp K.hreach (PassingCorner.rd_adj K) hb
    e' U hcy hΘ, ocomp_smul_right, hu, trace_smul_ocut_oid, trace_atUnit_ocut_oid]

include hW snake in
/-- **The form at a cut from a neutral state at `e'`**: if the physical operator `M` on `U` is the action
of `c y` for a neutral state `y` at `e'` whose reading is the graded projection of the product vector
of a block list when `c ≠ 0`, `M` vanishes when the path of `U` fails at `e'`, the positions of the blocks
(in order or reversed) are a built family, and when `M ≠ 0` every block has zero coefficients or is a
homogeneous unit vector, then its twist by `g` has the form of one entry in the coordinates carried by `g`. -/
theorem formAt_of_act (hb : R.StandardBends) (ρ : W.AtomReading K.Ch.ty S.spin S.parity e') (hρ : ρ.Laws)
    (g : R.Perms)
    (U : List (Fin S.pieces)) (bl : List (Fin S.blockCount × List ℕ))
    (hbl : ∀ kp ∈ bl, kp.2.map (fun q => U[q]?) = (S.blockSites kp.1).map some) (c : L.K)
    {y : R.OMap [] (W.wword (U.map K.Ch.ty))} (hy : W.NeutralAt e' (U := []) y)
    (hω : c ≠ 0 → ρ.omega [] U (cplx y) = spinorDensity U (blockSpinor S U bl))
    {M : R.OMap (U.map S.base) (U.map S.base)} (hM : W.act K.Ch U (c • y) = M)
    (hzero : ocut R e'.1 (readerWord laws K.rd U) = 0 → M = 0) {ps : List (List ℕ)}
    (hB : HullProduct.Built U.length ps)
    (hps : bl.map Prod.snd = ps ∨ (bl.map Prod.snd).reverse = ps)
    {Listed : Fin S.blockCount → Prop}
    (hstore : M ≠ 0 → ∀ kp ∈ bl, (∀ l, S.blockCoeff kp.1 l = 0) ∨ (Listed kp.1 ∧ UnitBlock S kp.1)) :
    FormAt S K.Ch ρ g (R.slotAction g *ᵥ e'.1) U (otwist laws g M) bl Listed := by
  refine ⟨hbl, ?_⟩
  have hdead : W.trm K.rd e' U = none → M = 0 := fun ht =>
    hzero (ocut_readerWord_of_trm_none K.obimod_rd K.hreach e' U ht)
  subst hM
  have hcy : W.NeutralAt e' (U := []) (c • y) := (neutralAtSpan e' [] (U.map K.Ch.ty)).smul_mem c hy
  have hact0 : ∀ z : L.K, z = 0 → W.act K.Ch U (z • y) = 0 := fun z hz => by
    subst hz
    show (W.actLinW K.Ch U) ((0 : L.K) • y) = 0
    rw [zero_smul, map_zero]
  cases ht : W.trm K.rd e' U with
  | none =>
    have h0 := hdead ht
    refine ⟨0, fun _ => by rw [h0, otwist_zero'], ?_, fun hD => absurd (by rw [h0, otwist_zero']) hD⟩
    rw [chartAt_otwist_act_dead hW K.hCh K.obimod_rd snake (PassingCorner.rd_idem K) K.hreach ρ g U ht hcy.1,
      zero_smul]
  | some k =>
    have hlsupp : ∀ (a : Fin S.pieces) (e : W.Atom), W.reach K.rd a e ≠ none →
        R.prod e.1 (K.Ch.leftSupp a) = e.1 :=
      fun a e h => prod_leftSupp_of_reach_ne hW K.hCh snake K.hR K.obimod_rd a e h
    refine ⟨L.complexEmbedding c, fun h0 => ?_, ?_, fun hD => ?_⟩
    · rw [hact0 c ((map_eq_zero _).1 h0), otwist_zero']
    · rw [chartAt_otwist_act_live hW K.hCh K.obimod_rd snake (PassingCorner.rd_idem K) hlsupp ρ g U ht hcy,
        AtomReading.op_smul]
      by_cases hc : c = 0
      · subst hc
        rw [map_zero, zero_smul, zero_smul]
      · unfold AtomReading.op
        rw [hω hc, VerificationData.spinorDensity_eq_opCoordsOf, opOf_opCoordsOf]
    · have hM : W.act K.Ch U (c • y) ≠ 0 := fun h => hD (by rw [h, otwist_zero'])
      have hc : c ≠ 0 := fun h => hM (hact0 c h)
      have hall : ∀ kp ∈ bl, Listed kp.1 ∧ UnitBlock S kp.1 := fun kp hkp => (hstore hM kp hkp).resolve_left fun hz => by
        have hψ := blockSpinor_eq_zero S U bl hkp hz
        have hop : ρ.op U y = ρ.op U 0 := by
          rw [AtomReading.op_zero]
          unfold AtomReading.op
          rw [hω hc, hψ]
          have h00 : (0 : WordIdx S.spin U → ℂ) = fun _ => 0 := rfl
          rw [h00, spinorDensity_zero]
          funext s s'
          simp only [opOf, Matrix.zero_apply, mul_zero]
        have hy0 := AtomReading.op_injective hρ U hy ⟨neutralMap_zero, ocut_zero _⟩ hop
        have hcy0 : c • y = (0 : L.K) • y := by rw [zero_smul, hy0]; exact smul_zero c
        exact hM (by rw [hcy0]; exact hact0 0 rfl)
      have hn := nsq_blockSpinor S U bl hB hps hbl (fun kp hkp => (hall kp hkp).2.1) fun kp hkp => (hall kp hkp).2.2
      refine ⟨hall, hn, c, rfl, ?_⟩
      have hop : ρ.op U y = vecMulVec (blockSpinor S U bl) (star (blockSpinor S U bl)) := by
        unfold AtomReading.op
        rw [hω hc, VerificationData.spinorDensity_eq_opCoordsOf, opOf_opCoordsOf]
      have hΘ : ocut R e'.1 (readerWord laws K.rd U) ≠ 0 := fun h => hM (hzero h)
      rw [otwist_eq_moveRef laws g (leftLinear_act U _), trace_atUnit_moveRef,
        trace_act_smul hW K snake hb ρ hρ U hy _ hop hn hΘ c, trace_leftMul_slotAction laws]

include hW in
/-- **A block stored at an atom is zero or a homogeneous unit vector**: a block of the shared data
with the word and the coefficients of a stored block is the stored column of a normalized projection state. -/
theorem unitBlock_of_atBlock {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {rd : R.PieceReaders S.base}
    {Ch : W.LocalCharts rd} {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty S.spin S.parity e} {bound : ℕ}
    {F : W.Atom → Prop} (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρT bound F)
    (hρT : ∀ e, F e → (ρT e).Laws) {e : W.Atom} {k : Fin S.blockCount} (hk : T.AtBlock e k) :
    (∀ l, S.blockCoeff k l = 0) ∨ ((∃ b, T.member b = e ∧ S.blockCoeff k = T.coeff b) ∧ UnitBlock S k) := by
  rcases hk with hz | ⟨b, hbm, hs, hc⟩
  · exact Or.inl hz
  · refine Or.inr ⟨⟨b, hbm, funext hc⟩, ?_⟩
    have H := op_normProj hW (hρT _ (T.member_mem b)) (T.state_normProj b)
    have hcol : (fun s : WordIdx S.spin (T.sites b) => T.coeff b (wordIdxNats s)) =
        W.storedCol Ch (ρT (T.member b)) (T.sites b) (T.state b) := funext (T.coeff_eq b)
    unfold UnitBlock
    rw [show S.blockCoeff k = T.coeff b from funext hc, hs]
    refine ⟨?_, ?_⟩
    · rw [hcol]; exact H.2.1
    · simp only [T.coeff_eq b]; exact H.2.2

end Form

section Scalar

open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The trace of the cut matrix of a central element is the trace of its left multiplication. -/
theorem trace_cutMat (z : R.Reg → L.K) : Matrix.trace (R.cutMat z) = Matrix.trace (R.leftMul z) := by
  simp only [Matrix.trace, Matrix.diag, RecordDatum.cutMat, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton]

/-- **The scalar of the density of a right-linear state cut by `z` is the reading of `u^* u`** (the scalar law, Section 15
convention *Strings at a labelling*, with (15.trace-string)): for a state `u` from the unit fixed by the readers
of the word of pieces, twisted by `τ` and a root term, whose square acts on the root by its reading, the trace of
the compressed density of `u` cut by a central self-adjoint idempotent `z` with `α_τ⁻¹ z` under the root is the
reading of `u^* u` times the trace of `z`. -/
theorem trace_cutStateDensity_eq_reading_rl (V : VerShared R laws) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z) (hzs : R.star z = z) (U : List (Fin V.pieces)) (t : R.OMap [] (U.map V.base))
    (hsel : ocomp laws (readerWord laws V.reader U) t = t) {τ : R.Perms}
    (htw : R.Twisted laws τ (atUnit (R.regAlgebra laws) t)) (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) (U.map V.base)) (atUnit (R.regAlgebra laws) t))
    (hroot : R.prod (R.gramValue (atUnit (R.regAlgebra laws) t)) R.root =
      (∑ i, R.reading i * R.gramValue (atUnit (R.regAlgebra laws) t) i) • R.root)
    (hz0 : R.prod (R.slotAction τ⁻¹ *ᵥ z) R.root = R.slotAction τ⁻¹ *ᵥ z) :
    Matrix.trace (atUnit (R.regAlgebra laws) (cutStateDensity laws V z U t)) =
      (∑ i, R.reading i * R.gramValue (atUnit (R.regAlgebra laws) t) i) * Matrix.trace (R.leftMul z) := by
  have hrb : ∀ a, R.OBimod laws (V.reader a) := V.obimod_reader
  have hΘb := obimod_readerWord_of laws hrb U
  generalize hzd : R.slotAction τ⁻¹ *ᵥ z = z₀ at hz0
  have hD : atUnit (R.regAlgebra laws) (cutStateDensity laws V z U t) =
      ((R.leftMul z ⊗ₖ 1) * atUnit (R.regAlgebra laws) (readerWord laws V.reader U)) *
        (((R.leftMul z ⊗ₖ 1) * (atUnit (R.regAlgebra laws) t * R.adj (atUnit (R.regAlgebra laws) t))) *
          ((R.leftMul z ⊗ₖ 1) * atUnit (R.regAlgebra laws) (readerWord laws V.reader U))) := by
    unfold cutStateDensity pieceProj
    rw [atUnit_ocomp, atUnit_ocomp, atUnit_ocut, atUnit_ocut, atUnit_ocomp, atUnit_oadj]
  generalize hE : (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map V.base))
    (WordIdx R.letterDim (U.map V.base)) L.K)) = E at hD
  generalize hΘ : atUnit (R.regAlgebra laws) (readerWord laws V.reader U) = Θ at hD
  generalize hT : atUnit (R.regAlgebra laws) t = T at hD htw hRL hroot ⊢
  have hΘT : Θ * T = T := by rw [← hΘ, ← hT, ← atUnit_ocomp, hsel]
  have hEΘ : E * Θ = Θ * E := by
    have h := hΘb.2.1 z
    rw [R.leftMulR_eq laws] at h
    rw [← hE, ← hΘ]
    exact h
  have hEE : E * E = E := by
    rw [← hE, ← Matrix.mul_kronecker_mul, Matrix.mul_one, leftMul_mul_leftMul laws, hzz]
  have hEa : R.adj E = E := by rw [← hE, R.adj_kron_one, adj_leftMul' laws, hzs]
  have hΘa : R.adj Θ = Θ := by
    rw [← hΘ, ← atUnit_oadj, oadj_readerWord_of hrb V.oadj_reader U]
  have hΘΘ : Θ * Θ = Θ := by
    rw [← hΘ, ← atUnit_ocomp, readerWord_idem_of laws hrb V.reader_idem U]
  have hTΘ : R.adj T * Θ = R.adj T := by
    rw [← hΘa, ← R.adj_mul, hΘT]
  have hET : E * T = T * R.cutMat z₀ := by
    have h := htw z₀
    rw [R.leftMulR_eq laws, R.leftMulR_eq laws, ← hzd, PhaseMember.slotAction_inv_cancel laws, hE] at h
    rw [h.symm, hzd]
    congr 1
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp [RecordDatum.cutMat, Matrix.kroneckerMap_apply]
  have hTT : R.adj T * T = R.cutMat (R.gramValue T) := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    exact R.adj_mul_eq_leftMul_gramValue laws hRL i b
  have hz₀c : R.IsCentral z₀ := by rw [← hzd]; exact PhaseMember.isCentral_slotAction laws τ⁻¹ hz
  have hgz : R.prod (R.gramValue T) z₀ = (∑ i, R.reading i * R.gramValue T i) • z₀ := by
    calc R.prod (R.gramValue T) z₀ = R.prod (R.gramValue T) (R.prod R.root z₀) := by
          rw [← prod_comm_of_central hz₀c R.root, hz0]
      _ = (∑ i, R.reading i * R.gramValue T i) • R.prod R.root z₀ := by
          rw [← R.prod_assoc laws, hroot, R.prod_smul_left]
      _ = _ := by rw [← prod_comm_of_central hz₀c R.root, hz0]
  have hPP : (E * Θ) * (E * Θ) = E * Θ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Θ, ← hEΘ, Matrix.mul_assoc, hΘΘ, ← Matrix.mul_assoc, hEE]
  have hTE : R.adj T * (E * Θ) = R.adj T * E := by
    rw [hEΘ, ← Matrix.mul_assoc, hTΘ]
  calc Matrix.trace (atUnit (R.regAlgebra laws) (cutStateDensity laws V z U t))
      = Matrix.trace ((E * (T * R.adj T)) * ((E * Θ) * (E * Θ))) := by
        rw [hD, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = Matrix.trace ((T * (R.adj T * E)) * E) := by
        rw [hPP, Matrix.mul_assoc, Matrix.mul_assoc, hTE, Matrix.trace_mul_comm]
    _ = Matrix.trace ((R.adj T * E) * T) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hEE, Matrix.trace_mul_comm]
    _ = Matrix.trace (R.cutMat (R.prod (R.gramValue T) z₀)) := by
        rw [Matrix.mul_assoc, hET, ← Matrix.mul_assoc, hTT, cutMat_mul laws]
    _ = _ := by
        rw [hgz, cutMat_smul, Matrix.trace_smul, smul_eq_mul, trace_cutMat, ← hzd, trace_leftMul_slotAction laws]

/-- **The scalar of the density of a state cut by `z` is the reading of `u^* u`** (the scalar law, Section 15
convention *Strings at a labelling*, with (15.trace-string)): for a state `u` from the unit fixed by the readers
of the word of pieces, twisted by `τ` and a root term, whose square acts on the root by its reading, the trace of
the compressed density of `u` cut by a central self-adjoint idempotent `z` with `α_τ⁻¹ z` under the root is the
reading of `u^* u` times the trace of `z`. -/
theorem trace_cutStateDensity_eq_reading (V : VerShared R laws) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z) (hzs : R.star z = z) (U : List (Fin V.pieces)) (t : R.OMap [] (U.map V.base))
    (hsel : ocomp laws (readerWord laws V.reader U) t = t) {τ : R.Perms}
    (htw : R.Twisted laws τ (atUnit (R.regAlgebra laws) t)) (hRT : R.RootTermR laws (atUnit (R.regAlgebra laws) t))
    (hroot : R.prod (R.gramValue (atUnit (R.regAlgebra laws) t)) R.root =
      (∑ i, R.reading i * R.gramValue (atUnit (R.regAlgebra laws) t) i) • R.root)
    (hz0 : R.prod (R.slotAction τ⁻¹ *ᵥ z) R.root = R.slotAction τ⁻¹ *ᵥ z) :
    Matrix.trace (atUnit (R.regAlgebra laws) (cutStateDensity laws V z U t)) =
      (∑ i, R.reading i * R.gramValue (atUnit (R.regAlgebra laws) t) i) * Matrix.trace (R.leftMul z) := by
  exact trace_cutStateDensity_eq_reading_rl laws V hz hzz hzs U t hsel htw hRT.rightLin hroot hz0

omit laws in
/-- **A selection inside a compression by a commuting idempotent cut is absorbed**:
`Tr((EΘ)(E(ΘXΘ))(EΘ)) = Tr((EΘ)(EX)(EΘ))` for commuting idempotents `E`, `Θ`. -/
theorem trace_sandwich_select {m : Type} [Fintype m] [DecidableEq m] (E Θ X : Matrix m m L.K) (hEΘ : E * Θ = Θ * E)
    (hEE : E * E = E) (hΘΘ : Θ * Θ = Θ) :
    Matrix.trace ((E * Θ) * ((E * (Θ * X * Θ)) * (E * Θ))) = Matrix.trace ((E * Θ) * ((E * X) * (E * Θ))) := by
  have hPP : (E * Θ) * (E * Θ) = E * Θ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Θ, ← hEΘ, Matrix.mul_assoc, hΘΘ, ← Matrix.mul_assoc, hEE]
  have hΘEΘ : Θ * (E * Θ) = E * Θ := by rw [← Matrix.mul_assoc, ← hEΘ, Matrix.mul_assoc, hΘΘ]
  have hEΘE : E * Θ * E = E * Θ := by rw [Matrix.mul_assoc, ← hEΘ, ← Matrix.mul_assoc, hEE]
  have red : ∀ Y : Matrix m m L.K, Matrix.trace ((E * Θ) * ((E * Y) * (E * Θ))) =
      Matrix.trace (Y * (E * Θ)) := fun Y => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hPP, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      hEΘE]
  rw [red, red, Matrix.mul_assoc, hΘEΘ, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc E, hΘΘ]

/-- **The scalar of the cap density cut by `z` is the reading of the selected Gram** (the scalar law at the cap
map `u = Θ_U c^*` into the string): for a cap system `c`, the selected state `u = Θ_U c^*` being twisted by `τ`,
right linear and acting by its reading on the root, the trace of the compressed cap density cut by a central
self-adjoint idempotent `z` with `α_τ⁻¹ z` under the root is the reading of `u^* u` times the trace of `z`. -/
theorem trace_cutCostateDensity_eq_reading (V : VerShared R laws) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z) (hzs : R.star z = z) (U : List (Fin V.pieces)) (c : R.OMap (U.map V.base) []) {τ : R.Perms}
    (htw : R.Twisted laws τ (atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c))))
    (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [])
      (wordPassage (R.refPassage laws) (U.map V.base))
        (atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c))))
    (hroot : R.prod (R.gramValue (atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c))))
        R.root = (∑ i, R.reading i * R.gramValue (atUnit (R.regAlgebra laws)
          (ocomp laws (readerWord laws V.reader U) (oadj laws c))) i) • R.root)
    (hz0 : R.prod (R.slotAction τ⁻¹ *ᵥ z) R.root = R.slotAction τ⁻¹ *ᵥ z) :
    Matrix.trace (atUnit (R.regAlgebra laws) (cutCostateDensity laws V z U c)) =
      (∑ i, R.reading i * R.gramValue (atUnit (R.regAlgebra laws)
        (ocomp laws (readerWord laws V.reader U) (oadj laws c))) i) * Matrix.trace (R.leftMul z) := by
  have hrb : ∀ a, R.OBimod laws (V.reader a) := V.obimod_reader
  have hΘb := obimod_readerWord_of laws hrb U
  have hidem := readerWord_idem_of laws hrb V.reader_idem U
  have hsel : ocomp laws (readerWord laws V.reader U) (ocomp laws (readerWord laws V.reader U) (oadj laws c)) =
      ocomp laws (readerWord laws V.reader U) (oadj laws c) := by
    rw [show ocomp laws (readerWord laws V.reader U) (ocomp laws (readerWord laws V.reader U) (oadj laws c)) =
      ocomp laws (ocomp laws (readerWord laws V.reader U) (readerWord laws V.reader U)) (oadj laws c) from
        compNode_assoc _ _ _ _, hidem]
  have hu : atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c)) =
      atUnit (R.regAlgebra laws) (readerWord laws V.reader U) * R.adj (atUnit (R.regAlgebra laws) c) := by
    rw [atUnit_ocomp, atUnit_oadj]
  rw [← trace_cutStateDensity_eq_reading_rl laws V hz hzz hzs U _ hsel htw hRL hroot hz0]
  unfold cutStateDensity cutCostateDensity pieceProj
  simp only [atUnit_ocomp, atUnit_ocut, atUnit_oadj]
  have ha1 : atUnit (R.regAlgebra laws) (oadj laws c) = R.adj (atUnit (R.regAlgebra laws) c) := atUnit_oadj laws c
  have ha2 : atUnit (R.regAlgebra laws) (oadj laws (ocomp laws (readerWord laws V.reader U) (oadj laws c))) =
      R.adj (atUnit (R.regAlgebra laws) (ocomp laws (readerWord laws V.reader U) (oadj laws c))) := atUnit_oadj laws _
  rw [ha2, hu, ha1, R.adj_mul, R.adj_adj laws, ← atUnit_oadj laws (readerWord laws V.reader U), oadj_readerWord_of hrb V.oadj_reader U,
    ← Matrix.mul_assoc (atUnit (R.regAlgebra laws) (readerWord laws V.reader U) * R.adj (atUnit (R.regAlgebra laws) c))
      (atUnit (R.regAlgebra laws) c) (atUnit (R.regAlgebra laws) (readerWord laws V.reader U)),
    Matrix.mul_assoc (atUnit (R.regAlgebra laws) (readerWord laws V.reader U)) (R.adj (atUnit (R.regAlgebra laws) c))
      (atUnit (R.regAlgebra laws) c)]
  refine (trace_sandwich_select _ _ _ ?_ ?_ ?_).symm
  · have h := hΘb.2.1 z
    rw [R.leftMulR_eq laws] at h
    exact h
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, leftMul_mul_leftMul laws, hzz]
  · rw [← atUnit_ocomp, hidem]

omit laws in
/-- The value at the unit of a cast state is the cast value. -/
theorem atUnit_ocast_state (laws : R.Laws) {w w' : List (Fin R.letters)} (h : w = w') (f : R.OMap [] w) :
    HEq (atUnit (R.regAlgebra laws) (ocast R rfl h f)) (atUnit (R.regAlgebra laws) f) := by
  subst h
  rfl

/-- **The facts of a state carried along an equation of words**: twist, root term, Gram value. -/
theorem ocast_state_facts {w w' : List (Fin R.letters)} (h : w = w') (f : R.OMap [] w) {τ : R.Perms}
    (htw : R.Twisted laws τ (atUnit (R.regAlgebra laws) f)) (hRT : R.RootTermR laws (atUnit (R.regAlgebra laws) f)) :
    R.Twisted laws τ (atUnit (R.regAlgebra laws) (ocast R rfl h f)) ∧
      R.RootTermR laws (atUnit (R.regAlgebra laws) (ocast R rfl h f)) ∧
      R.gramValue (atUnit (R.regAlgebra laws) (ocast R rfl h f)) = R.gramValue (atUnit (R.regAlgebra laws) f) := by
  subst h
  exact ⟨htw, hRT, rfl⟩

/-- **The facts of the adjoint of a costate carried along an equation of words**: twist and root term. -/
theorem oadj_ocast_costate_facts {w w' : List (Fin R.letters)} (h : w = w') (c : R.OMap w []) {τ : R.Perms}
    (htw : R.Twisted laws τ (atUnit (R.regAlgebra laws) (oadj laws c)))
    (hRT : R.RootTermR laws (atUnit (R.regAlgebra laws) (oadj laws c))) :
    R.Twisted laws τ (atUnit (R.regAlgebra laws) (oadj laws (ocast R h rfl c))) ∧
      R.RootTermR laws (atUnit (R.regAlgebra laws) (oadj laws (ocast R h rfl c))) := by
  subst h
  exact ⟨htw, hRT⟩

/-- **A state cut by the root vanishes exactly when the reading of its square does** (the scalar law: `u^* u` acts on
the root as its reading, and the matrix of the cut is faithful): for a right linear state `W` from the unit whose square
acts on the root by its reading, `W L_h = 0 ↔ reading(W^* W) = 0`. -/
theorem mul_cutMat_root_eq_zero_iff {w : List (Fin R.letters)}
    {W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K}
    (hRL : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) (wordPassage (R.refPassage laws) w) W)
    (hroot : R.prod (R.gramValue W) R.root = (∑ i, R.reading i * R.gramValue W i) • R.root) :
    W * R.cutMat R.root = 0 ↔ (∑ i, R.reading i * R.gramValue W i) = 0 := by
  have hself : R.star R.root = R.root := star_eq_of_centralIdem laws laws.root_central laws.root_idem
  have hTT : R.adj W * W = R.cutMat (R.gramValue W) := by
    ext ⟨i, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    exact R.adj_mul_eq_leftMul_gramValue laws hRL i b
  have hps : R.prod R.root ((∑ i, R.reading i * R.gramValue W i) • R.root) =
      (∑ i, R.reading i * R.gramValue W i) • R.root := by
    rw [prod_comm_of_central laws.root_central, R.prod_smul_left, laws.root_idem]
  have hsq : R.adj (W * R.cutMat R.root) * (W * R.cutMat R.root) =
      (∑ i, R.reading i * R.gramValue W i) • R.cutMat R.root := by
    rw [R.adj_mul, adj_cutMat laws hself, Matrix.mul_assoc, ← Matrix.mul_assoc (R.adj W), hTT, cutMat_mul laws,
      cutMat_mul laws, hroot, hps, cutMat_smul]
  have htr : Matrix.trace (R.cutMat R.root) ≠ 0 := trace_rootMat_ne_zero laws hself
  constructor
  · intro h0
    rw [h0, Matrix.mul_zero] at hsq
    by_contra hr
    have := congrArg Matrix.trace hsq
    rw [Matrix.trace_zero, Matrix.trace_smul, smul_eq_mul] at this
    exact (mul_ne_zero hr htr) this.symm
  · intro h0
    rw [h0, zero_smul] at hsq
    exact adj_mul_self_eq_zero laws hsq

/-- The Gram value of a state is kept along an equation of words. -/
theorem gramValue_ocast_state {w w' : List (Fin R.letters)} (h : w = w') (f : R.OMap [] w) :
    R.gramValue (atUnit (R.regAlgebra laws) (ocast R rfl h f)) = R.gramValue (atUnit (R.regAlgebra laws) f) := by
  subst h
  rfl

end Scalar

section WireGram

open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- **The Gram value of a renumbered state is that of the state**: the renumbering is a bijection of the rows. -/
theorem gramValue_stR {w : List (Fin R.letters)}
    (A : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K) :
    (R.adjoinWire W).gramValue (stR W A) = R.gramValue A := by
  funext i
  simp only [RecordDatum.gramValue]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  show ∑ x, (R.adj (stR W A)) (i, ()) x * stR W A x (b, ()) = ∑ x, R.adj A (i, ()) x * A x (b, ())
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv w)).symm _ _ fun x => rfl

end WireGram


section TreeFacts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The twisted readers fix the tree state** at `α_g e'` when the readers fix the tree state of the input moved
by `g⁻¹`. -/
theorem readerWord_termOf_slotTwist (V : VerShared R laws) (g : R.Perms) (x : ShapedInput R) (U : List (Fin V.pieces))
    (hU : U.map V.base = x.word)
    (hsel : ocomp laws (readerWord laws V.reader U)
      (ocast R rfl hU.symm (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) =
        ocast R rfl hU.symm (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) :
    ocomp laws (readerWord laws (V.slotTwist g).reader U) (ocast R rfl hU.symm (Record.termOf R laws x.tree x.treeLabels)) =
      ocast R rfl hU.symm (Record.termOf R laws x.tree x.treeLabels) := by
  have htt : ocast R rfl hU.symm (Record.termOf R laws x.tree x.treeLabels) =
      otwist laws g (ocast R rfl hU.symm (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) := by
    rw [otwist_ocast]
    exact congrArg _ (termOf_eq_otwist_movedLabels_inv laws g x.tree x.treeLabels)
  have h2 : ocomp laws (readerWord laws (twistReaders laws g V.reader) U)
      (otwist laws g (ocast R rfl hU.symm (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels))) =
      otwist laws g (ocast R rfl hU.symm (Record.termOf R laws (x.moved g⁻¹).tree (x.moved g⁻¹).treeLabels)) := by
    rw [readerWord_twistReaders, ← otwist_ocomp laws g (leftLinear_readerWord V.reader U), hsel]
  refine (congrArg (ocomp laws (readerWord laws (twistReaders laws g V.reader) U)) htt).trans (h2.trans htt.symm)

variable (W : R.WireLetters) (laws) (hW : W.Laws)

/-- **The square of the tree state of an image acts on the root by its reading** (the scalar law at the root of
`R`, carried to `R⁺ = R.adjoinWire W`): the tree state of an image is the renumbered tree state of the input. -/
theorem rootScalar_wire_tree (hRS : R.RootScalarAt laws) {x : ShapedInput (R.adjoinWire W)} (hx : wembLetterDom W laws x)
    {w : List (Fin (R.letters + 2))} (h : x.word = w) :
    (R.adjoinWire W).prod ((R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (ocast (R.adjoinWire W) rfl h (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.tree x.treeLabels))))
        (R.adjoinWire W).root =
      (∑ i, (R.adjoinWire W).reading i * (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra
        (adjoinWire_laws laws hW)) (ocast (R.adjoinWire W) rfl h
          (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.tree x.treeLabels))) i) • (R.adjoinWire W).root := by
  subst h
  obtain ⟨x₀, -, rfl⟩ := hx
  have h1 : (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
      (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembInput W x₀).tree (wembInput W x₀).treeLabels)) =
      R.gramValue (R.termX laws x₀.tree x₀.treeLabels) :=
    (congrArg _ (termX_wembExpr_stR W laws hW x₀.tree x₀.treeLabels)).trans (gramValue_stR W _)
  simp only [ocast_rfl]
  rw [h1]
  exact hRS _ (RootTermR.term x₀.tree x₀.treeLabels) (isCentral_gramValue laws (RootTermR.term _ _))

end TreeFacts

section TopLabels

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A cap system of natural caps with a nonzero term has top label one** (§ the natural caps): every cap with a
nonzero term carries the label one, and the composites and tensor products with nonzero terms carry the products of
the labels. -/
theorem topLabel_eq_one_of_capsNatural {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    R.CapsNatural laws c → ∀ ℓ : Expr.Labels R.Perms R.readerCount c, R.termX laws c ℓ ≠ 0 → R.topLabel c ℓ = 1 := by
  induction hc with
  | done => intro _ ℓ h; exact termX_id_ne_zero R laws h
  | @cap l r k hk rest hrest ih =>
    intro hnat ℓ h
    obtain ⟨⟨-, hX⟩, hnr⟩ := hnat
    rw [R.atUnit_term_comp laws] at h
    split_ifs at h with hcomp
    · have hr : R.termX laws rest ℓ.2.2 ≠ 0 := fun h0 => h (by rw [h0, Matrix.zero_mul])
      have hT : R.termX laws _ ℓ.2.1 ≠ 0 := fun h0 => h (by rw [h0, Matrix.mul_zero])
      obtain ⟨h1, hT1, hid⟩ := termX_tensor_ne_zero R laws hT
      obtain ⟨h2, hl, hXn⟩ := termX_tensor_ne_zero R laws hT1
      have hrr := termX_id_ne_zero R laws hid
      have hll := termX_id_ne_zero R laws hl
      have hX1 := hX _ hXn
      show ℓ.1 = 1
      rw [← hcomp, ih hnr ℓ.2.2 hr, one_mul]
      show ℓ.2.1.1 = 1
      rw [← h1]
      show ℓ.2.1.2.1.1 * ℓ.2.1.2.2 = 1
      rw [← h2, hX1, hrr]
      show ℓ.2.1.2.1.2.1 * 1 * 1 = 1
      rw [hll, one_mul, one_mul]
    · exact absurd rfl h

variable {W : R.WireLetters} (hW : W.Laws)

/-- **At an input of the domain passing the gate with a nonzero cap term, the tree and the caps have top label one**:
the caps are natural, so their top label is one, and the gate gives the tree top label one. Then the tree map and the
cap map are maps into the string commuting with the two actions. -/
theorem topLabels_eq_one_of_caps_ne_zero {x : ShapedInput (R.adjoinWire W)} (hx : wembLetterDom W laws x)
    (hg : x.gate) (hc : (R.adjoinWire W).termX (adjoinWire_laws laws hW) x.caps x.capLabels ≠ 0) :
    (R.adjoinWire W).topLabel x.caps x.capLabels = 1 ∧ (R.adjoinWire W).topLabel x.tree x.treeLabels = 1 := by
  have h1 := topLabel_eq_one_of_capsNatural (adjoinWire_laws laws hW) x.isCaps (capsNatural_wembLetterDom hW hx)
    x.capLabels hc
  refine ⟨h1, ?_⟩
  have h2 := hg.2
  rw [h1, one_mul] at h2
  exact h2

end TopLabels

section ReaderTerms

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The two spellings of the term of an expression agree. -/
theorem record_termOf_eq {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : Record.termOf R laws e ℓ = R.termOf laws e ℓ := rfl

/-- **The reader of a letter at a slot is the term of a reader expression or of an identity**, with consistent
labels of top label one. -/
theorem exists_term_readerOfSlot (a : Fin R.letters) (i : Fin (max 1 (R.readerCount a))) :
    ∃ (q : Expr R.signature [a] [a]) (ℓ : Expr.Labels R.Perms R.readerCount q),
      R.ConsistentNode laws q ℓ ∧ R.topLabel q ℓ = 1 ∧ R.readerOfSlot laws ⟨a, i⟩ = Record.termOf R laws q ℓ := by
  unfold readerOfSlot
  by_cases hi : i.val < R.readerCount a
  · refine ⟨Expr.read a, ((1 : R.Perms), ⟨i.val, hi⟩), rfl, rfl, ?_⟩
    rw [dif_pos hi]
    rw [record_termOf_eq, termOf_read_eq laws a, if_pos rfl]
  · refine ⟨Expr.id [a], (1 : R.Perms), rfl, rfl, ?_⟩
    rw [dif_neg hi]
    rw [record_termOf_eq, termOf_id_of laws [a] 1 rfl]

variable {W : R.WireLetters} (hW : W.Laws)

/-- **The reader of an embedded letter at a slot is the image of a term**, along the equation of its letter. -/
theorem exists_term_wireReaderOfSlot (a : Fin R.letters) {b : Fin (R.adjoinWire W).letters} (hb : b = wemb a)
    (j : Fin (max 1 ((R.adjoinWire W).readerCount b))) :
    ∃ (q : Expr R.signature [a] [a]) (ℓ : Expr.Labels R.Perms R.readerCount q),
      R.ConsistentNode laws q ℓ ∧ R.topLabel q ℓ = 1 ∧
        ocast (R.adjoinWire W) (congrArg (fun y => [y]) hb) (congrArg (fun y => [y]) hb)
          ((R.adjoinWire W).readerOfSlot (adjoinWire_laws laws hW) ⟨b, j⟩) =
            adjoinWireMap W [a] [a] (Record.termOf R laws q ℓ) := by
  subst hb
  obtain ⟨q, ℓ, hc, ht, he⟩ := exists_term_readerOfSlot laws a j
  refine ⟨q, ℓ, hc, ht, ?_⟩
  rw [← he]
  exact (adjoinWire_map_readerOfSlot laws hW ⟨a, j⟩).symm

/-- **The readers of a word of pieces over embedded letters are the image of a term** of consistent labels with
top label one (the reader word of the selected pieces, downstairs). -/
theorem exists_term_readerWord (V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hW)) :
    ∀ (U : List (Fin V.pieces)) (w : List (Fin R.letters)) (h : U.map V.base = w.map wemb),
      ∃ (q : Expr R.signature w w) (ℓ : Expr.Labels R.Perms R.readerCount q),
        R.ConsistentNode laws q ℓ ∧ R.topLabel q ℓ = 1 ∧
          ocast (R.adjoinWire W) h h (readerWord (adjoinWire_laws laws hW) V.reader U) =
            adjoinWireMap W w w (Record.termOf R laws q ℓ)
  | [], [], _ => ⟨Expr.id [], (1 : R.Perms), rfl, rfl, by
      rw [record_termOf_eq, termOf_id_of laws [] 1 rfl, adjoinWire_map_oid laws hW]; rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: U, a :: w, h => by
    have hp : V.base p = wemb a := (List.cons.inj h).1
    have hU : U.map V.base = w.map wemb := (List.cons.inj h).2
    obtain ⟨q₁, ℓ₁, hc₁, ht₁, he₁⟩ := exists_term_wireReaderOfSlot laws hW a hp (V.slotOf p)
    obtain ⟨q₂, ℓ₂, hc₂, ht₂, he₂⟩ := exists_term_readerWord V U w hU
    refine ⟨Expr.tensor q₁ q₂, (R.topLabel q₁ ℓ₁ * R.topLabel q₂ ℓ₂, ℓ₁, ℓ₂), ⟨hc₁, hc₂, rfl⟩,
      by show R.topLabel q₁ ℓ₁ * R.topLabel q₂ ℓ₂ = 1; rw [ht₁, ht₂, one_mul], ?_⟩
    rw [record_termOf_eq, termOf_tensor_of laws q₁ q₂ _ ⟨hc₁, hc₂, rfl⟩, ← record_termOf_eq, ← record_termOf_eq]
    have h1 : readerWord (adjoinWire_laws laws hW) V.reader (p :: U) =
        otensor (adjoinWire_laws laws hW) (V.reader p) (readerWord (adjoinWire_laws laws hW) V.reader U) := rfl
    rw [h1, V.reader_slotOf p]
    rw [ocast_otensor (adjoinWire_laws laws hW) (congrArg (fun y => [y]) hp) (congrArg (fun y => [y]) hp) hU hU,
      he₁, he₂, adjoinWire_map_otensor laws hW]
    rfl

/-- The value at the unit of the image of a state is the renumbered value. -/
theorem atUnit_adjoinWireMap_state {w : List (Fin R.letters)} (f : R.OMap [] w) :
    atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW)) (adjoinWireMap W [] w f) =
      stR W (atUnit (R.regAlgebra laws) f) := by
  ext p q
  rfl

/-- **The square of the selected cup state of an image acts on the root by its reading** (the scalar law at the
root of `R`, carried to `R⁺ = R.adjoinWire W`): the selected cup state `Θ_U c^*` of an image is the image of the
term of a reader expression composed with the cup state of the input. -/
theorem rootScalar_wire_cap (hRS : R.RootScalarAt laws) {x : ShapedInput (R.adjoinWire W)}
    (hx : wembLetterDom W laws x) (V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hW))
    (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    (R.adjoinWire W).prod ((R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (ocomp (adjoinWire_laws laws hW) (readerWord (adjoinWire_laws laws hW) V.reader U)
          (oadj (adjoinWire_laws laws hW) (ocast (R.adjoinWire W) hU.symm rfl
            (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.caps x.capLabels))))))
        (R.adjoinWire W).root =
      (∑ i, (R.adjoinWire W).reading i * (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra
        (adjoinWire_laws laws hW)) (ocomp (adjoinWire_laws laws hW) (readerWord (adjoinWire_laws laws hW) V.reader U)
          (oadj (adjoinWire_laws laws hW) (ocast (R.adjoinWire W) hU.symm rfl
            (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.caps x.capLabels))))) i) •
        (R.adjoinWire W).root := by
  rw [← ocast_oadj (adjoinWire_laws laws hW) hU.symm rfl]
  obtain ⟨x₀, -, rfl⟩ := hx
  obtain ⟨q, ℓ, -, -, hq⟩ := exists_term_readerWord laws hW V U x₀.word hU
  have hcast : ocast (R.adjoinWire W) rfl hU (ocomp (adjoinWire_laws laws hW)
      (readerWord (adjoinWire_laws laws hW) V.reader U)
      (ocast (R.adjoinWire W) rfl hU.symm (cupOf (adjoinWire_laws laws hW) (wembInput W x₀).caps
        (wembInput W x₀).capLabels))) =
      adjoinWireMap W [] x₀.word (ocomp laws (Record.termOf R laws q ℓ) (cupOf laws x₀.caps x₀.capLabels)) := by
    rw [ocast_ocomp (adjoinWire_laws laws hW) rfl hU hU, ocast_ocast]
    have hcup : ocast (R.adjoinWire W) (rfl.trans rfl) (hU.symm.trans hU)
        (cupOf (adjoinWire_laws laws hW) (wembInput W x₀).caps (wembInput W x₀).capLabels) =
        adjoinWireMap W [] x₀.word (cupOf laws x₀.caps x₀.capLabels) := by
      show oadj (adjoinWire_laws laws hW) (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW)
        (wembExpr W x₀.caps) (wembLabels W x₀.caps x₀.capLabels)) = adjoinWireMap W [] x₀.word (oadj laws _)
      rw [adjoinWire_map_oadj laws hW, ← record_termOf_eq laws, adjoinWire_map_termOf W laws hW]
    exact (congrArg₂ (ocomp (adjoinWire_laws laws hW)) hq hcup).trans (adjoinWire_map_ocomp laws hW _ _).symm
  have hg : (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
      (ocomp (adjoinWire_laws laws hW) (readerWord (adjoinWire_laws laws hW) V.reader U)
        (ocast (R.adjoinWire W) rfl hU.symm (cupOf (adjoinWire_laws laws hW) (wembInput W x₀).caps
          (wembInput W x₀).capLabels)))) =
      R.gramValue (atUnit (R.regAlgebra laws) (ocomp laws (Record.termOf R laws q ℓ)
        (cupOf laws x₀.caps x₀.capLabels))) := by
    rw [← gramValue_stR W, ← atUnit_adjoinWireMap_state laws hW, ← hcast]
    exact (gramValue_ocast_state (adjoinWire_laws laws hW) hU _).symm
  have hRT : R.RootTermR laws (atUnit (R.regAlgebra laws) (ocomp laws (Record.termOf R laws q ℓ)
      (cupOf laws x₀.caps x₀.capLabels))) := by
    rw [atUnit_ocomp, atUnit_oadj]
    exact RootTermR.mul (RootTermR.term q ℓ) (RootTermR.adj (RootTermR.term _ _))
  have key := hRS _ hRT (isCentral_gramValue laws hRT)
  rw [← hg] at key
  exact key

/-- **The scalar of the cap density of an image at a cut is the reading of the selected Gram** (Theorem 15.20 for
`u = c(z)`, the selected cup state `Θ_U c^*`): when `α_σ z` lies under the root, `σ` the top label of the caps. -/
theorem cap_scalar_wire (hRS : R.RootScalarAt laws) {x : ShapedInput (R.adjoinWire W)} (hx : wembLetterDom W laws x)
    (V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hW)) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word)
    {z : R.Reg → L.K} (hz : (R.adjoinWire W).IsCentral z) (hzz : (R.adjoinWire W).prod z z = z)
    (hzs : (R.adjoinWire W).star z = z) :
    (R.adjoinWire W).prod ((R.adjoinWire W).slotAction ((R.adjoinWire W).topLabel x.caps x.capLabels) *ᵥ z)
        (R.adjoinWire W).root =
        (R.adjoinWire W).slotAction ((R.adjoinWire W).topLabel x.caps x.capLabels) *ᵥ z →
      Matrix.trace (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (cutCostateDensity (adjoinWire_laws laws hW) V z U (ocast (R.adjoinWire W) hU.symm rfl
          (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.caps x.capLabels)))) =
        (∑ i, (R.adjoinWire W).reading i * (R.adjoinWire W).gramValue
          (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
            (ocomp (adjoinWire_laws laws hW) (readerWord (adjoinWire_laws laws hW) V.reader U)
              (oadj (adjoinWire_laws laws hW) (ocast (R.adjoinWire W) hU.symm rfl
                (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.caps x.capLabels))))) i) *
          Matrix.trace ((R.adjoinWire W).leftMul z) := by
  intro hz0
  have hrb : ∀ a, OBimod (adjoinWire_laws laws hW) (V.reader a) := V.obimod_reader
  have hΘb := obimod_readerWord_of (adjoinWire_laws laws hW) hrb U
  obtain ⟨htw, hRT⟩ := oadj_ocast_costate_facts (adjoinWire_laws laws hW) hU.symm
    (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.caps x.capLabels)
    (twisted_cupOf (laws := adjoinWire_laws laws hW) x.caps x.capLabels)
    (by rw [atUnit_oadj]; exact RootTermR.adj (RootTermR.term _ _))
  refine trace_cutCostateDensity_eq_reading (adjoinWire_laws laws hW) V hz hzz hzs U _
    (τ := ((R.adjoinWire W).topLabel x.caps x.capLabels)⁻¹)
    (twisted_ocomp_of_leftComm hΘb.2.1 htw) (by rw [atUnit_ocomp]; exact hΘb.2.2.mul hRT.rightLin)
    (rootScalar_wire_cap (W := W) (laws := laws) (hW := hW) hRS hx V U hU) (by rw [inv_inv]; exact hz0)

/-- **The zero test of the tree state of an image**: the tree state cut by the root vanishes exactly when the reading of
its square does. -/
theorem tree_zero_wire (hRS : R.RootScalarAt laws) {x : ShapedInput (R.adjoinWire W)} (hx : wembLetterDom W laws x)
    {w : List (Fin (R.letters + 2))} (h : x.word = w) :
    atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (ocast (R.adjoinWire W) rfl h (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.tree x.treeLabels)) *
        (R.adjoinWire W).cutMat (R.adjoinWire W).root = 0 ↔
      (∑ i, (R.adjoinWire W).reading i * (R.adjoinWire W).gramValue (atUnit ((R.adjoinWire W).regAlgebra
        (adjoinWire_laws laws hW)) (ocast (R.adjoinWire W) rfl h
          (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.tree x.treeLabels))) i) = 0 := by
  obtain ⟨-, hRT, -⟩ := ocast_state_facts (adjoinWire_laws laws hW) h _
    (twisted_termOf (R := R.adjoinWire W) (laws := adjoinWire_laws laws hW) x.tree x.treeLabels)
    (RootTermR.term (laws := adjoinWire_laws laws hW) x.tree x.treeLabels)
  exact mul_cutMat_root_eq_zero_iff (adjoinWire_laws laws hW) hRT.rightLin
    (rootScalar_wire_tree (W := W) (laws := laws) (hW := hW) hRS hx h)

/-- **The zero test of the selected cup state of an image**: the selected cup state `Θ_U c^*` cut by the root vanishes
exactly when the reading of its square does. -/
theorem cap_zero_wire (hRS : R.RootScalarAt laws) {x : ShapedInput (R.adjoinWire W)} (hx : wembLetterDom W laws x)
    (V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hW)) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
        (ocomp (adjoinWire_laws laws hW) (readerWord (adjoinWire_laws laws hW) V.reader U)
          (oadj (adjoinWire_laws laws hW) (ocast (R.adjoinWire W) hU.symm rfl
            (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.caps x.capLabels)))) *
        (R.adjoinWire W).cutMat (R.adjoinWire W).root = 0 ↔
      (∑ i, (R.adjoinWire W).reading i * (R.adjoinWire W).gramValue
        (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW))
          (ocomp (adjoinWire_laws laws hW) (readerWord (adjoinWire_laws laws hW) V.reader U)
            (oadj (adjoinWire_laws laws hW) (ocast (R.adjoinWire W) hU.symm rfl
              (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.caps x.capLabels))))) i) = 0 := by
  have hrb : ∀ a, OBimod (adjoinWire_laws laws hW) (V.reader a) := V.obimod_reader
  have hΘb := obimod_readerWord_of (adjoinWire_laws laws hW) hrb U
  obtain ⟨-, hRT⟩ := oadj_ocast_costate_facts (adjoinWire_laws laws hW) hU.symm
    (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) x.caps x.capLabels)
    (twisted_cupOf (laws := adjoinWire_laws laws hW) x.caps x.capLabels)
    (by rw [atUnit_oadj]; exact RootTermR.adj (RootTermR.term _ _))
  exact mul_cutMat_root_eq_zero_iff (adjoinWire_laws laws hW)
    (by rw [atUnit_ocomp]; exact hΘb.2.2.mul hRT.rightLin)
    (rootScalar_wire_cap (W := W) (laws := laws) (hW := hW) hRS hx V U hU)

end ReaderTerms

section Route

open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

/-- **The form of one entry at every cut, read at the cut itself, with one finite list** (Theorem 15.20),
for inputs `A` of the route at the class corners and an atom `c₀` of the scalars: one finite family `vec`
of vectors such that every atom `e` of the scalars, in particular every cut `e ≤ h`, is `e = α_g e'` for
an atom `e'` below `c₀`, with shared data `S` whose block vectors are members of the family, a corner `K`
passing their readers above `e'`, a lawful reading `ρ` of `e'`, a selection `pa` of the pieces and a
program `ov` for every code of the slot permutations, all fixed before the input, such that every input
`x` of the domain that passes the gate and is read has, on the word `U` of pieces of `x.moved g⁻¹`
(lying over the word of `x`), two block lists with:
* the form of one entry at `e` (`FormAt`) of its tree density and of its cap density, cut by `e` with the
  readers twisted by `g`, in the coordinates at `e` carried by `g` from `ρ`;
* the positions of the blocks of the tree list are the clusters of the vertices of the tree, in order, and those of
  the cap list are the clusters of the caps, in reverse order (the parts of the product vector);
* the readers of the pieces of `U`, twisted by `g`, fix the tree state (the tree map lands in the string of pieces);
* when the cap term is nonzero, the caps and the tree have top label one, so that the tree map and the cap map are
  maps into the string commuting with the two actions;
* for a cut `e ≤ h` and a tree map (the tree state, or the selected cup state `u = Θ_U c^*`) of top label one, the
  scalar of its density is `reading(u^* u)`: the trace of the density is `reading(u^* u)` times the trace of `e`;
* `u` cut by the root vanishes exactly when `reading(u^* u)` does;
* the word `U` and the two block lists printed by `ov` from the token word of `x` and the codes of its
  labels. -/
def EntryRouteClassInputs.FormAtEveryCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (vec : ι → List ℕ → ℂ),
    (∀ j, ∃ (n : ℕ) (sp : Fin n → ℕ) (par : Fin n → ℕ → ZMod 2) (M : List (Fin n)),
      Spinor.Homogeneous par (fun s : WordIdx sp M => vec j (wordIdxNats s)) ∧
        ∑ s : WordIdx sp M, star (vec j (wordIdxNats s)) * vec j (wordIdxNats s) = 1 ∧
        ∀ l, (∀ s : WordIdx sp M, wordIdxNats s ≠ l) → vec j l = 0) ∧
    ∀ e : (WireCell.lifts A.C).Atom,
      ∃ (g : (I.datum.adjoinWire A.W).Perms) (e' : (WireCell.lifts A.C).Atom)
        (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
        (K : (WireCell.lifts A.C).PassingCorner S) (_hK : (I.datum.adjoinWire A.W).prod e'.1 K.c = e'.1)
        (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity e')
        (pa : (a : Fin (I.datum.adjoinWire A.W).letters) →
          Option (Fin ((I.datum.adjoinWire A.W).readerCount a)) → Fin S.pieces)
        (ov : ∀ {d : ℕ} (_code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
          Program (List ExprToken × List (Fin d)) (RawProductPair S.pieceAlphabet S.blockCount)
            (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
            (rawProductPairBits S.pieceAlphabet S.blockCount)),
        e.1 = (I.datum.adjoinWire A.W).slotAction g *ᵥ e'.1 ∧
        (I.datum.adjoinWire A.W).prod e'.1 c₀ = e'.1 ∧ ρ.Laws ∧
        ∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → wembLetterDom A.W I.laws x →
          ∃ (hU : (S.pieceWordAt pa (x.moved g⁻¹)).map S.base = x.word) (blT blC : List (Fin S.blockCount × List ℕ)),
            ((I.datum.adjoinWire A.W).termX (adjoinWire_laws I.laws A.hW) x.caps x.capLabels ≠ 0 →
              (I.datum.adjoinWire A.W).topLabel x.caps x.capLabels = 1 ∧ (I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels = 1) ∧
            FormAt S K.Ch ρ g e.1 (S.pieceWordAt pa (x.moved g⁻¹))
              (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels))) blT
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            blT.map Prod.snd = (treeVertices (I.datum.adjoinWire A.W).slotAct (x.moved g⁻¹).tree
              (x.moved g⁻¹).treeLabels).map TreeVertex.positions ∧
            ocomp (adjoinWire_laws I.laws A.hW)
                (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)) =
              ocast (I.datum.adjoinWire A.W) rfl hU.symm
                (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels) ∧
            ((I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels = 1 → (I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
              Matrix.trace (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                (cutStateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                    (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)))) =
                (∑ i, (I.datum.adjoinWire A.W).reading i * (I.datum.adjoinWire A.W).gramValue
                  (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                    (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                      (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels))) i) *
                  Matrix.trace ((I.datum.adjoinWire A.W).leftMul e.1)) ∧
            ((atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                    (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels))) * (I.datum.adjoinWire A.W).cutMat (I.datum.adjoinWire A.W).root = 0 ↔
              (∑ i, (I.datum.adjoinWire A.W).reading i * (I.datum.adjoinWire A.W).gramValue (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocast (I.datum.adjoinWire A.W) rfl hU.symm
                    (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels))) i) = 0) ∧
            FormAt S K.Ch ρ g e.1 (S.pieceWordAt pa (x.moved g⁻¹))
              (cutCostateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
                (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                  (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))) blC
              (fun k => ∃ j, vec j = S.blockCoeff k) ∧
            (blC.map Prod.snd).reverse = (capVertices (x.moved g⁻¹).caps (x.moved g⁻¹).capLabels
              (List.range x.word.length)).reverse.map CapVertex.positions ∧
            ((I.datum.adjoinWire A.W).topLabel x.caps x.capLabels = 1 → (I.datum.adjoinWire A.W).prod e.1 (I.datum.adjoinWire A.W).root = e.1 →
              Matrix.trace (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                (cutCostateDensity (adjoinWire_laws I.laws A.hW) (S.slotTwist g) e.1 (S.pieceWordAt pa (x.moved g⁻¹))
                  (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                    (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels)))) =
                (∑ i, (I.datum.adjoinWire A.W).reading i * (I.datum.adjoinWire A.W).gramValue
                  (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                    (ocomp (adjoinWire_laws I.laws A.hW)
                      (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                      (oadj (adjoinWire_laws I.laws A.hW) (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                        (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))))) i) *
                  Matrix.trace ((I.datum.adjoinWire A.W).leftMul e.1)) ∧
            ((atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocomp (adjoinWire_laws I.laws A.hW)
                    (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                    (oadj (adjoinWire_laws I.laws A.hW) (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                      (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))))) * (I.datum.adjoinWire A.W).cutMat (I.datum.adjoinWire A.W).root = 0 ↔
              (∑ i, (I.datum.adjoinWire A.W).reading i * (I.datum.adjoinWire A.W).gramValue (atUnit ((I.datum.adjoinWire A.W).regAlgebra (adjoinWire_laws I.laws A.hW))
                  (ocomp (adjoinWire_laws I.laws A.hW)
                    (readerWord (adjoinWire_laws I.laws A.hW) (S.slotTwist g).reader (S.pieceWordAt pa (x.moved g⁻¹)))
                    (oadj (adjoinWire_laws I.laws A.hW) (ocast (I.datum.adjoinWire A.W) hU.symm rfl
                      (Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels))))) i) = 0) ∧
            ∀ {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d),
              (∀ a, (I.datum.adjoinWire A.W).readerCount a ≤ d) →
              ∀ z : Fin (Expr.arity x.expr) → Fin d, Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
                (ov code).run (x.expr.tokens, List.ofFn z) = (S.pieceWordAt pa (x.moved g⁻¹), (blT, blC))

/-- **The form of one entry at every cut, read at the cut itself, with one finite list** (Theorem 15.20):
`EntryRouteClassInputs.FormAtEveryCut` holds at every atom `c₀` of the scalars passing the embedded
letters read as one, when the datum with the wire adjoined has the snake identities. -/
theorem EntryRouteClassInputs.entryForm_atEveryCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) (hs : (I.datum.adjoinWire A.W).Snake)
    (hb : (I.datum.adjoinWire A.W).StandardBends) (hRS : I.datum.RootScalarAt I.laws) :
    EntryRouteClassInputs.FormAtEveryCut A c₀ := by
  classical
  have hWl := WireCell.lifts_laws A.hC
  have h := fun e => EntryRouteClassInputs.exists_slot_cut A hc₀ hζ e
  choose g e' he'c he'r hee using h
  let K := fun e => EntryRouteClassInputs.cellAtReads A hc₀ hζ (e' e) (he'c e) (he'r e)
  have : Finite (WireCell.lifts A.C).Atom := (WireCell.lifts A.C).finite_atom
  refine ⟨Σ e : (WireCell.lifts A.C).Atom, Fin (K e).T.count, inferInstance,
    fun j => (K j.1).T.coeff j.2, fun j => ?_, fun e => ?_⟩
  · obtain ⟨e, b⟩ := j
    have H := op_normProj hWl ((K e).hρT _ ((K e).T.member_mem b)) ((K e).T.state_normProj b)
    refine ⟨(K e).S.pieces, (K e).S.spin, (K e).S.parity, (K e).T.sites b, ?_, ?_, (K e).T.coeff_off b⟩
    · have hcol : (fun s : WordIdx (K e).S.spin ((K e).T.sites b) => (K e).T.coeff b (wordIdxNats s)) =
          (WireCell.lifts A.C).storedCol (K e).K.Ch ((K e).ρT ((K e).T.member b)) ((K e).T.sites b)
            ((K e).T.state b) := funext ((K e).T.coeff_eq b)
      show Spinor.Homogeneous (K e).S.parity
        (fun s : WordIdx (K e).S.spin ((K e).T.sites b) => (K e).T.coeff b (wordIdxNats s))
      rw [hcol]; exact H.2.1
    · show ∑ s : WordIdx (K e).S.spin ((K e).T.sites b),
        star ((K e).T.coeff b (wordIdxNats s)) * (K e).T.coeff b (wordIdxNats s) = 1
      simp only [(K e).T.coeff_eq b]; exact H.2.2
  let Aden := (K e).hden (e' e) (K e).hK
  refine ⟨g e, e' e, (K e).S, (K e).K, (K e).hK, (K e).ρT (e' e), Aden.pa,
    fun code => (Aden.ov code).comp (movedLabelsProgram code (g e)⁻¹), hee e, he'c e,
    (K e).hρT _ ((K e).hFb _ (K e).hK), fun x hg hr hd => ?_⟩
  have hgm := (ShapedInput.gate_moved (g e)⁻¹ x).2 hg
  have hrm := (ShapedInput.isRead_moved (g e)⁻¹ x).2 hr
  have hdm := (wembLetterDom_moved I.laws (g e)⁻¹ x).2 hd
  have hU := Aden.hbase _ hdm
  have hρe := (K e).hρT _ ((K e).hFb _ (K e).hK)
  have hpT : ((K e).S.blocksIdx Aden.Jt ((K e).S.pieceWordAt Aden.pa (x.moved (g e)⁻¹)) (x.moved (g e)⁻¹).tree
      (x.moved (g e)⁻¹).treeLabels).map Prod.snd = (treeVertices (I.datum.adjoinWire A.W).slotAct (x.moved (g e)⁻¹).tree
        (x.moved (g e)⁻¹).treeLabels).map TreeVertex.positions := by
    apply List.ext_getElem (by simp [VerShared.blocksIdx, treeBlockListP])
    intro i h1 h2
    simp [VerShared.blocksIdx, treeBlockListP]
  have hpC : (((K e).S.capBlocksIdx Aden.Jc ((K e).S.pieceWordAt Aden.pa (x.moved (g e)⁻¹)) (x.moved (g e)⁻¹).caps
      (x.moved (g e)⁻¹).capLabels).map Prod.snd).reverse = (capVertices (x.moved (g e)⁻¹).caps
        (x.moved (g e)⁻¹).capLabels (List.range x.word.length)).reverse.map CapVertex.positions := by
    rw [List.map_reverse, ← capVerticesTw_fst (x.moved (g e)⁻¹).isCaps (x.moved (g e)⁻¹).capLabels _
      (List.replicate (x.moved (g e)⁻¹).word.length 1), List.reverse_inj]
    apply List.ext_getElem (by simp [VerShared.capBlocksIdx, capBlockListTwP])
    intro i h1 h2
    simp [VerShared.capBlocksIdx, capBlockListTwP]
  have hprojT := readerWord_termOf_slotTwist (K e).S (g e) x _ hU
    (VerShared.readerWord_termOf_readAll_on (K e).S Aden.pa Aden.pa_slot Aden.hbase _ hdm hgm hrm)
  refine ⟨hU, (K e).S.blocksIdx Aden.Jt ((K e).S.pieceWordAt Aden.pa (x.moved (g e)⁻¹)) (x.moved (g e)⁻¹).tree
      (x.moved (g e)⁻¹).treeLabels,
    (K e).S.capBlocksIdx Aden.Jc ((K e).S.pieceWordAt Aden.pa (x.moved (g e)⁻¹)) (x.moved (g e)⁻¹).caps
      (x.moved (g e)⁻¹).capLabels, topLabels_eq_one_of_caps_ne_zero I.laws A.hW hd hg, ?_, hpT, hprojT, ?_, ?_, ?_,
      hpC, ?_, ?_, fun code hr' z hz => ?_⟩
  · obtain ⟨c, hbl, y, hy, -, hact, hω⟩ := Aden.hT _ hdm hgm hrm
    rw [hee e, cutStateDensity_moved _ (g e) (e' e).2.1.1 x _ hU]
    refine formAt_of_act hWl (K e).K hs hb _ hρe (g e) _ _ hbl c hy hω hact (fun ht => by
      rw [PhaseComp.stateDensity_eq_cut]; unfold cutStateDensity
      erw [PassingCorner.pieceProj_eq_zero_of_readers (K e).K (K e).hK _ ht]; exact ocomp_zero_left _)
      (by have h := built_treeVertices (act := (I.datum.adjoinWire A.W).slotAct)
            (x.moved (g e)⁻¹).isTree (x.moved (g e)⁻¹).treeLabels
          have hl : ((K e).S.pieceWordAt Aden.pa (x.moved (g e)⁻¹)).length = (x.moved (g e)⁻¹).word.length := by
            rw [← List.length_map (K e).S.base, hU]
          rw [hl]; exact h) (Or.inl ?_)
      fun hM kp hkp => (unitBlock_of_atBlock hWl (K e).T (K e).hρT (Aden.hBT _ hdm hgm hrm hM kp hkp)).imp_right
        fun h => ⟨⟨⟨e, h.1.choose⟩, h.1.choose_spec.2.symm⟩, h.2⟩
    exact hpT
  · intro htop he
    have hz0 : (I.datum.adjoinWire A.W).prod ((I.datum.adjoinWire A.W).slotAction
        ((I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels)⁻¹ *ᵥ e.1) (I.datum.adjoinWire A.W).root =
        (I.datum.adjoinWire A.W).slotAction ((I.datum.adjoinWire A.W).topLabel x.tree x.treeLabels)⁻¹ *ᵥ e.1 := by
      rw [htop, inv_one, (adjoinWire_laws I.laws A.hW).slotAction_one, Matrix.one_mulVec]
      exact he
    obtain ⟨htw, hRT, -⟩ := ocast_state_facts (adjoinWire_laws I.laws A.hW) hU.symm _
      (twisted_termOf (R := I.datum.adjoinWire A.W) (laws := adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)
      (RootTermR.term (laws := adjoinWire_laws I.laws A.hW) x.tree x.treeLabels)
    exact trace_cutStateDensity_eq_reading (adjoinWire_laws I.laws A.hW) ((K e).S.slotTwist (g e)) e.2.1.1
      e.2.2.2.1 e.2.2.1 _ _ (readerWord_termOf_slotTwist (K e).S (g e) x _ hU
        (VerShared.readerWord_termOf_readAll_on (K e).S Aden.pa Aden.pa_slot Aden.hbase _ hdm hgm hrm))
      htw hRT (rootScalar_wire_tree (W := A.W) (laws := I.laws) (hW := A.hW) hRS hd hU.symm) hz0
  · exact tree_zero_wire (W := A.W) (laws := I.laws) (hW := A.hW) hRS hd hU.symm
  · obtain ⟨c, hbl, y, hy, -, hact, hω⟩ := Aden.hC _ hdm hgm hrm
    rw [hee e, cutCostateDensity_moved _ (g e) (e' e).2.1.1 x _ hU]
    refine formAt_of_act hWl (K e).K hs hb _ hρe (g e) _ _ hbl c hy hω hact (fun ht => by
      rw [PhaseComp.costateDensity_eq_cut]; unfold cutCostateDensity
      erw [PassingCorner.pieceProj_eq_zero_of_readers (K e).K (K e).hK _ ht]; exact ocomp_zero_left _)
      (by have h := built_capVertices (x.moved (g e)⁻¹).isCaps (x.moved (g e)⁻¹).capLabels
          have hl : ((K e).S.pieceWordAt Aden.pa (x.moved (g e)⁻¹)).length = (x.moved (g e)⁻¹).word.length := by
            rw [← List.length_map (K e).S.base, hU]
          rw [hl]; exact h) (Or.inr ?_)
      fun hM kp hkp => (unitBlock_of_atBlock hWl (K e).T (K e).hρT (Aden.hBC _ hdm hgm hrm hM kp hkp)).imp_right
        fun h => ⟨⟨⟨e, h.1.choose⟩, h.1.choose_spec.2.symm⟩, h.2⟩
    exact hpC
  · intro htop he
    refine cap_scalar_wire (W := A.W) (laws := I.laws) (hW := A.hW) hRS hd ((K e).S.slotTwist (g e)) _ hU
      e.2.1.1 e.2.2.2.1 e.2.2.1 ?_
    rw [htop, (adjoinWire_laws I.laws A.hW).slotAction_one, Matrix.one_mulVec]
    exact he
  · exact cap_zero_wire (W := A.W) (laws := I.laws) (hW := A.hW) hRS hd ((K e).S.slotTwist (g e)) _ hU
  · obtain ⟨z', hrun, hz'⟩ := movedLabelsProgram_input code hr' (g e)⁻¹ x z hz
    rw [Program.comp_run, hrun, Aden.hov code hr' _ hdm hgm z' hz']
    show ((K e).S.pieceWordAt Aden.pa (x.moved (g e)⁻¹),
      (treeBlockListP _ (fun n _ => Aden.Jx (x.moved (g e)⁻¹) n) _ _,
        capBlockListTwP (fun n _ => Aden.Jcx (x.moved (g e)⁻¹) n) _ _)) = _
    rw [Aden.hJx _ hdm hgm hrm, Aden.hJcx _ hdm hgm hrm]

/-- **Theorem 15.20 at every cut, read at the cut itself**: at every record frame of the codes of the
verification component, the fused record inputs `I` have inputs `A` of the route at the class corners
and an atom `c₀` of the scalars passing the embedded letters read as one, and at every such atom the form
of one entry holds at every cut, read at the cut in the coordinates carried there by a slot move, with one
finite list and the printed block lists (`EntryRouteClassInputs.FormAtEveryCut`). -/
theorem entryForm_atEveryCut {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (N : FrobNewCodes S) (Np : N.Placement) (hN : RNatCodes cell Np)
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (SymPlGH.Even.Record.pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders) {q' : ℕ}
    (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
    (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q')
    (hF : RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
      (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF) :
    let I := X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws
    ∃ A : EntryRouteClassInputs I hF.atoms,
      (∃ c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K,
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ ∧
          ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1) ∧
      ∀ (c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K),
        ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀ →
        ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1 → EntryRouteClassInputs.FormAtEveryCut A c₀ := by
  intro I
  obtain ⟨hsn, hbe, ⟨A⟩⟩ := nonempty_entryRouteClassInputs_atFrames C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨A, exists_scalarLetterAtom_reads (W := WireCell.lifts A.C) (WireCell.lifts_laws A.hC) (Set.range wemb),
    fun c₀ hc₀ hζ => EntryRouteClassInputs.entryForm_atEveryCut A hc₀ hζ (adjoinWire_snake hsn A.hW)
      (adjoinWire_standardBends hbe A.hW) hF.rootScalar⟩

end Route

end SymPlGH.Paper.EntryForm

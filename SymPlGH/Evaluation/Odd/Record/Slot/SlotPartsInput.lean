module

public import SymPlGH.Evaluation.Odd.Record.LetterFields
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.DensitySlotMove
public import SymPlGH.Evaluation.Odd.Record.FreshTables
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

/-!
# The verification input of the slot pieces (Lemma 15.17 and Theorem 15.20)

See Lemmas 13.27 and 15.17 and Theorem 15.20.

The verification input over a record datum from its parts (`VerificationInput.ofSlotParts`): the slot pieces of the
datum with their readers (`RecordDatum.slotPieces`, `slotPieceReader`), the neutral projections and the passages of
the letter fields (`RecordDatum.LetterFields`, with the passage laws and the naturality of the compressed structure
maps), spins and parities given per letter, the available supports, and the tree and cap states with their laws. It
carries the fresh tables with zero coordinates and zero states, the same at every available support, and zero scalars;
the tables are replaced by `withFreshTables` and `withParityKeys`.
Its readers are slot covariant (`readerSlotCovariant_ofSlotParts`): on maps extended from their value at the unit the
slot move by `g` is the slot twist (`otwist_eq_moveRef`), which carries the reader at the copy `i` to the reader at the
copy `g_s(i)` (`oreader_slotMove`), and the readers of the pieces of a verification input are slot covariant
(`VerificationInput.reader_pieceTw_heq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **On a left-linear map the slot twist is the slot move** (Lemma 13.27): both are `α_g` on the reference of the
output and `α_g⁻¹` on that of the input, the map being the extension of its value at the unit. -/
theorem otwist_eq_moveRef (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f) :
    otwist laws g f = R.moveRef g f := by
  conv_rhs => rw [R.eq_leftExtend_atUnit laws hf]
  rw [moveRef_leftExtend]
  rfl

/-- **The slot move by `g` carries the reader at the copy `i` to the reader at the copy `g_s(i)`** (Lemma 13.27). -/
theorem oreader_slotMove (g : R.Perms) (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.moveRef g (oreader laws a i) = oreader laws a (R.readerAct g a i) := by
  rw [← otwist_eq_moveRef laws g (show R.LeftLinear (oreader laws a i) from R.leftLinear_leftExtend laws _)]
  exact otwist_oreader laws g a i

/-- A slot move does not see the casts of the words. -/
theorem moveRef_ocast_heq (x : R.Perms) {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (f : R.OMap u v) : HEq (R.moveRef x (ocast R hu hv f)) (R.moveRef x f) := by
  subst hu hv
  rfl

/-- The zero map is compressed by any projections. -/
theorem compressed_zero_of {p : ℕ} {base : Fin p → Fin R.letters} (Q : R.LetterProjections base)
    {U V : List (Fin p)} : R.Compressed laws Q (0 : R.OMap (R.jflat base U) (R.jflat base V)) := by
  unfold Compressed compress
  rw [show ocomp laws (0 : R.OMap (R.jflat base U) (R.jflat base V)) (projWord laws Q U) = 0
    from LinearMap.map_zero₂ (ocompL laws) _]
  exact (ocompL laws _).map_zero

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The verification input of the slot pieces** (Lemma 15.17 and Theorem 15.20): the slot pieces with their
readers, the letter fields `LF`, the spins and parities of the letters, the available supports `avail` (finitely
many, moved among themselves by the slot permutations), and the tree and cap states with their laws; the fresh tables
with zero coordinates and states, zero scalars, and the block indices `treeIdx`, `capIdx` of the vertices and caps. -/
def ofSlotParts (LF : LetterFields laws (R.slotPieceReader laws)) (spinL : Fin R.letters → ℕ)
    (spinL_pos : ∀ a, 0 < spinL a) (parityL : Fin R.letters → ℕ → ZMod 2) (avail : Set (R.Reg → L.K))
    (avail_central : ∀ z ∈ avail, R.IsCentral z ∧ R.prod z z = z ∧ R.star z = z)
    (avail_ne_zero : ∀ z ∈ avail, z ≠ 0) (avail_finite : avail.Finite)
    (avail_slot : ∀ (g : R.Perms), ∀ z ∈ avail, R.slotAction g *ᵥ z ∈ avail) (root_star : R.star R.root = R.root)
    (treeVal : ∀ (U : List (Fin R.slotPieces)) (t : Expr R.signature [] (U.map R.slotPieceBase)),
      Expr.Labels R.Perms R.readerCount t → R.OMap [] (R.jflat R.slotPieceBase U))
    (capVal : ∀ (U : List (Fin R.slotPieces)) (c : Expr R.signature (U.map R.slotPieceBase) []),
      Expr.Labels R.Perms R.readerCount c → R.OMap [] (R.jflat R.slotPieceBase U))
    (tree_bimod : ∀ U t ℓ, R.OBimod laws (treeVal U t ℓ)) (cap_bimod : ∀ U c ℓ, R.OBimod laws (capVal U c ℓ))
    (tree_compressed : ∀ U t ℓ, R.Compressed laws LF.proj (U := []) (treeVal U t ℓ))
    (cap_compressed : ∀ U c ℓ, R.Compressed laws LF.proj (U := []) (capVal U c ℓ))
    (treeIdx : avail → List (Fin R.slotPieces) → ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount t → ℕ → Fin (Fintype.card (FreshKeyBlock R R.slotPieces)))
    (capIdx : avail → List (Fin R.slotPieces) → ∀ {w : List (Fin R.letters)} (c : Expr R.signature w []),
      Expr.Labels R.Perms R.readerCount c → ℕ → Fin (Fintype.card (FreshKeyBlock R R.slotPieces))) :
    VerificationInput R laws where
  pieces := R.slotPieces
  base := R.slotPieceBase
  spin p := spinL (R.slotPieceBase p)
  spin_pos _ := spinL_pos _
  parity p := parityL (R.slotPieceBase p)
  base_onto := R.slotPieceBase_onto
  pieceAt := R.slotPieceAt
  base_pieceAt := R.slotPieceBase_pieceAt
  pieceAt_bijective := R.slotPieceAt_bijective
  proj := LF.proj
  proj_bimod := LF.proj_bimod
  proj_idem := LF.proj_idem
  proj_adj := LF.proj_adj
  proj_mul := LF.proj_mul
  proj_copair := LF.proj_copair
  reader := R.slotPieceReader laws
  reader_left := R.leftLinear_slotPieceReader laws
  reader_pieceAt := R.slotPieceReader_pieceAt laws
  proj_unit := LF.proj_unit
  avail := avail
  avail_central := avail_central
  avail_ne_zero := avail_ne_zero
  avail_finite := avail_finite
  avail_slot := avail_slot
  pass := LF.pass
  pass_bimod := LF.passage.bimod
  pass_proj := LF.passage.proj
  pass_unitary_left := LF.passage.unitary_left
  pass_unitary_right := LF.passage.unitary_right
  pass_cup := LF.passage.cup
  pass_projSlot := LF.pass_projSlot
  root_star := root_star
  blockCount := Fintype.card (FreshKeyBlock R R.slotPieces)
  blockSites b := freshSites ((freshEquiv R R.slotPieces).symm b)
  blockCoeff _ _ := 0
  blockTree k lab _ o := freshBlockTree k lab o
  blockCap k lab _ o := freshBlockCap k lab o
  treeIdx := treeIdx
  capIdx := capIdx
  freshVal _ := 0
  fresh_sites z q := freshTables_sites z q
  treeVal := treeVal
  treeScalar _ _ _ _ := 0
  capVal := capVal
  capScalar _ _ _ _ := 0
  fresh_bimod _ := obimod_zero
  tree_bimod := tree_bimod
  cap_bimod := cap_bimod
  fresh_compressed _ := compressed_zero_of laws LF.proj
  tree_compressed := tree_compressed
  cap_compressed := cap_compressed
  natural_mul := LF.passage.natural_mul
  natural_unit := LF.passage.natural_unit
  natural_symm := LF.passage.natural_symm

section Readers

variable (LF : LetterFields laws (R.slotPieceReader laws)) (spinL : Fin R.letters → ℕ)
  (spinL_pos : ∀ a, 0 < spinL a) (parityL : Fin R.letters → ℕ → ZMod 2) (avail : Set (R.Reg → L.K))
  (avail_central : ∀ z ∈ avail, R.IsCentral z ∧ R.prod z z = z ∧ R.star z = z)
  (avail_ne_zero : ∀ z ∈ avail, z ≠ 0) (avail_finite : avail.Finite)
  (avail_slot : ∀ (g : R.Perms), ∀ z ∈ avail, R.slotAction g *ᵥ z ∈ avail) (root_star : R.star R.root = R.root)
  (treeVal : ∀ (U : List (Fin R.slotPieces)) (t : Expr R.signature [] (U.map R.slotPieceBase)),
    Expr.Labels R.Perms R.readerCount t → R.OMap [] (R.jflat R.slotPieceBase U))
  (capVal : ∀ (U : List (Fin R.slotPieces)) (c : Expr R.signature (U.map R.slotPieceBase) []),
    Expr.Labels R.Perms R.readerCount c → R.OMap [] (R.jflat R.slotPieceBase U))
  (tree_bimod : ∀ U t ℓ, R.OBimod laws (treeVal U t ℓ)) (cap_bimod : ∀ U c ℓ, R.OBimod laws (capVal U c ℓ))
  (tree_compressed : ∀ U t ℓ, R.Compressed laws LF.proj (U := []) (treeVal U t ℓ))
  (cap_compressed : ∀ U c ℓ, R.Compressed laws LF.proj (U := []) (capVal U c ℓ))
  (treeIdx : avail → List (Fin R.slotPieces) → ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w),
      Expr.Labels R.Perms R.readerCount t → ℕ → Fin (Fintype.card (FreshKeyBlock R R.slotPieces)))
  (capIdx : avail → List (Fin R.slotPieces) → ∀ {w : List (Fin R.letters)} (c : Expr R.signature w []),
      Expr.Labels R.Perms R.readerCount c → ℕ → Fin (Fintype.card (FreshKeyBlock R R.slotPieces)))

/-- **The readers of the slot pieces are slot covariant** (Lemma 13.27): the reader at the piece moved by `g` is
the slot move by `g` of the reader at the piece. The readers of the pieces of a verification input are slot covariant
(`VerificationInput.reader_pieceTw_heq`), and on the left-linear readers the slot move is the slot twist. -/
theorem readerSlotCovariant_ofSlotParts :
    (ofSlotParts laws LF spinL spinL_pos parityL avail avail_central avail_ne_zero avail_finite avail_slot root_star
      treeVal capVal tree_bimod cap_bimod tree_compressed cap_compressed treeIdx capIdx).ReaderSlotCovariant laws := by
  set I := ofSlotParts laws LF spinL spinL_pos parityL avail avail_central avail_ne_zero avail_finite avail_slot
    root_star treeVal capVal tree_bimod cap_bimod tree_compressed cap_compressed treeIdx capIdx with hI
  intro g a
  refine eq_of_heq (HEq.trans ?_ (heq_ocast _ _ _).symm)
  rw [← otwist_eq_moveRef laws g (I.reader_left a)]
  exact I.reader_pieceTw_heq g a

end Readers

end VerificationInput

end SymPlGH.Evaluation.Odd.Record

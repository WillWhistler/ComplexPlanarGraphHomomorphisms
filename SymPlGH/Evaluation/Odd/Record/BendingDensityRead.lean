module

public import SymPlGH.Evaluation.Odd.Record.BendingDensityVertex
public import SymPlGH.Evaluation.Odd.Record.TermRules
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceReaders
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceUnit
public import SymPlGH.Evaluation.Odd.Record.PhysicalTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStates
public import SymPlGH.Evaluation.Odd.Record.VerificationLinear
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax

/-!
# A reader keeps the block density statement

See Lemma 15.17 and Theorem 15.20.

A reader `Θ_i` on the letter at position `|l|` of a tree state `s` gives the tree state
`t = s ∘ (1_l ⊗ Θ_i ⊗ 1_r)`. Its term is zero or the opened reader at that position composed
with the term of `s` (`termOf_readExpr`). Read on a word of pieces `U`, the piece of `U` at that
position is the reader point `i'` of the letter, and the projection onto the pieces absorbs the
reader when `i' = i` and is killed by it otherwise (`pieceProj_readOp`, `readOp_pieceProj`). So the
compressed density of `t` is that of `s` or zero, while its vertices, keys and positions are
those of `s` (a reader records a slot, which the keys do not read). The block density statement
passes from `s` to `t` with the same diagram, the scalar kept or replaced by zero
(`readStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The opened reader `1_l ⊗ Θ_i ⊗ 1_r` at the position `|l|` of the word `l a r`. -/
def readOp (l : List (Fin R.letters)) (a : Fin R.letters) (r : List (Fin R.letters))
    (i : Fin (R.readerCount a)) : R.OMap (l ++ [a] ++ r) (l ++ [a] ++ r) :=
  otensor laws (otensor laws (oid laws l) (oreader laws a i)) (oid laws r)

/-- The value at the unit of the identity of a word is `1`. -/
theorem atUnit_oid (u : List (Fin R.letters)) : atUnit (R.regAlgebra laws) (oid laws u) = 1 := by
  rw [oid_eq_leftExtend, atUnit_leftExtend]

/-- The value at the unit of the reader map of a letter is the word reader. -/
theorem atUnit_oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    atUnit (R.regAlgebra laws) (oreader laws a i) = R.wordReader a i := by
  rw [oreader, atUnit_leftExtend]

/-- **The value at the unit of the term of a reader expression** `1_l ⊗ Θ_i ⊗ 1_r` is zero or that
of the opened reader at `|l|`. -/
theorem termX_readExpr {l r : List (Fin R.letters)} {a : Fin R.letters}
    (ℓB : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r) :
        Expr R.signature (l ++ [a] ++ r) (l ++ [a] ++ r))) :
    R.termX laws (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓB = 0 ∨
      R.termX laws (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓB =
        atUnit (R.regAlgebra laws) (readOp laws l a r ℓB.2.1.2.2.2) := by
  rw [R.atUnit_term_tensor laws, R.atUnit_term_tensor laws, R.atUnit_term_id laws,
    R.atUnit_term_id laws, R.atUnit_term_read laws]
  simp only [readOp, atUnit_otensor laws, R.tensorConj_eq_loop laws, atUnit_oid laws,
    atUnit_oreader laws]
  split_ifs <;> simp [R.extendRight_zero, R.loopMap_zero]

/-- **The term of a tree state followed by a reader** is zero or the opened reader at its position
composed with the term of the state. -/
theorem termOf_readExpr {l r : List (Fin R.letters)} {a : Fin R.letters}
    (s : Expr R.signature [] (l ++ [a] ++ r))
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) :
    Record.termOf R laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ = 0 ∨
      Record.termOf R laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ =
        ocomp laws (readOp laws l a r ℓ.2.2.2.1.2.2.2) (Record.termOf R laws s ℓ.2.1) := by
  have e := R.eq_leftExtend_atUnit laws (R.term_leftLinear laws
    (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ)
  have es := R.eq_leftExtend_atUnit laws (R.term_leftLinear laws s ℓ.2.1)
  have eB := R.eq_leftExtend_atUnit laws (leftLinear_otensor laws
    (otensor laws (oid laws l) (oreader laws a ℓ.2.2.2.1.2.2.2)) (oid laws r))
  have hc := R.atUnit_term_comp laws s _ ℓ
  unfold Record.termOf
  rw [e]
  change leftExtend _ (R.termX laws _ ℓ) = 0 ∨ leftExtend _ (R.termX laws _ ℓ) = _
  rw [hc]
  rcases termX_readExpr laws ℓ.2.2 with h0 | h1
  · left
    rw [h0]
    simp [leftExtend_zero laws]
  · split_ifs
    · right
      rw [h1, readOp, ocomp, eB, es, compNode_leftExtend_leftExtend, atUnit_leftExtend]
    · left
      exact leftExtend_zero laws

/-- The reader maps are bimodule maps. -/
theorem obimod_oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.OBimod laws (oreader laws a i) := by
  refine ⟨R.leftLinear_leftExtend laws _, leftComm_oreader laws a i, ?_⟩
  unfold OLin
  rw [atUnit_oreader laws]
  exact R.reader_rightLin laws a i

/-- The reader maps are self-adjoint. -/
theorem oadj_oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    oadj laws (oreader laws a i) = oreader laws a i := by
  rw [oadj, atUnit_oreader laws, oreader, wordReader, R.adj_submatrix, laws.reader_herm]

/-- The reader of a letter placed between two words is a bimodule map. -/
theorem obimod_readOp (l : List (Fin R.letters)) (a : Fin R.letters) (r : List (Fin R.letters))
    (i : Fin (R.readerCount a)) : R.OBimod laws (readOp laws l a r i) :=
  obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_oreader laws a i)) (obimod_oid laws _)

/-- **The opened reader at a position is self-adjoint.** -/
theorem oadj_readOp (l : List (Fin R.letters)) (a : Fin R.letters) (r : List (Fin R.letters))
    (i : Fin (R.readerCount a)) : oadj laws (readOp laws l a r i) = readOp laws l a r i := by
  unfold readOp
  rw [oadj_otensor laws _ _ (obimod_otensor (obimod_oid laws _) (obimod_oreader laws a i)).2.2
      (obimod_oid laws _).2.1,
    oadj_otensor laws _ _ (obimod_oid laws _).2.2 (obimod_oreader laws a i).2.1,
    oadj_oid, oadj_oid, oadj_oreader]

/-- The tensor product with the zero map on the right is zero. -/
theorem otensor_zero_right {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) :
    otensor laws f (0 : R.OMap u' v') = 0 := by
  have h0 : atUnit (R.regAlgebra laws) (0 : R.OMap u' v') = 0 := by
    ext p q
    simp [atUnit]
  rw [otensor, tensorNode, R.tensorConj_eq_loop laws, h0, R.loopMap_zero, Matrix.mul_zero,
    leftExtend_zero laws]
  ext p q
  simp

/-- The compressed density of a state on a word, for a projection `P` of the word and the cut `z`. -/
def densOn (z : R.Reg → L.K) {w : List (Fin R.letters)} (P : R.OMap w w) (X : R.OMap [] w) :
    R.OMap w w :=
  ocomp laws P (ocomp laws (ocut R z (ocomp laws X (oadj laws X))) P)

/-- The cut by a central element of a state conjugated by a bimodule map. -/
theorem ocut_conj_eq {z : R.Reg → L.K} (hz : R.IsCentral z) {w : List (Fin R.letters)}
    (Θ : R.OMap w w) (X : R.OMap [] w) (hΘ : R.OBimod laws Θ) :
    ocut R z (ocomp laws (ocomp laws Θ X) (ocomp laws (oadj laws X) Θ)) =
      ocomp laws Θ (ocomp laws (ocut R z (ocomp laws X (oadj laws X))) Θ) := by
  have a1 : ocomp laws (ocomp laws Θ X) (ocomp laws (oadj laws X) Θ) =
      ocomp laws Θ (ocomp laws (ocomp laws X (oadj laws X)) Θ) := by
    simp only [ocomp_assoc]
  rw [a1, ← ocomp_ocut_right laws hz Θ _ hΘ.1 hΘ.2.1, ocut_ocomp]

/-- **A self-adjoint bimodule map absorbed by the projection on both sides leaves the density
unchanged.** -/
theorem densOn_ocomp_of_absorb {z : R.Reg → L.K} (hz : R.IsCentral z) {w : List (Fin R.letters)}
    (P Θ : R.OMap w w) (X : R.OMap [] w) (hΘ : R.OBimod laws Θ) (hΘa : oadj laws Θ = Θ)
    (h1 : ocomp laws P Θ = P) (h2 : ocomp laws Θ P = P) :
    densOn laws z P (ocomp laws Θ X) = densOn laws z P X := by
  unfold densOn
  rw [oadj_ocomp, hΘa]
  rw [ocut_conj_eq laws hz Θ X hΘ]
  simp only [ocomp_assoc]
  rw [h1, ← ocomp_assoc laws _ Θ P, h2]

/-- **A bimodule map killed by the projection kills the density.** -/
theorem densOn_ocomp_of_kill {z : R.Reg → L.K} (hz : R.IsCentral z) {w : List (Fin R.letters)}
    (P Θ : R.OMap w w) (X : R.OMap [] w) (hΘ : R.OBimod laws Θ) (hΘa : oadj laws Θ = Θ)
    (h1 : ocomp laws P Θ = 0) :
    densOn laws z P (ocomp laws Θ X) = 0 := by
  unfold densOn
  rw [oadj_ocomp, hΘa, ocut_conj_eq laws hz Θ X hΘ]
  simp only [ocomp_assoc]
  rw [h1]
  simp only [ocomp_zero_left]

/-- The reader maps of a letter are orthogonal idempotents: the composite of the `i`-th and `j`-th is the `i`-th if `i
= j` and zero otherwise. -/
theorem oreader_mul (a : Fin R.letters) (i j : Fin (R.readerCount a)) :
    ocomp laws (oreader laws a i) (oreader laws a j) = if i = j then oreader laws a i else 0 := by
  rw [oreader, oreader, ocomp, compNode_leftExtend_leftExtend, wordReader_mul laws]
  split_ifs
  · rfl
  · exact leftExtend_zero laws

/-- The density of the zero state is zero. -/
theorem densOn_zero (z : R.Reg → L.K) {w : List (Fin R.letters)} (P : R.OMap w w) :
    densOn laws z P 0 = 0 := by
  unfold densOn
  rw [ocomp_zero_left, ocut_zero, ocomp_zero_left, ocomp_zero_right]

/-- The action of the passages on the zero state is zero. -/
theorem act_zero {p : ℕ} {base : Fin p → Fin R.letters} (pass : R.Passages base) (U : List (Fin p)) :
    act laws pass U 0 = 0 := by
  unfold act
  rw [ocomp_zero_right, otensor_zero_left, ocast_zero, ocomp_zero_right, ocast_zero]

end RecordDatum

/-! ## Readers on the vertices -/

/-- The output keys of a tree vertex are unchanged by reading at a position. -/
theorem treeOutputKeys_readAt {n p : ℕ} {S : CouponSignature n} {G : Type} [Monoid G]
    (U : List (Fin p)) (x : TreeVertex S G) (L i j : ℕ) :
    treeOutputKeys U (x.readAt L i) j = treeOutputKeys U x j := by
  have ht : (x.readAt L i).outputTwist j = x.outputTwist j := rfl
  simp only [treeOutputKeys, outputs_readAt, ht]
  cases h : x.outputs[j]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some]
      split_ifs <;> rfl

/-- **A reader leaves the blocks of a tree state unchanged** (its slot is recorded on a vertex,
and the keys read the pieces and the twists only). -/
theorem treeBlockList_readExpr {L : ExactFieldPresentation} {R : RecordDatum L} {m : ℕ}
    (key : TreeVertex R.signature R.Perms → Fin m)
    (hkey : ∀ x L' i, key (x.readAt L' i) = key x)
    {l r : List (Fin R.letters)} {a : Fin R.letters} (s : Expr R.signature [] (l ++ [a] ++ r))
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) :
    treeBlockList R.slotAct key
        (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ =
      treeBlockList R.slotAct key s ℓ.2.1 := by
  unfold treeBlockList
  change ((treeVertices R.slotAct s ℓ.2.1).map fun x =>
      x.readAt l.length ℓ.2.2.2.1.2.2.2.val).map _ = _
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, hkey, positions_readAt]

/-- A word of pieces over `l a r` splits as pieces over `l`, a piece over `a`, pieces over `r`. -/
theorem exists_split_pieces {n' p : ℕ} {base : Fin p → Fin n'} {l r : List (Fin n')} {a : Fin n'}
    {U : List (Fin p)} (hU : U.map base = l ++ [a] ++ r) :
    ∃ Ul q Ur, U = Ul ++ [q] ++ Ur ∧ Ul.map base = l ∧ base q = a ∧ Ur.map base = r := by
  obtain ⟨U₁, Ur, rfl, h1, hr⟩ := List.map_eq_append_iff.mp hU
  obtain ⟨Ul, Uq, rfl, hl, hq⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨q, rfl, hqa⟩ := List.map_eq_singleton_iff.mp hq
  exact ⟨Ul, q, Ur, rfl, hl, hqa, hr⟩

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section SlotReaders

/-- The reader of a letter at a slot piece over it is a bimodule map. -/
theorem obimod_readerOfSlot (laws : R.Laws) (s : R.SlotPiece) : R.OBimod laws (readerOfSlot laws s) := by
  unfold readerOfSlot
  split_ifs
  · exact obimod_oreader laws _ _
  · exact obimod_oid laws _

/-- The reader of a letter at a slot piece over it is idempotent. -/
theorem readerOfSlot_idem (laws : R.Laws) (s : R.SlotPiece) :
    ocomp laws (readerOfSlot laws s) (readerOfSlot laws s) = readerOfSlot laws s := by
  unfold readerOfSlot
  split_ifs
  · rw [oreader_mul]
    simp
  · exact ocomp_oid_left laws _ (leftLinear_oid laws _)

/-- The reader of a letter at a slot piece over it is self-adjoint. -/
theorem oadj_readerOfSlot (laws : R.Laws) (s : R.SlotPiece) :
    oadj laws (readerOfSlot laws s) = readerOfSlot laws s := by
  unfold readerOfSlot
  split_ifs
  · exact oadj_oreader laws _ _
  · exact oadj_oid _

end SlotReaders

end RecordDatum

namespace VerSlots

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerSlots R laws)

/-- **The reader of a piece is the reader of its letter at its slot.** -/
theorem reader_eq_oreader (p : Fin V.pieces) (i : Fin (R.readerCount (V.base p)))
    (hi : V.pieceAt (V.base p) (some i) = p) : V.reader p = oreader laws (V.base p) i := by
  have key : ∀ (a : Fin R.letters) (q : Fin V.pieces) (e : V.base q = a) (j : Fin (R.readerCount a)),
      V.pieceAt a (some j) = q →
        V.reader q = ocast R (congrArg (fun x => [x]) e).symm (congrArg (fun x => [x]) e).symm
          (oreader laws a j) := by
    intro a q e j h
    subst h
    exact V.reader_pieceAt a j
  exact key (V.base p) p rfl i hi

end VerSlots

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The reader of a piece is a bimodule map: it is the reader of its letter at its slot. -/
theorem obimod_reader (p : Fin V.pieces) : R.OBimod laws (V.reader p) := by
  rw [V.reader_slotOf p]
  exact obimod_readerOfSlot laws _

/-- **The reader slot of a piece over a letter with readers.** -/
def slotIdx (p : Fin V.pieces) (h : 0 < R.readerCount (V.base p)) : Fin (R.readerCount (V.base p)) :=
  ⟨(V.slotOf p).val, lt_of_lt_of_eq (V.slotOf p).isLt (max_eq_right h)⟩

/-- **The reader of a piece over a letter with readers is the reader of the letter at its slot.** -/
theorem reader_eq_oreader_slotIdx (p : Fin V.pieces) (h : 0 < R.readerCount (V.base p)) :
    V.reader p = oreader laws (V.base p) (V.slotIdx p h) := by
  rw [V.reader_slotOf p]
  unfold readerOfSlot
  split_ifs with hlt
  · rfl
  · exact absurd (V.slotIdx p h).isLt hlt

/-- The readers of a word of pieces form a bimodule map. -/
theorem obimod_readerWord : ∀ W : List (Fin V.pieces), R.OBimod laws (readerWord laws V.reader W)
  | [] => obimod_oid laws []
  | p :: W => obimod_otensor (V.obimod_reader p) (obimod_readerWord W)

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The projection onto a word of pieces is a bimodule map. -/
theorem obimod_pieceProj (W : List (Fin V.pieces)) :
    R.OBimod laws (pieceProj laws V.reader V.comp W) :=
  obimod_ocut V.comp_central (V.obimod_readerWord W)

/-- The projection onto the pieces of `U_l p U_r`, on the juxtaposed physical word: the cut
projection of `U_l`, the reader of `p` and the readers of `U_r` (the cut stands at the left end). -/
abbrev splitProj (Ul : List (Fin V.pieces)) (p : Fin V.pieces) (Ur : List (Fin V.pieces)) :
    R.OMap (Ul.map V.base ++ [V.base p] ++ Ur.map V.base) (Ul.map V.base ++ [V.base p] ++ Ur.map V.base) :=
  otensor laws (otensor laws (pieceProj laws V.reader V.comp Ul) (V.reader p)) (readerWord laws V.reader Ur)

/-- The projection of a piece in the middle of a word of pieces, split along the word. -/
theorem pieceProj_split (Ul : List (Fin V.pieces)) (p : Fin V.pieces) (Ur : List (Fin V.pieces))
    (E : Ul.map V.base ++ [V.base p] ++ Ur.map V.base = (Ul ++ [p] ++ Ur).map V.base) :
    pieceProj laws V.reader V.comp (Ul ++ [p] ++ Ur) = ocast R E E (V.splitProj Ul p Ur) := by
  apply eq_of_heq
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  refine (V.pieceProj_append (Ul ++ [p]) Ur).trans ?_
  refine heq_otensor (by simp) (by simp) rfl rfl ?_ HEq.rfl
  refine (V.pieceProj_append Ul [p]).trans ?_
  refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
  show HEq (otensor laws (V.reader p) (oid laws [])) (V.reader p)
  rw [otensor_oid_nil laws _ (V.reader_left p)]
  exact heq_ocast _ _ _

/-- **The reader of a piece absorbs its own slot and is killed by the others.** -/
theorem reader_oreader (p : Fin V.pieces) (i' : Fin (R.readerCount (V.base p)))
    (hi' : V.pieceAt (V.base p) (some i') = p) (i : Fin (R.readerCount (V.base p))) :
    ocomp laws (V.reader p) (oreader laws (V.base p) i) = (if i' = i then V.reader p else 0) ∧
      ocomp laws (oreader laws (V.base p) i) (V.reader p) = (if i' = i then V.reader p else 0) := by
  rw [V.reader_eq_oreader p i' hi', oreader_mul laws, oreader_mul laws]
  constructor
  · split_ifs <;> rfl
  · split_ifs with h1 h2 h2
    · subst h2; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

/-- **The projection absorbs the reader at the selected piece** (both sides), or is killed by it. -/
theorem splitProj_readOp (Ul : List (Fin V.pieces)) (p : Fin V.pieces) (Ur : List (Fin V.pieces))
    (i' : Fin (R.readerCount (V.base p))) (hi' : V.pieceAt (V.base p) (some i') = p)
    (i : Fin (R.readerCount (V.base p))) :
    ocomp laws (V.splitProj Ul p Ur) (readOp laws (Ul.map V.base) (V.base p) (Ur.map V.base) i) =
        (if i' = i then V.splitProj Ul p Ur else 0) ∧
      ocomp laws (readOp laws (Ul.map V.base) (V.base p) (Ur.map V.base) i) (V.splitProj Ul p Ur) =
        (if i' = i then V.splitProj Ul p Ur else 0) := by
  unfold readOp splitProj
  obtain ⟨hr1, hr2⟩ := V.reader_oreader p i' hi' i
  constructor
  · rw [otensor_ocomp_obimod laws _ _ _ _
        (obimod_otensor (obimod_oid laws _) (obimod_oreader laws _ i)) (V.obimod_readerWord Ur),
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (V.obimod_reader p),
      ocomp_oid_right, ocomp_oid_right, hr1]
    split_ifs
    · rfl
    · rw [otensor_zero_right, otensor_zero_left]
  · rw [otensor_ocomp_obimod laws _ _ _ _
        (obimod_otensor (V.obimod_pieceProj Ul) (V.obimod_reader p)) (obimod_oid laws _),
      otensor_ocomp_obimod laws _ _ _ _ (V.obimod_pieceProj Ul) (obimod_oreader laws _ i),
      ocomp_oid_left laws _ (V.obimod_pieceProj Ul).1, ocomp_oid_left laws _ (V.obimod_readerWord Ur).1, hr2]
    split_ifs
    · rfl
    · rw [otensor_zero_right, otensor_zero_left]

/-- The state density is invariant under casting the state along an equality of words. -/
theorem stateDensity_ocast {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (e : w = U.map V.base)
    (X : R.OMap [] w) :
    V.stateDensity U (ocast R rfl e X) =
      ocast R e e (densOn laws V.comp (ocast R e.symm e.symm (pieceProj laws V.reader V.comp U)) X) := by
  subst e
  rfl

variable (K : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
    (Fin (R.signature.output k).length → Option (Fin V.pieces × R.Perms)) → Fin V.blockCount)

/-- **(Lemma 15.17): a reader keeps the block density statement.** Read on a word of pieces, the piece
at the position of the reader is the reader point `i'` of its letter; the compressed density of
the state followed by the reader `Θ_i` is that of the state when `i' = i` and zero otherwise, while
the blocks are those of the state. -/
theorem readStep : ReadStep V K := by
  intro l r a s _ hd U hU ℓ
  obtain ⟨Ul, p, Ur, rfl, hl, ha, hr⟩ := exists_split_pieces hU
  subst hl ha hr
  obtain ⟨c, hc, hsites, y, hy, hact, homega⟩ := hd (Ul ++ [p] ++ Ur) hU ℓ.2.1
  have hbl := treeBlockList_readExpr (fun x => K x.coupon (vertexLabelSix x.labels)
      fun j => treeOutputKeys (Ul ++ [p] ++ Ur) x j.val)
    (fun x L' i => by simp only [treeOutputKeys_readAt]; rfl) s ℓ
  obtain ⟨i', hi'⟩ := V.exists_slot (V.base p) ℓ.2.2.2.1.2.2.2.pos ⟨p, rfl⟩
  have hi'' : V.pieceAt (V.base p) (some i') = p := congrArg Subtype.val hi'
  have hden : ∀ X : R.OMap [] (Ul.map V.base ++ [V.base p] ++ Ur.map V.base),
      V.stateDensity (Ul ++ [p] ++ Ur) (hU ▸ X) =
        ocast R hU.symm hU.symm (densOn laws V.comp (V.splitProj Ul p Ur) X) := by
    intro X
    rw [cast_state_eq_ocast V _ hU, V.stateDensity_ocast _ hU.symm,
      V.pieceProj_split Ul p Ur hU.symm, ocast_ocast]
    rfl
  have hzero : act laws V.pass (Ul ++ [p] ++ Ur) ((0 : L.K) • y) = 0 := by
    rw [zero_smul]
    exact act_zero laws V.pass _
  have hc0 : ∃ lam : ℝ, 0 ≤ lam ∧ L.complexEmbedding 0 = lam := ⟨0, le_rfl, by simp⟩
  have hsites' := hsites
  rw [← hbl] at hsites' homega
  have hP := V.splitProj_readOp Ul p Ur i' hi'' ℓ.2.2.2.1.2.2.2
  rcases termOf_readExpr laws s ℓ with h0 | h1
  · refine ⟨0, hc0, hsites', y, hy, ?_, homega⟩
    rw [hzero, hden, h0, densOn_zero, ocast_zero]
  · by_cases hii : i' = ℓ.2.2.2.1.2.2.2
    · refine ⟨c, hc, hsites', y, hy, ?_, homega⟩
      rw [hact, hden, hden, h1, densOn_ocomp_of_absorb laws V.comp_central _ _ _
        (obimod_readOp laws _ _ _ _) (oadj_readOp laws _ _ _ _)
        (hP.1.trans (by simp [hii])) (hP.2.trans (by simp [hii]))]
    · refine ⟨0, hc0, hsites', y, hy, ?_, homega⟩
      rw [hzero, hden, h1, densOn_ocomp_of_kill laws V.comp_central _ _ _
        (obimod_readOp laws _ _ _ _) (oadj_readOp laws _ _ _ _) (hP.1.trans (by simp [hii])),
        ocast_zero]

end VerificationData

end SymPlGH.Evaluation.Odd.Record

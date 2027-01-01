module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyBase
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedCopiesC2
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedMergeNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# (C2) for the single-lift cable of the cell (Section 15)

See Section 15.

At the cell of a support pair, for the new codes with cell words `Sw t`:

* `copyWordEquiv`: the coordinates of the base word of the word of a list of factors, each at its own position pair,
  are those of the cell words of the factors side by side (`copyAppendEquiv`, `copyBaseEquiv`);
* `copyPairs c`, `cellOldCopy x c`: the factors of the new points at the position pairs `c`, and the old cable of the
  vacuum lift `x` of the cell through their word, read on the coordinates of the cell (`copyOld`);
* `cellOldSL x`: **the single-lift cable**, the sum over the position pairs of the copies merged back by `m_c`;
* `CellC2SL x`: (C2) at the single-lift cable; `CellC2Copy x c`: (C2) at the copy `c` for the copy
  `i_c = (m_c ⊗ 1)ᴴ i_R` of the presentation;
* `newPairs`, `newPairs_fst`, `cellCopyEquiv`: the new points with their pairs, whose codes are the new sorts, so the
  regrouped cell words of the factors are the cell word of the new points;
* `cellC2SL_of_copies`: **(C2) at the single-lift cable from (C2) at every copy** (`c2_of_copies`);
* `cellC2Copy_of_tie`: **(C2) at a copy from the tie of the lift with the presented word**, the passage part at the
  copy coming from `presentReg_copyPass_of_rel`.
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

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.CTY Notation.CBaseY Notation.FExtY Notation.FSidesY
  Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY
  Notation.FLawY

section Copies

variable {τ : Type} (Sw : τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

open scoped Notation.PPY_cellPin

/-- The factors of a list of codes at position pairs: the cell word of each code at its pair. -/
def copyFactors (ps : List (τ × PPY)) : List (FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)) × PPY) :=
  ps.map fun q : τ × PPY => (Sw q.1, q.2)

/-- **The word of a list of codes at position pairs**: the cell word of each code carried to its pair. -/
abbrev copyCellWord (ps : List (τ × PPY)) := cellCopyWord Y.M Y.O (copyFactors Y Sw ps)

/-- The base word of the word of no factors is empty. -/
theorem copyBase_nil : copyBase Y (copyCellWord Y Sw []) = Word.empty := rfl

/-- The type of the identification of the coordinates of the base word of a list of factors. -/
abbrev CopyWordEquivTy (ps : List (τ × PPY)) : Type :=
  Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw ps)) ≃
    Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) (ps.map Prod.fst))

/-- The identification for a list with one more factor in front. -/
def copyWordEquivCons (p : τ × PPY) (ps : List (τ × PPY)) (e : CopyWordEquivTy Y Sw ps) :
    CopyWordEquivTy Y Sw (p :: ps) :=
  (copyAppendEquiv Y (cellWordAtPair Y.M Y.O p.2 (Sw p.1)) (copyCellWord Y Sw ps)).trans
    ((copyBaseEquiv Y p.2 (Sw p.1)).prodCongr e)

/-- **The coordinates of the base word of a list of factors at their position pairs** are those of the cell words of
the factors side by side (`copyAppendEquiv`, `copyBaseEquiv`). -/
def copyWordEquiv (ps : List (τ × PPY)) : CopyWordEquivTy Y Sw ps :=
  List.rec (motive := CopyWordEquivTy Y Sw) (Equiv.cast (congrArg (Fine.wordTy (YB)) (copyBase_nil Y Sw)))
    (fun p ps e => copyWordEquivCons Y Sw p ps e) ps

end Copies

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The new points with their position pairs** `c`, in the order of the new word. -/
def newPairs (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    List (N.τ × PositionPair S.outer Y.O) :=
  List.ofFn fun i =>
    ((FrameChain.newPoint S.outer N.G N.mixed Cd i).1, c (FrameChain.newPoint S.outer N.G N.mixed Cd i))

/-- The first components of the new pairs are the frame positions. -/
theorem newPairs_fst (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    (newPairs Y N c).map Prod.fst = FrameChain.newSorts S.outer N.G N.mixed Cd := by
  unfold newPairs
  rw [List.map_ofFn]
  rfl

/-- **The coordinates of the base word of the copy word at `c` are those of the cell word of the new points.** -/
def cellCopyEquiv (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (newPairs Y N c))) ≃
      Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))) :=
  (copyWordEquiv Y Sw (newPairs Y N c)).trans (Equiv.cast (congrArg
    (fun l => Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) l)) (newPairs_fst Y N c)))

/-- The coordinates of the base word of a word over the alphabet of the cell carried to the pair of the cell. -/
abbrev strandBaseEquiv (A : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    Fine.wordTy (YB) (copyBase Y (cellWordAtPair Y.M Y.O (cellPair₀ Y) A)) ≃ Fine.wordTy (YB) ((CBaseY) A) :=
  copyBaseEquiv Y (cellPair₀ Y) A

/-- The coordinates of the base word of the lift of the cell carried to the pair of the cell. -/
def liftBaseEquiv (x : Bool) :
    Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x)) ≃ Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) :=
  copyBaseEquiv Y (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x)))

/-- **The copy at the position pairs `c` of the single-strand cable of a strand `A`**: the old cable of the strand,
carried to the pair of the cell with the passages `p`, through the word of the new points at the pairs `c`, read on the
coordinates of the cell. -/
def strandOldCopy (A : Detectors.Alpha.AWords (LObjY))
    (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) × Fine.wordTy (YB) ((CBaseY) A))
      (Fine.wordTy (YB) ((CBaseY) A) × (Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))) ℂ :=
  (strandCopyOld Y Z p (copyCellWord Y Sw (newPairs Y N c))).submatrix
    (Prod.map (Prod.map id (cellCopyEquiv Y N Sw c).symm) eZ.symm)
    (Prod.map eZ.symm (Prod.map id (cellCopyEquiv Y N Sw c).symm))

/-- **The copy at the position pairs `c` of the single-lift cable**: the old cable of the vacuum lift `x` of the cell
through the word of the new points at the pairs `c`, read on the coordinates of the cell. -/
abbrev cellOldCopy (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) ×
        (Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))))
      ℂ :=
  strandOldCopy Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) c

/-- **The single-strand cable** (Section 15): the copies of the cable of a strand at all the position pairs, merged
back by `m_c`, `Σ_c ((m_c ⊗ 1) ⊗ 1) Old_c (1 ⊗ (m_c ⊗ 1))ᴴ`. -/
def strandOldSL (A : Detectors.Alpha.AWords (LObjY))
    (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) :
    Matrix (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) × Fine.wordTy (YB) ((CBaseY) A))
      (Fine.wordTy (YB) ((CBaseY) A) ×
        ((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
          Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))) ℂ :=
  ∑ c, ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ)) ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)) * strandOldCopy Y N Sw A Z eZ p c *
    ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ) ⊗ₖ
      (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ)))ᴴ

/-- **The single-lift cable** (Section 15): the copies of the cable at all the position
pairs, merged back by `m_c`, `Σ_c ((m_c ⊗ 1) ⊗ 1) Old_c (1 ⊗ (m_c ⊗ 1))ᴴ`. -/
abbrev cellOldSL (x : Bool) :
    Matrix (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) ×
        ((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
          Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))) ℂ :=
  strandOldSL Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x)

/-- The passage of the regular frame through the record word of a word over the alphabet of the cell. -/
abbrev strandPass (A : Detectors.Alpha.AWords (LObjY)) := R'.carrierPass (strandRecordCar Y N R' X E A)

/-- The realization of a map `e` of a word over the alphabet of the cell (the cut `Ê` of a strand). -/
abbrev strandProj {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) :=
  (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').realizeMat ((CTY) e)

/-- The passage of the regular frame through the record word of the lift `x` (`cellLiftRecordCar`). -/
abbrev cellLiftPass (x : Bool) := strandPass Y N R' X E (cellLiftLetter Y x)

/-- The realization of the identity of the lift `x`, the projection `Ê_x`. -/
abbrev cellLiftProj (x : Bool) := strandProj Y N R' (𝟙 (cellLiftLetter Y x))

/-- **(C2) at the single-strand cable** (Section 15): the single-strand cable of a strand `A` with the cut `e` after
the presentation `i_R` is the presentation after the passage of the regular frame through the record word of `A`, cut
by `Ê`. -/
def StrandC2SL (A : Detectors.Alpha.AWords (LObjY)) (e : A ⟶ A)
    (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) : Prop :=
  strandOldSL Y N Sw A Z eZ p * ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ) ⊗ₖ
      FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R') =
    (FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R' ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)) * strandProj Y N R' e *
      (strandPass Y N R' X E A)ᴴ

/-- **(C2) at the single-lift cable** (Section 15): the single-lift cable after the presentation `i_R` is the
presentation after the passage of the regular frame through the record word of the lift, cut by `Ê_x`. -/
abbrev CellC2SL (x : Bool) : Prop :=
  StrandC2SL Y N R' X E Sw eI emb (cellLiftLetter Y x) (𝟙 _) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x)

/-- **(C2) at the copy `c`** of a strand, for the copy `i_c = (m_c ⊗ 1)ᴴ i_R` of the presentation. -/
def StrandC2Copy (A : Detectors.Alpha.AWords (LObjY)) (e : A ⟶ A)
    (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) : Prop :=
  strandOldCopy Y N Sw A Z eZ p c * ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ) ⊗ₖ
      ((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R')) =
    (((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
        FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R') ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)) * strandProj Y N R' e *
      (strandPass Y N R' X E A)ᴴ

/-- **(C2) at the copy `c`**, for the copy `i_c = (m_c ⊗ 1)ᴴ i_R` of the presentation. -/
abbrev CellC2Copy (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) : Prop :=
  StrandC2Copy Y N R' X E Sw eI emb (cellLiftLetter Y x) (𝟙 _) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) c

/-- **(C2) at the single-strand cable from (C2) at every copy** (Lemma 15.17: the merges are isometries with
orthogonal ranges summing to the identity). -/
theorem strandC2SL_of_copies {A : Detectors.Alpha.AWords (LObjY)} {e : A ⟶ A}
    {Z : Detectors.Alpha.AWords (FObjY)}
    {eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)} {p : ∀ U, Z ⊗ U ⟶ U ⊗ Z}
    (h : ∀ c, StrandC2Copy Y N R' X E Sw eI emb A e Z eZ p c) : StrandC2SL Y N R' X E Sw eI emb A e Z eZ p :=
  FrameChain.c2_of_copies _ (mergeCoord_sum S.outer Y.O _ _) _ _ _ _ h

/-- **(C2) at the single-lift cable from (C2) at every copy** (Lemma 15.17: the merges are isometries with orthogonal
ranges summing to the identity). -/
theorem cellC2SL_of_copies (x : Bool) (h : ∀ c, CellC2Copy Y N R' X E Sw eI emb x c) :
    CellC2SL Y N R' X E Sw eI emb x :=
  FrameChain.c2_of_copies _ (mergeCoord_sum S.outer Y.O _ _) _ _ _ _ h

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record

module

public import SymPlGH.Evaluation.Odd.Record.FrameChainTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameSlot
public import SymPlGH.Evaluation.Odd.Record.RealizedTwist
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedSlots
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The stabiliser of the cell fixes the realizations at the cell (Lemmas 13.27 and 15.17)

Lemma 15.17 (in its proof, the base change: the realization `F_B(U X)` at the last pair of slots, `B`
the slots before them), Lemma 15.17 (the transported `X^c` over the extended reference), Section 15
(the slot arrows act on the maps by conjugation with `α_g`), Lemma 13.27.

Along a column chain `K` from the reference of a slot resolution into the reference of the record, let a slot
permutation `g` of the record act on the regular coordinates as a unitary automorphism `A'`, and let `A' K = K A` for
a unitary automorphism `A` of the old reference. The slot twist by `g` of the realization of a map `f` commuting with
the left multiplications is then the realization of the conjugate `A f Aᴴ` (`Fine.indMat_kronConj`), so it fixes the
realization of every `f` fixed by the conjugation (`RecordDatum.otwist_recordWordRealizeAtL_fix`).

At the cell, a slot permutation `k` of the record fixing the two frame slots of the cell (`RNatCell.cellFrameSlot` of
the last two slots of the opening) acts on the old slots as a slot permutation `g` of the opening fixing its last two
slots (`FrameChain.oldSlotMove`), and `α'_k K = K α_g` for the chain of the old reference into the regular frame
(`FrameChain.slotAct_frameChainOf`). The transport of an actual map over the alphabet of the cell is the compression of
a member opened by the slots before the last two (`exists_cellTransport_whole`), which commutes with the slot exchange
of `g` (`Fine.exchOn_comm_pairOpened`), so its compression is fixed by `α_g` (`Fine.kronConj_cmp_of_comm`). Hence the
slot twist by `k` fixes the realization of the map in any coordinates of the record words (`otwist_cellRealize_stab`),
in particular `realNat` (`otwist_realNat_stab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {u v : List (Fin Rr.letters)}
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b))
  (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)

/-- **A slot twist intertwined by the chain fixes the realization of the maps fixed by the conjugation**: if the
slot permutation `gr` of the record acts on the regular coordinates as a unitary automorphism `A'` and `A' K = K A` for
a unitary automorphism `A` of the old reference, the slot twist by `gr` fixes the realization of every map `f`
commuting with the left multiplications with `A f Aᴴ = f`. -/
theorem otwist_recordWordRealizeAtL_fix (gr : Rr.Perms) {A' : Matrix (Fin Rr.rdim) (Fin Rr.rdim) ℂ}
    (hα : ∀ i j, L.complexEmbedding (Rr.slotAction gr i j) = A' i j) (hB : A'ᴴ * A' = 1) (hB' : A' * A'ᴴ = 1)
    (hBm : A' * m' = m' * (A' ⊗ₖ A')) {A : Matrix (Fin k) (Fin k) ℂ} (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = 1)
    (hAm : A * F.compMulOf sort R.ι = F.compMulOf sort R.ι * (A ⊗ₖ A)) (hAK : A' * C.K = C.K * A)
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hfl : LeftLin (F.compMulOf sort R.ι) f) (hfix : kronConj A f = f)
    (hf : MatOverL L f) :
    otwist laws gr (recordWordRealizeAtL laws C hm eu ev hK hu hf) = recordWordRealizeAtL laws C hm eu ev hK hu hf := by
  have hX : (atUnit (Rr.regAlgebra laws) (otwist laws gr (recordWordRealizeAtL laws C hm eu ev hK hu hf))).map
      L.complexEmbedding = recordWordRealizeMatAt C eu ev f := by
    rw [atUnit_otwist]
    unfold slotTwist
    rw [Matrix.map_mul, Matrix.map_mul, atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hf, kronOne_map,
      kronOne_map, ← Rr.adj_slotAction laws, laws.map_adj, slotAction_map_eq gr hα]
    have hind : kronConj A' (C.realizeMat f) = C.realizeMat f := by
      unfold RefChain.realizeMat
      rw [← indMat_kronConj R.specialDaggerFrobenius C.laws C.K C.mul C.unit hA hA' hAm hB hB' hBm hAK hfl, hfix]
    have hw1 := wordWire_left ev A'
    have hw2 := wordWire_adj_left eu A'ᴴ
    unfold recordWordRealizeMatAt
    conv_rhs => rw [← hind]
    unfold kronConj
    rw [kronOne_adj]
    calc (A' ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim v) (WordIdx Rr.letterDim v) ℂ)) *
          (wordWire ev * C.realizeMat f * (wordWire eu)ᴴ) *
          (A'ᴴ ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ))
        = ((A' ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim v) (WordIdx Rr.letterDim v) ℂ)) * wordWire ev) *
            C.realizeMat f * ((wordWire eu)ᴴ *
              (A'ᴴ ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = (wordWire ev * (A' ⊗ₖ (1 : Matrix Z Z ℂ))) * C.realizeMat f *
            ((A'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (wordWire eu)ᴴ) := by
          rw [hw1, hw2]
      _ = wordWire ev * ((A' ⊗ₖ (1 : Matrix Z Z ℂ)) * C.realizeMat f * (A'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) *
            (wordWire eu)ᴴ := by simp only [Matrix.mul_assoc]
  calc otwist laws gr (recordWordRealizeAtL laws C hm eu ev hK hu hf)
      = leftExtend (Rr.regAlgebra laws)
          (atUnit (Rr.regAlgebra laws) (otwist laws gr (recordWordRealizeAtL laws C hm eu ev hK hu hf))) := by
        rw [atUnit_otwist]
        rfl
    _ = _ := (recordWordRealizeAtL_eq laws C hm eu ev hK hu hf _ hX).symm

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY


/-- **A slot permutation of the record fixing the frame slot of a slot of the opening fixes that slot under the old
slot move.** -/
theorem oldSlotMove_cellFrameSlot (k : (Rn).Perms) (b : Bool) (j : Fin (S.outer.slotCount Y.O.sort b))
    (hk : k (Sum.inl b) (cellFrameSlot Y N Cd b j) = cellFrameSlot Y N Cd b j) :
    FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k)
        (S.outer.slotAt Y.O.sort b j) =
      S.outer.slotAt Y.O.sort b j := by
  set x : Cd.X (Sum.inl b) := (Fintype.equivOfCardEq (FrameChain.card_old S.outer N.G N.mixed Cd Y.O b)).symm
    ⟨S.outer.slotAt Y.O.sort b j, S.outer.sort_slotAt b j⟩ with hx
  have hpos : Fin.cast (CopyFrame.sortWord_length _) (FrameChain.oldPos S.outer N.G N.mixed Cd Y.O ⟨b, x⟩) =
      S.outer.slotAt Y.O.sort b j := by
    apply Fin.ext
    rw [Fin.val_cast, FrameChain.oldPos_val, hx, Equiv.apply_symm_apply]
  have hfix : typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k (Sum.inl b) x = x := by
    show (Fintype.equivFin (Cd.X (Sum.inl b))).symm (k (Sum.inl b) (Fintype.equivFin (Cd.X (Sum.inl b)) x)) = x
    have e : Fintype.equivFin (Cd.X (Sum.inl b)) x = cellFrameSlot Y N Cd b j := rfl
    rw [e, hk, ← e, Equiv.symm_apply_apply]
  rw [← hpos, FrameChain.oldSlotMove_oldPos]
  simp only [hfix]

/-- **The stabiliser of the cell fixes the realization of an actual map over the alphabet of the cell**, in any
coordinates of the record words of the openings of its base words (Lemmas 13.27 and 15.17): the slot twist by
a slot permutation of the record fixing the frame slots of the last two slots of the opening. -/
theorem otwist_cellRealize_stab {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) (k : (Rn).Perms)
    (hkL : k (Sum.inl false) (cellFrameSlot Y N Cd false Y.lastSlotL) = cellFrameSlot Y N Cd false Y.lastSlotL)
    (hkR : k (Sum.inl true) (cellFrameSlot Y N Cd true Y.lastSlotR) = cellFrameSlot Y N Cd true Y.lastSlotR) :
    RecordDatum.otwist (RLaws) k (RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK
        (oldUnitCol_overL Y N R' X hO) (realNat_overL Y N R' X hO hg)) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK (oldUnitCol_overL Y N R' X hO)
        (realNat_overL Y N R' X hO hg) := by
  obtain ⟨g₀, hg₀⟩ := slotPerm_surjective Y.O.sort
    (FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k))
    (FrameChain.sort_oldSlotMove S.outer N.G N.mixed Cd Y.O (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k))
  have hcell : ∀ j : Fin 2, slotPerm Y.O.sort g₀ (Fin.natAdd Y.O.n j) = Fin.natAdd Y.O.n j := by
    intro j
    rw [hg₀]
    fin_cases j
    · have e : Fin.natAdd Y.O.n (0 : Fin 2) = S.outer.slotAt Y.O.sort false Y.lastSlotL := by
        rw [show S.outer.slotAt Y.O.sort false Y.lastSlotL = Fin.castSucc (Fin.last Y.O.n) from Y.lastSlotL_spec]
        exact Fin.ext (by simp)
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact oldSlotMove_cellFrameSlot Y N R' X E k false Y.lastSlotL hkL
    · have e : Fin.natAdd Y.O.n (1 : Fin 2) = S.outer.slotAt Y.O.sort true Y.lastSlotR := by
        rw [show S.outer.slotAt Y.O.sort true Y.lastSlotR = Fin.last (Y.O.n + 1) from Y.lastSlotR_spec]
        exact Fin.ext (by simp)
      simp only [Fin.mk_one, Fin.isValue]
      rw [e]
      exact oldSlotMove_cellFrameSlot Y N R' X E k true Y.lastSlotR hkR
  obtain ⟨Mb, -, -, hpo, -, he⟩ := exists_cellTransport_whole Y hg
  have hcomm := Fine.exchOn_comm_pairOpened S.outer (slotPerm Y.O.sort g₀) hcell hpo
  rw [← Fine.slotExchange_eq_exchOn] at hcomm
  have hfix : Fine.kronConj (Y.O.res.α g₀) ((CTY) g) = (CTY) g := by
    rw [he]
    exact Fine.kronConj_cmp_of_comm Y.O.res g₀ hcomm
  have hB : (R'.α (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k))ᴴ *
      R'.α (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k) = 1 := by
    rw [R'.conjTranspose_α, ← R'.α_mul, inv_mul_cancel, R'.α_one]
  exact RecordDatum.otwist_recordWordRealizeAtL_fix (RLaws) (Cfc) (realize_hm N R' X E) ex ey hK
    (oldUnitCol_overL Y N R' X hO) k (A' := R'.α (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k))
    (fun i j => ResolvedChargedData.ExtendedReaders.emb_slot (X := X) k i j) hB (R'.α_unitary _)
    (R'.α_mul_compMul _) (Fine.slotAct_adj_mul Y.O.res g₀) (Y.O.res.α_unitary g₀) (Fine.slotAct_mul_hom Y.O.res g₀)
    (FrameChain.slotAct_frameChainOf S.outer N.G N.mixed Cd Y.O R'
      (typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)) k) g₀ hg₀) (realNat_leftLin Y hg) hfix _

/-- **The stabiliser of the cell fixes `realNat`** (Lemmas 13.27 and 15.17): the slot twist by a slot
permutation of the record fixing the frame slots of the last two slots of the opening fixes the realization of every
actual map over the alphabet of the cell. -/
theorem otwist_realNat_stab {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    (k : (Rn).Perms)
    (hkL : k (Sum.inl false) (cellFrameSlot Y N Cd false Y.lastSlotL) = cellFrameSlot Y N Cd false Y.lastSlotL)
    (hkR : k (Sum.inl true) (cellFrameSlot Y N Cd true Y.lastSlotR) = cellFrameSlot Y N Cd true Y.lastSlotR) :
    RecordDatum.otwist (RLaws) k (realNat Y N R' X E hK hO g hg) = realNat Y N R' X E hK hO g hg :=
  otwist_cellRealize_stab Y N R' X E hK hO g hg _ _ k hkL hkR

end RNatCell

end SymPlGH.Evaluation.Odd.Record

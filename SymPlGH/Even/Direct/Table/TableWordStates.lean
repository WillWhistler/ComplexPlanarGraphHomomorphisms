module

public import SymPlGH.Even.Direct.Table.TableWordPacket
public import SymPlGH.Even.Direct.StripCat
public import SymPlGH.Even.Direct.RecordAnchored
public import SymPlGH.Even.Direct.BentCoupons

/-!
# Actual states on a word packet, read in the table

See Section 14. Two packets read as
words concatenate to the successive packet read as the concatenated word. A placed state on the cut of a packet
read as a word compresses, by the coordinates of the letters, to an actual state of the table on that word: the
change of coordinates applied to the vector of the state, times the field factor of its payment; a vector natural
for the packet passages gives a natural state of the table.

* `assignAppend`: the assignments of a concatenated word.
* `IsBlockTransport.append`: transports of the passages of two words give a transport of the concatenation.
* `EvenTableLetters.appendChain`: the successive packet of two words read as the concatenated word.
* `EvenTableLetters.WordChain.stateEntry`: the compression of a placed state on the cut of a word packet;
  `stateEntry_read`, `stateEntry_actual`, `stateEntry_natural`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Matrix Kronecker

section Assign

variable {dim : ℕ → ℕ}

/-- The list form of a word assignment has the length of the word. -/
theorem WordAssign.length_toList : ∀ (W : Word) (t : WordAssign dim W), (WordAssign.toList W t).length = W.length
  | [], _ => rfl
  | _ :: W, t => by simp [WordAssign.toList, WordAssign.length_toList W t.2]

/-- **The assignments of a concatenated word** are pairs of assignments of the two words. -/
def assignAppend : (V W : Word) → WordAssign dim (V ++ W) ≃ WordAssign dim V × WordAssign dim W
  | [], W => (Equiv.punitProd (WordAssign dim W)).symm
  | x :: V, W => (Equiv.prodCongr (Equiv.refl (Fin (dim x.1))) (assignAppend V W)).trans
      (Equiv.prodAssoc (Fin (dim x.1)) (WordAssign dim V) (WordAssign dim W)).symm

/-- The list form of an appended assignment is the concatenation. -/
theorem toList_assignAppend_symm : ∀ (V W : Word) (a : WordAssign dim V) (b : WordAssign dim W),
    WordAssign.toList (V ++ W) ((assignAppend V W).symm (a, b)) = WordAssign.toList V a ++ WordAssign.toList W b
  | [], W, _, b => rfl
  | x :: V, W, a, b => by
      obtain ⟨i, a⟩ := a
      change i.val :: WordAssign.toList (V ++ W) ((assignAppend V W).symm (a, b)) = _
      rw [toList_assignAppend_symm V W a b]
      rfl

variable {q : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The transport of the passage of a concatenated word** (Theorem 14.1): transports of the passages of two words
give the transport of the successive passage, renumbered by the assignments of the concatenation. -/
theorem IsBlockTransport.append (P : (x : Letter) → Matrix (Fin (dim x.1) × Fin q) (Fin q × Fin (dim x.1)) ℂ)
    {V W : Word} {PV : Matrix (X × Fin q) (Fin q × X) ℂ} {PW : Matrix (Y × Fin q) (Fin q × Y) ℂ}
    {TV : Matrix (WordAssign dim V) X ℂ} {TW : Matrix (WordAssign dim W) Y ℂ}
    (tV : IsBlockTransport (letterWordPassage P V) PV TV) (tW : IsBlockTransport (letterWordPassage P W) PW TW) :
    IsBlockTransport (letterWordPassage P (V ++ W)) (successiveCarrierPassage PV PW)
      ((TV ⊗ₖ TW).submatrix (assignAppend V W) id) where
  iso := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, (tV.successive tW).iso, Matrix.submatrix_id_id]
  block j i := by
    have succ := (tV.successive tW).block j i
    ext t' t
    obtain ⟨⟨a', b'⟩, rfl⟩ := (assignAppend (dim := dim) V W).symm.surjective t'
    obtain ⟨⟨a, b⟩, rfl⟩ := (assignAppend (dim := dim) V W).symm.surjective t
    have e := congrFun (congrFun succ (a', b')) (a, b)
    rw [passageBlock_letterWordPassage, toList_assignAppend_symm, toList_assignAppend_symm,
      wordBlock_append q _ W j.val _ _ V i.val _ _ i.isLt (WordAssign.length_toList V a')
        (WordAssign.length_toList V a)]
    rw [passageBlock_successiveCarrierPassage] at e
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, passageBlock_letterWordPassage] at e
    rw [Finset.sum_congr rfl (fun k _ => rfl)] at e
    refine e.trans ?_
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id, Equiv.apply_symm_apply]

end Assign

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **Two word packets in succession** (Theorem 14.1): a packet read as `V` from the source `src` to the source
one, followed by a packet read as `W` based at the source one, is the successive packet read as `V ++ W`. -/
def appendChain {V W : Word} {src : NativeSourceUnit period phasePeriod} (first : E.WordChain V src)
    (last : E.WordChain W (nativeSourceOne C.large)) : E.WordChain (V ++ W) src where
  arity := first.arity + last.arity
  word := Fin.append first.word last.word
  currents := Fin.append first.currents last.currents
  Index := first.Index × last.Index
  packet := first.packet.successive DL.control DR.control last.packet
  coord := (first.coord ⊗ₖ last.coord).submatrix (assignAppend V W) id
  fine := by rw [List.ofFn_fin_append, first.fine, last.fine, wordFine_append]
  current := by rw [List.ofFn_fin_append, first.current, last.current]; simp [wordCurrent]
  transport s := by
    rw [packetPassage_successive]
    exact IsBlockTransport.append (E.passMatrix s) (first.transport s) (last.transport s)
  embedRead t y := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (assignAppend (dim := E.dim) V W).symm.surjective t
    have hy : y = Fin.append (fun i => y (Fin.castAdd last.arity i)) (fun i => y (Fin.natAdd first.arity i)) :=
      (Fin.append_castAdd_natAdd).symm
    rw [hy, toList_assignAppend_symm, List.ofFn_fin_append]
    rw [wordEmbed_append (fine := E.fine) (embed := E.embed) V W _ _ _ _ (WordAssign.length_toList V a)
      (by rw [← first.fine, List.length_ofFn, List.length_ofFn]), map_mul, first.embedRead a, last.embedRead b]
    change _ = (MarkedRectangularOperator.orderedProductChart first.packet.cut.chart last.packet.cut.chart *
      ((first.coord ⊗ₖ last.coord).submatrix (assignAppend V W) id)ᴴ) _ _
    rw [Matrix.conjTranspose_submatrix]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.apply_symm_apply]
    have := wordChart_mul_kronecker first.packet.cut.chart last.packet.cut.chart first.coord last.coord
      (fun i => y (Fin.castAdd last.arity i)) (fun i => y (Fin.natAdd first.arity i)) a b
    simp only [Matrix.mul_apply] at this
    rw [this]

omit [Nonempty (Fin q)] in
/-- A function whose list is `l` is the get of `l` after the cast. -/
theorem get_of_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (l : List α) (h : List.ofFn f = l) (k : l.length = n) :
    f ∘ Fin.cast k = l.get := by
  subst h
  funext i
  simp
  rfl

omit [Nonempty (Fin q)] in
/-- A current family whose list is `l` reads `l` after the cast. -/
theorem currentAt_of_ofFn {n : ℕ} (f : Fin n → D.residuePalette.PortCurrent) (l : List D.residuePalette.PortCurrent)
    (h : List.ofFn f = l) {m : ℕ} (k : m = n) : f ∘ Fin.cast k = currentAt D.residuePalette l := by
  subst h k
  funext i
  simp [currentAt]

/-- The physical length of a word packet is that of its word. -/
theorem WordChain.length {E : EvenTableLetters D DL DR C} {V : Word} {src : NativeSourceUnit period phasePeriod}
    (Y : E.WordChain V src) : (wordFine E.fine V).length = Y.arity := by
  rw [← Y.fine, List.length_ofFn]

/-- **A placed state on the cut of a word packet, read on the table word** (Theorem 14.1). -/
def WordChain.statePlaced {E : EvenTableLetters D DL DR C} {V : Word} {src : NativeSourceUnit period phasePeriod}
    (Y : E.WordChain V src) {v : Y.Index → ℂ}
    (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
      (Matrix.of fun x (_ : Unit) => v x)) :
    MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V)) :=
  recastOperator st.placed (rfl : (wordFine E.fine []).length = 0) Y.length (funext fun i => i.elim0)
    (get_of_ofFn Y.word _ Y.fine Y.length) (funext fun i => i.elim0)
    (currentAt_of_ofFn Y.currents _ Y.current Y.length)

/-- **The compressed state of a word packet** (Theorem 14.1): the placed state compressed by the coordinates of
the letters of the word. -/
def WordChain.stateEntry {E : EvenTableLetters D DL DR C} {V : Word} {src : NativeSourceUnit period phasePeriod}
    (Y : E.WordChain V src) {v : Y.Index → ℂ}
    (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
      (Matrix.of fun x (_ : Unit) => v x)) (o : List ℕ) : E.K.K :=
  compress E.ι E.fine E.embed [] V (Y.statePlaced st).table o []

variable {E} {V : Word} {src : NativeSourceUnit period phasePeriod}

/-- **The compressed state is an actual state** of the table on the word (Theorem 14.1). -/
theorem WordChain.stateEntry_actual (Y : E.WordChain V src) {v : Y.Index → ℂ}
    (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
      (Matrix.of fun x (_ : Unit) => v x)) : E.ActualState V (Y.stateEntry st) :=
  ⟨Y.statePlaced st, 1, one_ne_zero, fun o _ => by simp [WordChain.stateEntry]⟩

/-- **The compressed state in coordinates** (Theorem 14.1): the change of coordinates applied to the vector of the
state, times the field factor of its payment. -/
theorem WordChain.stateEntry_read (Y : E.WordChain V src) {v : Y.Index → ℂ}
    (st : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).PaidMap Y.packet.cut
      (Matrix.of fun x (_ : Unit) => v x)) (t : WordAssign E.dim V) :
    E.K.complexEmbedding (Y.stateEntry st (WordAssign.toList V t)) =
      (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier Y.packet.cut st.scale *
        (Y.coord *ᵥ v) t := by
  set A := Y.packet.cut.chart
  unfold WordChain.stateEntry compress
  rw [map_sum]
  let ey : (Fin Y.arity → Fin q ⊕ Fin q) ≃ (Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) :=
    Equiv.arrowCongr (finCongr Y.length.symm) (Equiv.refl _)
  rw [← ey.sum_comp]
  have : IsEmpty (Fin (wordFine E.fine []).length) := ⟨fun i => by have := i.isLt; simp [wordFine] at this⟩
  have term : ∀ y : Fin Y.arity → Fin q ⊕ Fin q,
      E.K.complexEmbedding (∑ x : Fin (wordFine E.fine []).length → Fin q ⊕ Fin q,
        star (wordEmbed E.fine E.embed V (WordAssign.toList V t) (List.ofFn (ey y))) *
          E.ι ((Y.statePlaced st).table (ey y) x) * wordEmbed E.fine E.embed [] [] (List.ofFn x)) =
        (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).multiplier
          Y.packet.cut st.scale * ∑ a, ∑ b, star (A y a) * Y.coord t a * (A y b * v b) := by
    intro y
    rw [Fintype.sum_unique]
    have hx : List.ofFn (default : Fin (wordFine E.fine []).length → Fin q ⊕ Fin q) = [] := by
      simp [wordFine]
    have hey : List.ofFn (ey y) = List.ofFn y := by
      change List.ofFn (y ∘ Fin.cast Y.length) = _
      exact ofFn_comp_cast _ _
    rw [hx, hey]
    simp only [wordEmbed, mul_one, map_mul, E.star_emb, E.ι_emb]
    rw [Y.embedRead t y]
    unfold WordChain.statePlaced
    rw [recastOperator_table]
    have rd := congrFun (congrFun st.read ((ey y) ∘ Fin.cast Y.length.symm)) (default ∘ Fin.cast rfl.symm)
    simp only [Matrix.map_apply] at rd
    rw [rd]
    have hy : (ey y) ∘ Fin.cast Y.length.symm = y := by
      funext i; simp [ey]
    rw [hy]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum, Fintype.sum_unique]
    have h1 : (NativePacketCut.empty D.residuePalette D.presentation.field.complexEmbedding).chart =
        MarkedRectangularOperator.emptyPacketChart := rfl
    simp only [h1, MarkedRectangularOperator.emptyPacketChart, Matrix.of_apply, star_one, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Finset.sum_congr rfl fun y _ => term y, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have iso := Y.packet.cut.isometry
  have hsum : ∀ b, ∑ y, star (A y a) * Y.coord t a * (A y b * v b) = Y.coord t a * v b * (Aᴴ * A) a b := by
    intro b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_congr rfl fun b _ => hsum b]
  change ∑ b, Y.coord t a * v b * (Y.packet.cut.chartᴴ * Y.packet.cut.chart) a b = _
  rw [iso]
  simp [Matrix.one_apply]

end EvenTableLetters

end SymPlGH.Record.Direct

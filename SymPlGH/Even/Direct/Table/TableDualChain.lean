module

public import SymPlGH.Even.Direct.FieldDecoderTable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The genuine dual of a word packet

See Theorem 14.1. A word
packet `Y` based at the source one, read as the word `V` of old letters, has the genuine dual packet `Y^v`, on the
reversed physical word with the negated reversed currents, the mates of both passages and the conjugate chart. It is
read as the dual word `V^v`: the assignments of `V^v` are the reversed assignments of `V`, the coordinates of `V^v`
are the conjugate coordinates of `V`, and the passages of the dual letters are the mates.

* `WordAssign.equivValid`, `WordAssign.dualEquiv`: the assignments of a word and of its dual word.
* `IsBlockTransport.reindexRows`: a transport renumbered on the side of the word.
* `EvenTableLetters.WordChain.dual`: the genuine dual of a word packet, read as the dual word.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Matrix Kronecker

section Assign

variable {dim : ℕ → ℕ}

/-- The list form of word assignments is injective. -/
theorem WordAssign.toList_injective : ∀ (W : Word), Function.Injective (WordAssign.toList (dim := dim) W)
  | [], a, b, _ => by cases a; cases b; rfl
  | x :: W, a, b, h => by
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      simp only [WordAssign.toList, List.cons.injEq] at h
      exact Prod.ext (Fin.ext h.1) (WordAssign.toList_injective W h.2)

/-- **The assignments of a word are its valid index lists.** -/
def WordAssign.equivValid (W : Word) : WordAssign dim W ≃ {l : List ℕ // Valid dim W l} :=
  Equiv.ofBijective (fun t => ⟨WordAssign.toList W t, WordAssign.valid_toList W t⟩)
    ⟨fun _ _ h => WordAssign.toList_injective W (congrArg Subtype.val h),
      fun l => by
        obtain ⟨t, ht⟩ := exists_wordAssign_of_valid l.2
        exact ⟨t, Subtype.ext ht⟩⟩

/-- The valid assignment of a word assignment is its list form. -/
theorem WordAssign.equivValid_apply (W : Word) (t : WordAssign dim W) :
    (WordAssign.equivValid W t).val = WordAssign.toList W t := rfl

/-- The list form of the inverse is the valid assignment. -/
theorem WordAssign.toList_equivValid_symm (W : Word) (l : {l : List ℕ // Valid dim W l}) :
    WordAssign.toList W ((WordAssign.equivValid W).symm l) = l.val := by
  rw [← WordAssign.equivValid_apply, Equiv.apply_symm_apply]

/-- A valid assignment of the dual word is a reversed valid assignment of the word. -/
theorem valid_dualWord_iff (W : Word) (l : List ℕ) :
    Valid dim (WordNode.dualWord W) l ↔ Valid dim W l.reverse :=
  ⟨valid_reverse_of_dualWord, fun h => by
    have := valid_dualWord_reverse h
    rwa [List.reverse_reverse] at this⟩

/-- **The assignments of the dual word are the reversed assignments of the word** (Theorem 14.1). -/
def WordAssign.dualEquiv (W : Word) : WordAssign dim (WordNode.dualWord W) ≃ WordAssign dim W :=
  (WordAssign.equivValid (WordNode.dualWord W)).trans
    ((Equiv.subtypeEquiv
      ⟨List.reverse, List.reverse, List.reverse_reverse, List.reverse_reverse⟩
      (fun l => valid_dualWord_iff W l)).trans (WordAssign.equivValid W).symm)

/-- The list form of the dual assignment is the reversed list form. -/
theorem WordAssign.toList_dualEquiv (W : Word) (t : WordAssign dim (WordNode.dualWord W)) :
    WordAssign.toList W (WordAssign.dualEquiv W t) = (WordAssign.toList (WordNode.dualWord W) t).reverse := by
  unfold WordAssign.dualEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, WordAssign.toList_equivValid_symm]
  rfl

/-- The list form of the inverse dual assignment is the reversed list form. -/
theorem WordAssign.toList_dualEquiv_symm (W : Word) (t : WordAssign dim W) :
    WordAssign.toList (WordNode.dualWord W) ((WordAssign.dualEquiv W).symm t) = (WordAssign.toList W t).reverse := by
  have h := WordAssign.toList_dualEquiv (dim := dim) W ((WordAssign.dualEquiv W).symm t)
  rw [Equiv.apply_symm_apply] at h
  rw [h, List.reverse_reverse]

end Assign

section Transport

variable {D X Y Y' : Type} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y] [Fintype Y']
  [DecidableEq X]

omit [Fintype D] [DecidableEq D] in
/-- **A transport renumbered on the side of the word**: if the blocks of `Q'` are those of `Q` renumbered by `e`, the
chart renumbered by `e` transports `P` to `Q'`. -/
theorem IsBlockTransport.reindexRows {Q : Matrix (Y × D) (D × Y) ℂ} {Q' : Matrix (Y' × D) (D × Y') ℂ}
    {P : Matrix (X × D) (D × X) ℂ} {T : Matrix Y X ℂ} (t : IsBlockTransport Q P T) (e : Y' ≃ Y)
    (h : ∀ j i, passageBlock Q' j i = (passageBlock Q j i).submatrix e e) :
    IsBlockTransport Q' P (T.submatrix e id) where
  iso := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, t.iso, Matrix.submatrix_id_id]
  block j i := by
    rw [h, t.block]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, id]

end Transport

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The passage of a dual letter is the mate of the passage of the letter, read in `ℂ` (Theorem 14.1). -/
theorem passMatrix_mate (s : Bool) (x : Letter) (hx : x.1 ∈ E.oldLetters) :
    E.passMatrix s (x.1, !x.2) = checkerboardMatePassage (E.passMatrix s x) := by
  ext ⟨a, j⟩ ⟨i, b⟩
  simp only [passMatrix, checkerboardMatePassage, passageBlock, Matrix.of_apply]
  exact congrArg E.K.complexEmbedding (E.mate s x hx j i a b)

/-- The blocks of a dual letter are the mates of the blocks of the letter, read in `ℂ` (Theorem 14.1). -/
theorem natBlock_passMatrix_mate (s : Bool) (x : Letter) (hx : x.1 ∈ E.oldLetters) (j i a b : ℕ) :
    natBlock (E.passMatrix s (x.1, !x.2)) j i a b = natBlock (E.passMatrix s x) i j b a := by
  rw [E.passMatrix_mate s x hx, natBlock_checkerboardMatePassage]

variable {E}

/-- **The genuine dual of a word packet, read as the dual word** (Theorem 14.1): the dual packet on the reversed
physical word, with the mates of both passages, read in the conjugate coordinates of the word on the reversed
assignments. -/
def WordChain.dual {V : Word} (old : ∀ a ∈ V, a.1 ∈ E.oldLetters) (Y : E.WordPacket V) :
    E.WordPacket (WordNode.dualWord V) where
  arity := Y.arity
  word := Y.word ∘ Fin.rev
  currents := fun i => -Y.currents i.rev
  Index := Y.Index
  packet := Y.packet.dual
  coord := (Y.coord.map star).submatrix (WordAssign.dualEquiv V) id
  fine := by rw [ofFn_comp_rev, Y.fine, wordFine_dualWord]
  current := by
    rw [wordCurrent_dualWord, ← Y.current, List.map_ofFn,
      show (fun i => -Y.currents i.rev) = (Neg.neg ∘ Y.currents) ∘ Fin.rev from rfl, ofFn_comp_rev]
  transport s := by
    rw [packetPassage_dual]
    refine (Y.transport s).mate.reindexRows (WordAssign.dualEquiv V) fun j i => ?_
    ext t' t
    simp only [Matrix.submatrix_apply]
    rw [passageBlock_checkerboardMatePassage, Matrix.transpose_apply, passageBlock_letterWordPassage,
      passageBlock_letterWordPassage, WordAssign.toList_dualEquiv, WordAssign.toList_dualEquiv]
    have e := wordBlock_dualWord q (fun x => natBlock (E.passMatrix s x)) V
      (fun x hx j' i' a b => E.natBlock_passMatrix_mate s x (old x hx) j' i' a b) j.val i.val
      (WordAssign.toList (WordNode.dualWord V) t').reverse (WordAssign.toList (WordNode.dualWord V) t).reverse
      j.isLt i.isLt
      (by rw [List.length_reverse, WordAssign.length_toList]; simp [WordNode.dualWord])
      (by rw [List.length_reverse, WordAssign.length_toList]; simp [WordNode.dualWord])
    rw [List.reverse_reverse, List.reverse_reverse] at e
    exact e
  embedRead o y := by
    have len : (WordAssign.toList V (WordAssign.dualEquiv V o)).length = V.length := WordAssign.length_toList _ _
    have lenY : (List.ofFn y).length = (wordFine E.fine V).length := by
      rw [List.length_ofFn, ← List.length_ofFn (f := Y.word), Y.fine]
    have hl : WordAssign.toList (WordNode.dualWord V) o = (WordAssign.toList V (WordAssign.dualEquiv V o)).reverse := by
      rw [WordAssign.toList_dualEquiv, List.reverse_reverse]
    rw [hl, wordEmbed_dualWord V _ _ len lenY, E.star_emb, ← ofFn_comp_rev, Y.embedRead]
    change star ((Y.packet.cut.chart * Y.coordᴴ) (y ∘ Fin.rev) (WordAssign.dualEquiv V o)) =
      (MarkedRectangularOperator.reverseDualProbeChart Y.packet.cut.chart *
        ((Y.coord.map star).submatrix (WordAssign.dualEquiv V) id)ᴴ) y o
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.submatrix_apply, id,
      MarkedRectangularOperator.reverseDualProbeChart, Matrix.of_apply, star_sum, star_mul', star_star]

variable {V : Word}

/-- The packet of the dual chain is the dual packet. -/
theorem WordChain.dual_packet (old : ∀ a ∈ V, a.1 ∈ E.oldLetters) (Y : E.WordPacket V) :
    (WordChain.dual old Y).packet = Y.packet.dual := rfl

/-- The coordinates of the dual word packet are the conjugate coordinates on the reversed assignment. -/
theorem WordChain.dual_coord (old : ∀ a ∈ V, a.1 ∈ E.oldLetters) (Y : E.WordPacket V)
    (t : WordAssign E.dim (WordNode.dualWord V)) (x : Y.Index) :
    (WordChain.dual old Y).coord t x = star (Y.coord (WordAssign.dualEquiv V t) x) := rfl

end EvenTableLetters

end SymPlGH.Record.Direct

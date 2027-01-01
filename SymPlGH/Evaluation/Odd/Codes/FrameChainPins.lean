module

public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedMerges
public import SymPlGH.Evaluation.Odd.Record.FrameSlotPoints

/-!
# The chain of the old reference sends a pinned point to its image at the place of its slot (Lemma 15.17)

Section 15 (the copy `c` is obtained by identifying the additional left slot with the slot of
the left regular word at `c_L` and the right one with that of the right regular word at `c_R`; the cuts by `z` are
the positions of the distinguished points), Lemma 13.19 (the slot embedding `γ_x`).

* `entry_wordAppend_snd_natAdd`, `entry_headSplit_snd`: the entries of the second part of a point of an appended word,
  and of the old part of a point of the frame word read back along the places;
* `insertAt_headDiag_injProj`: **the slot embedding of a code into a place of the old word, followed by the head diagram
  and the regular projection, is the slot embedding into the regular frame at the place the head carries it to.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

section Words

variable {σ : Type} (X : σ → Type)

/-- **The entries of the second part of a point of an appended word.** -/
theorem entry_wordAppend_snd_natAdd : ∀ (b a : List σ) (z : wordOf X (b ++ a)) (j : Fin a.length),
    entry X a (wordAppend X b a z).2 j =
      entry X (b ++ a) z (Fin.cast List.length_append.symm (Fin.natAdd b.length j))
  | [], a, z, j => by
      show entry X a z j = entry X a z _
      congr 1
      ext
      simp
  | c :: b, a, z, j => by
      have e : (Fin.cast List.length_append.symm (Fin.natAdd (c :: b).length j) : Fin ((c :: b) ++ a).length) =
          Fin.succ (Fin.cast List.length_append.symm (Fin.natAdd b.length j)) := by
        ext
        simp [Fin.val_natAdd, Nat.add_assoc, Nat.add_comm 1]
      rw [e]
      exact entry_wordAppend_snd_natAdd b a z.2 j

end Words

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

namespace Coords

variable {a b w : List σ} {π : Fin w.length ≃ Fin (b ++ a).length} {hπ : ∀ i, (b ++ a).get (π i) = w.get i}

/-- **The entries of the old part of a point of the long word**, read back along the places. -/
theorem entry_headSplit_snd (y : wordOf C.X w) (j : Fin a.length) :
    entry C.X a (C.headSplit a b w π hπ y).2 j =
      entry C.X w y (π.symm (Fin.cast List.length_append.symm (Fin.natAdd b.length j))) := by
  rw [headSplit, entry_wordAppend_snd_natAdd]
  show entry C.X (b ++ a) (pointOf C.X (b ++ a) (fun k => entry C.X w y (π.symm k)) _) _ = _
  rw [entry_pointOf]

/-- The place of the long word carrying the place `j` of the old word. -/
abbrev headPlace (π : Fin w.length ≃ Fin (b ++ a).length) (j : Fin a.length) : Fin w.length :=
  π.symm (Fin.cast List.length_append.symm (Fin.natAdd b.length j))

/-- The head place of a slot of `a` carries its sort. -/
theorem headPlace_get (hπ : ∀ i, (b ++ a).get (π i) = w.get i) (j : Fin a.length) :
    w.get (headPlace π j) = a.get j := by
  rw [← hπ, Equiv.apply_symm_apply]
  simp [List.getElem_append_right]

include C in
/-- **The slot embedding into the old word, then the head diagram and the regular projection, is the slot embedding
into the regular frame at the place the head carries it to.** -/
theorem insertAt_headDiag_injProj (hd : ∀ s ∈ b, s ∉ a) (j : Fin a.length) (s : σ) (h : a.get j = s) :
    F.insertAt a j s h ≫ F.headDiag a b w π hπ ≫ F.injProj w =
      F.slotEmb w (headPlace π j) s ((headPlace_get hπ j).trans h) := by
  apply C.read_injective
  rw [C.read_comp, C.read_comp, read_injProj, read_headDiag, read_insertAt, read_slotEmb]
  have hs : ∀ y, C.slotVal j h (C.headSplit a b w π hπ y).2 =
      C.slotVal (headPlace π j) ((headPlace_get hπ j).trans h) y := by
    intro y
    have e1 := C.entry_eq_slotVal j h (C.headSplit a b w π hπ y).2
    have e2 := C.entry_eq_slotVal (headPlace π j) ((headPlace_get hπ j).trans h) y
    rw [entry_headSplit_snd] at e1
    rw [e1] at e2
    exact eq_of_heq (Sigma.mk.inj e2).2
  ext y x
  simp only [dInd]
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.diagonal_mul]
  simp only [Matrix.diagonal_mul, Matrix.of_apply, Matrix.submatrix_apply, id, graphMat]
  rw [Finset.sum_eq_single (C.headSplit a b w π hπ y).2 (fun z _ hz => by simp [Ne.symm hz]) (by simp), hs y]
  by_cases hw : Regular C.X w y
  · have hb := ((regular_headSplit C hd (π := π) (hπ := hπ) y).mp hw).1
    simp [hw, hb]
  · simp [hw]

end Coords

end FrobCodeFamily

namespace FrameChain

open SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

omit [Fintype σ] [DecidableEq σ] in
/-- The old word at the cast position of `j` is the sort of `j`. -/
theorem oldWord_get_cast {N : ℕ} (s : Fin N → σ) (j : Fin N) :
    (oldWord τ s).get (Fin.cast (sortWord_length _).symm j) = Sum.inl (s j) :=
  sortWord_get (fun i => (Sum.inl (s i) : σ ⊕ τ)) j

/-- **The slot embedding of an old code into a slot of the old word reads as the pin of the slot** on the tuples:
the code at the slot, the constant units of the other COPY codes. -/
theorem mat_insertAt_oldWord : ∀ {N : ℕ} (s : Fin N → σ) (j : Fin N) (x : F.Tup s) (y : F.X (s j)),
    mat ((F.toFrob.sum G M).insertAt (oldWord τ s) (Fin.cast (sortWord_length _).symm j) (Sum.inl (s j))
        (oldWord_get_cast (τ := τ) s j)) ((tupWord F G M s).symm x) (cpt F G M (s j) [] y (ept F G M)) =
      if x j = y then 1 else 0
  | 0, _, j, _, _ => j.elim0
  | N + 1, s, j, x, y => by
    revert y
    refine Fin.cases ?_ (fun j' => ?_) j <;> intro y
    · show mat (𝟙 ((F.toFrob.sum G M).letter (Sum.inl (s 0))) ⊗ₘ
          (F.toFrob.sum G M).wordUnit (oldWord τ fun i => s i.succ))
          (cpt F G M (s 0) (oldWord τ fun i => s i.succ) (x 0) ((tupWord F G M fun i => s i.succ).symm (Fin.tail x)))
          (cpt F G M (s 0) [] y (ept F G M)) = _
      show (if x 0 = y then (1 : ℂ) else 0) * 1 * mat ((F.toFrob.sum G M).wordUnit (oldWord τ fun i => s i.succ))
            ((tupWord F G M fun i => s i.succ).symm (Fin.tail x)) (ept F G M) = _
      rw [mat_wordUnit, mul_one, mul_one]
    · show mat ((F.toFrob.sum G M).unitFront (Sum.inl (s 0)) ((F.toFrob.sum G M).insertAt
          (oldWord τ fun i => s i.succ) (Fin.cast (sortWord_length _).symm j') (Sum.inl (s j'.succ))
          (oldWord_get_cast (τ := τ) (fun i => s i.succ) j')))
          (cpt F G M (s 0) (oldWord τ fun i => s i.succ) (x 0) ((tupWord F G M fun i => s i.succ).symm (Fin.tail x)))
          (cpt F G M (s j'.succ) [] y (ept F G M)) = _
      rw [mat_unitFront, mat_insertAt_oldWord (fun i => s i.succ) j' (Fin.tail x) y]
      rfl

variable (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F) (b : List (σ ⊕ τ))
  (π : Fin C.frameWord.length ≃ Fin (b ++ oldWord τ O.sort).length)
  (hπ : ∀ i, (b ++ oldWord τ O.sort).get (π i) = C.frameWord.get i)

/-- **The pin of a slot of the opening at a point**, as a column: the tuples with that point at that slot
(`slotPoint`). -/
def pinCol (j : Fin (O.n + 2)) (y : F.X (O.sort j)) : Matrix (F.Tup O.sort) Unit ℂ :=
  Matrix.of fun x _ => slotPoint F O.sort j y x

/-- **The head diagram reads the pin of a slot as the slot embedding into the old word, then the head.** -/
theorem headMat_pinCol (j : Fin (O.n + 2)) (y : F.X (O.sort j)) :
    headMat F G M C O b π hπ * pinCol F O j y =
      Matrix.of fun z (_ : Unit) => mat ((F.toFrob.sum G M).insertAt (oldWord τ O.sort)
        (Fin.cast (sortWord_length _).symm j) (Sum.inl (O.sort j)) (oldWord_get_cast (τ := τ) O.sort j) ≫
          head F G M C O b π hπ) z (cpt F G M (O.sort j) [] y (ept F G M)) := by
  ext z u
  rw [Matrix.mul_apply, Matrix.of_apply, mat_comp, Matrix.mul_apply, sum_tup F G M O.sort]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [headMat, Matrix.submatrix_apply, id, mat_insertAt_oldWord, pinCol, Matrix.of_apply, slotPoint]

variable (hd : ∀ x ∈ b, x ∉ oldWord τ O.sort) {k' : ℕ} (R'' : C.FrameResolution k')

include hd in
/-- **The chain of the old reference sends the pin of a slot at a point to the slot embedding of the point at the
place the head carries the slot to** (Lemma 15.17), compressed to the resolution of the regular frame. -/
theorem chainK_pinCol (j : Fin (O.n + 2)) (y : F.X (O.sort j)) :
    chainK F G M C O b π hπ R'' * (O.res.ιᴴ * pinCol F O j y) =
      (Jw F G M C R'')ᴴ * Matrix.of fun z (_ : Unit) => mat ((F.toFrob.sum G M).slotEmb C.frameWord
        (Coords.headPlace π (Fin.cast (sortWord_length _).symm j)) (Sum.inl (O.sort j))
        ((Coords.headPlace_get hπ _).trans (oldWord_get_cast (τ := τ) O.sort j))) z
        (cpt F G M (O.sort j) [] y (ept F G M)) := by
  have hJ : (Jw F G M C R'')ᴴ * frameP F G M C = (Jw F G M C R'')ᴴ := by
    rw [← Jw_range, ← Matrix.mul_assoc, Jw_iso, Matrix.one_mul]
  calc chainK F G M C O b π hπ R'' * (O.res.ιᴴ * pinCol F O j y)
      = (Jw F G M C R'')ᴴ * (headMat F G M C O b π hπ * F.regularProjectionOn O.sort) * pinCol F O j y := by
        rw [chainK, ← O.res.range]
        simp only [Matrix.mul_assoc]
    _ = (Jw F G M C R'')ᴴ * (frameP F G M C * (headMat F G M C O b π hπ * pinCol F O j y)) := by
        rw [← headMat_regular F G M C O b π hπ hd, ← hJ]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [headMat_pinCol, ← Coords.insertAt_headDiag_injProj C hd]
        congr 1
        ext z u
        rw [Matrix.mul_apply, Matrix.of_apply, ← Category.assoc,
          mat_comp _ ((F.toFrob.sum G M).injProj C.frameWord), Matrix.mul_apply]
        rfl

/-- The frame point at the slot `j` of the opening: the point of the old code placed there by the chain. -/
abbrev slotFramePoint (j : Fin (O.n + 2)) : C.X (Sum.inl (O.sort j)) :=
  (Fintype.equivOfCardEq (card_old F G M C O (O.sort j))).symm ⟨j, rfl⟩

/-- **The head of the chain carries the slot `j` of the opening to the place of its frame point.** -/
theorem headPlace_places (j : Fin (O.n + 2)) :
    Coords.headPlace (places F G M C O) (Fin.cast (sortWord_length _).symm j) =
      C.framePos ⟨Sum.inl (O.sort j), slotFramePoint F G M C O j⟩ := by
  apply (places F G M C O).injective
  rw [Coords.headPlace, Equiv.apply_symm_apply]
  simp only [places, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumSigmaDistrib_apply, Equiv.sumComm_apply,
    Sum.swap_inl, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
  ext
  simp [oldPos, slotFramePoint, Fin.val_natAdd]

include hd in
/-- **The chain of the old reference into the regular frame sends the pin of a slot at a point to the slot
embedding of the point at its frame point** (Lemmas 15.17 and 13.19). -/
theorem frameChainOf_pinCol (j : Fin (O.n + 2)) (y : F.X (O.sort j)) :
    (frameChainOf F G M C O R'').K * (O.res.ιᴴ * pinCol F O j y) =
      (Jw F G M C R'')ᴴ * Matrix.of fun (z : (F.toFrob.sum G M).word C.frameWord) (_ : Unit) =>
        C.gmat (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z y := by
  have h := chainK_pinCol F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O)
    (newWord_disjoint F G M C O) R'' j y
  refine h.trans ?_
  have key : ∀ (p p' : Fin C.frameWord.length) (hp : p = p') (h : C.frameWord.get p = Sum.inl (O.sort j))
      (h' : C.frameWord.get p' = Sum.inl (O.sort j)),
      (F.toFrob.sum G M).slotEmb C.frameWord p _ h = (F.toFrob.sum G M).slotEmb C.frameWord p' _ h' := by
    intro p p' hp h h'
    subst hp
    rfl
  congr 1
  ext z u
  rw [Matrix.of_apply, Matrix.of_apply, Coords.gmat, Coords.frameEmb,
    key _ _ (headPlace_places F G M C O j)]
  rfl

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandDecoderSources
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRoot
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRoot
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodReaders

/-!
# The local tensors and the readers of the expansion of a detached node (Section 14.10, Lemma 14.47;
Lemma 14.37)

The expansion of a detached node (`detachedPlusE`) has as local tensors its inclusion, the equality tensor of one leg,
the local tensors of its tree and the equality tensor of two legs (`unitsPos_detachedPlusE`); when the equality
tensors read nothing, its readers are those of the inclusion and of the tree (`varLetters_detachedPlusE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram)

theorem varLetters_readsAt_idLegs : ∀ (off : ℕ) (w : Word) (vb o : ℕ),
    varLetters (Cat.readsAt ws₀ (Cat.idLegs ws₀) off w) vb o = []
  | _, [], _, _ => rfl
  | off, a :: w, vb, o => by
      simp only [PlusCatalogue.readsAt, varLetters, PlusCatalogue.idLegs, List.nil_append]
      exact varLetters_readsAt_idLegs (off + 1) w _ _

/-- **A local tensor with identity legs reads nothing.** -/
theorem varLetters_wrapOcc_idLegs (k : Fin Q.R.signature.coupons) (u v : Word) (vb o : ℕ) :
    varLetters (Cat.wrapOcc ws₀ (Cat.idLegs ws₀) k u v) vb o = [] := by
  simp only [PlusCatalogue.wrapOcc, varLetters, varLetters_readsAt_idLegs, List.nil_append]

/-- **The local tensors of the expansion of a detached node**: its inclusion, the equality tensor of one leg, the
local tensors of its tree, the equality tensor of two legs. -/
theorem unitsPos_detachedPlusE (s : Bool) {lgI lgO lgW : ℕ → Letter → CExpr Q.R.signature}
    (hI : ∀ o a, legPiece (lgI o a) = true) (hO : ∀ o a, legPiece (lgO o a) = true)
    (hW : ∀ o a, legPiece (lgW o a) = true) (kincl kone ktwo : Fin Q.R.signature.coupons) (u v vO uW : Word)
    {tm : CExpr Q.R.signature} (htm : ∀ k g, tm ≠ .comp (.occ k) g) (Ys : List (ℕ × Bool)) (vb o : ℕ) :
    ∃ (o1 v1 o2 v2 : ℕ), unitsPos (detachedPlusE Cat ws₀ s (Cat.wrapOcc ws₀ lgI kincl u v)
        (Cat.wrapOcc ws₀ lgO kone [] vO) tm (Cat.wrapOcc ws₀ lgW ktwo uW []) Ys) vb o =
      (o, vb, (kincl, chainFlags (Cat.readsAt ws₀ lgI 0 u), chainFlags (Cat.readsAt ws₀ lgI u.length v))) ::
        (o1, v1, (kone, chainFlags (Cat.readsAt ws₀ lgO 0 []), chainFlags (Cat.readsAt ws₀ lgO 0 vO))) ::
          (unitsPos tm (vb + (nVars (Cat.wrapOcc ws₀ lgI kincl u v) + nVars (Cat.wrapOcc ws₀ lgO kone [] vO)))
            (o + leafCount (Cat.wrapOcc ws₀ lgI kincl u v) + 1 + leafCount (Cat.wrapOcc ws₀ lgO kone [] vO)) ++
            [(o2, v2, (ktwo, chainFlags (Cat.readsAt ws₀ lgW 0 uW), chainFlags (Cat.readsAt ws₀ lgW uW.length [])))]) := by
  unfold detachedPlusE
  rw [unitsPos_comp_of_not (fun k g e => by cases e), unitsPos_wrapOcc Cat ws₀ hI,
    unitsPos_comp_of_not (fun k g e => by cases e), unitsPos_tensor, unitsPos_tensor, unitsPos_comp_of_not htm,
    unitsPos_wrapOcc Cat ws₀ hO, unitsPos_comp_of_not (fun k g e => by cases e), unitsPos_tensor, unitsPos_tensor,
    unitsPos_wrapOcc Cat ws₀ hW, unitsPos_noOcc (noOccLeaves_crossLeft Cat ws₀ s false Ys),
    unitsPos_noOcc (noOccLeaves_idPorts Cat ws₀ Ys)]
  have e0 : ∀ (p : ℕ × Bool) (a b : ℕ), unitsPos (CExpr.identity (S := Q.R.signature) p) a b = [] := fun _ _ _ => rfl
  have n0 : ∀ p : ℕ × Bool, nVars (CExpr.identity (S := Q.R.signature) p) = 0 := fun _ => rfl
  have l0 : ∀ p : ℕ × Bool, leafCount (CExpr.identity (S := Q.R.signature) p) = 1 := fun _ => rfl
  simp only [e0, n0, l0, List.nil_append, List.append_nil, List.cons_append, Nat.add_zero,
    List.length_nil]
  rw [Nat.add_assoc vb]
  exact ⟨_, _, _, _, rfl⟩

/-- **The readers of the expansion of a detached node** whose equality tensors read nothing are the readers of its
inclusion and of its tree. -/
theorem varLetters_detachedPlusE (s : Bool) (incl one tm two : CExpr Q.R.signature) (Ys : List (ℕ × Bool))
    (hone : ∀ vb o, varLetters one vb o = []) (htwo : ∀ vb o, varLetters two vb o = []) (vb o : ℕ) (x : ℕ × ℕ)
    (v : ℕ) (h : (x, v) ∈ varLetters (detachedPlusE Cat ws₀ s incl one tm two Ys) vb o) :
    (x, v) ∈ varLetters incl vb o ∨
      (x, v) ∈ varLetters tm (vb + (nVars incl + nVars one)) (o + leafCount incl + 1 + leafCount one) := by
  unfold detachedPlusE at h
  simp only [varLetters, List.mem_append, hone, htwo,
    varLetters_eq_nil_noVars _ (cexprNoVars_crossLeft Cat ws₀ s false Ys),
    varLetters_eq_nil_noVars _ (cexprNoVars_idPorts Cat ws₀ Ys), List.not_mem_nil, false_or, or_false] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    have n0 : ∀ p : ℕ × Bool, nVars (CExpr.identity (S := Q.R.signature) p) = 0 := fun _ => rfl
    have l0 : ∀ p : ℕ × Bool, leafCount (CExpr.identity (S := Q.R.signature) p) = 1 := fun _ => rfl
    simp only [n0, l0, Nat.add_zero] at h
    rw [Nat.add_assoc vb] at h
    exact h

end SymPlGH.Paper.Section14Record

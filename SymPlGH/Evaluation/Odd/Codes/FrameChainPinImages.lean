module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainPinPair
public import SymPlGH.Evaluation.Odd.Codes.PlaceImageFactors
public import SymPlGH.Evaluation.Odd.Codes.OuterImageLaws

/-!
# The chain of the old reference sends a pin of the last two slots to the frame product of the images of its points
Lemmas 15.17 and 13.19

Lemma 15.17, Lemma 13.19 (the slot embedding `γ_x`) and Lemma 13.27.

The realized pin of a point pair `t` of the last two slots is the frame product `L_(h_R) h_L` of the images
`h_L = γ_(i_L)(e_(t 0))`, `h_R = γ_(i_R)(e_(t 1))` of its two points at the frame points `i_L`, `i_R` of the two slots
(`FrameChain.frameChainOf_pairPinCol_copyImage`), when the last two codes cross literally.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker
open SymPlGH.Evaluation.Odd.Structure (rightMulM)

namespace FrameChain

open FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)
  (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)

/-- The sorts of the last two slots are those of the slots `n` and `n + 1`. -/
theorem lastTwo_eq_natAdd (j : Fin 2) : Fine.lastTwo O.sort j = O.sort (Fin.natAdd O.n j) := by
  fin_cases j
  · exact (Fine.lastTwo_zero O.sort).trans (congrArg O.sort (Fin.ext rfl))
  · exact (Fine.lastTwo_one O.sort).trans (congrArg O.sort (Fin.ext rfl))

/-- **A point of one of the last two slots as a point of its slot.** -/
def lastTwoPoint (j : Fin 2) (y : F.X (Fine.lastTwo O.sort j)) : F.X (O.sort (Fin.natAdd O.n j)) :=
  cast (congrArg F.X (lastTwo_eq_natAdd F O j)) y

/-- A sigma pair at `a` whose second component is cast along `b = a` equals the pair `⟨b, y⟩`. -/
theorem sigma_cast_mk {α : Type} {β : α → Type} {a b : α} (h : b = a) (y : β b) :
    (⟨a, cast (congrArg β h) y⟩ : Σ x, β x) = ⟨b, y⟩ := by
  subst h
  rfl

/-- The point of the last two slots, as a sigma pair, has the sort of that slot. -/
theorem sigma_lastTwoPoint (j : Fin 2) (y : F.X (Fine.lastTwo O.sort j)) :
    (⟨O.sort (Fin.natAdd O.n j), lastTwoPoint F O j y⟩ : Σ s, F.X s) = ⟨Fine.lastTwo O.sort j, y⟩ :=
  sigma_cast_mk (lastTwo_eq_natAdd F O j) y

/-- **The place of the frame point of one of the last two slots**, numbered among the places of its sort. -/
abbrev lastTwoPlace (j : Fin 2) : Fin (Fintype.card (C.X (Sum.inl (O.sort (Fin.natAdd O.n j))))) :=
  Fintype.equivFin _ (slotFramePoint F G M C O (Fin.natAdd O.n j))

variable {k' : ℕ} (R'' : C.FrameResolution k')

/-- The image of a point at the frame point of a slot, read as a column through the chain. -/
theorem jw_gmat_eq_copyImage (j : Fin (O.n + 2)) (y : F.X (O.sort j)) :
    ((Jw F G M C R'')ᴴ * Matrix.of fun (z : (F.toFrob.sum G M).word C.frameWord) (_ : Unit) =>
        C.gmat (Sum.inl (O.sort j)) (slotFramePoint F G M C O j) z y) =
      Matrix.of fun t (_ : Unit) => R''.copyImage (Sum.inl (O.sort j))
        (Fintype.equivFin _ (slotFramePoint F G M C O j)) y t := by
  ext t u
  simp only [Matrix.of_apply, FrobCodeFamily.Coords.FrameResolution.copyImage, Equiv.symm_apply_apply]
  rw [show R''.image ⟨Sum.inl (O.sort j), y⟩ ⟨Sum.inl (O.sort j), slotFramePoint F G M C O j⟩ =
    R''.ιᴴ * colAt (C.gmat (Sum.inl (O.sort j)) (slotFramePoint F G M C O j)) y from R''.image_mk _ _ _]
  simp only [Jw, colAt, Matrix.of_apply, Matrix.mul_apply]
  rfl

/-- **The chain of the old reference sends a pin of the last two slots to the frame product of the images of its two
points at their frame points** (Lemmas 15.17 and 13.19): `K p_t = L_(h_R) h_L`. -/
theorem frameChainOf_pairPinCol_copyImage
    (hlit : ∀ e i, passageBlock (F.cross (Fine.lastTwo O.sort 1) (Fine.lastTwo O.sort 0)) e i =
      if e = i then 1 else 0)
    (t : F.Tup (Fine.lastTwo O.sort)) :
    (frameChainOf F G M C O R'').K * Fine.pairPinCol O.res t =
      frobeniusLeftAction (C.compMul R''.ι)
          (Matrix.of fun k (_ : Unit) => R''.copyImage (Sum.inl (O.sort (Fin.natAdd O.n 1)))
            (lastTwoPlace F G M C O 1) (lastTwoPoint F O 1 (t 1)) k) *
        Matrix.of fun k (_ : Unit) => R''.copyImage (Sum.inl (O.sort (Fin.natAdd O.n 0)))
            (lastTwoPlace F G M C O 0) (lastTwoPoint F O 0 (t 0)) k := by
  rw [frameChainOf_pairPinCol F G M C O R'' hlit t (lastTwoPoint F O 0 (t 0)) (lastTwoPoint F O 1 (t 1))
    (sigma_lastTwoPoint F O 0 (t 0)) (sigma_lastTwoPoint F O 1 (t 1)),
    jw_gmat_eq_copyImage, jw_gmat_eq_copyImage]

/-- **The right multiplication by the image of a point of one of the last two slots** at a place of its sort. -/
def lastTwoImage (j : Fin 2) (i : Fin (Fintype.card (C.X (Sum.inl (O.sort (Fin.natAdd O.n j))))))
    (x : F.X (Fine.lastTwo O.sort j)) : Matrix (Fin k') (Fin k') ℂ :=
  rightMulM (C.compMul R''.ι) (R''.copyImage (Sum.inl (O.sort (Fin.natAdd O.n j))) i (lastTwoPoint F O j x))

/-- **The images of the points of one of the last two slots at one place are orthogonal idempotents** (Lemma 13.19). -/
theorem lastTwoImage_mul_same (j : Fin 2) (i : Fin (Fintype.card (C.X (Sum.inl (O.sort (Fin.natAdd O.n j))))))
    (x x' : F.X (Fine.lastTwo O.sort j)) :
    lastTwoImage F G M C O R'' j i x * lastTwoImage F G M C O R'' j i x' =
      if x = x' then lastTwoImage F G M C O R'' j i x else 0 := by
  have h := R''.rightMulM_copyImage_mul_same (sum_code_inl_isCopy F G M (O.sort (Fin.natAdd O.n j))) i
    (lastTwoPoint F O j x) (lastTwoPoint F O j x')
  refine h.trans ?_
  by_cases hx : x = x'
  · subst hx
    split_ifs with hc hc2 <;> first | rfl | exact absurd rfl hc | exact absurd rfl hc2
  · have hne : lastTwoPoint F O j x ≠ lastTwoPoint F O j x' := fun e => hx ((cast_inj _).1 e)
    split_ifs with hc <;> first | rfl | exact absurd hc hne

/-- **The images of the points of the last two slots commute** when the two codes cross literally (Section 13). -/
theorem lastTwoImage_comm
    (hlit : ∀ e i, passageBlock (F.cross (Fine.lastTwo O.sort 1) (Fine.lastTwo O.sort 0)) e i =
      if e = i then 1 else 0)
    (iL : Fin (Fintype.card (C.X (Sum.inl (O.sort (Fin.natAdd O.n 0))))))
    (iR : Fin (Fintype.card (C.X (Sum.inl (O.sort (Fin.natAdd O.n 1)))))) (x : F.X (Fine.lastTwo O.sort 0))
    (y : F.X (Fine.lastTwo O.sort 1)) :
    lastTwoImage F G M C O R'' 0 iL x * lastTwoImage F G M C O R'' 1 iR y =
      lastTwoImage F G M C O R'' 1 iR y * lastTwoImage F G M C O R'' 0 iL x := by
  have hl : ∀ e i, passageBlock (F.cross (O.sort (Fin.natAdd O.n 1)) (O.sort (Fin.natAdd O.n 0))) e i =
      if e = i then 1 else 0 := by
    rw [← lastTwo_eq_natAdd F O 1, ← lastTwo_eq_natAdd F O 0]
    exact hlit
  exact (R''.rightMulM_copyImage_comm_of_literal (s := Sum.inl (O.sort (Fin.natAdd O.n 1)))
    (t := Sum.inl (O.sort (Fin.natAdd O.n 0))) (sum_T_inl_literal F G M _ _ hl) iR iL (lastTwoPoint F O 1 y)
    (lastTwoPoint F O 0 x)).symm

end FrameChain

end SymPlGH.Evaluation.Odd.Codes

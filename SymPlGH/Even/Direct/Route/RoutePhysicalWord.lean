module

public import SymPlGH.Even.Direct.Route.RouteWordWire
public import SymPlGH.Even.Direct.ActualTable
public import SymPlGH.Evaluation.Odd.DatumFiniteType
public import SymPlGH.Even.Direct.Even.EvenRouteLetterCup
public import SymPlGH.Util.SharedFacts

/-!
# The chart of a word of letters read on its physical word

Theorem 14.1 (a word of letters is placed on the concatenation of the
physical words of its letters, with the ordered product of their charts), Sections 13 and 14 (Section 13: an
old coupon is a nonzero multiple of the compression of an actual gadget between the physical words of its words).

A placed letter is **physical** for a word `fine`, a current word `current` and coordinates `embed` of the oriented
letters (`PhysicalLetter`) when its typed word has the shores and currents of the physical word of the oriented
letter and its chart is the coordinate isometry read on the colourings. For a word `U` of physical letters the
realized word of `U` is the physical word `wordFine fine U` with the current word `wordCurrent current U`, and the
chart of `U` is the product `wordEmbed` of the coordinates of its letters (`tupleChart_physical`). Hence a map that
is a nonzero multiple of the compression of a bank member between the colourings of the physical words, by the
coordinates of the two words, is a bank member at the charts of the two words (`mem_of_physical`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {n : ℕ}
  {A : SymPlGH.Decision.Spaces.Alphabet (Option (Fin n))}

/-- The index list of a coordinate of the word of a list of letters. -/
def listWordIdx (dim : Option (Fin n) → ℕ) :
    ∀ w : List (Fin n), SymPlGH.Decision.Spaces.Word.Index dim (listWord w) → List ℕ
  | [], _ => []
  | _ :: w, i => i.1.val :: listWordIdx dim w i.2

/-- The entry of a concatenation at a left index is that of the left list. -/
theorem listGetD_append_left {α : Type} (l l' : List α) (d : α) {j : ℕ} (h : j < l.length) :
    (l ++ l').getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The entry of a concatenation at a right index is that of the right list. -/
alias listGetD_append_right := SymPlGH.Shared.listGetD_append_right

/-- Appending functions read off two lists reads off the concatenation. -/
theorem fin_append_getD {α : Type} {m k : ℕ} (f : Fin m → α) (g : Fin k → α) (l l' : List α) (d : α)
    (hm : m = l.length) (hf : ∀ j, f j = l.getD j.val d) (hg : ∀ j, g j = l'.getD j.val d) :
    ∀ j, Fin.append f g j = (l ++ l').getD j.val d := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, hf, Fin.val_castAdd, listGetD_append_left _ _ _ (hm ▸ i.isLt)]
  · rw [Fin.append_right, hg, Fin.val_natAdd, hm, listGetD_append_right]

/-- The fine word of a word headed by `a` starts with the fine word of `a`. -/
theorem wordFine_cons (fine : ℕ → List Bool) (a : Letter) (U : Word) :
    wordFine fine (a :: U) = orFine fine a ++ wordFine fine U := by
  simp [wordFine]

/-- The current word of a word headed by `a` starts with the current of `a`. -/
theorem wordCurrent_cons (current : ℕ → List R.PortCurrent) (a : Letter) (U : Word) :
    wordCurrent R current (a :: U) = orCurrent R current a ++ wordCurrent R current U := by
  simp [wordCurrent]

/-- **A placed letter read on the physical word of an oriented letter** (Theorem 14.1): the typed word of the placed
letter has the shores and currents of the physical word of the oriented letter, and its chart is the coordinate
isometry of the oriented letter read on the colourings. -/
structure PhysicalLetter (B : BankLetters A R) (lo : Letter → Fin n) (fine : ℕ → List Bool)
    (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ) (current : ℕ → List R.PortCurrent) (a : Letter) : Prop where
  length : len (B.word (some (lo a))) = (orFine fine a).length
  shore : ∀ j, shores (B.word (some (lo a))) j = (orFine fine a).getD j.val false
  currLength : (orCurrent R current a).length = (orFine fine a).length
  curr : ∀ j, currents (B.word (some (lo a))) j = currentAt R (orCurrent R current a) j
  chart : ∀ z i, B.chart (some (lo a)) z i = orEmbed embed a i.val (List.ofFn z)

variable (B : BankLetters A R) (lo : Letter → Fin n) (fine : ℕ → List Bool)
  (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → ℂ) (current : ℕ → List R.PortCurrent)

/-- **The realized word of a word of physical letters has the length of its physical word.** -/
theorem len_physical : ∀ U : Word, (∀ a ∈ U, PhysicalLetter B lo fine embed current a) →
    len (B.realization.realize (listWord (U.map lo))) = (wordFine fine U).length
  | [], _ => rfl
  | a :: U, h => by
    have ha := h a List.mem_cons_self
    have hU := len_physical U fun b hb => h b (List.mem_cons_of_mem a hb)
    change len (B.word (some (lo a))) + len (B.realization.realize (listWord (U.map lo))) = _
    rw [wordFine_cons, List.length_append, ha.length, hU]

/-- **The realized word of a word of physical letters has the shores of its physical word.** -/
theorem shores_physical : ∀ U : Word, (∀ a ∈ U, PhysicalLetter B lo fine embed current a) →
    ∀ j, shores (B.realization.realize (listWord (U.map lo))) j = (wordFine fine U).getD j.val false
  | [], _, j => j.elim0
  | a :: U, h, j => by
    have ha := h a List.mem_cons_self
    have hU := shores_physical U fun b hb => h b (List.mem_cons_of_mem a hb)
    change shores (Decision.Spaces.Word.tensor (B.word (some (lo a)))
      (B.realization.realize (listWord (U.map lo)))) j = _
    rw [shores_tensor, wordFine_cons]
    exact fin_append_getD _ _ _ _ false ha.length ha.shore hU j

/-- **The realized word of a word of physical letters has the currents of its physical word.** -/
theorem currents_physical : ∀ U : Word, (∀ a ∈ U, PhysicalLetter B lo fine embed current a) →
    ∀ j, currents (B.realization.realize (listWord (U.map lo))) j = currentAt R (wordCurrent R current U) j
  | [], _, j => j.elim0
  | a :: U, h, j => by
    have ha := h a List.mem_cons_self
    have hU := currents_physical U fun b hb => h b (List.mem_cons_of_mem a hb)
    change currents (Decision.Spaces.Word.tensor (B.word (some (lo a)))
      (B.realization.realize (listWord (U.map lo)))) j = _
    rw [currents_tensor, wordCurrent_cons]
    exact fin_append_getD _ _ _ _ 0 (ha.length.trans ha.currLength.symm) ha.curr hU j

/-- **The chart of a word of physical letters is the product of the coordinates of its letters** on the
consecutive pieces of the physical colouring (Theorem 14.1). -/
theorem tupleChart_physical : ∀ U : Word, (∀ a ∈ U, PhysicalLetter B lo fine embed current a) →
    ∀ z i, B.tupleChart (listWord (U.map lo)) z i =
      wordEmbed fine embed U (listWordIdx A.dim (U.map lo) i) (List.ofFn z)
  | [], _, z, i => by
    have : List.ofFn z = [] := List.ofFn_zero
    rw [this]
    rfl
  | a :: U, h, z, i => by
    have ha := h a List.mem_cons_self
    have hU := tupleChart_physical U fun b hb => h b (List.mem_cons_of_mem a hb)
    obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv (len (B.word (some (lo a))))
      (len (B.realization.realize (listWord (U.map lo))))).surjective z
    obtain ⟨i₁, i₂⟩ := i
    change orderedProductChart (B.chart (some (lo a))) (B.tupleChart (listWord (U.map lo))) (Fin.append x y)
      (i₁, i₂) = wordEmbed fine embed (a :: U) (i₁.val :: listWordIdx A.dim (U.map lo) i₂)
        (List.ofFn (Fin.append x y))
    first | rw [PortPlacement.orderedProductChart_apply_append, ha.chart, hU, List.ofFn_fin_append, wordEmbed] | (rw [PortPlacement.orderedProductChart_apply_append, ha.chart]; dsimp only; rw [hU, List.ofFn_fin_append, wordEmbed])
    have hx : (List.ofFn x).length = (orFine fine a).length := by rw [List.length_ofFn, ha.length]
    rw [← hx, List.take_left, List.drop_left]

/-- **The chart of a word read on the colourings of its physical word**: the product of the coordinates of its
letters. -/
def physicalChart (U : Word) :
    Matrix (Fin (wordFine fine U).length → Fin q ⊕ Fin q)
      (SymPlGH.Decision.Spaces.Word.Index A.dim (listWord (U.map lo))) ℂ :=
  fun z i => wordEmbed fine embed U (listWordIdx A.dim (U.map lo) i) (List.ofFn z)

/-- The colourings of two words of equal length. -/
def colouringCast {m k : ℕ} (h : m = k) : (Fin m → Fin q ⊕ Fin q) ≃ (Fin k → Fin q ⊕ Fin q) :=
  (finCongr h).arrowCongr (Equiv.refl _)

/-- **The chart of a word of physical letters is its physical chart**, read on the realized colourings. -/
theorem tupleChart_eq_physicalChart (U : Word) (hU : ∀ a ∈ U, PhysicalLetter B lo fine embed current a) :
    B.tupleChart (listWord (U.map lo)) =
      (physicalChart (A := A) lo fine embed U).submatrix
        (colouringCast (len_physical B lo fine embed current U hU)) id := by
  ext z i
  rw [tupleChart_physical B lo fine embed current U hU]
  exact congrArg _ (List.ofFn_congr (len_physical B lo fine embed current U hU) z)

/-- **A multiple of the compression of a bank member between physical words by the coordinates of two words of
physical letters is a bank member at the charts of the two words** (Section 13 and Theorem 14.1). -/
theorem mem_of_physical {U V : Word} (hU : ∀ a ∈ U, PhysicalLetter B lo fine embed current a)
    (hV : ∀ a ∈ V, PhysicalLetter B lo fine embed current a)
    {N : Matrix (Fin (wordFine fine V).length → Fin q ⊕ Fin q) (Fin (wordFine fine U).length → Fin q ⊕ Fin q) ℂ}
    (hN : N ∈ R.currentCodeMapBank (fun j => (wordFine fine U).getD j.val false)
      (fun j => (wordFine fine V).getD j.val false) (fun j => currentAt R (wordCurrent R current U) j)
      (fun j => currentAt R (wordCurrent R current V) j)
      (1 : Matrix (Fin (wordFine fine U).length → Fin q ⊕ Fin q) (Fin (wordFine fine U).length → Fin q ⊕ Fin q) ℂ)
      (1 : Matrix (Fin (wordFine fine V).length → Fin q ⊕ Fin q) (Fin (wordFine fine V).length → Fin q ⊕ Fin q) ℂ))
    (c : P.field.K) (hc : c ≠ 0)
    {M : Matrix (SymPlGH.Decision.Spaces.Word.Index A.dim (listWord (V.map lo)))
      (SymPlGH.Decision.Spaces.Word.Index A.dim (listWord (U.map lo))) ℂ}
    (hM : M = P.field.complexEmbedding c •
      ((physicalChart (A := A) lo fine embed V)ᴴ * N * physicalChart (A := A) lo fine embed U)) :
    M ∈ R.currentCodeMapBank (shores (B.realization.realize (listWord (U.map lo))))
      (shores (B.realization.realize (listWord (V.map lo))))
      (currents (B.realization.realize (listWord (U.map lo))))
      (currents (B.realization.realize (listWord (V.map lo))))
      (B.tupleChart (listWord (U.map lo))) (B.tupleChart (listWord (V.map lo))) := by
  have hX := len_physical B lo fine embed current U hU
  have hY := len_physical B lo fine embed current V hV
  have hN' := R.currentCodeMapBank_recastCuts hN hX hY
    (funext fun j => (shores_physical B lo fine embed current U hU j).symm)
    (funext fun j => (shores_physical B lo fine embed current V hV j).symm)
    (funext fun j => (currents_physical B lo fine embed current U hU j).symm)
    (funext fun j => (currents_physical B lo fine embed current V hV j).symm)
    (colouringCast hX) (colouringCast hY)
    (Matrix.submatrix_one_equiv (colouringCast hX)) (Matrix.submatrix_one_equiv (colouringCast hY))
  have h := R.currentCodeMapBank_smul
    (R.compress_mem (B.tupleChart_mem _).1 (B.tupleChart_mem _).2 hN') c hc
  rw [hM]
  convert h using 2
  rw [tupleChart_eq_physicalChart B lo fine embed current U hU,
    tupleChart_eq_physicalChart B lo fine embed current V hV, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

end SymPlGH.Record.Direct

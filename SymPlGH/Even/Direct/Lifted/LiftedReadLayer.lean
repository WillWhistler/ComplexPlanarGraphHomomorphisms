module

public import SymPlGH.Even.Direct.Lifted.LiftedRowSlots

/-!
# A read layer reads its letter at the lifts

Lemma 14.34, read at the lifts.

A read layer reads only at its piece: the identities of the other ports read nothing (`readsAtL_idLayer`) and pass
the input on (`readsAtL_readLayer_pre`); the piece reads its letter at the position of the input after its first
piece (`readsAtL_readPiece`). So a read layer at a port that occurs once in its row reads its letter when its variable
holds the position of the row at the letter (`readsAtL_readLayer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {d : ℕ} (ws : WordProgram)
  (sm : Fin R₀.letters → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool)

/-- The identities of a read layer off its port read nothing. -/
theorem readsAtL_idLayer (piece : CExpr R₀.signature) :
    ∀ (row : List (ℕ × Bool)), q0 ∉ row → ∀ (y : List (Fin d)) (U : List (Fin R₀.letters)) (A : SelWord RT),
      ReadsAtL (RT := RT) ws sm (readLayer e0 addr q0 piece row) y U A
  | [], _, _, _, _ => trivial
  | q :: row, h, y, U, A => by
      have hq : q ≠ q0 := fun e => h (e ▸ List.mem_cons_self)
      simp only [readLayer, hq, ↓reduceIte]
      exact ⟨trivial, readsAtL_idLayer piece row (fun h' => h (List.mem_cons_of_mem _ h')) _ _ _⟩

/-- The identities of a read layer before its port pass the input on. -/
theorem readsAtL_readLayer_pre (piece : CExpr R₀.signature) (rest : List (ℕ × Bool)) :
    ∀ (pre : List (ℕ × Bool)), q0 ∉ pre → ∀ (y : List (Fin d)) (U : List (Fin R₀.letters)) (A : SelWord RT),
      ReadsAtL (RT := RT) ws sm (readLayer e0 addr q0 piece rest) y (U.drop (rowWord ws addr pre).length)
        (A.drop (rowWord ws addr pre).length) →
      ReadsAtL (RT := RT) ws sm (readLayer e0 addr q0 piece (pre ++ rest)) y U A
  | [], _, y, U, A, h => by simpa [rowWord] using h
  | q :: pre, hpre, y, U, A, h => by
      have hq : q ≠ q0 := fun e => hpre (e ▸ List.mem_cons_self)
      simp only [List.cons_append, readLayer, hq, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      have hv : nVars (CExpr.identity (S := R₀.signature) (portAt addr q)) = 0 := by simp [nVars, CExpr.varKinds]
      rw [hv, List.drop_zero]
      refine readsAtL_readLayer_pre piece rest pre (fun h' => hpre (List.mem_cons_of_mem _ h')) y _ _ ?_
      simp only [rowWord_cons, List.length_append, inLen] at h ⊢
      simpa [List.drop_drop, Nat.add_comm] using h

/-- **A read piece reads its letter at the position of the input after its first piece.** -/
theorem readsAtL_readPiece (a : Fin R₀.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (hx : (portWordAt ws u.2.1).length = 1) (y : List (Fin d)) (U : List (Fin R₀.letters)) (A : SelWord RT)
    (hU : U[(portWordAt ws u.1).length]? = some a) (hsm : sm a = false)
    (hy : y.head?.map Fin.val = some (RT.posOf A (portWordAt ws u.1).length)) :
    ReadsAtL (RT := RT) ws sm (readPiece a u) y U A := by
  have hv0 : ∀ q, nVars (CExpr.identity (S := R₀.signature) q) = 0 := fun q => by simp [nVars, CExpr.varKinds]
  have hvr : nVars (CExpr.read (S := R₀.signature) a) = 1 := by simp [nVars, CExpr.varKinds]
  simp only [readPiece, ReadsAtL, inLen, hv0, List.drop_zero, hx, true_and, and_true]
  rw [nVars_comp_eq, hv0, hvr]
  refine ⟨?_, hsm, ?_⟩
  · rw [List.take_one, List.head?_drop, hU]; rfl
  · have : (List.take (0 + 1) y).head? = y.head? := by cases y <;> rfl
    rw [this, hy]
    simp [RecordDatum.posOf, List.getElem?_drop]

/-- **A read layer at a port occurring once in its row reads its letter** (Lemma 14.34 at the lifts): its variable holds
the position of the input at the letter of its piece, the letter off the summed letters. -/
theorem readsAtL_readLayer (a : Fin R₀.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (hx : (portWordAt ws u.2.1).length = 1) (pre post : List (ℕ × Bool)) (hpre : q0 ∉ pre) (hpost : q0 ∉ post)
    (v : Fin d) (U : List (Fin R₀.letters)) (A : SelWord RT)
    (hU : U[(rowWord ws addr pre).length + (portWordAt ws u.1).length]? = some a) (hsm : sm a = false)
    (hv : v.val = RT.posOf A ((rowWord ws addr pre).length + (portWordAt ws u.1).length)) :
    ReadsAtL (RT := RT) ws sm (readLayer e0 addr q0 (readPiece a u) (pre ++ q0 :: post)) [v] U A := by
  refine readsAtL_readLayer_pre ws sm e0 addr q0 _ _ pre hpre _ _ _ ?_
  simp only [readLayer, ↓reduceIte]
  refine ⟨?_, readsAtL_idLayer ws sm e0 addr q0 _ post hpost _ _ _⟩
  have hl : (portWordAt ws u.1).length < inLen ws (readPiece (S := R₀.signature) a u) := by
    simp only [readPiece, inLen, hx]; omega
  have hvp : nVars (readPiece (S := R₀.signature) a u) = 1 := by simp [readPiece, nVars, CExpr.varKinds]
  rw [hvp]
  refine readsAtL_readPiece ws sm a u hx _ _ _ ?_ hsm ?_
  · rw [List.getElem?_take_of_lt hl, List.getElem?_drop]; exact hU
  · simp only [List.take_succ_cons, List.take_zero, List.head?_cons, Option.map_some, hv]
    simp [RecordDatum.posOf, List.getElem?_take_of_lt hl, List.getElem?_drop, Nat.add_comm]

end SymPlGH.Record.Direct

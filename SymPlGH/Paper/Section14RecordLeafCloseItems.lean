module

public import SymPlGH.Paper.Section14RecordLeafChains

/-!
# The closing of a string against its dual, entry by entry (proof of Lemma 14.23)

The closing of the string of a list of items against its dual (`slCloseItems`) is a loop over the items, each writing
at most one node of the program (the dual of its node for the direct passage) and two closing nodes. As for the
closings of the removed crossings (`slStubCloses_eq`), the state before the item `j` is read off the first `j`
items (`chainProg`, `chainForm`, `chainNear`), and the closing of the item `j` stands after the letters of the items
after it, read on the current program (`slCloseItems_eq`), for every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH

/-- The chain of a list of items: the items as entries with no key. -/
def itemsChain (V : List (ℕ × Bool)) : List (ℕ × ℕ × Bool) := V.map fun x => (0, x.1, x.2)

/-- **The letter of the closing of the item `j`**: after the letters of the items after it. -/
def closeItemAt (w : WordProgram) (i₀ : ℕ) (V : List (ℕ × Bool)) (j : ℕ) : ℕ :=
  i₀ + slLetters (chainProg w (itemsChain V) j) (V.drop (j + 1))

theorem chainProg_zero (w : WordProgram) (Z : List (ℕ × ℕ × Bool)) : chainProg w Z 0 = w := by
  simp [chainProg, chainDuals]

/-- **The closing of a string against its dual, item by item.** -/
theorem slCloseItems_eq (i₀ : ℕ) : ∀ (V : List (ℕ × Bool)) (r : Record) (f : BVForm),
    slCloseItems i₀ V (r, f) =
      ({ r with program := chainProg r.program (itemsChain V) V.length
                exprs := r.exprs ++ ((itemsChain V).mapIdx fun j z => closeNodes (chainForm r.exprs.length f j)
                  (closeItemAt r.program i₀ V j) (chainNear r.program (itemsChain V) j z)).flatten },
        chainForm r.exprs.length f V.length)
  | [], r, f => by
    simp [slCloseItems, chainProg, chainDuals, chainForm, itemsChain]
  | x :: V, r, f => by
    obtain ⟨p, inv⟩ := x
    rw [slCloseItems]
    simp only [closeStep]
    rw [slCloseItems_eq i₀ V]
    have hZ : itemsChain ((p, inv) :: V) = (0, p, inv) :: itemsChain V := rfl
    have hi : i₀ + slLetters r.program V = closeItemAt r.program i₀ ((p, inv) :: V) 0 := by
      simp [closeItemAt, chainProg_zero, hZ]
    rw [hi]
    simp only [Record.pushExprs_eq_with, List.length_append, List.length_cons, hZ, List.mapIdx_cons,
      List.flatten_cons]
    have hf0 : chainForm r.exprs.length f 0 = f := rfl
    have hat : ∀ j, closeItemAt (chainProg r.program ((0, p, inv) :: itemsChain V) 1) i₀ V j =
        closeItemAt r.program i₀ ((p, inv) :: V) (j + 1) := by
      intro j
      simp only [closeItemAt, hZ, chainProg_succ, List.drop_succ_cons]
    refine Prod.ext ?_ ?_
    · simp only
      have e1 := chainProg_one r.program (0, p, inv) (itemsChain V)
      have e2 := chainNear_zero r.program (0, p, inv) (itemsChain V)
      simp only at e1 e2
      rw [← e1, chainProg_succ]
      congr 1
      simp only [List.append_assoc, closeNodes, hf0, ← e2]
      congr 2
      refine congrArg (fun g => (List.mapIdx g (itemsChain V)).flatten) ?_
      funext j y
      simp only [List.length_cons, List.length_nil]
      rw [show r.exprs.length + (0 + 1 + 1) = r.exprs.length + 2 from rfl, chainForm_succ, chainNear_succ, ← hat,
        e1]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have := chainForm_succ r.exprs.length f V.length
      rw [← this]

end SymPlGH.Paper.Section14Record

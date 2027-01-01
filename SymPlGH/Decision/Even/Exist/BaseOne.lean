module

public import SymPlGH.Decision.Even.CertBase

/-!
# The cubes at the source one when every exposed path is (1, 1)

Theorem 42.1 (for test 2 the whole letters, field packets and bank letters are based at one by
Section 14. All interior path changes occur inside these letters), with the cube of Section 14. When
every listed letter of an even certificate has the source path `(1, 1)`, the laws of the table (`RoleLaws`) give the
laws of the dual cubes, the source-1 cubes and the based decoders (`BaseLaws`): the cube of a letter is its cube at
the crossing of the source one; the crossing equals the crossing of `H` at the colours, so the cube of the dual letter
follows from the two mate equations by `LetterCube.dual` with the symmetry of the four-cycle (`crossingEntry_symm`);
and every word of listed letters chains from the source one back to it (`one_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {R : EvenRoles}

/-- **A word of letters with the path `(1, 1)` chains from the source one back to it.** -/
theorem one_chain (W : Word) (h : ∀ a ∈ W, rolePath R a.1 = (1, 1)) : PathChain (rolePath R) 1 W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    have e : letterPathOf (rolePath R) a = (1, 1) := by
      simp [letterPathOf, h a (by simp)]
    rw [PathChain, e]
    exact ⟨rfl, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

/-- **The laws of the dual cubes, the source-1 cubes and the based decoders from the laws of the table**, when every
listed letter has the source path `(1, 1)` and the input words of the decoders use listed letters. -/
theorem base_one (r : RoleLaws s lay A R) (p : ∀ x < R.letters.length, rolePath R x = (1, 1))
    (d : ∀ D ∈ R.decoders, ∀ a ∈ D.2.2.1, a.1 < R.letters.length) : BaseLaws s lay R A := by
  let H := hadOf lay.P ((evenAug s lay).mat A R.hslot)
  have eq : ∀ y x k l : Fin lay.P,
      sigmaR s lay A R 1 k.val l.val y.val x.val = crossingEntry H k.val l.val y.val x.val :=
    fun y x k l => r.cross _ _ _ _ k.isLt l.isLt y.isLt x.isLt
  have both : ∀ a : Letter, a.1 < R.letters.length →
      LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true)
        a (sigmaR s lay A R 1) (sigmaR s lay A R 1) := by
    rintro ⟨x, b⟩ hx
    have h : LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true)
        (x, false) (sigmaR s lay A R 1) (sigmaR s lay A R 1) := by
      have c := r.cube x hx
      rw [show (R.letter x).2.2.2.2.2.1 = 1 from congrArg Prod.fst (p x hx),
          show (R.letter x).2.2.2.2.2.2 = 1 from congrArg Prod.snd (p x hx)] at c
      exact c
    cases b with
    | false => exact h
    | true =>
      have c : LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true)
          (x, false) (crossingEntry H) (crossingEntry H) := by
        unfold LetterCube at *
        simp only [eq] at h
        exact h
      have u := c.dual (r.mate false (x, false) hx) (r.mate true (x, false) hx)
        (crossingEntry_symm H) (crossingEntry_symm H)
      unfold LetterCube
      simp only [eq]
      exact u
  have all : ∀ a : Letter, a.1 < R.letters.length →
      LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) a
        (sigmaR s lay A R (letterPathOf (rolePath R) a).1)
        (sigmaR s lay A R (letterPathOf (rolePath R) a).2) := by
    intro a ha
    simpa [letterPathOf, p _ ha] using both a ha
  exact ⟨fun x hx => all (x, true) hx, all, fun D hm => one_chain _ fun a ha => p _ (d D hm a ha), both⟩

end SymPlGH.Decision.Even.Exist

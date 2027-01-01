module

public import SymPlGH.Decision.Bounded.Test
public import SymPlGH.Decision.Bounded.ShapeNorm
public import SymPlGH.Decision.Compile.Bal.Graded.PrimBound

/-!
# The bound of a branch from a computed list of certificates

Theorem 45.2: the finite preprocessing selects one finite list of shapes
for each terminal problem, and at FRT at least one passes by completeness. Here a branch comes with a
computable list `xs b c` of certificates at each code, before completion by `fill`, which at FRT contains
a certificate that completes to a valid one with a true sentence (`Covered`). The bound of the branch is
the largest size of a listed certificate (`maxCost`, `maxCost_primrec`, `le_maxCost`). The specification
with this bound (`resize`) has the soundness of the given one, since soundness does not read the bound
(`resize_soundB`, `resize_soundBP`), and it is complete with its bound (`resize_completeB`). The bounded
test still runs over every certificate of size at most the new bound, not only over the list.

Conversely, completeness with a computable bound gives coverage by the list `tyEnum` of all certificates
of size at most the bound (`covered_of_completeB`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounded

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Branch SymPlGH.Algorithm.Language

/-- **Coverage of a branch by lists of certificates** (Theorem 45.2: at FRT at least one passes by
completeness): at every code of the branch `b` denoting a sheet of FRT, some certificate of the list
`xs b c`, completed by `fill`, is valid and has a true sentence at the described numbers. -/
def Covered (sp : Branch → BoundedSpec) (xs : ∀ b, SheetCode → List (sp b).cert.denote)
    (b : Branch) : Prop :=
  ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = b →
    Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ x ∈ xs b c, (sp b).valid c ((sp b).fill x) = true ∧
        ((sp b).sent c ((sp b).fill x)).Holds (envOf L)

/-- **The largest size of the values of a list**, zero for the empty list. -/
def maxCost (τ : Ty) (l : List τ.denote) : ℕ :=
  (l.map (tyNorm τ)).foldr max 0

/-- `maxCost` is primitive recursive as a function of the tuple of its arguments. -/
theorem maxCost_primrec (τ : Ty) : Primrec (maxCost τ) :=
  Primrec.list_foldr (Primrec.list_map Primrec.id ((tyNorm_primrec τ).comp Primrec.snd).to₂)
    (Primrec.const 0) (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- The norm of every member of a list is at most its maximum cost. -/
theorem le_maxCost {τ : Ty} {l : List τ.denote} {x : τ.denote} (h : x ∈ l) :
    tyNorm τ x ≤ maxCost τ l :=
  le_foldr_max (List.mem_map.2 ⟨x, h, rfl⟩)

/-- **Coverage from bounded completeness** (for Theorem 43.9): at every code of the branch denoting a sheet
with FRT, some certificate of size at most the bound, hence in the list `tyEnum` of the certificates of
size at most the bound, is valid with a true sentence. -/
theorem covered_of_completeB {spec : Branch → BoundedSpec} {b : Branch} (h : BranchCompleteB spec b) :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = b →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ x ∈ tyEnum (spec b).cert ((spec b).size c), (spec b).valid c ((spec b).fill x) = true ∧
          ((spec b).sent c ((spec b).fill x)).Holds (envOf L) := by
  intro c S L hb hd hs hf hl
  obtain ⟨x, hx, hv, hh⟩ := h c S L hb hd hs hf hl
  exact ⟨x, mem_tyEnum _ x _ hx, hv, hh⟩

section Resize

variable (sp : Branch → BoundedSpec) (xs : ∀ b, SheetCode → List (sp b).cert.denote)
  (hx : ∀ b, Computable (xs b))

/-- **The specification bounded by the listed certificates** (Theorem 45.2): at
each branch the bound is the largest size of a certificate of the list, and the certificates, their
completion, validity and sentence are those of `sp`. -/
def resize (b : Branch) : BoundedSpec :=
  { sp b with
    size := fun c => maxCost (sp b).cert (xs b c)
    size_computable := (maxCost_primrec _).to_comp.comp (hx b) }

/-- Soundness of a branch does not read its bound. -/
theorem resize_soundB {b : Branch} (h : BranchSoundB sp b) : BranchSoundB (resize sp xs hx) b := h

/-- Soundness of a sorted branch given Lemma 45.1 does not read its bound. -/
theorem resize_soundBP {b : Branch} (h : BranchSoundBP sp b) : BranchSoundBP (resize sp xs hx) b := h

/-- **Completeness with the bound of the lists** (Theorem 45.2): a listed certificate that passes has
size at most the largest size of the list. -/
theorem resize_completeB {b : Branch} (h : Covered sp xs b) : BranchCompleteB (resize sp xs hx) b := by
  intro c S L hb hd hs hf hl
  obtain ⟨x, hm, hv, hh⟩ := h c S L hb hd hs hf hl
  exact ⟨x, le_maxCost hm, hv, hh⟩

end Resize

end SymPlGH.Decision.Bounded

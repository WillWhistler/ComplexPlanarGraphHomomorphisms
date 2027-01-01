module

public import SymPlGH.Decision.Bounded.Test
public import SymPlGH.Decision.Bounded.Fill

/-!
# Branches whose certificates are shapes

Theorem 45.2 for the branches tested by the word problem of Section 43 (ungraded):
the certificate is a shape, completed by its universal diagram lists (`Shape.fillUniv`), and its sentence
is `Shape.compileV` with the linear tests of the branch. `ofBranchSpec` turns a branch specification with
a size bound into a `BoundedSpec`; soundness and completeness transfer
(`branchSoundB_of`, `branchSoundBP_of`, `branchCompleteB_of`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounded

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Branch SymPlGH.Algorithm.Language

/-- **A shape branch with a size bound.** -/
def ofBranchSpec (sp : BranchSpec) (size : SheetCode → ℕ) (hsize : Computable size) : BoundedSpec where
  cert := Prog.shapeT
  fill := Shape.fillUniv
  fill_computable := Shape.fillUniv_computable
  valid := sp.valid
  valid_computable := sp.valid_computable
  sent c s := Shape.compileV (s : Shape) (sp.tests c s)
  sent_computable := (Shape.compileV_code_computable.comp (Computable.pair Computable.snd
      (sp.tests_computable : Computable fun p : SheetCode × Shape => sp.tests p.1 p.2))).of_eq fun _ => rfl
  size := size
  size_computable := hsize

variable {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec} {b : Branch}
  {size : SheetCode → ℕ} {hsize : Computable size}

/-- A sound branch whose specification is the shape specification of its branch data is sound on
    the bounded route. -/
theorem branchSoundB_of (he : spec b = ofBranchSpec (sps b) size hsize) (h : BranchSound branchOf sps b) :
    BranchSoundB spec b := by
  unfold BranchSoundB
  rw [he]
  intro c S x L hb hd hS hL hv hh
  exact h c S (x : Shape) L hb hd hS hL hv hh

/-- **Bounded completeness of a shape branch**: at FRT a shape of size at most the bound whose
completion by its universal lists is valid with a true sentence. -/
theorem branchCompleteB_of (he : spec b = ofBranchSpec (sps b) size hsize)
    (h : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = b →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ s : Shape, tyNorm Prog.shapeT s ≤ size c ∧ (sps b).valid c s.fillUniv = true ∧
          (s.fillUniv.compileV ((sps b).tests c s.fillUniv)).Holds (envOf L)) :
    BranchCompleteB spec b := by
  unfold BranchCompleteB
  rw [he]
  exact h

end SymPlGH.Decision.Bounded

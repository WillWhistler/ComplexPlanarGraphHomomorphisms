module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRowHolds

/-!
# The runs of the shaded doubled leaf: the face `W` after the rotations, on the record of the move (proof of
Lemma 14.23)

From the record of the start of the row with the program and the expressions of the record after the move
(`Record.slRrE r' d`), the two rotations of the content of `W` lead to a record with the facts of the row whose face
`W` reads `S_u B S_h ρ A` through the re-rooting and holds the rotated content of `W` (`slRotStage_holds`). Its
program and expressions are those of the record after the move, as for the record after the box.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Holds

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The face `W` after the two rotations, on the program and the expressions of the record after the move**: a
record with the facts of the row, the trees and the program of the start of the row, whose face `W` reads
`S_u B S_h ρ A` re-keyed and holds the rotated content of `W`. -/
theorem slRotStage_holds (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (x : Input D) (r r' : Record) (d : ℕ) (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hPG : PlusInv Cat K (r.slGrow d)) (hFCG : FaceCover Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') :
    ∃ s₂ : Record, Record.WrapFacts Cat K s₂ ∧ s₂ = { r.slRrE r' d with faces := s₂.faces } ∧
      s₂.faces.length = r.faces.length ∧
      Record.faceReading (s₂.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
        (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ∧
      Record.faceContent s₂ (Section14Record.faceOf r (r.graph.L d)) = (r.slRf₂ ops d).2.node ∧
      (∀ f, f ≠ Section14Record.faceOf r (r.graph.L d) →
        s₂.faces.getD f ([], [], 0) = (r.slRrE r' d).faces.getD f ([], [], 0)) ∧
      Record.NoOcc Cat K s₂ r.program.length r'.program.length := by
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have h : SLShape r d := slShape_of_denotes hde hu hI hA
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨ms, hms⟩ := Record.slProgram_extends hI d
  have hPE : Cat.ProgExt r.program (r.slProgram d) := by
    rw [hms]; exact ⟨hCat _ ms hI.backward, ⟨ms, rfl⟩, hI.backward⟩
  have hcovr : Record.Covered Cat K r := fun e he =>
    PlusCatalogue.nodeCovered_prefix Cat hPE K hK e (hI.exprsBelow e he) (hPG.covered e he)
  have hR₂ := Record.slRf₂_extends_out ops test scale hop
  have hE₀₂ : (r.slRf₀ d).1.Extends (r.slRf₂ ops d).1 :=
    slExt_trans (slRotItems_extends ops _ _) (slRotItems_extends ops _ _)
  obtain ⟨m₂, hm₂⟩ := (slExt_trans hE₀₂ hR₂).program
  have hRp : ∃ more, r'.program = r.slProgram d ++ more := ⟨m₂, hm₂⟩
  have hRe : ∃ new, r'.exprs = r.exprs ++ new := (slExt_trans hE₀₂ hR₂).exprs
  have hEr : r.Extends r' :=
    slExt_trans (slExt_trans (program_extends' r (r.slProgram d) (Record.slProgram_extends hI d)) hE₀₂) hR₂
  obtain ⟨-, hFC₀, -⟩ := Record.slHead_links (Cat := Cat) hI h hCat hNew hK htr (Record.slGrow_growInv hK hI hon d)
    hPG hFCG hRp hRe hI'.backward (lt_of_le_of_lt (Nat.zero_le _) hWE.W_lt)
  have hO : OldExprs K r' := ⟨hI'.backward, hI'.exprsBelow, hI'.typed, hK⟩
  have F₀ := Record.slRrE_wrapFacts (Cat := Cat) hI h hK hO hcov' hEr hFC₀
  have hfl0 : 0 < r.faces.length := lt_of_le_of_lt (Nat.zero_le _) hWE.W_lt
  have hno₀ := Record.slRrE_noOcc (Cat := Cat) (d := d) hI h hCat hNew hK hF hI'.backward hcovr hEr hfl0
  obtain ⟨-, s₂, -, -, F₂, hsh₂, hfl₂, hrd₂, hcon₂, hoth₂, -, hno₂, -⟩ :=
    Record.slRot_wrap (Cat := Cat) ops hI h hWE hK (hWL _) (hOW _) F₀ hEr hR₂ hno₀ le_rfl
  exact ⟨s₂, F₂, hsh₂, hfl₂, hrd₂, hcon₂, hoth₂, hno₂⟩

end Holds

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Cover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivBareCover
public import SymPlGH.Paper.Section14RecordPlusRunsCupSubFaceCover

/-!
# The subdivision of the contraction keeps the cover of the faces (Lemma 14.8, Lemma 14.23)

When the moved interval has no piece, the subdivision has the diagram of the re-rooted view
(`m2RotView_faceCover_bare`); otherwise it is a subdivision by cups and a crossing of the re-rooted view
(`Record.CupSub`, `Record.CupChain`) whose ports are those of the chain of cups at the face of the cups and the old
ones elsewhere (`M2CupCover`), and it covers its faces (`Record.CupChain.face_cover`). So the subdivision keeps the
cover of the faces (`m2SubdivCover_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The subdivision with pieces is a subdivision by cups and a crossing of the re-rooted view**, with the ports of
the chain of cups at the face of the cups, and elsewhere the old ports, covered as before when the view is covered
and free of the new nodes, when the view covers its faces. -/
def M2CupCover : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) →
    ∀ r₁, m2Core (r.m2RotView ops d) d = some r₁ → RunInvCore K r₁ →
    RunInvCore K (m2RotStage ops r d) → (r.m2RotView ops d).ContentItems K →
    (∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord) →
    PlusInv Cat K (r.m2RotView ops d) → FaceCover Cat K (r.m2RotView ops d) →
    ∀ rs, m2Subdiv (r.m2RotView ops d) d = some rs → intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ [] →
    ∃ (fa fW u L K₀ Y A : ℕ) (tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)) (CF : List (ℕ × ℕ)) (X' : CExpr Pd.R.signature)
      (W₁ Wc W₂ : List (ℕ × Bool)),
      Record.CupSub Cat K ((r.m2RotView ops d).m2Relab d) rs fa fW u L K₀ Y A tr CF ∧
      Record.CupChain Cat K ((r.m2RotView ops d).m2Relab d) rs fa fW u L K₀ Y A X' W₁ Wc W₂ ∧
      (∀ t, rs.exprLegs K (Record.faceContent rs fa) = some ([], t) →
        Cat.ports rs.program t = seqPorts W₁ Wc W₂ Wc.length) ∧
      Cat.pLen rs.program (W₁ ++ W₂) = (Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) fa).length ∧
      (∀ f < ((r.m2RotView ops d).m2Relab d).faces.length, f ≠ fa → ∀ t,
        rs.exprLegs K (Record.faceContent rs f) = some ([], t) →
        Cat.pLen rs.program (Cat.ports rs.program t) =
          (Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) f).length ∧
        (∀ q < ((r.m2RotView ops d).m2Relab d).program.length,
          Record.PortCoverB Cat K ((r.m2RotView ops d).m2Relab d) rs.program q (Cat.ports rs.program t)
            (Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) f)
            ((Record.tgtF Cat K ((r.m2RotView ops d).m2Relab d) f).map (WPos.content f))) ∧
        ∀ q, ((r.m2RotView ops d).m2Relab d).program.length ≤ q → q < rs.program.length →
          ∀ w ∈ Cat.ports rs.program t, portOccs (Cat.plusProgram rs.program) (Cat.flatAddr rs.program q) w = [])

/-- **The subdivision keeps the cover of the faces**, from its description as a subdivision by cups and a crossing
when the interval has a piece. -/
theorem m2SubdivCover_of (hcup : M2CupCover Cat Kt K letters decs PM ops) :
    M2SubdivCover Cat Kt K letters decs PM ops := by
  intro Dt _ _ st r nm d facts hF hCat hNew hK hWL hOW r₁ hcore hC₁ hC hCI hCW hP hc rs hs _
  by_cases hps : intervalPieces ((r.m2RotView ops d).m2Fz d) = []
  · exact m2RotView_faceCover_bare ops facts hC hK hCat hNew hCI hP hc hs hps
  · obtain ⟨fa, fW, u, L, K₀, Y, A, tr, CF, X', W₁, Wc, W₂, H, C, hA, hlenA, hO⟩ :=
      hcup st r nm d facts hF hCat hNew hK hWL hOW r₁ hcore hC₁ hC hCI hCW hP hc rs hs hps
    exact C.face_cover H hA hlenA hO

end SymPlGH.Paper.Section14Record

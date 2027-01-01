module

public import SymPlGH.Paper.Section14PlusRotNodeSimCI
public import SymPlGH.Paper.Section14PlusRotSideCounts

/-!
# The step of the simulation at the map of a rotated form from the shapes and the chains of its sides (Lemma 14.36)

At the legs of the discs of a record, the conditions `RotSideOK` of the two sides of the map of a rotated form follow
from the counts of the earlier nodes (`PartsCount`), the shape of the items of the sides (one wire in the source and in
the target of a side that is a map `β`, none for an identity) and the agreement of the transport of each side with its
chain (`rotSideOK_of`). So the step of the induction at the node (`nodeSimStepCI'_rotMap_of`) needs, besides the
regrouping of the disc (`hRG`) and the valuations (`hne`, `hA`), only the shapes (`hwire`) and the chains (`hchain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {d : ℕ}

/-- **The step of the simulation at the map of a rotated form** (`NodeSimStepCI'`) at the legs of the discs of a
record, from the regrouping of its disc (`hRG`), the shapes of the items of its sides (`hwire`), the agreement of the
transport of each side that is a map `β` with its chain (`hchain`), and the valuations (`hne`, `hA`). -/
theorem nodeSimStepCI'_rotMap_of (Dt : PTData P.R.signature d) (A : Set (PlusVarKey → Option (Fin d)))
    {dimE : ℕ → ℕ} (F : KitAtTransFold Cat dimE) (G : List ℕ) (cands : Bool → List Letter)
    (legT : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (jA jI : Bool → ℕ → ℕ) {i tR tL j k : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hRG : ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece P)) (dk : List PlusVarKey) (c : CExpr P.R.signature),
      rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some dJ) i tR tL j k = some Δ' →
      rotMapRegrouped Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some dJ) i tR tL j k = some c →
      ∀ ρ α,
        Dt.denC P.X (Cat.plusProgram r.program) ρ (flatten Cat r.program (Δ'.term (plusKinds Cat r.program))) α
            (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI i tR tL j k dk) =
          Dt.denC P.X (Cat.plusProgram r.program) ρ c α
            (rotRegroupedKeys Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI i tR tL j k dk))
    (hwire : ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL,
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
        (itemsWord r.program cRt.2) oR →
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
        (itemsWord r.program cLt.2) oL →
      ((∀ sp, oR = some sp → ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧ (oR = none → cR.1 = [] ∧ cRt.2 = [])) ∧
        ((∀ sp, oL = some sp → ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b]) ∧ (oL = none → cL.1 = [] ∧ cLt.2 = [])))
    (hchain : ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL ss,
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
        (itemsWord r.program cRt.2) oR →
      SideSpec Cat r.program (Record.discLeg Cat K r) K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
        (itemsWord r.program cLt.2) oL →
      seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL (rotPorts Cat r.program cJ.1) 1
        ((rotPorts Cat r.program cJ.1).length - 1) = some ss →
      ∀ (isR : Bool) (sp : RotSide P) (N M : ℕ), (if isR then oR else oL) = some sp → sp.incl.src = [(N, true)] →
        sp.adj.tgt = [(M, true)] → ∀ ρ, ∀ α ∈ A,
        Dt.denC P.X (Cat.plusProgram r.program) ρ
            (bendE Cat r.program (dualPorts (Cat.ports r.program cJ.1)) N M
              (Cat.transF r.program (dualPorts (Cat.ports r.program cJ.1)) M)) α
            (transFKeys i isR 0 (dualPorts (Cat.ports r.program cJ.1)).length) =
          Dt.denC P.X (Cat.plusProgram r.program) ρ
            (rotChainE Cat r.program sp.side sp.incl (ss.map (if isR then Prod.fst else Prod.snd)) sp.adj
              (rotPorts Cat r.program cJ.1)) α
            (rotChainKeys (Record.discLeg Cat K r) i isR (Cat.ports r.program cJ.1).length
              (rotPorts Cat r.program cJ.1).length jA jI (some sp)))
    (hne : A.Nonempty)
    (hA : ∀ (dJ Δ' : Disc Letter (Section14Composite.Piece P)) (dk : List PlusVarKey) (α : PlusVarKey → Option (Fin d)),
      rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some dJ) i tR tL j k = some Δ' →
      dk.length = plusVarCount (flatten Cat r.program (dJ.term (plusKinds Cat r.program))) →
      (∃ (ρ : Dt.H) (m : DenMat Dt), Dt.denC P.X (Cat.plusProgram r.program) ρ
          (flatten Cat r.program (Δ'.term (plusKinds Cat r.program))) α
          (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI i tR tL j k dk) = some m ∧
        m.2.2 ≠ 0) →
      (∃ α'' ∈ A, ∀ key ∈ dk, α'' key = α key) →
      ∃ α' ∈ A, ∀ key ∈ rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI i tR tL j k dk,
        α' key = α key) :
    NodeSimStepCI' Cat K r.program Dt P.X A legT (Record.discLeg Cat K r) (r.exprLegs K) G cands
      (rotTextKeys Cat r.program (r.exprLegs K))
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) jA jI) i (.rotMap tR tL j k) := by
  refine nodeSimStepCI'_rotMap Cat K r.program Dt A F (r.exprLegs K) G cands legT (Record.discLeg Cat K r) jA jI
    i tR tL j k hRG ?_ hne hA
  intro env penv envK envKP _ hC _ lR lL lJ cJ cR cL cLt cRt oR oL ss xR xL e1 e2 e3 f1 f2 f3 f4 f5 hn sR sL hss hxR
    hxL
  have hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt := ⟨hi, lR, lL, lJ, e1, e2, e3, f1, f2, f3, f4, f5, hn⟩
  obtain ⟨⟨wR, nR⟩, ⟨wL, nL⟩⟩ := hwire cJ cR cL cLt cRt hnode oR oL sR sL
  have hch := hchain cJ cR cL cLt cRt hnode oR oL ss sR sL hss
  refine ⟨rotSideOK_of Cat Dt A cands hi jA jI true (c₁ := cJ.1) (oO := oL) sR hss ((hC tR).1 xR hxR).symm wR nR
      (fun sp N M h => hch true sp N M h), ?_⟩
  exact rotSideOK_of Cat Dt A cands hi jA jI false (c₁ := cJ.1) (oO := oR) sL hss ((hC tL).1 xL hxL).symm wL nL
    (fun sp N M h => hch false sp N M h)

end SymPlGH.Paper.Section14Record

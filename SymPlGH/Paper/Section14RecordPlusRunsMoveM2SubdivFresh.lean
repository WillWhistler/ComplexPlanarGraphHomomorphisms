module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupTrace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshOpt
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover

/-!
# The occurrences of the content with its cups (Lemma 14.8, Lemma 14.40)

Every occurrence of the content of the face of `ra` after the subdivision, the renamed old content `X'` with the cups
placed, is chained to an occurrence of the old content or stands at the target of the cups (`fresh_chainE`); an
occurrence of the old content is an old occurrence whose letters trace to themselves (`traceR_block_old`,
`m2Subdiv_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Every occurrence of a content with a chain of cups is chained to one of the content or stands at the target.** -/
theorem fresh_chainE {ws : WordProgram} {X' : CExpr P.R.signature} {W₁ Wc W₂ : List (ℕ × Bool)} {Q : ℕ}
    (hQ : 0 < Cat.qLen ws Q) {Inh : OccBlock → Prop} (hInh : ∀ B, OccAtO Cat ws X' 0 Q B → Inh B) :
    FreshRep (Cat := Cat) (ws := ws) (Cat.chainE ws X' (cupSeq W₁ Wc W₂ Wc.length)) Inh
      (W₁ ++ Wc ++ dualPorts Wc ++ W₂) Q := by
  have h := FreshRep.cupSeq (x := X') (P1 := W₁) (Ys := Wc) (P2 := W₂) hQ (FreshRep.base X' (W₁ ++ W₂) Q)
    Wc.length le_rfl
  have e : seqPorts W₁ Wc W₂ Wc.length = W₁ ++ Wc ++ dualPorts Wc ++ W₂ := by simp [seqPorts]
  rw [e] at h
  exact h.mono hInh

/-- **The letters of an occurrence of the content trace to themselves.** -/
theorem traceR_block_old {ws : WordProgram} {x : CExpr P.R.signature} {ss : List PlusCatalogue.CupData} {Q : ℕ}
    {B : OccBlock} (hB : OccAtO Cat ws x 0 Q B) (p : ℕ) :
    Cat.traceR ws (Cat.plusProgram ws) x ss (blockLetter (Cat.plusProgram ws) Q B p) =
      .inl (blockLetter (Cat.plusProgram ws) Q B p) :=
  PlusCatalogue.traceR_old _ x ss _ (by have := (occAtO_leaf_range hB).2; simpa [blockLetter] using this)

variable {v rs : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

/-- **The occurrences of the content of the face of `ra` with its cups**, for an old node of positive length: each
is chained to an old occurrence of the old content, whose letters trace to themselves, or stands at the target. -/
theorem m2Subdiv_fresh (hCat : Cat.FlatRename) (hB : Backward v.program) {fa : ℕ} {W₁ Wc W₂ : List (ℕ × Bool)}
    {ss : List PlusCatalogue.CupData}
    (htag : Record.tagF Cat K rs fa = Cat.chainE rs.program (renameP (extRen Cat v rs) (Record.tagF Cat K (v.m2Relab d) fa))
      (cupSeq W₁ Wc W₂ Wc.length)) {q : ℕ} (hq : q < v.program.length)
    (hpos : 0 < Cat.qLen rs.program (Cat.flatAddr rs.program q)) :
    FreshRep (Cat := Cat) (ws := rs.program) (Record.tagF Cat K rs fa)
      (fun B => OccAt (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) fa)
          (Cat.flatAddr (v.m2Relab d).program q) B ∧
        ∀ p, Cat.traceR rs.program (Cat.plusProgram rs.program) (renameP (extRen Cat v rs)
            (Record.tagF Cat K (v.m2Relab d) fa)) ss
            (blockLetter (Cat.plusProgram (v.m2Relab d).program) (Cat.flatAddr (v.m2Relab d).program q) B p) =
          .inl (blockLetter (Cat.plusProgram (v.m2Relab d).program) (Cat.flatAddr (v.m2Relab d).program q) B p))
      (W₁ ++ Wc ++ dualPorts Wc ++ W₂) (Cat.flatAddr rs.program q) := by
  rw [htag]
  refine fresh_chainE hpos fun B hB' => ⟨(m2Subdiv_occ_ren hs hCat hB hq _ B).mp hB', fun p => ?_⟩
  rw [← m2Subdiv_letterEq hs hCat hB hq B p]
  exact traceR_block_old hB' p

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTurns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoRecord
public import SymPlGH.Paper.Section14RecordPlusPorts

/-!
# The turn slots of the private reading at the ordinary word nodes of a record (Section 14.10; Lemma 14.37)

At a record, the oracle table of the evaluation expression at a word node sent by the site map to a word node of `D⁺`
has the shape of the oracle table of `D⁺` there (`privTurnAt_shape_record`): every reference of the private table
reads, under the member of its offset, the word of the related public reference in the decorated program of the walk
of `D⁺` (`Record.plusP0R`), with its labels read as labels of the private copies of their variables (`varOf`), in the
decorated program of the evaluation expression (`Record.privP0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)

/-- **The oracle table of the evaluation expression of a record at an ordinary word node has the shape of the oracle
table of `D⁺`** at the word node of `D⁺` that the site map gives: its references read the public words of the related
references with the labels of the private copies of their variables, under the members of the two offsets, when every
table of the node is a transport and no cap of the node is on a rail word. -/
theorem privTurnAt_shape_record (varOf : ℕ → ℕ) (r : Record) (hflat : Cat.flat r.program = flatD wl r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (rail : Letter → Bool) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he' : e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (hmap : Record.privSiteMap Cat Ev K starts r e' = some e)
    (hT : ∀ l s t, e.2.2 = .table l s t → l = Cat.transLabel)
    (hrail : ∀ q, e.2.2 = .cap q → railWord rail (portWordAt (Record.evalProgram Cat Ev K r) q) = false) :
    SelShape (fun j' m' j m => (Record.privP0 Cat Ev wl K starts varOf r).word j' =
        ((Record.plusP0R Cat wl K r).word j).map (relabelLetterD fun p => (varOf p.1, p.2)) ∧ m' = e'.1 ∧ m = e.1)
      (privTurnAt (Record.evalProgram Cat Ev K r) rail Cat.transLabel slL dlL cb
        (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length e'.1 e'.2.2)
      (wordTurnAt (Cat.plusProgram r.program) Cat.transLabel (Record.plusDecoProgram Cat wl K r).length e.1
        e.2.2) := by
  obtain ⟨he, hN⟩ := privSiteMap_spec Cat Ev K starts r hst hsP hsQ he' hmap
  have hev := plusProgram_append_privIsl Cat Ev K r
  have hlPd : (Record.plusDecoProgram Cat wl K r).length = (Cat.plusProgram r.program).length := by
    have h := congrArg List.length (eraseDecorated_recordPlusDeco Cat wl K r hflat)
    unfold eraseDecorated at h
    rw [List.length_mapIdx] at h
    exact h
  have hlPd' : (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).length =
      (Cat.plusProgram r.program ++ Record.privIsl Cat Ev K r).length := by
    rw [length_privDecoPrefix, length_privPlusDeco, hlPd, List.length_append]
  have hw : ∀ j < (Cat.plusProgram r.program).length,
      (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r) (Record.privIsl Cat Ev K r)).word j =
        ((Record.plusDecoProgram Cat wl K r).word j).map (relabelLetterD fun p => (varOf p.1, p.2)) := by
    intro j hj
    unfold privDecoPrefix
    rw [DecoProgram.word_append _ _ (by rw [length_privPlusDeco, hlPd]; exact hj), word_privPlusDeco]
  have hpb : (Record.plusD Cat K r).PortsBelow (Cat.plusProgram r.program).length :=
    Record.plusWith_portsBelow Cat (Record.runStarts Cat K r) K r hwt hcov
  have hpe := portsBelow_of_mem_wordNodes _ _ 0 0 hpb e he
  have hports : (∀ q, e.2.2 = .cup q → q.1 < (Cat.plusProgram r.program).length) ∧
      (∀ q, e.2.2 = .cap q → q.1 < (Cat.plusProgram r.program).length) ∧
      ∀ l s t, e.2.2 = .table l s t → t.1 < (Cat.plusProgram r.program).length := by
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun l s t hq => ?_⟩
    · rw [hq] at hpe; exact hpe
    · rw [hq] at hpe; exact hpe
    · rw [hq] at hpe; exact hpe.2
  have hlab : Record.privExtraLab Cat Ev K starts varOf r e' =
      (fun p : ℕ × ℕ => (varOf p.1, p.2)) (Record.wordExtraLab Cat K r e) := by
    unfold Record.privExtraLab
    rw [hmap]
  have hrail' : ∀ q, e.2.2 = .cap q →
      railWord rail (portWordAt (Cat.plusProgram r.program ++ Record.privIsl Cat Ev K r) q) = false := by
    intro q hq
    rw [hev]
    exact hrail q hq
  have H := privTurnAt_shape (Cat.plusProgram r.program) (Record.privIsl Cat Ev K r) rail Cat.transLabel slL dlL cb
    (Record.plusDecoProgram Cat wl K r) (privDecoPrefix (Record.privPlusDeco Cat wl K varOf r)
      (Record.privIsl Cat Ev K r)) hlPd hlPd' (fun p => (varOf p.1, p.2)) hw
    (Record.wordExtraLab Cat K r) (Record.privExtraLab Cat Ev K starts varOf r) (Record.plusD Cat K r)
    (Record.evalWith Cat Ev K starts r).2 he he' hN.symm hlab hports hT hrail'
  rw [hev] at H
  exact H

end SymPlGH.Paper.Section14Record

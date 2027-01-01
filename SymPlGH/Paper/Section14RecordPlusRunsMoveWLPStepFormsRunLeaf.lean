module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunBigon
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunEmit
public import SymPlGH.Paper.Section14RecordMoveWLPEmission

/-!
# The runs of the emitted vector of the unshaded doubled leaf (Lemma 14.11, (B2), (B5); proof of Lemma 14.23)

The run of the emission (`Record.leafRun`) aligns the stored form of the bigon (a rotation), emits the vector of the
term (`emitStep`) and rotates it once more. At a record `R` extending the record after the run, whose nodes have
their expansions, with the runs through the rotation maps and with no shared leaf in any node, the form of the
emitted vector has the runs of its map against its node, from those of the stored form of the bigon; the codes of its
map are new codes, of nodes written by the run, followed by those of the map of the bigon (`Record.leafRun_formAtX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- The codes of an identity are none. -/
theorem codesAt_ident {R : Record} (hE : Record.ExpOK Cat K R) {j p : ℕ} (he : R.exprs[j]? = some (.ident p)) :
    codesAt (Record.nodeTagged Cat K R j) 0 = [] := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  have e : Record.nodeTagged Cat K R j = .identity (Cat.flatAddr R.program p, false) := by
    apply nodeTagged_eq_of_plusAt
    rw [plusAt_eq Cat _ K R _ hj, hej]; rfl
  rw [e]; rfl

/-- The emission only appends to the program and the expressions. -/
theorem emitStep_extends (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    s.Extends (emitStep ops cT side s f).1 := by
  unfold emitStep
  split
  · exact Record.extends_refl_mg s
  · exact ⟨⟨_, by rw [Record.pushExprs_program']⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩

/-- **The emission on the forms** (see the head of the file): the emitted form lies below the expressions, and at a
later record its runs follow from those of the aligned form, with the codes of the gathering map of the other wire
before those of the aligned map. -/
theorem emitStep_formAtX (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm)
    (hb : f.map < s.exprs.length ∧ f.node < s.exprs.length) :
    ((emitStep ops cT side s f).2.map < (emitStep ops cT side s f).1.exprs.length ∧
        (emitStep ops cT side s f).2.node < (emitStep ops cT side s f).1.exprs.length) ∧
      ∀ R : Record, (emitStep ops cT side s f).1.Extends R → Record.ExpOK Cat K R →
      (∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
        0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length) →
      (∀ c, Record.NoShOcc Cat K R c) →
      Record.FormAtX Cat K R f.map f.node → Record.TgtNodesAt K R f.node →
      Record.FormAtX Cat K R (emitStep ops cT side s f).2.map (emitStep ops cT side s f).2.node ∧
        Record.TgtNodesAt K R (emitStep ops cT side s f).2.node ∧
        ∃ W, codesAt (Record.nodeTagged Cat K R (emitStep ops cT side s f).2.map) 0 =
          W ++ codesAt (Record.nodeTagged Cat K R f.map) 0 ∧ W.Nodup ∧
          ∀ x ∈ W, s.exprs.length ≤ (legOfCode x).1 ∧ (legOfCode x).1 < (emitStep ops cT side s f).1.exprs.length := by
  unfold emitStep
  split
  · refine ⟨hb, fun R _ _ _ _ X T => ⟨X, T, [], rfl, List.nodup_nil, by simp⟩⟩
  rename_i m hm
  set n := s.exprs.length with hn
  set s' : Record := { s with program := s.program ++ emitWords K s.program.length m (f.sideWire !side) } with hs'
  have hn' : s'.exprs.length = n := rfl
  rcases ho : f.sideWire !side with _ | a
  · -- without another wire
    have hlen : (s'.pushExprs (emitNodes ops side (cT m) n f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none)).exprs.length = n + 7 := by
      rw [Record.pushExprs_length]; simp [emitNodes, hn']
    refine ⟨by rw [hlen]; simp only [emitForm]; omega, fun R hR hE hpos hNS X T => ?_⟩
    have hget : ∀ i (e : ENode), (emitNodes ops side (cT m) n f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none)[i]? = some e → R.exprs[n + i]? = some e :=
      fun i e h => getElem?_of_pushExprs (s := s') hR h
    have e1 := hget 1 _ rfl
    have e3 := hget 3 _ rfl
    have e4 := hget 4 _ rfl
    have e5 := hget 5 _ rfl
    have e6 := hget 6 _ rfl
    have e0 := hget 0 _ rfl
    rw [Nat.add_zero] at e0
    have hfm : f.map < n := hb.1
    cases side
    · simp only [emitNodes, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        at e0 e1 e3 e4 e5 e6
      have e2 := hget 2 (.mtensor f.map (n + 1)) rfl
      obtain ⟨Xe, hc⟩ := formAtX_emitNone hE hpos e0 e2 (by omega) (by omega) e3 e4 e5 e6 (hNS _)
      refine ⟨Xe, tgtNodesAt_emitNone hE.typed e2 (by omega) (by omega) e3 e4 e6 (tgtNodesAt_map X T)
        (tgtNodesAt_ident hE.typed e1), [], ?_, List.nodup_nil, by simp⟩
      simp only [emitForm]
      rw [hc, codesAt_ident hE e1, List.append_nil, List.nil_append]
    · simp only [emitNodes, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ] at e0 e1 e3 e4 e5 e6
      have e2 := hget 2 (.mtensor (n + 1) f.map) rfl
      obtain ⟨Xe, hc⟩ := formAtX_emitNone hE hpos e0 e2 (by omega) (by omega) e3 e4 e5 e6 (hNS _)
      refine ⟨Xe, tgtNodesAt_emitNone hE.typed e2 (by omega) (by omega) e3 e4 e6 (tgtNodesAt_ident hE.typed e1)
        (tgtNodesAt_map X T), [], ?_, List.nodup_nil, by simp⟩
      simp only [emitForm]
      rw [hc, codesAt_ident hE e1, List.nil_append]
  · -- with another wire
    have hlen : (s'.pushExprs (emitNodes ops side (cT m) n f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a))).exprs.length = n + 9 := by
      rw [Record.pushExprs_length]; simp [emitNodes, hn']
    refine ⟨by rw [hlen]; cases side <;> simp only [emitForm] <;> simp <;> omega, fun R hR hE hpos hNS X T => ?_⟩
    have hget : ∀ i (e : ENode), (emitNodes ops side (cT m) n f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a))[i]? = some e → R.exprs[n + i]? = some e :=
      fun i e h => getElem?_of_pushExprs (s := s') hR h
    have e0 := hget 0 _ rfl
    rw [Nat.add_zero] at e0
    have e1 := hget 1 _ rfl
    have e2 := hget 2 _ rfl
    have e3 := hget 3 _ rfl
    have e5 := hget 5 _ rfl
    have e6 := hget 6 _ rfl
    have e7 := hget 7 _ rfl
    have e8 := hget 8 _ rfl
    have hfm : f.map < n := hb.1
    have key : ∀ (W₁ : List ℕ), W₁.Nodup → (∀ x ∈ W₁, (legOfCode x).1 = n) →
        ∃ W, W₁ ++ codesAt (Record.nodeTagged Cat K R f.map) 0 = W ++ codesAt (Record.nodeTagged Cat K R f.map) 0 ∧
          W.Nodup ∧ ∀ x ∈ W, s.exprs.length ≤ (legOfCode x).1 ∧ (legOfCode x).1 < n + 9 :=
      fun W₁ h1 h2 => ⟨W₁, rfl, h1, fun x hx => by rw [h2 x hx]; omega⟩
    cases side
    · simp only [emitNodes, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ] at e1
      have e4 := hget 4 (.mtensor f.map (n + 3)) rfl
      obtain ⟨Xe, k, hc⟩ := formAtX_emitSome hE hpos false e0 e1 e2 e4 (by omega) (by omega) e5 e6 e7 e8 (hNS _)
      obtain ⟨hW, hWg⟩ := codesAt_wrapOcc_legTag (Cat := Cat) R.program n k
        (Cat.flatW (legWord R.program [s.program.length + 2])) (Cat.flatW (legWord R.program [s.program.length + 2]))
      obtain ⟨W, hWe, hWn, hWb⟩ := key _ hW hWg
      refine ⟨Xe, tgtNodesAt_emitSome hE.typed e4 (by omega) (by omega) e5 e6 e8 (tgtNodesAt_map X T)
        (tgtNodesAt_ident hE.typed e3), W, ?_, hWn, fun x hx => by simp only [emitForm]; rw [hlen]; exact hWb x hx⟩
      simp only [emitForm, Bool.false_eq_true, ↓reduceIte]
      rw [hc, codesAt_ident hE e3, List.append_nil, ← hWe]
    · simp only [emitNodes, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ] at e1
      have e4 := hget 4 (.mtensor (n + 3) f.map) rfl
      obtain ⟨Xe, k, hc⟩ := formAtX_emitSome hE hpos true e0 e1 e2 e4 (by omega) (by omega) e5 e6 e7 e8 (hNS _)
      obtain ⟨hW, hWg⟩ := codesAt_wrapOcc_legTag (Cat := Cat) R.program n k
        (Cat.flatW (legWord R.program [s.program.length + 2])) (Cat.flatW (legWord R.program [s.program.length + 2]))
      obtain ⟨W, hWe, hWn, hWb⟩ := key _ hW hWg
      refine ⟨Xe, tgtNodesAt_emitSome hE.typed e4 (by omega) (by omega) e5 e6 e8 (tgtNodesAt_ident hE.typed e3)
        (tgtNodesAt_map X T), W, ?_, hWn, fun x hx => by simp only [emitForm]; rw [hlen]; exact hWb x hx⟩
      simp only [emitForm, ↓reduceIte]
      rw [hc, codesAt_ident hE e3, List.nil_append, ← hWe]

/-- **The form of the emitted vector has the runs of its map against its node** (see the head of the file). -/
theorem Record.leafRun_formAtX (cT : ℕ → ℕ) (r : Record) (d : ℕ)
    (hb : (r.bigonForm d).map < r.exprs.length ∧ (r.bigonForm d).node < r.exprs.length) :
    r.Extends (r.leafRun ops cT d).1 ∧
      ((r.leafRun ops cT d).2.map < (r.leafRun ops cT d).1.exprs.length ∧
        (r.leafRun ops cT d).2.node < (r.leafRun ops cT d).1.exprs.length) ∧
      ∀ R : Record, (r.leafRun ops cT d).1.Extends R → Record.ExpOK Cat K R →
      (∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
        0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length) →
      Record.RotRunsAt Cat K R → (∀ c, Record.NoShOcc Cat K R c) →
      Record.FormAtX Cat K R (r.bigonForm d).map (r.bigonForm d).node → Record.TgtNodesAt K R (r.bigonForm d).node →
      Record.FormAtX Cat K R (r.leafRun ops cT d).2.map (r.leafRun ops cT d).2.node ∧
        Record.TgtNodesAt K R (r.leafRun ops cT d).2.node ∧
        ∃ W, codesAt (Record.nodeTagged Cat K R (r.leafRun ops cT d).2.map) 0 =
          W ++ codesAt (Record.nodeTagged Cat K R (r.bigonForm d).map) 0 ∧ W.Nodup ∧
          ∀ x ∈ W, r.exprs.length ≤ (legOfCode x).1 ∧ (legOfCode x).1 < (r.leafRun ops cT d).1.exprs.length := by
  set A := r.leafAligned ops d with hA
  have SA : WFormStage Cat K (r, r.bigonForm d) A := wlpRotStep_stage ops r (r.bigonForm d) hb _
  obtain ⟨hbE, HE⟩ := emitStep_formAtX (Cat := Cat) ops cT (r.hubSide d) A.1 A.2 SA.below
  have extAE : A.1.Extends (emitStep ops cT (r.hubSide d) A.1 A.2).1 := emitStep_extends ops cT (r.hubSide d) A.1 A.2
  have SL : WFormStage Cat K ((emitStep ops cT (r.hubSide d) A.1 A.2).1, (emitStep ops cT (r.hubSide d) A.1 A.2).2) (r.leafRun ops cT d) :=
    wlpRotStep_stage ops (emitStep ops cT (r.hubSide d) A.1 A.2).1 (emitStep ops cT (r.hubSide d) A.1 A.2).2 hbE _
  refine ⟨SA.ext.trans_mg (extAE.trans_mg SL.ext), SL.below, fun R hR hE hpos RA hNS X T => ?_⟩
  have hRE : (emitStep ops cT (r.hubSide d) A.1 A.2).1.Extends R := SL.ext.trans_mg hR
  have hRA : A.1.Extends R := extAE.trans_mg hRE
  obtain ⟨XA, TA, WA, cA, nA, lA⟩ := (SA.runs R hRA hE RA).2 X T (hNS _)
  obtain ⟨XE, TE, WE, cE, nE, lE⟩ := HE R hRE hE hpos hNS XA TA
  obtain ⟨XL, TL, WL, cL, nL, lL⟩ := (SL.runs R hR hE RA).2 XE TE (hNS _)
  have le₁ := SA.ext.length_le
  have le₂ := extAE.length_le
  have le₃ := SL.ext.length_le
  refine ⟨XL, TL, WL ++ (WE ++ WA), by rw [cL, cE, cA, List.append_assoc, List.append_assoc], ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨nL, List.nodup_append.mpr ⟨nE, nA, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      have := (lE x hx).1; have := (lA y hy).2; rw [hxy] at *; simp only at *; omega
    · intro x hx y hy hxy
      have := (lL x hx).1
      rcases List.mem_append.mp hy with hy | hy
      · have := (lE y hy).2; rw [hxy] at *; simp only at *; omega
      · have := (lA y hy).2; rw [hxy] at *; simp only at *; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := lL x hx; simp only at *; omega
    rcases List.mem_append.mp hx with hx | hx
    · have := lE x hx; simp only at *; omega
    · have := lA x hx; simp only at *; omega

end SymPlGH.Paper.Section14Record

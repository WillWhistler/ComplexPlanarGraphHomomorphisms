module

public import SymPlGH.Paper.Section14PlusWrapFoldCross

/-!
# A crossing choice from a compressed transition table

The ordinary table suffices when the initial map of directions is the identity.
For a crossing at the inside boundary the program additionally reads one finite
table of maps of the codes, indexed by the final state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)

variable {Q S H Cls : Type} [Fintype H] [DecidableEq H] [Fintype S] [DecidableEq S] [Fintype Cls]
  {eQ : BitEncoding Q} {r' nD : ℕ}
  (tabP : Program Q (WrapEffect H (S × (Fin nD → Fin nD))) eQ (finTypeBits _))
  (insideP : Program Q H eQ (finTypeBits H)) (initP : Program Q S eQ (finTypeBits S))
  (lastP : Program Q (S → Fin nD → Fin nD) eQ (finTypeBits _))
  (hrC : Fintype.card Cls * nD ^ nD ≤ r') (clOf : S → Cls)

/-- The map at the inside boundary acts first on the code of the enclosed disc. -/
def plusWrapCrossTableP : Program Q (Fin r') eQ (finBitEncoding r') :=
  (ofFiniteDomain _ (finBitEncoding r') (fun z =>
    let r := (z.1 z.2.1).2 (z.2.2.1, id)
    plusWrapChoiceOf hrC (clOf r.1) (r.2 ∘ z.2.2.2 r.1))).comp
    (tabP.fanout (insideP.fanout (initP.fanout lastP)))

variable {A B : Type} (outer : B → H → H) (readB : B → H → A) (next : A → S → S)
  (step : A → S → Fin nD → Fin nD)

theorem plusWrapCrossTableP_run (q : Q) (bs : List B)
    (ht : tabP.run q = WrapEffect.ofList outer readB (plusWrapFoldUpd next step) bs) :
    (plusWrapCrossTableP tabP insideP initP lastP hrC clOf).run q =
      let l := WrapEffect.labels outer readB bs (insideP.run q)
      let s := threadNext next l (initP.run q)
      plusWrapChoiceOf hrC (clOf s) (threadRun next step l (initP.run q) ∘ lastP.run q s) := by
  simp only [plusWrapCrossTableP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, ht,
    WrapEffect.ofList, plusWrapFold_foldl]
  rfl

theorem plusWrapCrossTableP_nil (q : Q) (ht : tabP.run q = WrapEffect.empty) :
    (plusWrapCrossTableP tabP insideP initP lastP hrC clOf).run q =
      plusWrapChoiceOf hrC (clOf (initP.run q)) (lastP.run q (initP.run q)) := by
  simp only [plusWrapCrossTableP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, ht, WrapEffect.empty]
  rfl

theorem plusWrapCrossTableP_id (q : Q) (hl : ∀ s, lastP.run q s = id) :
    (plusWrapCrossTableP tabP insideP initP lastP hrC clOf).run q =
      (plusWrapTableChooseP tabP insideP initP hrC clOf).run q := by
  simp only [plusWrapCrossTableP, plusWrapTableChooseP, Program.comp_run, Program.fanout_run,
    ofFiniteDomain_run, hl, Function.comp_id]

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V]
  (hD : nD ≤ r') (dir : Fin r' → V) (top : Fin r' → P)
  {vi vw : V} {ki kw : P}

/-- Both parts of the choice at a nonzero crossing wrap. -/
theorem plusWrapCrossTableP_act (q : Q) (bs : List B)
    (ht : tabP.run q = WrapEffect.ofList outer readB (plusWrapFoldUpd next step) bs)
    (h : WrapCrossActs hD dir top next step (lastP.run q) K vi ki
      (WrapEffect.labels outer readB bs (insideP.run q)) (initP.run q) vw kw)
    (hw : vw ≠ 0) :
    ∃ f : Fin nD → Fin nD,
      (plusWrapCrossTableP tabP insideP initP lastP hrC clOf).run q =
        plusWrapChoiceOf hrC
          (clOf (threadNext next (WrapEffect.labels outer readB bs (insideP.run q)) (initP.run q))) f ∧
      WrapCodeAct hD dir top K f vw vi kw ki := by
  exact ⟨_, plusWrapCrossTableP_run tabP insideP initP lastP hrC clOf outer readB next step q bs ht, h.run hw⟩

/-- The ordinary choice table with no separate crossing at the inside. -/
theorem plusWrapTableChooseP_act (q : Q) (bs : List B)
    (ht : tabP.run q = WrapEffect.ofList outer readB (plusWrapFoldUpd next step) bs)
    (h : WrapCrossActs hD dir top next step (fun _ => id) K vi ki
      (WrapEffect.labels outer readB bs (insideP.run q)) (initP.run q) vw kw)
    (hw : vw ≠ 0) :
    ∃ f : Fin nD → Fin nD,
      (plusWrapTableChooseP tabP insideP initP hrC clOf).run q =
        plusWrapChoiceOf hrC
          (clOf (threadNext next (WrapEffect.labels outer readB bs (insideP.run q)) (initP.run q))) f ∧
      WrapCodeAct hD dir top K f vw vi kw ki := by
  exact ⟨_, plusWrapTableChooseP_run tabP insideP initP hrC clOf outer readB next step q bs ht, h.run hw⟩


end SymPlGH.Paper.Section14Record

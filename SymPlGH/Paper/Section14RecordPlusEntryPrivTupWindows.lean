module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootShapeAt
public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns

/-!
# The caps of the evaluation expression of a record (Section 14.10, Lemma 14.47)

A cap of the island core of a tree caps the dual port of the colour letter of the core (`islandBody_capsAt`,
`islandCore_capsAt`). So every cap of the evaluation expression of a covered record either closes a word off the rails
(outside the island cores) or caps the dual port of a colour letter (`privEvalCapsAt`, from
`leavesOut_privOutMem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Caps

variable {n : ℕ} {S : CouponSignature n}

/-- **Every cap of an expression caps the port `q₀`.** -/
def CExpr.CapsAt (q₀ : ℕ × Bool) : CExpr S → Prop
  | .comp f g => CExpr.CapsAt q₀ f ∧ CExpr.CapsAt q₀ g
  | .tensor f g => CExpr.CapsAt q₀ f ∧ CExpr.CapsAt q₀ g
  | .cap q => q = q₀
  | _ => True

theorem CExpr.CapsAt.occurs {q₀ : ℕ × Bool} : ∀ {c : CExpr S}, CExpr.CapsAt q₀ c → ∀ {g : CExpr S}, COccurs g c →
    ∀ q, g = .cap q → q = q₀
  | .comp _ _, h, _, hg, q, hq => by
      cases hg with
      | refl => cases hq
      | compL hg => exact CExpr.CapsAt.occurs h.1 hg q hq
      | compR hg => exact CExpr.CapsAt.occurs h.2 hg q hq
  | .tensor _ _, h, _, hg, q, hq => by
      cases hg with
      | refl => cases hq
      | tens_l hg => exact CExpr.CapsAt.occurs h.1 hg q hq
      | tens_r hg => exact CExpr.CapsAt.occurs h.2 hg q hq
  | .cap _, h, _, hg, q, hq => by cases hg; cases hq; exact h
  | .occ _, _, _, hg, q, hq => by cases hg; cases hq
  | .read _, _, _, hg, q, hq => by cases hg; cases hq
  | .select _, _, _, hg, q, hq => by cases hg; cases hq
  | .table _ _ _, _, _, hg, q, hq => by cases hg; cases hq
  | .identity _, _, _, hg, q, hq => by cases hg; cases hq
  | .cup _, _, _, hg, q, hq => by cases hg; cases hq

variable (I : IslandPorts S)

/-- **The caps of the enlarged recursion of a tree cap the dual port of the colour letter.** -/
theorem islandBody_capsAt : ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → CExpr.CapsAt I.aV e
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      simp only [islandBody] at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => simp [ha, hb] at h
          | some eb =>
              simp only [ha, hb, Option.some.injEq] at h
              subst h
              exact islandBody_capsAt b _ eb hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              simp only [ha, hb, Option.some.injEq] at h
              subst h
              exact islandBody_capsAt a k ea ha
          | some eb =>
              simp only [ha, hb, Option.some.injEq] at h
              subst h
              exact ⟨trivial, islandBody_capsAt a k ea ha, islandBody_capsAt b _ eb hb⟩
  | .strip Y c, k, e, h => by
      simp only [islandBody, Option.map_eq_some_iff] at h
      obtain ⟨e', he', rfl⟩ := h
      simp only [CExpr.CapsAt, true_and, and_true]
      exact islandBody_capsAt c _ e' he'
  | .dec l Z, k, e, h => by
      simp only [islandBody, Option.map_eq_some_iff] at h
      obtain ⟨d, -, rfl⟩ := h
      simp [CExpr.CapsAt, decoderExpr]

/-- **The caps of the island core of a tree cap the dual port of the colour letter.** -/
theorem islandCore_capsAt {pN : ℕ × Bool} {g : GTree} {c : CExpr S} (h : islandCore I pN g = some c) :
    CExpr.CapsAt I.aV c := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨trivial, trivial, islandBody_capsAt I g 0 e he⟩

/-- A node of the word nodes of an expression occurs in it. -/
theorem cOccurs_of_mem_wordNodes : ∀ (c : CExpr S) (off o : ℕ), ∀ e ∈ wordNodesFrom c off o, COccurs e.2.2 c
  | .comp f g, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact .compL (cOccurs_of_mem_wordNodes f _ _ e he)
      · exact .compR (cOccurs_of_mem_wordNodes g _ _ e he)
  | .tensor f g, off, o, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact .tens_l (cOccurs_of_mem_wordNodes f _ _ e he)
      · exact .tens_r (cOccurs_of_mem_wordNodes g _ _ e he)
  | .table _ _ _, _, _, e, he => by simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact .refl
  | .identity _, _, _, e, he => by simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact .refl
  | .cup _, _, _, e, he => by simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact .refl
  | .cap _, _, _, e, he => by simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact .refl
  | .occ _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, e, he => by simp [wordNodesFrom] at he

end Caps

variable {P : PlusData} {Cat : PlusCatalogue P} (Ev : EvalData (P := P)) (K : RecordKit)

/-- **Every cap of the evaluation expression of a covered record closes a word off the rails or caps the dual port of
a colour letter**: outside the island cores by `privOutLeaf`, inside them by `islandCore_capsAt`. -/
theorem privEvalCapsAt (r : Record) (hcov : r.Covered Cat K) (ws' : WordProgram)
    (hpre : ∀ q : ℕ × Bool, q.1 < (Cat.plusProgram r.program).length →
      portWordAt ws' q = portWordAt (Cat.plusProgram r.program) q)
    (rail : Letter → Bool) (hrail : ∀ a : Letter, a.1 ∈ Cat.oldNames → rail a = false)
    (hold : Cat.OldWords r.program) (hwo : Cat.WiresOld)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (m : ℕ) (hm : 1 ≤ m)
    (hsel : ∀ t s g k, Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      ((Cat.flatW (legWord r.program g)).map P.X.letterOf).length ≤ m)
    (sel starts : ℕ → ℕ → ℕ → Bool) (closeL : ℕ → Bool)
    (hCl : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached Cat Ev K r.program t w = some sg → closeL (Ev.labCl sg.1 sg.2.1) = true) :
    ∀ g, COccurs g (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 → ∀ q, g = .cap q →
      (∀ a ∈ portWordAt ws' q, rail a = false) ∨
        ∃ b, q = Ev.leafP r.program ((Cat.colourLetter b false).1, !(Cat.colourLetter b false).2) := by
  set Core : CExpr P.R.signature → Prop := fun s => ∀ g, COccurs g s → ∀ q, g = .cap q →
    ∃ b, q = Ev.leafP r.program ((Cat.colourLetter b false).1, !(Cat.colourLetter b false).2)
  have hLO := leavesOut_privOutMem Ev K r hcov ws' hpre rail hrail hold hwo hin (fun _ => True)
    (fun _ _ _ _ _ => trivial) m hm hsel sel starts (island := isIslandC closeL) (Core := Core)
    (fun i t w sg core hm' hsg hc => by
      refine ⟨?_, fun g hg q hq => ⟨sg.1, (islandCore_capsAt _ hc).occurs hg q hq⟩⟩
      unfold islandCore at hc
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact hCl i t w sg hm' hsg)
  exact hLO.nodes _ (fun s h q hq => Or.inl (h.2.1 q hq)) (fun s h g hg q hq => Or.inr (h g hg q hq))
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Even.Direct.TrackNodesExpr
public import SymPlGH.Even.Direct.DerivedCopyNodes
public import SymPlGH.Even.Direct.DerivedCuts

/-!
# The tables of the expressions of the decorated replay

Lemma 14.37 (every stored word has an immutable address, and a node reads finitely many of them).
The expressions of the nodes of the decorated replay read its word
program at the wrappers of the ribbons, at the copies of the recipe words, at the legs and the pieces of the spines of
these copies, and at the letter pieces of the strand starts and of the cuts of the cap words (`derivedWinAddrs`). With
the windows, the nodes, the spines, the cuts and the ends there as tables, keyed by these addresses
(`derivedExprTables`), the tables agree with the decorated replay on its addresses and strand starts
(`derivedExprTables_of`) and at every node of the state (`derivedExprTables_vertexOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.TrackW

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (WInfo winfo tableAddr)
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A table of values at addresses**: the value of an address on the table, none off it. -/
theorem lookup_map_self {β : Type} (f : ℕ → β) (a : ℕ) :
    ∀ l : List ℕ, (l.map fun x => (x, f x)).lookup a = if a ∈ l then some (f a) else none
  | [] => rfl
  | x :: l => by
      by_cases h : a = x
      · subst h
        simp
      · have hb : (a == x) = false := by simp [h]
        simp only [List.map_cons, List.lookup, hb, lookup_map_self f a l, List.mem_cons, h, false_or]

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum) (b : ℕ) (p : MacroState)

/-- The word program of the compilation over the decorated replay. -/
abbrev derivedWords : WordProgram := compressWords (derivedProg dd) wrapperAddr p

/-- **The legs of the copies of the recipe words**: the copy of the right child of a concatenation. -/
def derivedLegAddrs : List ℕ :=
  (recipeAddrs p).filterMap fun t => match p.1.1.getD t .empty with
    | .cat _ r => if r < t then some (derivedRa dd p t - 1) else none
    | _ => none

/-- **The addresses read by the expressions of the decorated replay**: the wrappers of the ribbons, the copies of the
recipe words, their legs and the pieces of their spines, and the letter pieces of the strand starts and of the cuts. -/
def derivedWinAddrs : List ℕ :=
  (p.1.2.1.map Prod.fst).map (wrapperAddr p) ++ (recipeAddrs p).map (derivedRa dd p) ++ derivedLegAddrs dd p ++
    (recipeAddrs p).flatMap (fun t => spinePieces (derivedWords dd p) (derivedRa dd p t)) ++
    (startPieces (derivedProg dd) wrapperAddr p).map (fun st => st.2.2.1) ++
    (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2.map fun t => t.2.1

/-- **The tables of the expressions of the decorated replay**, keyed by the addresses read. -/
def derivedExprTables : ExprTables where
  e0 := (derivedProg dd p).length
  addr := idxTable (realProgram p).length (p.1.2.1.map Prod.fst)
  ra := raTable (ribbonProgram p).length (treeSizes p.1.1) (recipeAddrs p)
  wins := (derivedWinAddrs dd p).map fun a => (a, winfo b ((derivedWords dd p).word a))
  nodes := ((recipeAddrs p).map (derivedRa dd p)).map fun a => (a, (derivedWords dd p).getD a .empty)
  spines := ((recipeAddrs p).map (derivedRa dd p)).map fun a => (a, spinePieces (derivedWords dd p) a)
  cuts := ((dd p).cuts.map Prod.fst).map fun w => (w, (derivedCutsAt dd p w).map Prod.snd)
  starts := startPieces (derivedProg dd) wrapperAddr p
  ends := ((startPieces (derivedProg dd) wrapperAddr p).map fun st => st.2.2.1).map fun a =>
    (a, readEnd (compressDeco (derivedProg dd) wrapperAddr p) a)

/-- The window at a derived window address is the window information of its word. -/
theorem winAt_derived {a : ℕ} (h : a ∈ derivedWinAddrs dd p ∨ (derivedWords dd p).word a = []) :
    winAt b (derivedExprTables dd b p).wins a = winfo b ((derivedWords dd p).word a) := by
  unfold winAt derivedExprTables
  simp only
  rw [lookup_map_self]
  by_cases ha : a ∈ derivedWinAddrs dd p
  · rw [ite_eq_left ha, Option.getD_some]
  · rw [ite_eq_right ha, Option.getD_none, h.resolve_left ha]

/-- The derived words are empty at address zero. -/
theorem word_derived_zero : (derivedWords dd p).word 0 = [] := by
  unfold derivedWords compressWords
  rw [← word_eraseDecorated, word_compressDeco_zero dd p]
  rfl

/-- **The tables agree with the decorated replay on its addresses and strand starts.** -/
theorem derivedExprTables_of : (derivedExprTables dd b p).Of b (derivedDeco NT dd) p where
  e0 := rfl
  addr := (wrapperAddr_idxTable p).symm
  ra := (derivedRa_raTable dd p).symm
  starts := rfl
  ends := fun st hst => by
    unfold endAt derivedExprTables
    simp only
    have hm : st.2.2.1 ∈ (startPieces (derivedProg dd) wrapperAddr p).map fun st => st.2.2.1 :=
      List.mem_map.mpr ⟨st, hst, rfl⟩
    rw [lookup_map_self, ite_eq_left hm, Option.getD_some]
    rfl
  win_starts := fun st hst => winAt_derived dd b p (Or.inl (by
    unfold derivedWinAddrs
    simp only [List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨st, hst, rfl⟩))))

/-! ## The tables at the nodes -/

/-- **The copy of a recipe word is a root of a copy in the compiled program.** -/
theorem isCopyRoot_derivedRa {t : ℕ} (ht : t ∈ recipeAddrs p) :
    ∃ start, IsCopyRoot p.1.1 (compressDeco (derivedProg dd) wrapperAddr p) t (derivedRa dd p t) start := by
  obtain ⟨q, hq, he⟩ := copyChains_root p.1.1 (ribbonProgram p)
    (fun w => (recipeLabelled p ((dd p).segs w) w).map Prod.snd) (recipeAddrs p) t ht
  refine ⟨q.length, q, _, ?_, he.symm, rfl⟩
  have e1 : Ext (derivedChains p (dd p)).1 (derivedProg dd p) := (derivedProg_spec dd p).1
  have e2 : Ext (derivedProg dd p) (compressDeco (derivedProg dd) wrapperAddr p) := by
    obtain ⟨x, hx⟩ := (DecoProgram.cutStarts_ge (derivedProg dd p).length (wrapperAddr p) (labelStarts p)
      (derivedProg dd p ++ [DecoNode.empty])).1
    exact ⟨[DecoNode.empty] ++ x, by unfold compressDeco; rw [hx, List.append_assoc]⟩
  exact hq.trans (e1.trans e2)

/-- The addresses of a recipe vertex are recipe addresses of the state. -/
theorem mem_recipeAddrs_of_vertex {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hr : v.1 = .inr r) : ∀ a ∈ r.addresses, a ∈ recipeAddrs p := by
  intro a ha
  unfold recipeAddrs
  rw [List.mem_dedup, List.mem_flatMap]
  exact ⟨v, hv, by rw [hr]; exact ha⟩

/-- **The tables agree with the decorated replay at a coupon between two recipe words.** -/
theorem couponAgrees_derived {s t : ℕ} (hs : s ∈ recipeAddrs p) (ht : t ∈ recipeAddrs p) :
    CouponAgrees b (derivedWords dd p) (winAt b (derivedExprTables dd b p).wins)
      (nodeAt (derivedExprTables dd b p).nodes) (spineAt (derivedExprTables dd b p).spines)
      (derivedRa dd p s) (derivedRa dd p t) := by
  have hroot : ∀ w ∈ recipeAddrs p, derivedRa dd p w ∈ derivedWinAddrs dd p := fun w hw => by
    unfold derivedWinAddrs
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨w, hw, rfl⟩)))))
  have hnode : ∀ w ∈ recipeAddrs p, derivedRa dd p w ∈ (recipeAddrs p).map (derivedRa dd p) :=
    fun w hw => List.mem_map.mpr ⟨w, hw, rfl⟩
  refine ⟨winAt_derived dd b p (Or.inl (hroot s hs)), winAt_derived dd b p (Or.inl (hroot t ht)), ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · unfold nodeAt derivedExprTables
    simp only
    rw [lookup_map_self, ite_eq_left (hnode t ht), Option.getD_some]
  · intro c r hcr
    obtain ⟨start, hc⟩ := isCopyRoot_derivedRa dd p ht
    have hg := hc.getD
    unfold derivedWords compressWords at hcr
    rw [hg] at hcr
    unfold copyRootNode at hcr
    refine winAt_derived dd b p (Or.inl ?_)
    cases hn : p.1.1.getD t .empty with
    | cat c0 r0 =>
        rw [hn] at hcr
        simp only [WordNode.cat.injEq] at hcr
        rw [← hcr.2]
        by_cases hr0 : r0 < t
        · rw [ite_eq_left hr0]
          unfold derivedWinAddrs
          simp only [List.mem_append]
          refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
          unfold derivedLegAddrs
          exact List.mem_filterMap.mpr ⟨t, ht, by rw [hn]; simp [hr0]⟩
        · rw [ite_eq_right hr0]
          exact hroot t ht
    | empty => rw [hn] at hcr; exact absurd hcr (by simp)
    | letter x d => rw [hn] at hcr; exact absurd hcr (by simp)
    | dual x => rw [hn] at hcr; exact absurd hcr (by simp)
  · unfold spineAt derivedExprTables
    simp only
    rw [lookup_map_self, ite_eq_left (hnode s hs), Option.getD_some]
  · unfold spineAt derivedExprTables
    simp only
    rw [lookup_map_self, ite_eq_left (hnode t ht), Option.getD_some]
  · intro c hc
    refine winAt_derived dd b p (Or.inl ?_)
    unfold derivedWinAddrs
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨t, ht, hc⟩)))
  · intro c hc
    refine winAt_derived dd b p (Or.inl ?_)
    unfold derivedWinAddrs
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨s, hs, hc⟩)))

/-- **The tables agree with the decorated replay along a recipe of the state.** -/
theorem recipeTablesOK_derived : ∀ r : SymPlGH.Record.Direct.Expr, (∀ a ∈ r.addresses, a ∈ recipeAddrs p) →
    RecipeTablesOK b (derivedDeco NT dd) p (derivedExprTables dd b p) r
  | .coupon _ s t, h => couponAgrees_derived dd b p (h s (by simp [Expr.addresses]))
      (h t (by simp [Expr.addresses]))
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap w, _ => by
      refine ⟨?_, fun c hc => winAt_derived dd b p (Or.inl ?_)⟩
      · show cutsAtT (derivedExprTables dd b p).cuts w = (derivedCutsAt dd p w).map Prod.snd
        unfold cutsAtT derivedExprTables
        simp only
        rw [lookup_map_self]
        split_ifs with hw
        · rw [Option.getD_some]
        · rw [Option.getD_none]
          symm
          rw [List.map_eq_nil_iff]
          unfold derivedCutsAt
          rw [List.filterMap_eq_nil_iff]
          intro c hc
          have hc1 : c.1 ∈ (dd p).cuts := (List.of_mem_zip hc).1
          have hne : c.1.1 ≠ w := fun e => hw (List.mem_map.mpr ⟨c.1, hc1, e⟩)
          simp [hne]
      · have hc' : c ∈ derivedCutsAt dd p w := hc
        unfold derivedCutsAt at hc'
        obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hc'
        split_ifs at hxe with hxw
        simp only [Option.some.injEq] at hxe
        unfold derivedWinAddrs
        simp only [List.mem_append]
        refine Or.inr (List.mem_map.mpr ⟨x.2, (List.of_mem_zip hx).2, ?_⟩)
        rw [← hxe]
  | .comp f g, h => ⟨recipeTablesOK_derived f fun a ha => h a (by simp [Expr.addresses, ha]),
      recipeTablesOK_derived g fun a ha => h a (by simp [Expr.addresses, ha])⟩
  | .tensor f g, h => ⟨recipeTablesOK_derived f fun a ha => h a (by simp [Expr.addresses, ha]),
      recipeTablesOK_derived g fun a ha => h a (by simp [Expr.addresses, ha])⟩

/-- **The tables agree with the decorated replay at every node of the state.** -/
theorem derivedExprTables_vertexOK {v : MacroVertex} (hv : v ∈ p.1.2.2) :
    (derivedExprTables dd b p).VertexOK b (derivedDeco NT dd) p v := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      intro q _
      refine winAt_derived dd b p ?_
      by_cases he : q.1 ∈ p.1.2.1.map Prod.fst
      · left
        unfold derivedWinAddrs
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨q.1, he, rfl⟩)))))
      · right
        have h0 : wrapperAddr p q.1 = 0 := by unfold wrapperAddr; rw [ite_eq_right he]
        show (derivedWords dd p).word (wrapperAddr p q.1) = []
        rw [h0]
        exact word_derived_zero dd p
  | inr r => exact recipeTablesOK_derived NT dd b p r (mem_recipeAddrs_of_vertex p hv rfl)

end SymPlGH.Record.Direct.TrackW

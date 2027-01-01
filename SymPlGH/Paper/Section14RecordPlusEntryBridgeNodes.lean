module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeFixed
public import SymPlGH.Paper.Section14RecordPlusCovered

/-!
# The public and the private expressions of a record node by node (Lemma 14.37)

Along the nodes of a record, the expansion `D⁺` (`plusFrom`) and the evaluation (`evalFrom`) give related entries
(`forall₂_plusFrom_evalFrom`): both none, or a good pair (`SiteGood`) whose private expression is not a table outside
`L` and whose public expression has its ports in the program. Ordinary nodes are filled alike from the environments
(`nodePlus_fill`), fixed tensors are good pairs (`siteGood_fixed`), and detached trees are good pairs by hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)
  (L : ℕ → Prop) (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin P.labels)))
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
  (A : RegAlgebra Λ P.L.K) (dim : Fin P.R.letters → ℕ) (σ : Fin P.R.letters → H)
  (Pp : H → ∀ a, RefPassage Λ (Fin (dim a)) P.L.K)
  (mat : ∀ k, Matrix (WordIdx dim (P.R.signature.output k)) (WordIdx dim (P.R.signature.input k)) P.L.K)
  (Pi : H → P.lists → Matrix (Λ × Λ) (Λ × Λ) P.L.K)
  (Θ : H → ∀ a, Fin (P.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) P.L.K)
  (tbl : ℕ → (u v : Word) → Option (OExpr P.R.signature (u.map P.X.letterOf) (v.map P.X.letterOf)))
  (more : WordProgram)

/-- **Related entries**: a good pair, the private one not a table outside `L`, the public one with its ports in the
program. -/
def EntryGood (c c' : CExpr P.R.signature) : Prop :=
  SiteGood Cat r.program L isl A dim σ Pp mat Pi Θ tbl more c c' ∧ NotBad L c' ∧ Cat.PB r.program c

theorem optRel_getD {R : CExpr P.R.signature → CExpr P.R.signature → Prop}
    {acc acc' : List (Option (CExpr P.R.signature))} (h : List.Forall₂ (OptRel R) acc acc') (j : ℕ) :
    OptRel R (acc.getD j none) (acc'.getD j none) := by
  induction h generalizing j with
  | nil => trivial
  | cons hab _ ih =>
      cases j with
      | zero => exact hab
      | succ j => exact ih j


/-- **An ordinary node on two related environments gives related entries.** -/
theorem entryGood_ordinary (ht : ∀ l, L l → tbl l = P.X.table l) (hL : L Cat.transLabel)
    (lg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (legs : ℕ → Option (List Item × List Item))
    (env env' : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j, OptRel (EntryGood Cat r L isl A dim σ Pp mat Pi Θ tbl more) (env j) (env' j)) (i : ℕ) (e : ENode)
    (he : e.Ordinary) (hpb : ∀ c, Cat.nodePlus r.program lg K legs env i e = some c → Cat.PB r.program c) :
    OptRel (EntryGood Cat r L isl A dim σ Pp mat Pi Θ tbl more) (Cat.nodePlus r.program lg K legs env i e)
      (Cat.nodePlus r.program lg K legs env' i e) := by
  have hfill := nodePlus_fill Cat r.program lg K L hL
    (fun c c' => SiteGood Cat r.program L isl A dim σ Pp mat Pi Θ tbl more c c' ∧ Cat.PB r.program c) legs env env'
    (fun j => (henv j).mono fun c c' h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩) i e he
  revert hpb hfill
  cases Cat.nodePlus r.program lg K legs env i e <;> cases Cat.nodePlus r.program lg K legs env' i e <;>
    intro hpb hfill <;> simp only [OptRel] at hfill ⊢
  rename_i c c'
  have hpbc := hpb c rfl
  refine ⟨pairGood_of_fill A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X (Cat.plusProgram r.program) more _ _
    tbl L ht _ (fun c c' h _ => h.1) hfill.1 hpbc, hfill.2, hpbc⟩

/-- **The expansion `D⁺` and the evaluation give related entries node by node.** -/
theorem forall₂_plusFrom_evalFrom (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ht : ∀ l, L l → tbl l = P.X.table l) (hL : L Cat.transLabel) (sel starts : ℕ → ℕ → ℕ → Bool)
    (legs : ℕ → Option (List Item × List Item))
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram r.program)
    (hletters : ∀ (i t : ℕ) (s g : List ℕ) (k : Fin P.R.signature.coupons), Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      ∀ a ∈ Cat.flatW (legWord r.program g), a ∈ Cat.letters)
    (hdet : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.NodeCovered r.program K (.detached t w) →
      (∀ c, Cat.nodePlus r.program (Cat.stdLegS r.program sel starts) K legs env i (.detached t w) = some c →
        Cat.PB r.program c) →
      OptRel (EntryGood Cat r L isl A dim σ Pp mat Pi Θ tbl more)
        (Cat.nodePlus r.program (Cat.stdLegS r.program sel starts) K legs env i (.detached t w))
        (evalIsland Cat Ev K (Cat.stdLegS r.program sel starts) r i t w)) :
    ∀ (i : ℕ) (acc acc' : List (Option (CExpr P.R.signature))) (es : List ENode), r.exprs.drop i = es →
      (∀ e ∈ es, Cat.NodeCovered r.program K e) →
      List.Forall₂ (OptRel (EntryGood Cat r L isl A dim σ Pp mat Pi Θ tbl more)) acc acc' →
      List.Forall₂ (OptRel (EntryGood Cat r L isl A dim σ Pp mat Pi Θ tbl more))
        (Cat.plusFrom r.program (Cat.stdLegS r.program sel starts) K legs i acc es)
        (evalFrom Cat Ev K (Cat.stdLegS r.program sel starts) r legs i acc' es)
  | _, acc, acc', [], _, _, h => h
  | i, acc, acc', e :: rest, hes, hcov, h => by
      have hi : r.exprs.getD i (.cup 0) = e := by
        have h0 := congrArg (fun l : List ENode => l[0]?) hes
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
        rw [List.getD_eq_getElem?_getD, h0]
        rfl
      simp only [PlusCatalogue.plusFrom, evalFrom]
      refine forall₂_plusFrom_evalFrom complete readers_complete ht hL sel starts legs hlegs hletters hdet (i + 1)
        _ _ rest (by rw [← List.drop_drop, hes]; rfl) (fun e' he' => hcov e' (List.mem_cons_of_mem _ he'))
        (List.rel_append h ?_)
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have henv := optRel_getD h
      have hpbenv : ∀ j c, acc.getD j none = some c → Cat.PB r.program c := by
        intro j c hc
        have := henv j
        rw [hc] at this
        cases hc' : acc'.getD j none with
        | none => rw [hc'] at this; exact this.elim
        | some c' => rw [hc'] at this; exact this.2.2
      have hpb := Cat.pb_nodePlus (Cat.stdLegS r.program sel starts)
        (fun i j o a => Cat.pb_stdLegS (ws := r.program) sel starts i j o a) K legs _ hpbenv hlegs i e
        (hcov e List.mem_cons_self)
      cases e with
      | detached t w => exact hdet _ i t w hi (hcov _ List.mem_cons_self) hpb
      | fixed t s g =>
          simp only [evalNode, evalFixed, PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hpb ⊢
          cases hk : Cat.fixed t (legWord r.program s) (legWord r.program g) with
          | none => trivial
          | some k =>
              simp only [Option.map_some]
              refine ⟨siteGood_fixed Cat r.program L isl A dim σ Pp mat Pi Θ tbl more complete readers_complete ht sel
                starts i k _ _ (hletters i t s g k hk), (fun _ _ _ h => by cases h), ?_⟩
              exact hpb _ (by rw [hk]; rfl)
      | fixedMap t s g =>
          simp only [evalNode, evalFixed, PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hpb ⊢
          cases hk : Cat.fixed t (legWord r.program s) (legWord r.program g) with
          | none => trivial
          | some k =>
              simp only [Option.map_some]
              refine ⟨siteGood_fixed Cat r.program L isl A dim σ Pp mat Pi Θ tbl more complete readers_complete ht sel
                starts i k _ _ (hletters i t s g k hk), (fun _ _ _ h => by cases h), ?_⟩
              exact hpb _ (by rw [hk]; rfl)
      | _ => exact entryGood_ordinary Cat K r L isl A dim σ Pp mat Pi Θ tbl more ht hL _ legs _ _ henv i _ trivial hpb

theorem evalWords_eq_append (ws : WordProgram) :
    ∀ (acc : WordProgram) (es : List ENode), ∃ m, evalWords Cat Ev K ws acc es = acc ++ m
  | acc, [] => ⟨[], by simp [evalWords]⟩
  | acc, e :: rest => by
      cases e with
      | detached t w =>
          simp only [evalWords]
          cases evalDetached Cat Ev K ws t w with
          | none => exact evalWords_eq_append ws acc rest
          | some sg =>
              obtain ⟨m, hm⟩ := evalWords_eq_append ws (acc ++ crossNodesSeq id acc.length
                (islandPortLists (Ev.leafP ws) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1) sg.2.2)) rest
              exact ⟨_, hm.trans (List.append_assoc _ _ _)⟩
      | _ => exact evalWords_eq_append ws acc rest

/-- **The evaluation program extends the program of `D⁺`.** -/
theorem evalProgram_eq_append : ∃ m, Record.evalProgram Cat Ev K r = Cat.plusProgram r.program ++ m :=
  evalWords_eq_append Cat Ev K _ _ _

/-- **The public and the private expression of a record match on the sites of the comparison** (`siteFrom`), for a
private expansion with another table outside `L` on a private program extending the public one, where every detached
tree and its island core are a good pair. -/
theorem matchAt_plusWith_evalWith (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ht : ∀ l, L l → tbl l = P.X.table l) (hL : L Cat.transLabel) (starts : ℕ → ℕ → ℕ → Bool)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hmore : Record.evalProgram Cat Ev K r = Cat.plusProgram r.program ++ more)
    (hletters : ∀ (i t : ℕ) (s g : List ℕ) (k : Fin P.R.signature.coupons),
      Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      ∀ a ∈ Cat.flatW (legWord r.program g), a ∈ Cat.letters)
    (hdet : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.NodeCovered r.program K (.detached t w) →
      (∀ c, Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
        (.detached t w) = some c → Cat.PB r.program c) →
      OptRel (EntryGood Cat r L isl A dim σ Pp mat Pi Θ tbl more)
        (Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
          (.detached t w))
        (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w)) :
    MatchAt A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl }
      (Record.plusWith Cat starts K r).1 (Record.evalWith Cat Ev K starts r).1
      (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2
      (siteFrom P.X (Record.plusWith Cat starts K r).1 L isl (Record.plusWith Cat starts K r).2
        (Record.evalWith Cat Ev K starts r).2).1
      (siteFrom P.X (Record.plusWith Cat starts K r).1 L isl (Record.plusWith Cat starts K r).2
        (Record.evalWith Cat Ev K starts r).2).2 := by
  have hw := forall₂_plusFrom_evalFrom Cat Ev K r L isl A dim σ Pp mat Pi Θ tbl more complete readers_complete ht hL
    (Record.fwdOut Cat K r) starts (r.exprLegs K) (Record.exprLegs_inProgram K r hwt) hletters hdet 0 [] [] r.exprs rfl
    hcov List.Forall₂.nil
  have hroot := optRel_getD hw r.rootNode
  have hgood : SiteGood Cat r.program L isl A dim σ Pp mat Pi Θ tbl more (Record.plusWith Cat starts K r).2
      (Record.evalWith Cat Ev K starts r).2 := by
    simp only [Record.plusWith, Record.plusWithG, Record.evalWith, Record.evalWithG]
    revert hroot
    cases (Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) 0 []
        r.exprs).getD r.rootNode none <;>
      cases (evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
        r.exprs).getD r.rootNode none <;> intro hroot <;> simp only [OptRel] at hroot
    · exact siteGood_refl Cat r.program L isl A dim σ Pp mat Pi Θ tbl more ht
        (PlusCatalogue.pb_identity PlusCatalogue.low_empty) trivial
    · exact hroot.1
  have h1 : (Record.plusWith Cat starts K r).1 = Cat.plusProgram r.program := rfl
  have h2 : (Record.evalWith Cat Ev K starts r).1 = Cat.plusProgram r.program ++ more := hmore
  rw [h1, h2]
  intro u v
  exact matchAt_pairSites A dim σ Pp mat Pi P.readers Θ P.code P.readers_le P.X { P.X with table := tbl }
    (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) _ _ complete _ _ hgood

end SymPlGH.Paper.Section14Record

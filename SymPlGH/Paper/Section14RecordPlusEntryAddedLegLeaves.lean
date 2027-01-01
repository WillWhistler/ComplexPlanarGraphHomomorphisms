module

public import SymPlGH.Paper.Section14RecordPlusEntryLegNames
public import SymPlGH.Paper.Section14RecordPlusRunsR1

/-!
# The readers of `D⁺` on the legs read backwards (Section 14.10; Lemma 14.37)

The expansion with a marker on every leg (`Record.plusTagged`) and `D⁺` with readers on the added legs agree except
at the legs, leaf by leaf (`plusWithG_legRel`, `LegRel.leaves`). A marker stands at the leaf of its leg, and a leg read
backwards of a local tensor that carries no wire across is a reader in `D⁺` with readers on the added legs. So the leaf
of every leg read backwards (`Record.bwdLegs`) is a reader of the expansion with readers on the added legs
(`bwdLegs_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

theorem isLeaf_legTag (i j o : ℕ) (a : Letter) : IsLeaf (Cat.legTag r.program i j o a) := trivial

theorem isLeaf_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    IsLeaf (Cat.stdLegS r.program sel starts i j o a) := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> trivial

theorem forall₂_mem_exists_leaf {α β : Type} {Rr : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rr l₁ l₂ → ∀ {x : α}, x ∈ l₁ → ∃ y ∈ l₂, Rr x y
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab hr, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨y, hy, hxy⟩ := forall₂_mem_exists_leaf hr h
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- **The leg read backwards of a local tensor that carries no wire across is a reader** of `D⁺` with readers on the
added legs. -/
theorem stdLegS_addStarts_bwd (starts : ℕ → ℕ → ℕ → Bool) {i j o : ℕ} (h : Record.bwdOut Cat K r i j o = true)
    (a : Letter) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts) i j o a = .read (P.X.letterOf a) := by
  have hsel : Record.fwdOut Cat K r i j o = false := by
    unfold Record.bwdOut at h
    unfold Record.fwdOut
    cases hw : Record.legWords Cat K r i j with
    | none => simp
    | some uv =>
        rw [hw] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [fwdOutLeg, h.2, Bool.not_true, Bool.and_false]
  simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, hsel, Record.addStarts, h, Bool.or_true, ↓reduceIte,
    Bool.false_eq_true]

/-- **The leaf of every leg read backwards is a reader** of `D⁺` with readers on the added legs. -/
theorem bwdLegs_read (starts : ℕ → ℕ → ℕ → Bool) :
    ∀ e ∈ Record.bwdLegs Cat K r, ∃ a : Letter,
      (e.1, CExpr.read (P.X.letterOf a)) ∈
        leavesFrom (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 0 := by
  intro e he
  have hrel := plusWithG_legRel Cat (leg₁ := Cat.legTag r.program)
    (leg₂ := Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.addStarts Cat K r starts)) K r
  have hl := (LegRel.leaves (fun c d h => by
    obtain ⟨i, j, o, a, rfl, rfl⟩ := h
    exact ⟨isLeaf_legTag Cat r i j o a, isLeaf_stdLegS Cat r _ _ i j o a⟩) hrel 0).2
  simp only [Record.bwdLegs, List.mem_filter] at he
  obtain ⟨hm, hb⟩ := he
  simp only [markers, List.mem_filterMap] at hm
  obtain ⟨x, hx, hxe⟩ := hm
  obtain ⟨y, hy, hxy1, hxy2⟩ := forall₂_mem_exists_leaf hl hx
  rcases hx2 : x.2 with _ | _ | _ | _ | _ | _ | ⟨l, sp, tp⟩ | _ | _ <;> rw [hx2] at hxe <;> simp at hxe
  obtain ⟨⟨hs, ht, hst⟩, rfl⟩ := hxe
  rw [hx2] at hxy2
  rcases hxy2 with ⟨-, hpl⟩ | ⟨i, j, o, a, hlt, hst'⟩
  · simp [PlainLeaf, hs] at hpl
  · simp only [PlusCatalogue.legTag, CExpr.table.injEq] at hlt
    obtain ⟨rfl, rfl, -⟩ := hlt
    simp only [legOfCode_legCode] at hb
    refine ⟨a, ?_⟩
    rw [hxy1, ← stdLegS_addStarts_bwd Cat K r starts hb a, ← hst']
    exact hy

end SymPlGH.Paper.Section14Record

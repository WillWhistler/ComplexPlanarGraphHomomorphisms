module

public import SymPlGH.Paper.Section14RecordPlusCloseFold
public import SymPlGH.Paper.Section14RecordPlusRunsR1
public import SymPlGH.Paper.Section14RecordPlusRunsFlowBalance
public import SymPlGH.Paper.Section14RecordPlusRunsWhole
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotStep

/-!
# The letters of the source and of the target of the expansion of a node (Lemma 14.40)

The expansion with markers of a node of the expressions of a well-typed covered record reads, at its source and at its
target, as many letters as the ports of the items of the source and of the target of the node
(`Record.nodeTagged_lengths`); a node without source items reads nothing at its source
(`Record.runSrc_nodeTagged_nil`). The expansion with identities at the legs has the words of the ports of the items
(`PlusCatalogue.typed_fold`); a typed expression reads as many letters as its words (`CExpr.Typed.lengths`); and the
markers at the legs read as many letters as the identities there (`LegRel.lengths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Typed

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}

/-- **A typed expression reads as many letters as its words**, at its source and at its target. -/
theorem CExpr.Typed.lengths : ∀ {c : CExpr S} {u v : List (Fin n)}, CExpr.Typed X ws c u v → ∀ o : ℕ,
    (runSrc ws c o).length = u.length ∧ (runTgt ws c o).length = v.length
  | .occ k, u, v, h, o => by
      obtain ⟨E, ps, h⟩ := h
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, -⟩ := h
      cases h1
      simp [runSrc, runTgt, lettersAt]
  | .read a, u, v, h, o => by
      obtain ⟨E, ps, h⟩ := h
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, -⟩ := h
      cases h1
      simp [runSrc, runTgt, lettersAt]
  | .select ls, u, v, h, o => by
      obtain ⟨rfl, rfl⟩ := typed_select_inv h
      simp [runSrc, runTgt, lettersAt]
  | .table l s t, u, v, h, o => by
      obtain ⟨rfl, rfl⟩ := typed_table_inv h
      simp [runSrc, runTgt, lettersAt]
  | .identity p, u, v, h, o => by
      obtain ⟨rfl, rfl⟩ := typed_identity_inv h
      simp [runSrc, runTgt, lettersAt, portW]
  | .cup p, u, v, h, o => by
      obtain ⟨rfl, rfl⟩ := typed_cup_inv h
      simp [runSrc, runTgt, lettersAt, WordNode.dualWord]
  | .cap p, u, v, h, o => by
      obtain ⟨rfl, rfl⟩ := typed_cap_inv h
      simp [runSrc, runTgt, lettersAt, WordNode.dualWord]
  | .comp f g, u, w, h, o => by
      obtain ⟨v, hf, hg⟩ := typed_comp_inv h
      exact ⟨(CExpr.Typed.lengths hf o).1, (CExpr.Typed.lengths hg (o + leafCount f)).2⟩
  | .tensor f g, u, v, h, o => by
      obtain ⟨u₁, u₂, v₁, v₂, rfl, rfl, hf, hg⟩ := typed_tensor_inv h
      have h1 := CExpr.Typed.lengths hf o
      have h2 := CExpr.Typed.lengths hg (o + leafCount f)
      simp only [runSrc, runTgt, List.length_append]
      omega

/-- The number of letters read does not depend on the number of the first leaf. -/
theorem length_runSrc_runTgt_offset : ∀ (c : CExpr S) (o o' : ℕ),
    (runSrc ws c o).length = (runSrc ws c o').length ∧ (runTgt ws c o).length = (runTgt ws c o').length
  | .occ _, _, _ => by simp [runSrc, runTgt, lettersAt]
  | .read _, _, _ => by simp [runSrc, runTgt, lettersAt]
  | .select _, _, _ => by simp [runSrc, runTgt, lettersAt]
  | .table _ _ _, _, _ => by simp [runSrc, runTgt, lettersAt]
  | .identity _, _, _ => by simp [runSrc, runTgt, lettersAt]
  | .cup _, _, _ => by simp [runSrc, runTgt, lettersAt]
  | .cap _, _, _ => by simp [runSrc, runTgt, lettersAt]
  | .comp f g, o, o' => ⟨(length_runSrc_runTgt_offset f o o').1,
      (length_runSrc_runTgt_offset g (o + leafCount f) (o' + leafCount f)).2⟩
  | .tensor f g, o, o' => by
      have h1 := length_runSrc_runTgt_offset f o o'
      have h2 := length_runSrc_runTgt_offset g (o + leafCount f) (o' + leafCount f)
      simp only [runSrc, runTgt, List.length_append]
      omega

/-- **Expressions that agree except at the legs read as many letters**, when the leaves at the legs do. -/
theorem LegRel.lengths {R : CExpr S → CExpr S → Prop}
    (hR : ∀ c d, R c d → ∀ o, (runSrc ws c o).length = (runSrc ws d o).length ∧
      (runTgt ws c o).length = (runTgt ws d o).length) :
    ∀ {c d : CExpr S}, LegRel R c d → ∀ o, (runSrc ws c o).length = (runSrc ws d o).length ∧
      (runTgt ws c o).length = (runTgt ws d o).length
  | _, _, .plain _, _ => ⟨rfl, rfl⟩
  | _, _, .leg h, o => hR _ _ h o
  | _, _, .comp (f := f) (f' := f') (g' := g') hf hg, o => by
      refine ⟨(LegRel.lengths hR hf o).1, ?_⟩
      simp only [runTgt]
      rw [(LegRel.lengths hR hg (o + leafCount f)).2]
      exact (length_runSrc_runTgt_offset g' _ _).2
  | _, _, .tensor (f := f) (f' := f') (g' := g') hf hg, o => by
      have h1 := LegRel.lengths hR hf o
      have h2 := LegRel.lengths hR hg (o + leafCount f)
      have h3 := length_runSrc_runTgt_offset (ws := ws) g' (o + leafCount f) (o + leafCount f')
      simp only [runSrc, runTgt, List.length_append]
      omega

end Typed

section Nodes

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

theorem PlusCatalogue.length_pw (ws : WordProgram) (ps : List (ℕ × Bool)) :
    (Cat.pw ws ps).length = Cat.pLen ws ps := by
  induction ps with
  | nil => simp [PlusCatalogue.pw, PlusCatalogue.pLen]
  | cons p ps ih =>
      rw [PlusCatalogue.pw_cons, List.length_append, ih]
      simp [PlusCatalogue.pLen, PlusCatalogue.plen, portW]

/-- **The expansion with markers of a node reads the letters of the ports of its items**: at its source as many as
the ports of the items of its source, at its target as many as those of its target. -/
theorem Record.nodeTagged_lengths (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {c : ℕ} {src tgt : List Item}
    (h : r.exprLegs K c = some (src, tgt)) (o : ℕ) :
    (runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) o).length =
        Cat.pLen r.program (Cat.ports r.program src) ∧
      (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) o).length =
        Cat.pLen r.program (Cat.ports r.program tgt) := by
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program)
      (Cat.idLeg r.program i j o a) [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨y, hy, ty⟩ := PlusCatalogue.typed_fold r K (Cat.idLeg r.program) hleg hl hold hwt r.exprs [] [] 0
    rfl rfl rfl hcov (fun j la h => by simp at h) c (src, tgt) h
  have hrel := forall₂_getD (plusFrom_legRel Cat r.program (leg₁ := Cat.legTag r.program)
    (leg₂ := Cat.idLeg r.program) K (r.exprLegs K) r.exprs 0 List.Forall₂.nil) c
  rw [hy] at hrel
  unfold Record.nodeTagged
  generalize (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none = X at hrel ⊢
  cases hrel with
  | some hxy =>
    rename_i x
    have hR : ∀ c d, LegPair (Cat.legTag r.program) (Cat.idLeg r.program) c d → ∀ o,
        (runSrc (Cat.plusProgram r.program) c o).length = (runSrc (Cat.plusProgram r.program) d o).length ∧
        (runTgt (Cat.plusProgram r.program) c o).length = (runTgt (Cat.plusProgram r.program) d o).length := by
      rintro c d ⟨i, j, o', a, rfl, rfl⟩ o
      simp [runSrc, runTgt, PlusCatalogue.legTag, PlusCatalogue.idLeg, lettersAt, portWordAt, WordNode.dualWord]
    have e1 := LegRel.lengths hR hxy o
    have e2 := CExpr.Typed.lengths ty o
    simp only [Option.getD_some]
    rw [e1.1, e1.2, e2.1, e2.2, PlusCatalogue.IW, PlusCatalogue.IW, PlusCatalogue.length_pw,
      PlusCatalogue.length_pw]
    exact ⟨rfl, rfl⟩

/-- **A node with no source items**: its expansion with markers reads nothing at its source, and at its target as
many letters as the ports of the items of its target. -/
theorem Record.runSrc_nodeTagged_nil (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {c : ℕ} {tgt : List Item}
    (h : r.exprLegs K c = some ([], tgt)) :
    runSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0 = [] ∧
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r c) 0).length =
        Cat.pLen r.program (Cat.ports r.program tgt) := by
  have e := Record.nodeTagged_lengths hl hold hwt hcov h 0
  refine ⟨List.eq_nil_of_length_eq_zero ?_, ?_⟩
  · rw [e.1]; simp [PlusCatalogue.ports, PlusCatalogue.pLen]
  · rw [length_tgtL, e.2]

end Nodes

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14DiscMarking
public import SymPlGH.Paper.Section14DiscLinkedBlocks
public import SymPlGH.Paper.Section14DiscAtomShapes
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns

/-!
# A turn letter linked to no variable marks the root part actively (Section 14.10, Lemma 14.55, Stage A)

At the closed composite `t` of parts of the root, a turn letter `x₀` off the colour wires linked to no letter of a
reader of a variable has the following consequences (`stageA_termBits`):

* every part has imbalance at most `0` (a block by `wrapOcc_bound`, an expression of blocks by `blocks_balance`), the
  closed composite has imbalance `0`, so the imbalance of every part is `0` (`term_balance`) and every local tensor is
  an expression of blocks without a marked leg (`BlocksGoodAt`);
* so no letter of the sides of a local tensor has the bit of `x₀` (`hclear`), and the bit of `x₀` marks the wires of
  the composite (`termBits_of_marking`) at the empty sides;
* the leaf of `x₀` is a cup, a cap or a crossing of a part that is no local tensor (the turn letters of the local
  tensors are on colour wires, `hturnc`), so the marking is active.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Leaves

variable {P : PlusData} {Cat : PlusCatalogue P} {wsr : WordProgram}

/-- The parts of a composite sitting in `D` sit in `D`. -/
theorem atomsAt_sitsAt {D : CExpr P.R.signature} :
    ∀ (t : Term Letter (Piece P)) (o : ℕ), SitsAt Cat wsr D (flatten Cat wsr t) o →
      ∀ p ∈ atomsAt Cat wsr t o, SitsAt Cat wsr D p.1.expr p.2
  | .atom a, o, hs, p, hp => by
      simp only [atomsAt, List.mem_singleton] at hp
      subst hp
      exact hs
  | .ident _, _, _, p, hp => by simp [atomsAt] at hp
  | .comp f g, o, hs, p, hp => by
      simp only [atomsAt, List.mem_append] at hp
      rcases hp with hp | hp
      · exact atomsAt_sitsAt f o hs.comp_left p hp
      · exact atomsAt_sitsAt g _ hs.comp_right p hp
  | .tensor f g, o, hs, p, hp => by
      simp only [atomsAt, List.mem_append] at hp
      rcases hp with hp | hp
      · exact atomsAt_sitsAt f o hs.tensor_left p hp
      · exact atomsAt_sitsAt g _ hs.tensor_right p hp

theorem leavesFrom_idPorts_ident (ws : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    ∀ e ∈ leavesFrom (Cat.idPorts ws ps) o, ∃ q, e.2 = .identity q
  | [], o, e, he => by simp [PlusCatalogue.idPorts, leavesFrom] at he; exact ⟨_, by rw [he]⟩
  | [_], o, e, he => by simp [PlusCatalogue.idPorts, leavesFrom] at he; exact ⟨_, by rw [he]⟩
  | _ :: _ :: ps, o, e, he => by
      simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact ⟨_, by rw [he]⟩
      · exact leavesFrom_idPorts_ident ws (_ :: ps) _ e he

/-- **A leaf of a composite of parts** is a leaf of one of its parts, or an identity. -/
theorem leavesFrom_flatten : ∀ (t : Term Letter (Piece P)) (o : ℕ), ∀ e ∈ leavesFrom (flatten Cat wsr t) o,
    (∃ p ∈ atomsAt Cat wsr t o, e ∈ leavesFrom p.1.expr p.2) ∨ ∃ q, e.2 = .identity q
  | .atom a, o, e, he => Or.inl ⟨(a, o), by simp [atomsAt], he⟩
  | .ident w, o, e, he => Or.inr (leavesFrom_idPorts_ident wsr _ o e he)
  | .comp f g, o, e, he => by
      simp only [flatten, leavesFrom, List.mem_append] at he
      rcases he with he | he
      · rcases leavesFrom_flatten f o e he with ⟨p, hp, h⟩ | h
        · exact Or.inl ⟨p, by simp [atomsAt, hp], h⟩
        · exact Or.inr h
      · rcases leavesFrom_flatten g _ e he with ⟨p, hp, h⟩ | h
        · exact Or.inl ⟨p, by simp [atomsAt, hp], h⟩
        · exact Or.inr h
  | .tensor f g, o, e, he => by
      simp only [flatten, leavesFrom, List.mem_append] at he
      rcases he with he | he
      · rcases leavesFrom_flatten f o e he with ⟨p, hp, h⟩ | h
        · exact Or.inl ⟨p, by simp [atomsAt, hp], h⟩
        · exact Or.inr h
      · rcases leavesFrom_flatten g _ e he with ⟨p, hp, h⟩ | h
        · exact Or.inl ⟨p, by simp [atomsAt, hp], h⟩
        · exact Or.inr h

theorem identsOn_of (t : Term Letter (Piece P)) (h : ∀ w ∈ t.idents, Cat.Listed w) : IdentsOn Cat t := by
  induction t with
  | atom _ => trivial
  | ident w => exact h w (by simp [Term.idents])
  | comp f g ihf ihg => exact ⟨ihf fun w hw => h w (by simp [Term.idents, hw]),
      ihg fun w hw => h w (by simp [Term.idents, hw])⟩
  | tensor f g ihf ihg => exact ⟨ihf fun w hw => h w (by simp [Term.idents, hw]),
      ihg fun w hw => h w (by simp [Term.idents, hw])⟩

end Leaves

section StageA

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record}

/-- **The turn letters of a leaf**: the letters of the target of a cup, of the source of a cap, and the letter `0` of
the target of a crossing. -/
def TurnLetterOf (W : WordProgram) (e : CExpr P.R.signature) (o : ℕ) (y : ℕ × ℕ) : Prop :=
  (∃ q, e = .cup q ∧ y ∈ (runTgt W e o).map Prod.fst) ∨ (∃ q, e = .cap q ∧ y ∈ (runSrc W e o).map Prod.fst) ∨
    ∃ l s t, e = .table l s t ∧ y = (o, (portWordAt W s).length)

/-- **A turn letter linked to no variable marks the root part actively** (Lemma 14.55, Stage A): at a closed composite
of parts with its shapes, given that no letter of the sides of a local tensor without marked legs has the bit
(`hclear`) and that the turn letters of the local tensors are on colour wires (`hturnc`). -/
theorem stageA_termBits (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program) {t : Term Letter (Piece P)}
    (hD : StartBlocks Cat r.program (flatten Cat r.program t))
    (hT : CExpr.Typed P.X (Cat.plusProgram r.program) (flatten Cat r.program t) [] [])
    (hA : AtomShapes Cat r.program t)
    (hclear : ∀ (a : Piece P) (o : ℕ) (x₀ : ℕ × ℕ), LocalShape Cat r.program a →
      SitsAt Cat r.program (flatten Cat r.program t) a.expr o →
      BlocksGoodAt (StartBlock Cat r.program) (BlockClear (Cat := Cat) (r := r) (flatten Cat r.program t) x₀)
        a.expr o →
      (∀ y ∈ runSrc (Cat.plusProgram r.program) a.expr o, ¬ Bit Cat r.program (flatten Cat r.program t) x₀ y.1) ∧
        ∀ y ∈ runTgt (Cat.plusProgram r.program) a.expr o, ¬ Bit Cat r.program (flatten Cat r.program t) x₀ y.1)
    (hturnc : ∀ (a : Piece P) (o : ℕ), LocalShape Cat r.program a →
      SitsAt Cat r.program (flatten Cat r.program t) a.expr o → ∀ e ∈ leavesFrom a.expr o, ∀ y,
        TurnLetterOf (Cat.plusProgram r.program) e.2 e.1 y →
          ColourTurnC Cat r.program (flatten Cat r.program t) y)
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    {x₀ : ℕ × ℕ} {k : ℕ}
    (hxk : (x₀, k) ∈ turnLetters P.X (Cat.plusProgram r.program) letterCup plusTabTurns (flatten Cat r.program t) 0 0)
    (hnc : ¬ ColourTurnC Cat r.program (flatten Cat r.program t) x₀)
    (hnv : ¬ VarLinked (Cat.plusProgram r.program) (flatten Cat r.program t) x₀) :
    termBits Cat r.program t [] [] true := by
  set D := flatten Cat r.program t with hDdef
  have hx₀ : ∀ y v, (y, v) ∈ varLetters D 0 0 → ¬ StepLinked (Cat.plusProgram r.program) D x₀ y :=
    fun y v hy hs => hnv ⟨y, v, hy, Relation.EqvGen.symm _ _ hs⟩
  have hx := startBlocks_colTablesAt Cat r.program hD
  have hb := startBlocks_blocksOf Cat r.program hD
  have hs : SlotsOK Cat r.program (leavesFrom D 0) D 0 [] [] :=
    blocks_slotsOK hinj hl (leavesFrom_nodup D 0)
      (fun c o U V hB hsub ht => wrapOcc_slotsOK hinj hl (leavesFrom_nodup D 0) c o U V hB hsub ht) hb 0
      (fun e he => he) (hx 0) hT
  have hcol := colour_runJoins hs
  have hX : ColTables Cat r.program D := hx 0
  have htab : ∀ (o l : ℕ) (s t : ℕ × Bool), (o, CExpr.table l s t) ∈ leavesFrom D 0 →
      ∀ x y φ, RunJoins (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l s t) o x y φ →
        (Bit Cat r.program D x₀ x ↔ Bit Cat r.program D x₀ y) :=
    fun o l s t hm => bit_colCross hinj x₀ hcol hm (hX o l s t hm)
  have hbands := bit_bandsConst (Cat := Cat) (wsr := r.program) x₀ hcol
  -- every local tensor is an expression of blocks without marked legs
  have hper : ∀ p ∈ atomsAt Cat r.program t 0, ∀ U' V',
      CExpr.Typed P.X (Cat.plusProgram r.program) p.1.expr U' V' → SitsAt Cat r.program D p.1.expr p.2 →
      imb (Bit Cat r.program D x₀) (orientW Cat) (Cat.plusProgram r.program) p.1.expr p.2 U' V' ≤ 0 ∧
        (imb (Bit Cat r.program D x₀) (orientW Cat) (Cat.plusProgram r.program) p.1.expr p.2 U' V' = 0 →
          (p.1.kind = .local →
            BlocksGoodAt (StartBlock Cat r.program) (BlockClear (Cat := Cat) (r := r) D x₀) p.1.expr p.2)) := by
    intro p hp U' V' ht' hs'
    obtain ⟨hloc, hnl, -, -⟩ := hA.1 p hp
    by_cases hk : p.1.kind = .local
    · obtain ⟨hsb, -, -, -⟩ := hloc hk
      obtain ⟨h1, h2⟩ := blocks_balance (weightOK_orient hinj) hl
        (BlockClear (Cat := Cat) (r := r) D x₀) hbands hX htab
        (fun c o U V hB hsub ht => wrapOcc_bound hinj x₀ hx₀ c o U V hB hsub ht)
        (startBlocks_blocksOf Cat r.program hsb) p.2 hs' ht'
      exact ⟨h1, fun h0 _ => h2 h0⟩
    · obtain ⟨h1, -⟩ := blocks_balance (weightOK_orient hinj) hl (B := fun _ => False)
        (fun _ _ => True) hbands hX htab (fun c _ _ _ hB => hB.elim) (hnl hk) p.2 hs' ht'
      exact ⟨h1, fun _ hk' => absurd hk' hk⟩
  have hgood := (term_balance (C := Bit Cat r.program D x₀) (wt := orientW Cat)
    (fun p : Piece P × ℕ => p.1.kind = .local →
      BlocksGoodAt (StartBlock Cat r.program) (BlockClear (Cat := Cat) (r := r) D x₀) p.1.expr p.2)
    hbands t 0 (subAt_self D) hT hper).2 (by simp [imb])
  -- the marking of the composite
  have hsat := atomsAt_sitsAt (Cat := Cat) (wsr := r.program) t 0 (subAt_self D)
  have hatoms : ∀ p ∈ atomsAt Cat r.program t 0,
      (p.1.kind = .local →
        (runSrc (Cat.plusProgram r.program) p.1.expr p.2).length = p.1.src.length ∧
        (runTgt (Cat.plusProgram r.program) p.1.expr p.2).length = p.1.tgt.length ∧
        (∀ y ∈ runSrc (Cat.plusProgram r.program) p.1.expr p.2, ¬ Bit Cat r.program D x₀ y.1) ∧
        ∀ y ∈ runTgt (Cat.plusProgram r.program) p.1.expr p.2, ¬ Bit Cat r.program D x₀ y.1) ∧
      (p.1.kind ≠ .local → BlocksOf (fun _ => False) p.1.expr) := by
    intro p hp
    refine ⟨fun hk => ?_, fun hk => (hA.1 p hp).2.1 hk⟩
    obtain ⟨-, l1, l2, hsh⟩ := (hA.1 p hp).1 hk
    obtain ⟨z1, z2⟩ := hclear p.1 p.2 x₀ hsh (hsat p hp) (hgood p hp hk)
    refine ⟨?_, ?_, z1, z2⟩
    · rw [runSrc_offset, List.length_map, l1]
    · rw [runTgt_offset, List.length_map, l2]
  obtain ⟨act, hbits, hact⟩ := termBits_of_marking hinj x₀ hcol hX t 0 (subAt_self D) hT
    (identsOn_of t hA.2) hatoms
  have hl0 := typed_lengths D 0 hT
  have hs0 : runSrc (Cat.plusProgram r.program) D 0 = [] := List.eq_nil_of_length_eq_zero (by simpa using hl0.1)
  have ht0 : runTgt (Cat.plusProgram r.program) D 0 = [] := List.eq_nil_of_length_eq_zero (by simpa using hl0.2)
  rw [hs0, ht0] at hbits
  have hact' : act = true := by
    apply hact
    obtain ⟨o', e, tb', he, -, hcase⟩ := turnLetters_leaf P.X (Cat.plusProgram r.program) letterCup plusTabTurns D 0 0
      x₀ k hxk
    have hbit : Bit Cat r.program D x₀ x₀ := ⟨Relation.EqvGen.refl _, hnc⟩
    -- the letter of `x₀` and its turn letter
    have hmem : (x₀ ∈ (runSrc (Cat.plusProgram r.program) e o').map Prod.fst ∨
        x₀ ∈ (runTgt (Cat.plusProgram r.program) e o').map Prod.fst) ∧
        TurnLetterOf (Cat.plusProgram r.program) e o' x₀ := by
      rcases hcase with ⟨q, i, rfl, hi, hx, -⟩ | ⟨q, i, rfl, hi, hx, -⟩ | ⟨l, s, t', p, rfl, hp, hx, -⟩
      · have hm : x₀ ∈ (runTgt (Cat.plusProgram r.program) (CExpr.cup (S := P.R.signature) q) o').map Prod.fst := by
          rw [hx, List.getD_eq_getElem _ _ hi]
          exact List.mem_map_of_mem (List.getElem_mem hi)
        exact ⟨Or.inr hm, Or.inl ⟨q, rfl, hm⟩⟩
      · have hm : x₀ ∈ (runSrc (Cat.plusProgram r.program) (CExpr.cap (S := P.R.signature) q) o').map Prod.fst := by
          rw [hx, List.getD_eq_getElem _ _ hi]
          exact List.mem_map_of_mem (List.getElem_mem hi)
        exact ⟨Or.inl hm, Or.inr (Or.inl ⟨q, rfl, hm⟩)⟩
      · have hp0 : p = (0, 0) := by simpa [plusTabTurns] using hp
        subst hp0
        obtain ⟨Y, A, -, htw, -, -⟩ := (hX o' l s t' he).words
        refine ⟨Or.inr ?_, Or.inr (Or.inr ⟨l, s, t', rfl, by simpa using hx⟩)⟩
        simp only [runTgt, List.map_map, List.mem_map, List.mem_range]
        exact ⟨0, by rw [htw]; simp, by simpa using hx.symm⟩
    rcases leavesFrom_flatten (Cat := Cat) (wsr := r.program) t 0 (o', e) he with ⟨p, hp, hep⟩ | ⟨q, hq⟩
    · by_cases hk : p.1.kind = .local
      · obtain ⟨-, -, -, hsh⟩ := (hA.1 p hp).1 hk
        exact absurd (hturnc p.1 p.2 hsh (hsat p hp) (o', e) hep x₀ hmem.2) hnc
      · exact ⟨p, hp, hk, (o', e), hep, x₀, hmem.1, hbit⟩
    · simp only at hq
      subst hq
      rcases hmem.2 with ⟨q', hq', -⟩ | ⟨q', hq', -⟩ | ⟨l, s, t', hq', -⟩ <;> cases hq'
  rw [hact'] at hbits
  exact hbits

end StageA

end SymPlGH.Paper.Section14Composite

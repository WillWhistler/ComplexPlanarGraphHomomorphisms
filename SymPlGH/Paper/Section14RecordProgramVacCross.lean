module

public import SymPlGH.Paper.Section14RecordProgramOpsListFold
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The crossing above a corner leaf by a machine (proof of Theorem 14.10, `The content`)

The crossing just above the corner leaf `k` of a tree (`RTree.crossAt`) is a fold of the tree (`crossAlg`): with each
subtree the crossing found in it and whether it is a corner leaf. `crossAtProgram` computes it on every tree and corner
(`crossAtProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

/-- A value of the fold: the crossing found and the name of the corner leaf the subtree is. -/
abbrev CrV := Option (ℕ × ℕ × Bool) × Option ℕ
abbrev crEntryBits : BitEncoding (ℕ × ℕ × Bool) := prodBitEncoding NB (prodBitEncoding NB BB)
abbrev crVBits : BitEncoding CrV := prodBitEncoding (optionBitEncoding crEntryBits) (optionBitEncoding NB)

/-- The first crossing found among the legs. -/
def firstSome : List CrV → Option (ℕ × ℕ × Bool)
  | [] => none
  | v :: vs => match v.1 with
    | some x => some x
    | none => firstSome vs

/-- The found crossings of the legs, the first one first. -/
theorem crFirstSome_eq (vs : List CrV) : firstSome vs = ((vs.map Prod.fst).filterMap id).head? := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rcases h : v.1 with _ | x <;> simp [firstSome, h, ih]

/-- The crossings found among the legs, in order. -/
def crFoundP : Program (List CrV × ℕ) (List (ℕ × ℕ × Bool)) (prodBitEncoding (listBitEncoding crVBits) NB)
    (listBitEncoding crEntryBits) :=
  SymPlGH.Record.Direct.CoreProg.flatMapWithProgram (projectFirst (listBitEncoding crVBits) NB)
    (ifProgram ((optionIsSome crEntryBits).comp ((projectFirst _ (optionBitEncoding NB)).comp (entProgram crVBits)))
      (SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram ((optionGetD crEntryBits (0, 0, false)).comp
        ((projectFirst _ (optionBitEncoding NB)).comp (entProgram crVBits))))
      (constant _ _ []))

theorem crFoundP_run (vs : List CrV) (k : ℕ) : crFoundP.run (vs, k) = (vs.map Prod.fst).filterMap id := by
  simp only [crFoundP, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run, projectFirst_run]
  generalize (vs, k) = e
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, ih]
    rcases h : v.1 with _ | x <;> simp [h, ifProgram_run, Program.comp_run]

/-- **The fold of the crossing above the corner leaf** (the corner in the state). -/
def crossAlg : FoldAlg CrV ℕ crVBits NB where
  v₀ := (none, none)
  eqP :=
    ((ifProgram (SymPlGH.Record.Direct.CoreProg.isNilProgram crFoundP) (constant _ _ none)
      ((optionSome crEntryBits).comp (getDP (natProgram 0) crFoundP (0, 0, false)))).fanout (constant _ _ none)).fanout
      (projectSecond _ NB)
  crossProgram :=
    let f : Program ((ℕ × ℕ × Bool) × CrV × ℕ) (ℕ × ℕ × Bool) _ crEntryBits := projectFirst _ _
    let v : Program ((ℕ × ℕ × Bool) × CrV × ℕ) CrV _ crVBits := (projectFirst crVBits NB).comp (projectSecond _ _)
    let s : Program ((ℕ × ℕ × Bool) × CrV × ℕ) ℕ _ NB := (projectSecond crVBits NB).comp (projectSecond _ _)
    let name := (projectSecond (optionBitEncoding crEntryBits) (optionBitEncoding NB)).comp v
    ((ifProgram (SymPlGH.Record.Direct.CompileProg.andP ((optionIsSome NB).comp name)
        (eqP ((optionGetD NB 0).comp name) s))
      ((optionSome crEntryBits).comp f) ((projectFirst _ (optionBitEncoding NB)).comp v)).fanout
      (constant _ _ none)).fanout s
  readoutP := (constant _ crVBits (none, none)).fanout (projectSecond _ NB)
  cornerP := (((constant _ _ none).fanout ((optionSome NB).comp (projectFirst NB NB)))).fanout (projectSecond NB NB)

theorem RForest.crossAt_firstSome (k : ℕ) : ∀ cs : RForest,
    cs.crossAt k = firstSome (cs.trees.map fun t => (t.crossAt k, t.cornerName?))
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.crossAt, RForest.trees, List.map_cons, firstSome]
    rcases t.crossAt k with _ | x
    · exact RForest.crossAt_firstSome k rest
    · rfl

theorem crossAlg_eq (vs : List CrV) (k : ℕ) : crossAlg.eqP.run (vs, k) = ((firstSome vs, none), k) := by
  rw [crFirstSome_eq]
  simp only [crossAlg, Program.fanout_run, ifProgram_run, Program.comp_run, constant_run, optionSome_run, getDP_run,
    natProgram_run, projectSecond_run, SymPlGH.Record.Direct.CoreProg.isNilProgram_run, crFoundP_run]
  rcases (vs.map Prod.fst).filterMap id with _ | ⟨x, l⟩ <;> simp

theorem crName_test (o : Option ℕ) (k : ℕ) : (o.isSome && decide (o.getD 0 = k)) = decide (o = some k) := by
  cases o <;> simp

mutual
theorem crossAlg_tree : ∀ (t : RTree) (k : ℕ), crossAlg.tree t k = ((t.crossAt k, t.cornerName?), k)
  | .equality cs, k => by
    rw [FoldAlg.tree, crossAlg_forest cs k, crossAlg_eq, ← RForest.crossAt_firstSome]
    rfl
  | .crossing key p inv c, k => by
    rw [FoldAlg.tree, crossAlg_tree c k, show (RTree.crossing key p inv c).cornerName? = none from rfl, RTree.crossAt]
    generalize c.cornerName? = o
    simp only [crossAlg, Program.fanout_run, ifProgram_run, Program.comp_run, projectFirst_run,
      projectSecond_run, optionIsSome_run, optionGetD_run, eqP_run, optionSome_run, constant_run,
      SymPlGH.Record.Direct.CompileProg.andP_run]
    rcases o with _ | o
    · simp
    · by_cases hk : o = k <;> simp [hk]
  | .readout key k' p d, k => by simp [FoldAlg.tree, crossAlg, RTree.crossAt, RTree.cornerName?]
  | .corner c, k => by simp [FoldAlg.tree, crossAlg, RTree.crossAt, RTree.cornerName?]

theorem crossAlg_forest : ∀ (cs : RForest) (k : ℕ),
    crossAlg.forest cs k = (cs.trees.map fun t => (t.crossAt k, t.cornerName?), k)
  | .nil, k => rfl
  | .cons t rest, k => by
    simp only [FoldAlg.forest, crossAlg_tree t k, crossAlg_forest rest k, RForest.trees, List.map_cons]
end

/-! ## The machine -/

/-- The bound of the entries of a value. -/
def CrQV (M : ℕ) (_ : ℕ) (v : CrV) : Prop := (∀ x ∈ v.1, x.1 ≤ M ∧ x.2.1 ≤ M) ∧ ∀ y ∈ v.2, y ≤ M

theorem crGood (M k : ℕ) : crossAlg.FoldGood M (CrQV M) (fun _ s => s = k) (fun _ => 0) 1 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ => by simp [crossAlg, CrQV]
  eq := by
    intro n vs s hv hs
    subst hs
    rw [crossAlg_eq, crFirstSome_eq]
    refine ⟨⟨fun x hx => ?_, by simp⟩, rfl⟩
    have hx' := List.mem_of_mem_head? hx
    rw [List.mem_filterMap] at hx'
    obtain ⟨o, ho, rfl⟩ := hx'
    obtain ⟨v, hv', hvx⟩ := List.mem_map.1 ho
    exact (hv v hv').1 x hvx
  cross := by
    intro n f v s hf1 hf2 hv hs
    refine ⟨⟨fun x hx => ?_, by simp [crossAlg]⟩, by simpa [crossAlg] using hs⟩
    simp only [crossAlg, Program.fanout_run, ifProgram_run, Program.comp_run, projectFirst_run,
      projectSecond_run, optionIsSome_run, optionGetD_run, eqP_run, optionSome_run, constant_run,
      SymPlGH.Record.Direct.CompileProg.andP_run] at hx
    split_ifs at hx
    · cases hx; exact ⟨hf1, hf2⟩
    · exact hv.1 x hx
  readout := by
    intro n f s _ _ _ _ hs
    exact ⟨⟨by simp [crossAlg], by simp [crossAlg]⟩, by simpa [crossAlg] using hs⟩
  corner := by
    intro n x s hx hs
    refine ⟨⟨by simp [crossAlg], ?_⟩, by simpa [crossAlg] using hs⟩
    intro y hy
    simp [crossAlg] at hy
    omega
  μv₀ := by simp
  μeq := by intros; simp
  μcross := by intros; simp
  μreadout := by intros; simp
  μcorner := by intros; simp

/-- The bound of the bits of a value of the fold. -/
def crB (W : ℕ) : ℕ := 10 * W + 14

theorem cr_budget_poly (W : ℕ) (hW : 1 ≤ W) :
    2 * (2 * (W * (W + 1) + 1)) + 1 +
      (2 * (2 * (W * (16 * (W + 1) + 2 * (W * (crB W + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (crB W + 1) + 1 + crB W)) ≤ 10 ^ 6 * W ^ 4 := by
  have h1 : 1 ≤ W ^ 4 := Nat.one_le_pow _ _ hW
  have h2 : W ≤ W ^ 4 := by simpa using Nat.pow_le_pow_right hW (show 1 ≤ 4 by omega)
  have h3 : W ^ 2 ≤ W ^ 4 := Nat.pow_le_pow_right hW (by omega)
  have h4 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right hW (by omega)
  unfold crB
  ring_nf
  omega

/-- The budget of the machine of the crossing above a corner leaf. -/
def crA : ℕ := 10 ^ 6 * 200 ^ 4

/-- **The machine of the crossing just above a corner leaf.** -/
def crossAtProgram : Program (RTree × ℕ) (Option (ℕ × ℕ × Bool)) (prodBitEncoding rtreeBits NB)
    (optionBitEncoding crEntryBits) :=
  (projectFirst (optionBitEncoding crEntryBits) (optionBitEncoding NB)).comp ((projectFirst crVBits NB).comp
    (crossAlg.treeP 0 crA 4))

theorem crEntry_size_le {W M : ℕ} (x : ℕ × ℕ × Bool) (h1 : x.1 ≤ M) (h2 : x.2.1 ≤ M) (hM : Nat.size M ≤ W) :
    crEntryBits.size x ≤ 4 * W + 5 := by
  obtain ⟨a, b, c⟩ := x
  simp only [crEntryBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize]
  have : BB.size c ≤ 3 := by cases c <;> decide
  have ha : Nat.size a ≤ Nat.size M := Nat.size_le_size h1
  have hb : Nat.size b ≤ Nat.size M := Nat.size_le_size h2
  omega

/-- **The machine computes the crossing just above the corner leaf `k`** of every tree. -/
theorem crossAtProgram_run (t : RTree) (k : ℕ) : crossAtProgram.run (t, k) = t.crossAt k := by
  set sz := (FoldAlg.foldTreeInBits NB).size (t, k) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set W := 200 * (sz + 1) with hW
  have hsz' : sz = 2 * LNB.size t.code + 1 + NB.size k := by
    simp only [hsz, FoldAlg.foldTreeInBits, prodBitEncoding_size]; rfl
  have hL : t.code.length ≤ LNB.size t.code := length_le_listBitEncodingSize natBitEncoding t.code
  have hm : Nat.size (t.code.foldr max 0) ≤ sz := by
    rcases foldr_max_mem t.code with h | h
    · rw [h]; simp
    · have := elementSize_le_listBitEncodingSize natBitEncoding h
      rw [natBitEncoding_size_eq_natSize] at this
      change Nat.size _ ≤ LNB.size t.code at this
      omega
  have hMs : Nat.size M ≤ sz + 1 := by
    show Nat.size (t.code.foldr max 0 + 1) ≤ sz + 1
    have := natSize_add_le (t.code.foldr max 0) 1
    have : Nat.size 1 = 1 := by decide
    omega
  have hMW : Nat.size M ≤ W := by omega
  have hrun := crossAlg.treeP_run 0 crA 4 t k M (crB W) (crGood M k) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      obtain ⟨o₁, o₂⟩ := v
      obtain ⟨h₁, h₂⟩ := hv
      have e₁ : (optionBitEncoding crEntryBits).size o₁ ≤ 4 * W + 6 := by
        cases o₁ with
        | none => rw [optionBitEncoding_size_none]; omega
        | some x =>
          rw [optionBitEncoding_size_some]
          have := crEntry_size_le x (h₁ x rfl).1 (h₁ x rfl).2 hMW
          omega
      have e₂ : (optionBitEncoding NB).size o₂ ≤ W + 1 := by
        cases o₂ with
        | none => rw [optionBitEncoding_size_none]; omega
        | some y =>
          rw [optionBitEncoding_size_some, natBitEncoding_size_eq_natSize]
          have := Nat.size_le_size (h₂ y rfl)
          omega
      simp only [crVBits, prodBitEncoding_size]
      unfold crB
      omega)
    (fun n hn s' hs' => by
      subst hs'
      unfold crB
      omega)
    (by
      have hb := cr_budget_poly W (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (crB W) ≤
          2 * (2 * (W * (W + 1) + 1)) + 1 +
            (2 * (2 * (W * (16 * (W + 1) + 2 * (W * (crB W + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (crB W + 1) + 1 + crB W)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ W := by omega
        have hs : Nat.size M ≤ W := by omega
        gcongr
      have e : 10 ^ 6 * W ^ 4 = crA * (sz + 1) ^ 4 := by rw [hW]; unfold crA; ring
      rw [← hsz]
      omega)
  have e : crossAtProgram.run (t, k) = (crossAlg.tree t k).1.1 := by
    simp only [crossAtProgram, Program.comp_run, hrun]
    rfl
  rw [e, crossAlg_tree]

end SymPlGH.Paper.Section14Record

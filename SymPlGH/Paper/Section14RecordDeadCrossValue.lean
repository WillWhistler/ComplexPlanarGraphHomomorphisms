module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesDead
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# The value of the crossings that the normal form removes (Lemma 14.22, proof of Lemma 14.23)

A crossing over a subtree without leaves stands for a strip over a tree without leaves and decoders: by the rows of
the passage of its word, at every colour of its root its tensor is the cup joining the two sides of the crossing,
times the tensor of the subtree. So the tensor of a tree of a record is that of the tree with its crossings on legs
that end nowhere removed (`RTree.clearStubs`), times the cups of the removed crossings (`RTree.deadCross`), at every
index list that reads the strings of the sides of the removed crossings (`RTree.val_clearStubs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The names of the near side of a crossing (key, node, passage). -/
def deadNear (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) : List ℕ :=
  names nm x.1 nearSide 0 (crossWord ws x.2.1 x.2.2).length

/-- The names of the far side of a crossing (key, node, passage). -/
def deadFar (ws : WordProgram) (nm : Naming) (x : ℕ × ℕ × Bool) : List ℕ :=
  names nm x.1 farSide 0 (crossWord ws x.2.1 x.2.2).length

/-- **The cup of a removed crossing**: the far side reads the near side reversed. -/
def deadCup (ws : WordProgram) (nm : Naming) (ℓ : ℕ → ℕ) (x : ℕ × ℕ × Bool) : ℂ :=
  if ((deadNear ws nm x).map ℓ).reverse = (deadFar ws nm x).map ℓ then 1 else 0

/-- The product of the cups of a list of removed crossings. -/
def deadVal (ws : WordProgram) (nm : Naming) (ℓ : ℕ → ℕ) (l : List (ℕ × ℕ × Bool)) : ℂ :=
  (l.map (deadCup ws nm ℓ)).prod

theorem deadVal_append (ws : WordProgram) (nm : Naming) (ℓ : ℕ → ℕ) (l₁ l₂ : List (ℕ × ℕ × Bool)) :
    deadVal ws nm ℓ (l₁ ++ l₂) = deadVal ws nm ℓ l₁ * deadVal ws nm ℓ l₂ := by
  simp [deadVal, List.prod_append]

/-- **A removed crossing reads its strings**: its word has listed letters and the index lists of its two sides read
it (the near side reversed). -/
def DeadOK (K : StrandKit) (letters : List ℕ) (ws : WordProgram) (nm : Naming) (ℓ : ℕ → ℕ) (x : ℕ × ℕ × Bool) :
    Prop :=
  MagicBlocks.OnWord letters (crossWord ws x.2.1 x.2.2) ∧
    Valid K.dim (crossWord ws x.2.1 x.2.2) ((deadNear ws nm x).map ℓ).reverse ∧
    Valid K.dim (crossWord ws x.2.1 x.2.2) ((deadFar ws nm x).map ℓ)

variable {K : StrandKit} {letters : List ℕ} (ws : WordProgram) (nm : Naming)

theorem RForest.leaves_cons_eq_zero {t : RTree} {rest : RForest} (h : (RForest.cons t rest).leaves = 0) :
    t.leaves = 0 ∧ rest.leaves = 0 := by
  simp only [RForest.leaves] at h
  omega

mutual
/-- **A tree without leaves, its crossings removed, has the tensor `1`.** -/
theorem RTree.val_clearStubs_leafless (p : ℕ) (κ ℓ : ℕ → ℕ) :
    ∀ t : RTree, t.leaves = 0 → (t.clearStubs.toCTree ws nm).val K p κ ℓ = 1
  | .equality cs, h => by
    simp only [RTree.clearStubs, RTree.toCTree, CTree.val]
    exact RForest.val_clearStubs_leafless p κ ℓ cs h
  | .crossing _ _ _ c, h => by
    have hc : c.leaves = 0 := h
    simp only [RTree.clearStubs, hc, if_true, RTree.toCTree, RForest.toCForest, CTree.val, CForest.val]
  | .readout _ _ _ _, h => absurd h (by simp [RTree.leaves])
  | .corner _, h => absurd h (by simp [RTree.leaves])

theorem RForest.val_clearStubs_leafless (p : ℕ) (κ ℓ : ℕ → ℕ) :
    ∀ cs : RForest, cs.leaves = 0 → (cs.clearStubs.toCForest ws nm).val K p κ ℓ = 1
  | .nil, _ => by simp only [RForest.clearStubs, RForest.toCForest, CForest.val]
  | .cons t rest, h => by
    obtain ⟨h₁, h₂⟩ := RForest.leaves_cons_eq_zero h
    simp only [RForest.clearStubs, RForest.toCForest, CForest.val]
    rw [RTree.val_clearStubs_leafless p κ ℓ t h₁, RForest.val_clearStubs_leafless p κ ℓ rest h₂, one_mul]
end

variable {ws nm}

mutual
/-- **The tensor of a tree of a record is that of the tree with its crossings on legs that end nowhere removed,
times the cups of the removed crossings**, at every colour below `q`, when the removed crossings read their strings. -/
theorem RTree.val_clearStubs (M : MagicBlocks K.dim letters K.q K.pass) (κ ℓ : ℕ → ℕ) :
    ∀ t : RTree, (∀ x ∈ t.deadCross, DeadOK K letters ws nm ℓ x) → ∀ p < K.q,
      (t.toCTree ws nm).val K p κ ℓ = (t.clearStubs.toCTree ws nm).val K p κ ℓ * deadVal ws nm ℓ t.deadCross
  | .equality cs, h, p, hp => by
    simp only [RTree.clearStubs, RTree.toCTree, CTree.val, RTree.deadCross]
    exact RForest.val_clearStubs M κ ℓ cs h p hp
  | .crossing key q inv c, h, p, hp => by
    have hc : ∀ x ∈ c.deadCross, DeadOK K letters ws nm ℓ x := fun x hx =>
      h x (by simp only [RTree.deadCross]; exact List.mem_append_left _ hx)
    have ih : ∀ i : Fin K.q, (c.toCTree ws nm).val K i.val κ ℓ =
        (c.clearStubs.toCTree ws nm).val K i.val κ ℓ * deadVal ws nm ℓ c.deadCross :=
      fun i => RTree.val_clearStubs M κ ℓ c hc i.val i.isLt
    by_cases hl : c.leaves = 0
    · have hx : DeadOK K letters ws nm ℓ (key, q, inv) := h _ (by simp [RTree.deadCross, hl])
      obtain ⟨hon, va, vb⟩ := hx
      simp only [deadNear, deadFar] at va vb hon
      have h1 : ∀ i : Fin K.q, (c.clearStubs.toCTree ws nm).val K i.val κ ℓ = 1 := fun i =>
        RTree.val_clearStubs_leafless ws nm i.val κ ℓ c hl
      simp only [RTree.toCTree, CTree.val, RTree.clearStubs, hl, if_true, RForest.toCForest, CForest.val,
        RTree.deadCross, deadVal_append, one_mul]
      rw [Finset.sum_congr rfl fun i _ => by rw [ih i, h1 i, one_mul], ← Finset.sum_mul,
        wordBlock_rowSum M _ hon p hp _ _ va vb]
      rw [mul_comm]
      simp only [deadVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
    · simp only [RTree.toCTree, CTree.val, RTree.clearStubs, hl, ite_false, RTree.deadCross, List.append_nil]
      rw [Finset.sum_congr rfl fun i _ => by rw [ih i], Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  | .readout _ _ _ _, _, p, _ => by simp [RTree.clearStubs, RTree.deadCross, deadVal]
  | .corner _, _, p, _ => by simp [RTree.clearStubs, RTree.deadCross, deadVal]

theorem RForest.val_clearStubs (M : MagicBlocks K.dim letters K.q K.pass) (κ ℓ : ℕ → ℕ) :
    ∀ cs : RForest, (∀ x ∈ cs.deadCross, DeadOK K letters ws nm ℓ x) → ∀ p < K.q,
      (cs.toCForest ws nm).val K p κ ℓ = (cs.clearStubs.toCForest ws nm).val K p κ ℓ * deadVal ws nm ℓ cs.deadCross
  | .nil, _, p, _ => by simp [RForest.clearStubs, RForest.toCForest, CForest.val, RForest.deadCross, deadVal]
  | .cons t rest, h, p, hp => by
    simp only [RForest.clearStubs, RForest.toCForest, CForest.val, RForest.deadCross, deadVal_append]
    rw [RTree.val_clearStubs M κ ℓ t (fun x hx => h x (List.mem_append_left _ hx)) p hp,
      RForest.val_clearStubs M κ ℓ rest (fun x hx => h x (List.mem_append_right _ hx)) p hp]
    ring
end

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Even.Direct.RecipePortsIn
public import SymPlGH.Even.Direct.RecipeCoreEnds
public import SymPlGH.Even.Direct.RecipeAnchorsRecipe
public import SymPlGH.Even.Direct.CapsOffRailsC

/-!
# The boundary words of a compiled expression outside its island cores

Section 14 (the old names lie below the two strands), Lemma 14.37, Lemmas 14.23 and 14.34.

A compressed expression has its boundary words in a set `good₀` of datum letters outside its island cores
(`CExpr.PortsInC`) when every leaf not inside a composite passing the island test, and every composite passing it,
has the datum letters of the source and target words of its expansion in `good₀` (`CExpr.BoundaryIn`). The property
passes to the arms of a composite that is no island core and to the arms of a tensor product
(`CExpr.PortsInC.comp_left`, `CExpr.PortsInC.tensor_left`, …), and gives the boundary words of every node
(`CExpr.PortsInC.boundary_in`) and the condition `PortQ` at every block (`blocksFit_portsIn`).

The property is carried through the compile from the letters of the words, a set `good` of letters closed under duals
whose datum letters are in `good₀`, the readers reading letters of their pieces and the occurrences joining the datum
letters of their words. A coupon of a recipe has the boundary words of its leaves among the letters of its source and
target words (`portsInC_couponExpr`); a compiled cap among those of its word and of its cuts (`portsInC_cutCap`). An
island core of a recipe has as source the source of its first coupon and as target the target of the recipe
(`srcIn_couponExpr`, `tgtIn_recipeC`). So a compiled recipe has its boundary words in `good₀` outside its island cores
when the recipe has its port words in `good` outside its island cores (`Expr.PortsIn`) and the ends of its island
cores in `good` (`Expr.CoreEnds`), the compiled words reading letters of the recipe words (`portsInC_recipeC`). The
readers of the strand starts read pieces of the words of the ribbons of the row (`portsInC_withReads`,
`startPieces_mem`), and the elimination of the drawing reads the words of the ribbons of the rows and the empty word
only (`portsInC_compressReplayC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Respelled recipes -/

namespace Expr

variable {core : ℕ → Bool} {good : Letter → Prop}

/-- **The port words of a respelled recipe outside its island cores are in `good`** when those of the recipe are: a
respelled recipe reads at every address a copy of the word of the recipe at the address it respells, and keeps the
labels of its coupons. -/
theorem PortsIn.of_respellRel {ws ws' : WordProgram} :
    ∀ {r r' : Recipe}, RespellRel ws ws' r r' → r.PortsIn core ws good → r'.PortsIn core ws' good
  | .coupon _ _ _, r', h, hp => by
      cases r' <;> simp only [RespellRel] at h
      refine ⟨?_, ?_⟩
      · rw [h.2.1.word]
        exact hp.1
      · rw [h.2.2.word]
        exact hp.2
  | .identity _, r', h, hp => by
      cases r' <;> simp only [RespellRel] at h
      show ∀ a ∈ ws'.word _, good a
      rw [h.word]
      exact hp
  | .cup _, r', h, hp => by
      cases r' <;> simp only [RespellRel] at h
      show ∀ a ∈ ws'.word _, good a
      rw [h.word]
      exact hp
  | .cap _, r', h, hp => by
      cases r' <;> simp only [RespellRel] at h
      show ∀ a ∈ ws'.word _, good a
      rw [h.word]
      exact hp
  | .comp _ _, r', h, hp => by
      cases r' with
      | comp f' g' =>
          simp only [RespellRel] at h
          rcases hp with hc | ⟨hf, hg⟩
          · exact Or.inl ((RespellRel.coreHead_eq h.1).trans hc)
          · exact Or.inr ⟨PortsIn.of_respellRel h.1 hf, PortsIn.of_respellRel h.2 hg⟩
      | _ => simp only [RespellRel] at h
  | .tensor _ _, r', h, hp => by
      cases r' with
      | tensor f' g' =>
          simp only [RespellRel] at h
          exact ⟨PortsIn.of_respellRel h.1 hp.1, PortsIn.of_respellRel h.2 hp.2⟩
      | _ => simp only [RespellRel] at h

/-- The ends of an island core of a recipe. -/
theorem CoreEnds.of_core {ws : WordProgram} {f g : Recipe} (h : (Expr.comp f g).CoreEnds core ws good)
    (hc : f.coreHead core = true) : (∀ a ∈ f.src ws, good a) ∧ ∀ a ∈ g.tgt ws, good a := by
  have h' : if f.coreHead core = true then (∀ a ∈ f.src ws, good a) ∧ ∀ a ∈ g.tgt ws, good a
      else f.CoreEnds core ws good ∧ g.CoreEnds core ws good := h
  rw [ite_eq_left hc] at h'
  exact h'

/-- The arms of a composite that is no island core keep the ends of their island cores. -/
theorem CoreEnds.of_not_core {ws : WordProgram} {f g : Recipe} (h : (Expr.comp f g).CoreEnds core ws good)
    (hc : ¬f.coreHead core = true) : f.CoreEnds core ws good ∧ g.CoreEnds core ws good := by
  have h' : if f.coreHead core = true then (∀ a ∈ f.src ws, good a) ∧ ∀ a ∈ g.tgt ws, good a
      else f.CoreEnds core ws good ∧ g.CoreEnds core ws good := h
  rw [ite_eq_right hc] at h'
  exact h'

/-- **The ends of the island cores of a respelled recipe are in `good`** when those of the recipe are: a respelled
recipe reads one word at its source and its target, and keeps the head tests. -/
theorem CoreEnds.of_respellRel {ws ws' : WordProgram} :
    ∀ {r r' : Recipe}, RespellRel ws ws' r r' → r.CoreEnds core ws good → r'.CoreEnds core ws' good
  | .coupon _ _ _, r', h, _ => by
      cases r' <;> simp only [RespellRel] at h
      exact trivial
  | .identity _, r', h, _ => by
      cases r' <;> simp only [RespellRel] at h
      exact trivial
  | .cup _, r', h, _ => by
      cases r' <;> simp only [RespellRel] at h
      exact trivial
  | .cap _, r', h, _ => by
      cases r' <;> simp only [RespellRel] at h
      exact trivial
  | .comp f g, r', h, hc => by
      cases r' with
      | comp f' g' =>
          simp only [RespellRel] at h
          have hh : f'.coreHead core = f.coreHead core := RespellRel.coreHead_eq h.1
          show if f'.coreHead core = true then (∀ a ∈ f'.src ws', good a) ∧ ∀ a ∈ g'.tgt ws', good a
            else f'.CoreEnds core ws' good ∧ g'.CoreEnds core ws' good
          rw [hh]
          by_cases hcf : f.coreHead core = true
          · rw [ite_eq_left hcf]
            obtain ⟨hs, ht⟩ := hc.of_core hcf
            rw [(RespellRel.src_tgt h.1).1, (RespellRel.src_tgt h.2).2]
            exact ⟨hs, ht⟩
          · rw [ite_eq_right hcf]
            obtain ⟨hf, hg⟩ := hc.of_not_core hcf
            exact ⟨CoreEnds.of_respellRel h.1 hf, CoreEnds.of_respellRel h.2 hg⟩
      | _ => simp only [RespellRel] at h
  | .tensor _ _, r', h, hc => by
      cases r' with
      | tensor f' g' =>
          simp only [RespellRel] at h
          exact ⟨CoreEnds.of_respellRel h.1 hc.1, CoreEnds.of_respellRel h.2 hc.2⟩
      | _ => simp only [RespellRel] at h

end Expr

/-! ## The owners of a state -/

/-- **The port words of the owners of a state outside their island cores have their letters in `good`**
(Lemma 14.37). -/
def PortsInAt (core : ℕ → Bool) (good : Letter → Prop) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.PortsIn core p.1.1 good

/-- **The ends of the island cores of the owners of a state are in `good`** (Lemma 14.37). -/
def CoreEndsAt (core : ℕ → Bool) (good : Letter → Prop) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CoreEnds core p.1.1 good

/-- **The port words of the respelled owners outside their island cores are in `good`** when those of the owners are:
a respelled owner reads copies of the words of the owner it respells. -/
theorem PortsInAt.respell {core : ℕ → Bool} {good : Letter → Prop} {p : MacroState} (h : PortsInAt core good p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : PortsInAt core good (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact Expr.PortsIn.of_respellRel hrel (h v hv recipe hr)

/-- **The ends of the island cores of the respelled owners are in `good`** when those of the owners are. -/
theorem CoreEndsAt.respell {core : ℕ → Bool} {good : Letter → Prop} {p : MacroState} (h : CoreEndsAt core good p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : CoreEndsAt core good (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact Expr.CoreEnds.of_respellRel hrel (h v hv recipe hr)

/-! ## Boundary words in a set of datum letters -/

section Boundary

variable {n : ℕ} {S : CouponSignature n} (isIslandC : CExpr S → Bool) (X : CompressedExpansion S)
  (ws : WordProgram) (good₀ : Fin n → Prop)

/-- **The source and target words of the expansion of a node have their datum letters in `good₀`.** -/
def CExpr.BoundaryIn (c : CExpr S) : Prop :=
  ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) →
    (∀ a ∈ E.1, good₀ a) ∧ ∀ a ∈ E.2.1, good₀ a

/-- The source word of the expansion of a node has its datum letters in `good₀`. -/
def CExpr.SrcIn (c : CExpr S) : Prop :=
  ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) → ∀ a ∈ E.1, good₀ a

/-- The target word of the expansion of a node has its datum letters in `good₀`. -/
def CExpr.TgtIn (c : CExpr S) : Prop :=
  ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) → ∀ a ∈ E.2.1, good₀ a

/-- **A compressed expression has its boundary words in `good₀` outside its island cores** (Lemma 14.37): every
composite passing the island test and every leaf outside such composites has the datum letters of the source and target
words of its expansion in `good₀`. -/
def CExpr.PortsInC : CExpr S → Prop
  | .comp f g => if isIslandC (.comp f g) = true then CExpr.BoundaryIn X ws good₀ (.comp f g)
      else CExpr.PortsInC f ∧ CExpr.PortsInC g
  | .tensor f g => CExpr.PortsInC f ∧ CExpr.PortsInC g
  | s => CExpr.BoundaryIn X ws good₀ s

variable {isIslandC X ws good₀}

/-- Boundary words in `good₀` give source words in `good₀`. -/
theorem CExpr.BoundaryIn.src_in {c : CExpr S} (h : CExpr.BoundaryIn X ws good₀ c) : CExpr.SrcIn X ws good₀ c :=
  fun E ps hE => (h E ps hE).1

/-- Boundary words in `good₀` give target words in `good₀`. -/
theorem CExpr.BoundaryIn.tgt_in {c : CExpr S} (h : CExpr.BoundaryIn X ws good₀ c) : CExpr.TgtIn X ws good₀ c :=
  fun E ps hE => (h E ps hE).2

/-- Source and target words in `good₀` give boundary words in `good₀`. -/
theorem CExpr.boundaryIn_of {c : CExpr S} (hs : CExpr.SrcIn X ws good₀ c) (ht : CExpr.TgtIn X ws good₀ c) :
    CExpr.BoundaryIn X ws good₀ c :=
  fun E ps hE => ⟨hs E ps hE, ht E ps hE⟩

/-- A composite reads its source on its first arm. -/
theorem CExpr.srcIn_comp {f g : CExpr S} (hf : CExpr.SrcIn X ws good₀ f) : CExpr.SrcIn X ws good₀ (.comp f g) := by
  intro E ps hE
  simp only [CExpr.expandVars] at hE
  split at hE
  · rename_i u v0 e pf v w e' pg hf' hg'
    split_ifs at hE with hv
    subst hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, -⟩ := hE
    have h1 := hf _ _ hf'
    exact h1
  · exact absurd hE (by simp)

/-- A composite reads its target on its second arm. -/
theorem CExpr.tgtIn_comp {f g : CExpr S} (hg : CExpr.TgtIn X ws good₀ g) : CExpr.TgtIn X ws good₀ (.comp f g) := by
  intro E ps hE
  simp only [CExpr.expandVars] at hE
  split at hE
  · rename_i u v0 e pf v w e' pg hf' hg'
    split_ifs at hE with hv
    subst hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, -⟩ := hE
    have h1 := hg _ _ hg'
    exact h1
  · exact absurd hE (by simp)

/-- A tensor of expressions with source words in `good₀` has source words in `good₀`. -/
theorem CExpr.srcIn_tensor {f g : CExpr S} (hf : CExpr.SrcIn X ws good₀ f) (hg : CExpr.SrcIn X ws good₀ g) :
    CExpr.SrcIn X ws good₀ (.tensor f g) := by
  intro E ps hE
  simp only [CExpr.expandVars] at hE
  split at hE
  · rename_i u v e pf u' v' e' pg hf' hg'
    simp only [Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, -⟩ := hE
    have h1 := hf _ _ hf'
    have h2 := hg _ _ hg'
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h1 a ha
    · exact h2 a ha
  · exact absurd hE (by simp)

/-- A tensor of expressions with target words in `good₀` has target words in `good₀`. -/
theorem CExpr.tgtIn_tensor {f g : CExpr S} (hf : CExpr.TgtIn X ws good₀ f) (hg : CExpr.TgtIn X ws good₀ g) :
    CExpr.TgtIn X ws good₀ (.tensor f g) := by
  intro E ps hE
  simp only [CExpr.expandVars] at hE
  split at hE
  · rename_i u v e pf u' v' e' pg hf' hg'
    simp only [Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, -⟩ := hE
    have h1 := hf _ _ hf'
    have h2 := hg _ _ hg'
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h1 a ha
    · exact h2 a ha
  · exact absurd hE (by simp)

/-- A composite of expressions with boundary words in `good₀` has boundary words in `good₀`. -/
theorem CExpr.boundaryIn_comp {f g : CExpr S} (hf : CExpr.BoundaryIn X ws good₀ f)
    (hg : CExpr.BoundaryIn X ws good₀ g) : CExpr.BoundaryIn X ws good₀ (.comp f g) :=
  CExpr.boundaryIn_of (CExpr.srcIn_comp hf.src_in) (CExpr.tgtIn_comp hg.tgt_in)

/-- A tensor of expressions with boundary words in `good₀` has boundary words in `good₀`. -/
theorem CExpr.boundaryIn_tensor {f g : CExpr S} (hf : CExpr.BoundaryIn X ws good₀ f)
    (hg : CExpr.BoundaryIn X ws good₀ g) : CExpr.BoundaryIn X ws good₀ (.tensor f g) :=
  CExpr.boundaryIn_of (CExpr.srcIn_tensor hf.src_in hg.src_in) (CExpr.tgtIn_tensor hf.tgt_in hg.tgt_in)

/-- **Every node with its boundary words in `good₀` outside the island cores has its boundary words in `good₀`.** -/
theorem CExpr.PortsInC.boundary_in : ∀ {c : CExpr S}, CExpr.PortsInC isIslandC X ws good₀ c →
    CExpr.BoundaryIn X ws good₀ c
  | .comp f g, h => by
      have h' : if isIslandC (.comp f g) = true then CExpr.BoundaryIn X ws good₀ (.comp f g)
          else CExpr.PortsInC isIslandC X ws good₀ f ∧ CExpr.PortsInC isIslandC X ws good₀ g := h
      split_ifs at h'
      · exact h'
      · exact CExpr.boundaryIn_comp (CExpr.PortsInC.boundary_in (c := f) h'.1)
          (CExpr.PortsInC.boundary_in (c := g) h'.2)
  | .tensor f g, h => CExpr.boundaryIn_tensor (CExpr.PortsInC.boundary_in (c := f) h.1)
      (CExpr.PortsInC.boundary_in (c := g) h.2)
  | .occ _, h => h
  | .read _, h => h
  | .select _, h => h
  | .table _ _ _, h => h
  | .identity _, h => h
  | .cup _, h => h
  | .cap _, h => h

/-- **The arms of a composite that is no island core keep their boundary words in `good₀`.** -/
theorem CExpr.PortsInC.comp_left {f g : CExpr S} (h : CExpr.PortsInC isIslandC X ws good₀ (.comp f g))
    (hi : isIslandC (.comp f g) = false) : CExpr.PortsInC isIslandC X ws good₀ f := by
  have h' : if isIslandC (.comp f g) = true then CExpr.BoundaryIn X ws good₀ (.comp f g)
      else CExpr.PortsInC isIslandC X ws good₀ f ∧ CExpr.PortsInC isIslandC X ws good₀ g := h
  have hn : ¬isIslandC (.comp f g) = true := by
    rw [hi]
    exact Bool.false_ne_true
  rw [ite_eq_right hn] at h'
  exact h'.1

/-- The ports outside the cores of a composite that is not an island hold for its right factor. -/
theorem CExpr.PortsInC.comp_right {f g : CExpr S} (h : CExpr.PortsInC isIslandC X ws good₀ (.comp f g))
    (hi : isIslandC (.comp f g) = false) : CExpr.PortsInC isIslandC X ws good₀ g := by
  have h' : if isIslandC (.comp f g) = true then CExpr.BoundaryIn X ws good₀ (.comp f g)
      else CExpr.PortsInC isIslandC X ws good₀ f ∧ CExpr.PortsInC isIslandC X ws good₀ g := h
  have hn : ¬isIslandC (.comp f g) = true := by
    rw [hi]
    exact Bool.false_ne_true
  rw [ite_eq_right hn] at h'
  exact h'.2

/-- The ports outside the cores of a tensor hold for its left factor. -/
theorem CExpr.PortsInC.tensor_left {f g : CExpr S} (h : CExpr.PortsInC isIslandC X ws good₀ (.tensor f g)) :
    CExpr.PortsInC isIslandC X ws good₀ f :=
  h.1

/-- The ports outside the cores of a tensor hold for its right factor. -/
theorem CExpr.PortsInC.tensor_right {f g : CExpr S} (h : CExpr.PortsInC isIslandC X ws good₀ (.tensor f g)) :
    CExpr.PortsInC isIslandC X ws good₀ g :=
  h.2

/-- **A composite of two arms with their boundary words in `good₀`** has them, at any island test. -/
theorem CExpr.portsInC_comp {f g : CExpr S} (hf : CExpr.PortsInC isIslandC X ws good₀ f)
    (hg : CExpr.PortsInC isIslandC X ws good₀ g) : CExpr.PortsInC isIslandC X ws good₀ (.comp f g) := by
  show if isIslandC (.comp f g) = true then CExpr.BoundaryIn X ws good₀ (.comp f g)
    else CExpr.PortsInC isIslandC X ws good₀ f ∧ CExpr.PortsInC isIslandC X ws good₀ g
  split_ifs
  · exact CExpr.boundaryIn_comp hf.boundary_in hg.boundary_in
  · exact ⟨hf, hg⟩

/-- **An island core with its boundary words in `good₀`** has its boundary words in `good₀` outside the cores. -/
theorem CExpr.portsInC_island {f g : CExpr S} (hi : isIslandC (.comp f g) = true)
    (h : CExpr.BoundaryIn X ws good₀ (.comp f g)) : CExpr.PortsInC isIslandC X ws good₀ (.comp f g) := by
  show if isIslandC (.comp f g) = true then CExpr.BoundaryIn X ws good₀ (.comp f g)
    else CExpr.PortsInC isIslandC X ws good₀ f ∧ CExpr.PortsInC isIslandC X ws good₀ g
  rw [ite_eq_left hi]
  exact h

end Boundary

/-! ## The leaves -/

section Leaves

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram) {good : Letter → Prop}
  {good₀ : Fin n → Prop}

/-- The letters of the dual of a word are the duals of its letters. -/
theorem exists_of_mem_dualWord {W : Word} {a : Letter} (h : a ∈ WordNode.dualWord W) :
    ∃ b ∈ W, a = dualLetter b := by
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at h
  obtain ⟨⟨x, o⟩, hx, rfl⟩ := h
  exact ⟨(x, o), hx, rfl⟩

/-- **A word in `good` has its port words in `good` at both orientations** when `good` is closed under duals. -/
theorem portWordAt_in (hdual : ∀ a, good a → good (dualLetter a)) {A : ℕ} (hA : ∀ a ∈ ws.word A, good a) :
    ∀ b : Bool, ∀ a ∈ portWordAt ws (A, b), good a
  | false, a, ha => hA a ha
  | true, a, ha => by
      obtain ⟨x, hx, rfl⟩ := exists_of_mem_dualWord (W := ws.word A) ha
      exact hdual x (hA x hx)

/-- The first letter of a word in `good`, or the default letter, is in `good` when the default letter is. -/
theorem good_headD (hdef : good (0, false)) {W : Word} (hW : ∀ a ∈ W, good a) : good (W.headD (0, false)) := by
  cases W with
  | nil => exact hdef
  | cons x _ => exact hW x List.mem_cons_self

/-- A table with good source letters has source words in `good₀`. -/
theorem srcIn_table (hX : ∀ a, good a → good₀ (X.letterOf a)) {l : ℕ} {s t : ℕ × Bool}
    (hs : ∀ a ∈ portWordAt ws s, good a) : CExpr.SrcIn X ws good₀ (.table l s t) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact hX x (hs x hx)

/-- A table with good target letters has target words in `good₀`. -/
theorem tgtIn_table (hX : ∀ a, good a → good₀ (X.letterOf a)) {l : ℕ} {s t : ℕ × Bool}
    (ht : ∀ a ∈ portWordAt ws t, good a) : CExpr.TgtIn X ws good₀ (.table l s t) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact hX x (ht x hx)

/-- **A table coupon between words in `good` has its boundary words in `good₀`.** -/
theorem boundaryIn_table (hX : ∀ a, good a → good₀ (X.letterOf a)) {l : ℕ} {s t : ℕ × Bool}
    (hs : ∀ a ∈ portWordAt ws s, good a) (ht : ∀ a ∈ portWordAt ws t, good a) :
    CExpr.BoundaryIn X ws good₀ (.table l s t) :=
  CExpr.boundaryIn_of (srcIn_table X ws hX hs) (tgtIn_table X ws hX ht)

/-- **The identity of a word in `good` has its boundary words in `good₀`.** -/
theorem boundaryIn_identity (hX : ∀ a, good a → good₀ (X.letterOf a)) {q : ℕ × Bool}
    (hq : ∀ a ∈ portWordAt ws q, good a) : CExpr.BoundaryIn X ws good₀ (.identity q) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hX x (hq x hx)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hX x (hq x hx)

/-- **The cup of a word in `good` has its boundary words in `good₀`**, `good` closed under duals. -/
theorem boundaryIn_cup (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    {q : ℕ × Bool} (hq : ∀ a ∈ portWordAt ws q, good a) : CExpr.BoundaryIn X ws good₀ (.cup q) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  refine ⟨fun a ha => absurd ha List.not_mem_nil, fun a ha => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hx with hx | hx
  · exact hX x (hq x hx)
  · obtain ⟨y, hy, rfl⟩ := exists_of_mem_dualWord hx
    exact hX _ (hdual y (hq y hy))

/-- **The cap of a word in `good` has its boundary words in `good₀`**, `good` closed under duals. -/
theorem boundaryIn_cap (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    {q : ℕ × Bool} (hq : ∀ a ∈ portWordAt ws q, good a) : CExpr.BoundaryIn X ws good₀ (.cap q) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  refine ⟨fun a ha => ?_, fun a ha => absurd ha List.not_mem_nil⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := exists_of_mem_dualWord hx
    exact hX _ (hdual y (hq y hy))
  · exact hX x (hq x hx)

/-- **A reader of a letter in `good₀` has its boundary words in `good₀`.** -/
theorem boundaryIn_read {a : Fin n} (ha : good₀ a) : CExpr.BoundaryIn X ws good₀ (.read a) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [List.mem_singleton.mp hb]
    exact ha
  · rw [List.mem_singleton.mp hb]
    exact ha

/-- **The readers of letters in `good₀` have their boundary words in `good₀`.** -/
theorem boundaryIn_select {ls : List (Fin n)} (h : ∀ a ∈ ls, good₀ a) : CExpr.BoundaryIn X ws good₀ (.select ls) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  exact ⟨h, h⟩

/-- **An occurrence of a coupon on letters in `good₀` has its boundary words in `good₀`.** -/
theorem boundaryIn_occ {k : Fin S.coupons} (h1 : ∀ a ∈ S.input k, good₀ a) (h2 : ∀ a ∈ S.output k, good₀ a) :
    CExpr.BoundaryIn X ws good₀ (.occ k) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  exact ⟨h1, h2⟩

end Leaves

/-! ## The compiled recipes -/

section Recipes

variable {n : ℕ} {S : CouponSignature n} (isIslandC : CExpr S → Bool) (X : CompressedExpansion S) (ws : WordProgram)
  {good : Letter → Prop} {good₀ : Fin n → Prop}

/-- A member of a zip with a function comes from a member of the right list. -/
theorem mem_zipWith_right {α β γ : Type} {f : α → β → γ} :
    ∀ {l₁ : List α} {l₂ : List β} {x : γ}, x ∈ List.zipWith f l₁ l₂ → ∃ a b, b ∈ l₂ ∧ x = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: _, b :: _, _, h => by
      simp only [List.zipWith, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, b, List.mem_cons_self, rfl⟩
      · obtain ⟨a', b', hb', rfl⟩ := mem_zipWith_right h
        exact ⟨a', b', List.mem_cons_of_mem _ hb', rfl⟩

/-- **The words of the pieces of a spine are parts of its word.** -/
theorem mem_of_mem_spinePieces {A c : ℕ} (hc : c ∈ spinePieces ws A) {a : Letter} (ha : a ∈ ws.word c) :
    a ∈ ws.word A := by
  rw [← flatMap_spinePieces ws A]
  exact List.mem_flatMap.mpr ⟨c, hc, ha⟩

/-- A tensor of expressions with ports outside the cores has ports outside the cores. -/
theorem portsInC_tensorList : ∀ (cs : List (CExpr S)) {c : CExpr S},
    (∀ d ∈ cs, CExpr.PortsInC isIslandC X ws good₀ d) → tensorList cs = some c →
      CExpr.PortsInC isIslandC X ws good₀ c
  | [], _, _, h => by simp [tensorList] at h
  | [d], _, hd, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hd d List.mem_cons_self
  | d :: d' :: ds, _, hd, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      exact ⟨hd d List.mem_cons_self,
        portsInC_tensorList (d' :: ds) (fun e he => hd e (List.mem_cons_of_mem _ he)) hc'⟩

/-- **The pieces of the readers of a word in `good` have their boundary words in `good₀`**: every piece is the
identity of a piece of the spine of the word, read at its first letter or not. -/
theorem portsInC_freshPieces (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdef : good (0, false))
    (rl : Letter → Fin n) (hrl : ∀ a, good a → good₀ (rl a)) (flags : List Bool) {A : ℕ}
    (hA : ∀ a ∈ ws.word A, good a) {r : CExpr S}
    (h : tensorList (List.zipWith (freshPiece rl ws) flags (spinePieces ws A)) = some r) :
    CExpr.PortsInC isIslandC X ws good₀ r :=
  portsInC_tensorList isIslandC X ws _ (fun d hd => by
    obtain ⟨b, c, hc, rfl⟩ := mem_zipWith_right hd
    have hc' : ∀ a ∈ ws.word c, good a := fun a ha => hA a (mem_of_mem_spinePieces ws hc ha)
    unfold freshPiece
    split
    · refine CExpr.portsInC_comp ?_ ?_
      · exact boundaryIn_identity X ws hX (q := (c, false)) hc'
      · exact boundaryIn_read X ws (hrl _ (good_headD hdef hc'))
    · exact boundaryIn_identity X ws hX (q := (c, false)) hc') h

/-- **A coupon of a recipe has the boundary words of its leaves among the letters of its words**
(Lemmas 14.34 and 14.37): a table of list `1` at its two words, the readers of its read inputs and of its fresh outputs
at pieces of them, an occurrence at the datum letters of its words, the leg of a decoder at the last letter of its
target, and a coupon with no occurrence at the identity of its source. -/
theorem portsInC_couponExpr (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdef : good (0, false))
    (NT : NodeTables S) (hrl : ∀ a, good a → good₀ (NT.readLetter a))
    (hin : ∀ l u v k, NT.occOf l u v = some k → (∀ a ∈ u, good a) → ∀ b ∈ S.input k, good₀ b)
    (hout : ∀ l u v k, NT.occOf l u v = some k → (∀ a ∈ v, good a) → ∀ b ∈ S.output k, good₀ b)
    (l s t : ℕ) (hs : ∀ a ∈ ws.word s, good a) (ht : ∀ a ∈ ws.word t, good a) :
    CExpr.PortsInC isIslandC X ws good₀ (couponExpr NT ws l s t) := by
  have htable : CExpr.PortsInC isIslandC X ws good₀ (tableExpr NT ws l s t) := by
    unfold tableExpr
    split
    · rename_i r hr
      unfold freshReadOf at hr
      split at hr
      · refine CExpr.portsInC_comp ?_ ?_
        · exact boundaryIn_table X ws hX (s := (s, false)) (t := (t, false)) hs ht
        · exact portsInC_freshPieces isIslandC X ws hX hdef NT.readLetter hrl _ ht hr
      · cases hr
    · exact boundaryIn_table X ws hX (s := (s, false)) (t := (t, false)) hs ht
  unfold couponExpr
  split
  · split
    · rename_i ri hri
      unfold inReadOf at hri
      split at hri
      · cases hri
      · split at hri
        · exact CExpr.portsInC_comp (portsInC_freshPieces isIslandC X ws hX hdef NT.readLetter hrl _ hs hri) htable
        · cases hri
    · exact htable
  · split
    · rename_i k hk
      have hI : ∀ b ∈ S.input k, good₀ b := hin l _ _ k hk hs
      have hO : ∀ b ∈ S.output k, good₀ b := hout l _ _ k hk ht
      split
      · rename_i r hr
        obtain ⟨-, _, _, hw, hr1, -⟩ := decoderLeg_spec hr
        have hid : ∀ a ∈ ws.word r, good a := fun a ha => ht a (by
          rw [hw]
          refine List.mem_append_right _ ?_
          rw [← hr1]
          exact ha)
        refine CExpr.portsInC_comp ?_ (CExpr.portsInC_comp ?_ ⟨?_, ?_⟩)
        · exact boundaryIn_select X ws hI
        · exact boundaryIn_occ X ws hI hO
        · exact boundaryIn_select X ws fun b hb => hO b (List.dropLast_subset _ hb)
        · exact boundaryIn_identity X ws hX (q := (r, false)) hid
      · refine CExpr.portsInC_comp ?_ (CExpr.portsInC_comp ?_ ?_)
        · exact boundaryIn_select X ws hI
        · exact boundaryIn_occ X ws hI hO
        · exact boundaryIn_select X ws hO
    · exact boundaryIn_identity X ws hX (q := (s, false)) hs

/-- **The source of a coupon of a recipe is read among the letters of its source word** (Lemma 14.34). -/
theorem srcIn_couponExpr (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdef : good (0, false)) (NT : NodeTables S)
    (hrl : ∀ a, good a → good₀ (NT.readLetter a))
    (hin : ∀ l u v k, NT.occOf l u v = some k → (∀ a ∈ u, good a) → ∀ b ∈ S.input k, good₀ b)
    (l s t : ℕ) (hs : ∀ a ∈ ws.word s, good a) : CExpr.SrcIn X ws good₀ (couponExpr NT ws l s t) := by
  have htable : CExpr.SrcIn X ws good₀ (tableExpr NT ws l s t) := by
    unfold tableExpr
    split
    · exact CExpr.srcIn_comp (srcIn_table X ws hX (s := (s, false)) hs)
    · exact srcIn_table X ws hX (s := (s, false)) hs
  unfold couponExpr
  split
  · split
    · rename_i ri hri
      unfold inReadOf at hri
      split at hri
      · cases hri
      · split at hri
        · exact CExpr.srcIn_comp (CExpr.PortsInC.boundary_in (isIslandC := fun _ => false)
            (portsInC_freshPieces (fun _ => false) X ws hX hdef NT.readLetter hrl _ hs hri)).src_in
        · cases hri
    · exact htable
  · split
    · rename_i k hk
      split
      · exact CExpr.srcIn_comp (boundaryIn_select X ws (hin l _ _ k hk hs)).src_in
      · exact CExpr.srcIn_comp (boundaryIn_select X ws (hin l _ _ k hk hs)).src_in
    · exact (boundaryIn_identity X ws hX (q := (s, false)) hs).src_in

/-- **The target of a coupon of a recipe is read among the letters of its target word** (Lemma 14.34), when a coupon
with no occurrence reads a source word in `good`. -/
theorem tgtIn_couponExpr (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdef : good (0, false)) (NT : NodeTables S)
    (hrl : ∀ a, good a → good₀ (NT.readLetter a))
    (hout : ∀ l u v k, NT.occOf l u v = some k → (∀ a ∈ v, good a) → ∀ b ∈ S.output k, good₀ b)
    (l s t : ℕ) (hs : NT.listOne l = false → ∀ a ∈ ws.word s, good a) (ht : ∀ a ∈ ws.word t, good a) :
    CExpr.TgtIn X ws good₀ (couponExpr NT ws l s t) := by
  have htable : CExpr.TgtIn X ws good₀ (tableExpr NT ws l s t) := by
    unfold tableExpr
    split
    · rename_i r hr
      unfold freshReadOf at hr
      split at hr
      · exact CExpr.tgtIn_comp (CExpr.PortsInC.boundary_in (isIslandC := fun _ => false)
          (portsInC_freshPieces (fun _ => false) X ws hX hdef NT.readLetter hrl _ ht hr)).tgt_in
      · cases hr
    · exact tgtIn_table X ws hX (t := (t, false)) ht
  unfold couponExpr
  split
  · split
    · exact CExpr.tgtIn_comp htable
    · exact htable
  · rename_i hl
    have hl' : NT.listOne l = false := by simpa using hl
    split
    · rename_i k hk
      have hO : ∀ b ∈ S.output k, good₀ b := hout l _ _ k hk ht
      split
      · rename_i r hr
        obtain ⟨-, _, _, hw, hr1, -⟩ := decoderLeg_spec hr
        have hid : ∀ a ∈ ws.word r, good a := fun a ha => ht a (by
          rw [hw]
          refine List.mem_append_right _ ?_
          rw [← hr1]
          exact ha)
        exact CExpr.tgtIn_comp (CExpr.tgtIn_comp (CExpr.tgtIn_tensor
          (boundaryIn_select X ws fun b hb => hO b (List.dropLast_subset _ hb)).tgt_in
          (boundaryIn_identity X ws hX (q := (r, false)) hid).tgt_in))
      · exact CExpr.tgtIn_comp (CExpr.tgtIn_comp (boundaryIn_select X ws hO).tgt_in)
    · exact (boundaryIn_identity X ws hX (q := (s, false)) (hs hl')).tgt_in

/-- A compiled cap has the empty target. -/
theorem tgtIn_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), CExpr.TgtIn X ws good₀ (cutCap (S := S) letter A ts)
  | [] => by
      intro E ps hE
      simp only [cutCap, CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, -, rfl, -⟩ := hE
      intro a ha
      exact absurd ha List.not_mem_nil
  | _ :: ts => CExpr.tgtIn_comp (tgtIn_cutCap letter A ts)

/-- **A compiled cap reads the word of its address, its dual and the pieces of its cuts** (Lemma 14.34). -/
theorem portsInC_cutCap (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (letter : ℕ × Bool → Fin n) (A : ℕ) (hA : ∀ a ∈ ws.word A, good a) :
    ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, (∀ a ∈ ws.word t.1 ++ ws.word t.2.1 ++ ws.word t.2.2, good a) ∧
      good₀ (letter (t.2.1, false))) → CExpr.PortsInC isIslandC X ws good₀ (cutCap (S := S) letter A ts)
  | [], _ => boundaryIn_cap X ws hX hdual (q := (A, false)) hA
  | t :: ts, ht => by
      obtain ⟨h, hlet⟩ := ht t List.mem_cons_self
      have h1 : ∀ a ∈ ws.word t.1, good a := fun a ha => h a (List.mem_append_left _ (List.mem_append_left _ ha))
      have h2 : ∀ a ∈ ws.word t.2.1, good a := fun a ha =>
        h a (List.mem_append_left _ (List.mem_append_right _ ha))
      have h3 : ∀ a ∈ ws.word t.2.2, good a := fun a ha => h a (List.mem_append_right _ ha)
      refine CExpr.portsInC_comp ⟨?_, ?_, CExpr.portsInC_comp ?_ ?_, ?_⟩
        (portsInC_cutCap hX hdual letter A hA ts fun t' ht' => ht t' (List.mem_cons_of_mem _ ht'))
      · exact boundaryIn_identity X ws hX (q := (A, true)) (portWordAt_in ws hdual hA true)
      · exact boundaryIn_identity X ws hX (q := (t.1, false)) h1
      · exact boundaryIn_identity X ws hX (q := (t.2.1, false)) h2
      · exact boundaryIn_read X ws hlet
      · exact boundaryIn_identity X ws hX (q := (t.2.2, false)) h3

/-- **The target of a compiled recipe is read among the letters of the target word of the recipe** (Lemma 14.34): the
target of a composite is that of its second arm, of a juxtaposition the targets of its arms, of a coupon its target
word, a coupon with no occurrence reading the empty source word of an occurrence. -/
theorem tgtIn_recipeC (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (hdef : good (0, false)) (ws₀ : WordProgram) (NT : NodeTables S) (hrl : ∀ a, good a → good₀ (NT.readLetter a))
    (hout : ∀ l u v k, NT.occOf l u v = some k → (∀ a ∈ v, good a) → ∀ b ∈ S.output k, good₀ b)
    (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) :
    ∀ r : Recipe, (∀ w ∈ r.addresses, ∀ a ∈ ws.word (ra w), a ∈ ws₀.word w) → r.OccEmpty ws₀ NT.listOne →
      (∀ a ∈ r.tgt ws₀, good a) → CExpr.TgtIn X ws good₀ (recipeC NT ws ra cutsAt r)
  | .coupon l s t, hw, ho, ht => tgtIn_couponExpr X ws hX hdef NT hrl hout l (ra s) (ra t)
      (fun hl a ha => by
        have he : ws₀.word s = [] := ho (l, s, t) List.mem_cons_self hl
        have := hw s List.mem_cons_self a ha
        rw [he] at this
        exact absurd this List.not_mem_nil)
      (fun a ha => ht a (hw t (List.mem_cons_of_mem _ List.mem_cons_self) a ha))
  | .identity w, hw, _, ht => (boundaryIn_identity X ws hX (q := (ra w, false))
      (fun a ha => ht a (hw w List.mem_cons_self a ha))).tgt_in
  | .cup w, hw, _, ht => (boundaryIn_cup X ws hX hdual (q := (ra w, false))
      (fun a ha => ht a (List.mem_append_left _ (hw w List.mem_cons_self a ha)))).tgt_in
  | .cap w, _, _, _ => tgtIn_cutCap X ws _ (ra w) _
  | .comp f g, hw, ho, ht => CExpr.tgtIn_comp (tgtIn_recipeC hX hdual hdef ws₀ NT hrl hout ra cutsAt g
      (fun w hw' => hw w (List.mem_append_right _ hw')) (fun c hc => ho c (List.mem_append_right _ hc)) ht)
  | .tensor f g, hw, ho, ht => CExpr.tgtIn_tensor
      (tgtIn_recipeC hX hdual hdef ws₀ NT hrl hout ra cutsAt f (fun w hw' => hw w (List.mem_append_left _ hw'))
        (fun c hc => ho c (List.mem_append_left _ hc)) fun a ha => ht a (List.mem_append_left _ ha))
      (tgtIn_recipeC hX hdual hdef ws₀ NT hrl hout ra cutsAt g (fun w hw' => hw w (List.mem_append_right _ hw'))
        (fun c hc => ho c (List.mem_append_right _ hc)) fun a ha => ht a (List.mem_append_right _ ha))

/-- **A compiled recipe has its boundary words in `good₀` outside its island cores** (Lemmas 14.34 and 14.37) when the
recipe has its port words in `good` outside its island cores and the ends of its island cores in `good`, its island
cores becoming island cores of the expression, the compiled word at the address of every word of the recipe and the
pieces of the cuts of every cap word reading letters of the word of the recipe, and its occurrences reading the empty
word. -/
theorem portsInC_recipeC (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (hdef : good (0, false)) (core : ℕ → Bool) (ws₀ : WordProgram) (NT : NodeTables S)
    (hrl : ∀ a, good a → good₀ (NT.readLetter a))
    (hin : ∀ l u v k, NT.occOf l u v = some k → (∀ a ∈ u, good a) → ∀ b ∈ S.input k, good₀ b)
    (hout : ∀ l u v k, NT.occOf l u v = some k → (∀ a ∈ v, good a) → ∀ b ∈ S.output k, good₀ b)
    (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
    (hcore : ∀ l s t g, core l = true → isIslandC (.comp (couponExpr NT ws l (ra s) (ra t)) g) = true) :
    ∀ r : Recipe, (∀ w ∈ r.addresses, ∀ a ∈ ws.word (ra w), a ∈ ws₀.word w) →
      (∀ w ∈ r.capAddrs, ∀ c ∈ cutsAt w, ∀ a ∈ ws.word c.2.1 ++ ws.word c.2.2.1 ++ ws.word c.2.2.2,
        a ∈ ws₀.word w) →
      r.OccEmpty ws₀ NT.listOne → r.PortsIn core ws₀ good → r.CoreEnds core ws₀ good →
      CExpr.PortsInC isIslandC X ws good₀ (recipeC NT ws ra cutsAt r)
  | .coupon l s t, hw, _, _, h, _ => portsInC_couponExpr isIslandC X ws hX hdef NT hrl hin hout l (ra s) (ra t)
      (fun a ha => h.1 a (hw s List.mem_cons_self a ha))
      (fun a ha => h.2 a (hw t (List.mem_cons_of_mem _ List.mem_cons_self) a ha))
  | .identity w, hw, _, _, h, _ => boundaryIn_identity X ws hX (q := (ra w, false))
      (fun a ha => h a (hw w List.mem_cons_self a ha))
  | .cup w, hw, _, _, h, _ => boundaryIn_cup X ws hX hdual (q := (ra w, false))
      (fun a ha => h a (hw w List.mem_cons_self a ha))
  | .cap w, hw, hc, _, h, _ => portsInC_cutCap isIslandC X ws hX hdual _ (ra w)
      (fun a ha => h a (hw w List.mem_cons_self a ha)) _ fun t ht => by
        obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
        have hp : ∀ a ∈ ws.word c.2.1 ++ ws.word c.2.2.1 ++ ws.word c.2.2.2, good a :=
          fun a ha => h a (hc w List.mem_cons_self c hc' a ha)
        refine ⟨hp, hrl _ (good_headD hdef fun a ha => hp a ?_)⟩
        exact List.mem_append_left _ (List.mem_append_right _ ha)
  | .comp f g, hw, hc, ho, h, he => by
      by_cases hcf : f.coreHead core = true
      · cases f with
        | coupon l s t =>
            obtain ⟨hs, ht⟩ := he.of_core hcf
            refine CExpr.portsInC_island (hcore l s t _ hcf) (CExpr.boundaryIn_of ?_ ?_)
            · exact CExpr.srcIn_comp (srcIn_couponExpr X ws hX hdef NT hrl hin l (ra s) (ra t)
                fun a ha => hs a (hw s List.mem_cons_self a ha))
            · exact CExpr.tgtIn_comp (tgtIn_recipeC X ws hX hdual hdef ws₀ NT hrl hout ra cutsAt g
                (fun w hw' => hw w (List.mem_append_right _ hw')) (fun c hc => ho c (List.mem_append_right _ hc)) ht)
        | _ => simp [SymPlGH.Record.Direct.Expr.coreHead] at hcf
      · have h' : f.PortsIn core ws₀ good ∧ g.PortsIn core ws₀ good := by
          rcases h with h | h
          · exact absurd h hcf
          · exact h
        obtain ⟨hef, heg⟩ := he.of_not_core hcf
        exact CExpr.portsInC_comp
          (portsInC_recipeC hX hdual hdef core ws₀ NT hrl hin hout ra cutsAt hcore f
            (fun w hw' => hw w (List.mem_append_left _ hw')) (fun w hw' => hc w (List.mem_append_left _ hw'))
            (fun c hc => ho c (List.mem_append_left _ hc)) h'.1 hef)
          (portsInC_recipeC hX hdual hdef core ws₀ NT hrl hin hout ra cutsAt hcore g
            (fun w hw' => hw w (List.mem_append_right _ hw')) (fun w hw' => hc w (List.mem_append_right _ hw'))
            (fun c hc => ho c (List.mem_append_right _ hc)) h'.2 heg)
  | .tensor f g, hw, hc, ho, h, he =>
      ⟨portsInC_recipeC hX hdual hdef core ws₀ NT hrl hin hout ra cutsAt hcore f
          (fun w hw' => hw w (List.mem_append_left _ hw')) (fun w hw' => hc w (List.mem_append_left _ hw'))
          (fun c hc => ho c (List.mem_append_left _ hc)) h.1 he.1,
        portsInC_recipeC hX hdual hdef core ws₀ NT hrl hin hout ra cutsAt hcore g
          (fun w hw' => hw w (List.mem_append_right _ hw')) (fun w hw' => hc w (List.mem_append_right _ hw'))
          (fun c hc => ho c (List.mem_append_right _ hc)) h.2 he.2⟩

/-! ## The readers of the strand starts -/

/-- **The reader of a strand start on pieces in `good` has its boundary words in `good₀`.** -/
theorem portsInC_readPiece (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (a : Fin n) (ha : good₀ a) (t : ℕ × ℕ × ℕ) (c : Bool)
    (ht : ∀ x ∈ ws.word t.1 ++ ws.word t.2.1 ++ ws.word t.2.2, good x) :
    CExpr.PortsInC isIslandC X ws good₀ (readPiece (S := S) a (readPorts t c)) := by
  have h1 : ∀ x ∈ ws.word t.1, good x := fun x hx => ht x (List.mem_append_left _ (List.mem_append_left _ hx))
  have h2 : ∀ x ∈ ws.word t.2.1, good x := fun x hx => ht x (List.mem_append_left _ (List.mem_append_right _ hx))
  have h3 : ∀ x ∈ ws.word t.2.2, good x := fun x hx => ht x (List.mem_append_right _ hx)
  cases c
  · refine ⟨?_, CExpr.portsInC_comp ?_ ?_, ?_⟩
    · exact boundaryIn_identity X ws hX (q := (t.1, false)) (portWordAt_in ws hdual h1 false)
    · exact boundaryIn_identity X ws hX (q := (t.2.1, false)) (portWordAt_in ws hdual h2 false)
    · exact boundaryIn_read X ws ha
    · exact boundaryIn_identity X ws hX (q := (t.2.2, false)) (portWordAt_in ws hdual h3 false)
  · refine ⟨?_, CExpr.portsInC_comp ?_ ?_, ?_⟩
    · exact boundaryIn_identity X ws hX (q := (t.2.2, true)) (portWordAt_in ws hdual h3 true)
    · exact boundaryIn_identity X ws hX (q := (t.2.1, true)) (portWordAt_in ws hdual h2 true)
    · exact boundaryIn_read X ws ha
    · exact boundaryIn_identity X ws hX (q := (t.1, true)) (portWordAt_in ws hdual h1 true)

/-- The read layer of a row has its boundary words in `good₀` when its piece has and the words of the ribbons of the
row and the empty word are in `good`. -/
theorem portsInC_readLayer (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) (piece : CExpr S) (hp : CExpr.PortsInC isIslandC X ws good₀ piece)
    (he0 : ∀ a ∈ ws.word e0, good a) :
    ∀ row : List (ℕ × Bool), (∀ q ∈ row, ∀ a ∈ ws.word (addr q.1), good a) →
      CExpr.PortsInC isIslandC X ws good₀ (readLayer e0 addr q0 piece row)
  | [], _ => boundaryIn_identity X ws hX (q := (e0, false)) he0
  | q :: row, hrow => ⟨by
      show CExpr.PortsInC isIslandC X ws good₀ (if q = q0 then piece else .identity (portAt addr q))
      split_ifs
      · exact hp
      · exact boundaryIn_identity X ws hX (q := (addr q.1, q.2))
          (portWordAt_in ws hdual (hrow q List.mem_cons_self) q.2),
      portsInC_readLayer hX hdual e0 addr q0 piece hp he0 row fun q' hq' => hrow q' (List.mem_cons_of_mem _ hq')⟩

/-- **The readers of the strand starts of a node read pieces of the words of the ribbons of its
row** (Lemma 14.34): a node with its boundary words in `good₀` keeps them with its readers when the
words of the ribbons of its
row and the empty word are in `good`, every start is cut into parts of the word of its ribbon, and every reader reads a
letter in `good₀`. -/
theorem portsInC_withReads (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (hrow : ∀ q ∈ row, ∀ a ∈ ws.word (addr q.1), good a) (he0 : ∀ a ∈ ws.word e0, good a) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))),
      (∀ st ∈ pieces, ∀ a ∈ ws.word st.2.1 ++ ws.word st.2.2.1 ++ ws.word st.2.2.2, a ∈ ws.word (addr st.1.1)) →
      (∀ st ∈ pieces, readPort endOf st ∈ row → good₀ (letter (st.2.2.1, endOf st.2.2.1))) →
      ∀ c : CExpr S, CExpr.PortsInC isIslandC X ws good₀ c →
        CExpr.PortsInC isIslandC X ws good₀ (withReads letter endOf e0 addr row pieces c)
  | [], _, _, _, h => h
  | st :: pieces, hsub, hlet, c, h => by
      unfold withReads
      rw [List.foldl_cons]
      refine portsInC_withReads hX hdual letter endOf e0 addr row hrow he0 pieces
        (fun st' h' => hsub st' (List.mem_cons_of_mem _ h')) (fun st' h' => hlet st' (List.mem_cons_of_mem _ h'))
        _ ?_
      split_ifs with hin
      · refine CExpr.portsInC_comp h (portsInC_readLayer isIslandC X ws hX hdual e0 addr _ _ ?_ he0 row hrow)
        exact portsInC_readPiece isIslandC X ws hX hdual _ (hlet st List.mem_cons_self hin) st.2 _ fun a ha =>
          hrow _ hin a (hsub st List.mem_cons_self a ha)
      · exact h

/-- **The pieces of every strand start are parts of the word of its ribbon** in the word program of the compilation
(Lemma 14.34). -/
theorem startPieces_mem (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) (p : MacroState)
    (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length) :
    ∀ st ∈ startPieces progOf addrOf p, ∀ a ∈ (compressWords progOf addrOf p).word st.2.1 ++
      (compressWords progOf addrOf p).word st.2.2.1 ++ (compressWords progOf addrOf p).word st.2.2.2,
        a ∈ (compressWords progOf addrOf p).word (addrOf p st.1.1) := by
  intro st hst a ha
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  obtain ⟨-, -, -, w1, w2, w3⟩ := forall₂_zip_mem (compressDeco_spec progOf addrOf p starts).2 st hst
  have hA := starts st.1 hs
  have base : DecoProgram.word (progOf p ++ [DecoNode.empty]) (addrOf p st.1.1) =
      DecoProgram.word (progOf p) (addrOf p st.1.1) := DecoProgram.word_append _ _ hA
  have e : ∀ i, (compressWords progOf addrOf p).word i =
      (DecoProgram.word (compressDeco progOf addrOf p) i).map Prod.fst := fun i => (word_eraseDecorated _ _).symm
  rw [e, e, e, w1, w2, w3, base] at ha
  rw [compressWords_word progOf addrOf p starts hA, ← word_eraseDecorated]
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact List.mem_map.mpr ⟨x, List.mem_of_mem_take hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact List.mem_map.mpr ⟨x, List.mem_of_mem_take (List.mem_of_mem_drop hx), rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨x, List.mem_of_mem_drop hx, rfl⟩

end Recipes

/-! ## The elimination of the drawing -/

section Elimination

variable {n : ℕ} {S : CouponSignature n} (isIslandC : CExpr S → Bool) (X : CompressedExpansion S) (ws : WordProgram)
  (good : Letter → Prop) (good₀ : Fin n → Prop) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **A node with its ports in `good`**: its expression has its boundary words in `good₀` outside the island cores, and
the words of the ribbons of its row are in `good`. -/
def NodePortsIn (x : List (ℕ × Bool) × CExpr S) : Prop :=
  CExpr.PortsInC isIslandC X ws good₀ x.2 ∧ ∀ q ∈ x.1, ∀ a ∈ ws.word (addr q.1), good a

variable {good good₀}

/-- The identity of a row has its boundary words in `good₀`. -/
theorem portsInC_idRow (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (he0 : ∀ a ∈ ws.word e0, good a) :
    ∀ row : List (ℕ × Bool), (∀ q ∈ row, ∀ a ∈ ws.word (addr q.1), good a) →
      CExpr.PortsInC isIslandC X ws good₀ (idRow (S := S) e0 addr row)
  | [], _ => boundaryIn_identity X ws hX (q := (e0, false)) he0
  | q :: row, h => ⟨boundaryIn_identity X ws hX (q := (addr q.1, q.2))
      (portWordAt_in ws hdual (h q List.mem_cons_self) q.2),
      portsInC_idRow hX hdual he0 row fun q' hq' => h q' (List.mem_cons_of_mem _ hq')⟩

/-- **A rotation reads the word of its first port** at both orientations (Section 14). -/
theorem portsInC_rotNode (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (he0 : ∀ a ∈ ws.word e0, good a) {p : ℕ × Bool} (hp : ∀ a ∈ ws.word (addr p.1), good a)
    (row : List (ℕ × Bool)) (hrow : ∀ q ∈ row, ∀ a ∈ ws.word (addr q.1), good a) {c : CExpr S}
    (hc : CExpr.PortsInC isIslandC X ws good₀ c) : CExpr.PortsInC isIslandC X ws good₀ (rotNode e0 addr p row c) := by
  refine CExpr.portsInC_comp (CExpr.portsInC_comp ?_ ⟨⟨?_, hc⟩, ?_⟩) ⟨⟨?_, ?_⟩, ?_⟩
  · exact boundaryIn_cup X ws hX hdual (q := (addr p.1, !p.2)) (portWordAt_in ws hdual hp _)
  · exact boundaryIn_identity X ws hX (q := (addr p.1, !p.2)) (portWordAt_in ws hdual hp _)
  · exact boundaryIn_identity X ws hX (q := (addr p.1, p.2)) (portWordAt_in ws hdual hp _)
  · exact boundaryIn_cap X ws hX hdual (q := (addr p.1, p.2)) (portWordAt_in ws hdual hp _)
  · exact portsInC_idRow isIslandC X ws e0 addr hX hdual he0 row hrow
  · exact boundaryIn_identity X ws hX (q := (addr p.1, p.2)) (portWordAt_in ws hdual hp _)

/-- **The cap of the two ends of a ribbon reads the word of the ribbon.** -/
theorem portsInC_capNode (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (he0 : ∀ a ∈ ws.word e0, good a) {p' : ℕ × Bool} (hp : ∀ a ∈ ws.word (addr p'.1), good a)
    (row : List (ℕ × Bool)) (hrow : ∀ q ∈ row, ∀ a ∈ ws.word (addr q.1), good a) {c : CExpr S}
    (hc : CExpr.PortsInC isIslandC X ws good₀ c) :
    CExpr.PortsInC isIslandC X ws good₀ (capNode e0 addr p' row c) := by
  refine CExpr.portsInC_comp hc ⟨?_, ?_⟩
  · exact boundaryIn_cap X ws hX hdual (q := (addr p'.1, p'.2)) (portWordAt_in ws hdual hp _)
  · exact portsInC_idRow isIslandC X ws e0 addr hX hdual he0 row hrow

/-- Iterated rotation keeps the node ports outside the cores. -/
theorem nodePortsIn_rotK (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (he0 : ∀ a ∈ ws.word e0, good a) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), NodePortsIn isIslandC X ws good good₀ addr x →
      NodePortsIn isIslandC X ws good good₀ addr (rotK e0 addr k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      show NodePortsIn isIslandC X ws good good₀ addr (rotK e0 addr k (row ++ [p], rotNode e0 addr p row c))
      refine nodePortsIn_rotK hX hdual he0 k _ ⟨portsInC_rotNode isIslandC X ws e0 addr hX hdual he0
        (h.2 p List.mem_cons_self) row (fun q hq => h.2 q (List.mem_cons_of_mem _ hq)) h.1, fun q hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h.2 q (List.mem_cons_of_mem _ hq)
      · rw [List.mem_singleton] at hq
        subst hq
        exact h.2 _ List.mem_cons_self

/-- **The fusion of two nodes reads the word of the ribbon they share.** -/
theorem nodePortsIn_fuseNodes (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (he0 : ∀ a ∈ ws.word e0, good a) {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × CExpr S}
    (hx : NodePortsIn isIslandC X ws good good₀ addr x) (hy : NodePortsIn isIslandC X ws good good₀ addr y)
    (he : ∀ a ∈ ws.word (addr e), good a) : NodePortsIn isIslandC X ws good good₀ addr (fuseNodes e0 addr e b x y) := by
  have hx' := nodePortsIn_rotK isIslandC X ws e0 addr hX hdual he0 (x.1.idxOf (e, b) + 1) x hx
  have hy' := nodePortsIn_rotK isIslandC X ws e0 addr hX hdual he0 (y.1.idxOf (e, !b)) y hy
  have ht := nodePortsIn_rotK isIslandC X ws e0 addr hX hdual he0
    ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotK e0 addr (y.1.idxOf (e, !b)) y).1,
      .tensor (rotK e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotK e0 addr (y.1.idxOf (e, !b)) y).2)
    ⟨⟨hx'.1, hy'.1⟩, fun q hq => (List.mem_append.mp hq).elim (hx'.2 q) (hy'.2 q)⟩
  exact ⟨portsInC_capNode isIslandC X ws e0 addr hX hdual he0 he _ (fun q hq => ht.2 q (List.mem_of_mem_drop hq))
    ht.1, fun q hq => ht.2 q (List.mem_of_mem_drop hq)⟩

/-- **The cap of a loop reads the word of its ribbon.** -/
theorem nodePortsIn_capLoop (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (he0 : ∀ a ∈ ws.word e0, good a) {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × CExpr S}
    (hx : NodePortsIn isIslandC X ws good good₀ addr x) (he : ∀ a ∈ ws.word (addr e), good a) :
    NodePortsIn isIslandC X ws good good₀ addr (capLoop e0 addr e b x) := by
  have hx' := nodePortsIn_rotK isIslandC X ws e0 addr hX hdual he0 (x.1.idxOf (e, b)) x hx
  exact ⟨portsInC_capNode isIslandC X ws e0 addr hX hdual he0 he _ (fun q hq => hx'.2 q (List.mem_of_mem_drop hq))
    hx'.1, fun q hq => hx'.2 q (List.mem_of_mem_drop hq)⟩

/-- **A step of the elimination keeps the nodes with their ports in `good`.** -/
theorem nodePortsIn_elimStep (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (he0 : ∀ a ∈ ws.word e0, good a) {nodes : List (List (ℕ × Bool) × CExpr S)}
    (h : ∀ x ∈ nodes, NodePortsIn isIslandC X ws good good₀ addr x) :
    ∀ x ∈ elimStep e0 addr nodes, NodePortsIn isIslandC X ws good good₀ addr x := by
  unfold elimStep
  split
  · rename_i p x y rest hs
    obtain ⟨perm, hp, -⟩ := fuseSplit_spec hs
    have hx := h x (perm.symm.subset List.mem_cons_self)
    have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact nodePortsIn_fuseNodes isIslandC X ws e0 addr hX hdual he0 hx hy (hx.2 p hp)
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · split
    · rename_i p x rest hs
      obtain ⟨perm, hp, -⟩ := capSplit_spec hs
      have hx := h x (perm.symm.subset List.mem_cons_self)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nodePortsIn_capLoop isIslandC X ws e0 addr hX hdual he0 hx (hx.2 p hp)
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    · exact h

/-- Elimination keeps the node ports outside the cores. -/
theorem nodePortsIn_eliminate (hX : ∀ a, good a → good₀ (X.letterOf a)) (hdual : ∀ a, good a → good (dualLetter a))
    (he0 : ∀ a ∈ ws.word e0, good a) :
    ∀ (k : ℕ) {nodes : List (List (ℕ × Bool) × CExpr S)}, (∀ x ∈ nodes, NodePortsIn isIslandC X ws good good₀ addr x) →
      ∀ x ∈ eliminate e0 addr k nodes, NodePortsIn isIslandC X ws good good₀ addr x
  | 0, _, h => h
  | k + 1, _, h => nodePortsIn_eliminate hX hdual he0 k (nodePortsIn_elimStep isIslandC X ws e0 addr hX hdual he0 h)

/-- The tensor product of the nodes has its boundary words in `good₀` when every node has and the empty word is in
`good`. -/
theorem portsInC_closeNodes (hX : ∀ a, good a → good₀ (X.letterOf a)) (he0 : ∀ a ∈ ws.word e0, good a) :
    ∀ {nodes : List (List (ℕ × Bool) × CExpr S)}, (∀ x ∈ nodes, CExpr.PortsInC isIslandC X ws good₀ x.2) →
      CExpr.PortsInC isIslandC X ws good₀ (closeNodes e0 nodes)
  | [], _ => boundaryIn_identity X ws hX (q := (e0, false)) he0
  | x :: _, h => ⟨h x List.mem_cons_self, portsInC_closeNodes hX he0 fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

end Elimination

/-! ## The compressed expression of a state -/

section State

variable {n : ℕ} {S : CouponSignature n} {K : Type} [Field K] [StarRing K]

/-- **The compressed expression of a state has its boundary words in `good₀` outside the island cores**
(Lemmas 14.34 and 14.37), `good` closed under duals with its datum letters in `good₀` and the default letter in `good`,
when the expressions of its nodes have and the words of the ribbons of their rows are in `good`: the readers of the
strand starts read pieces of the words of the ribbons at a letter of them, the elimination reads the words of the
ribbons and the empty word only. -/
theorem portsInC_compressReplayC (isIslandC : CExpr S → Bool) (good : Letter → Prop) (good₀ : Fin n → Prop)
    (X : CompressedExpansion S) (hX : ∀ a, good a → good₀ (X.letterOf a))
    (hdual : ∀ a, good a → good (dualLetter a)) (hdef : good (0, false)) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) (starts : ∀ s ∈ labelStarts p, addrOf p s.1 < (progOf p).length)
    (hnodes : ∀ v ∈ p.1.2.2, CExpr.PortsInC isIslandC X (compressWords progOf addrOf p) good₀
      (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) (capOf p) v))
    (hrib : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, ∀ a ∈ (compressWords progOf addrOf p).word (addrOf p q.1), good a) :
    CExpr.PortsInC isIslandC X (compressWords progOf addrOf p) good₀
      (compressReplayC X NT T progOf addrOf raOf capOf p) := by
  have he0 : ∀ a ∈ (compressWords progOf addrOf p).word (progOf p).length, good a := by
    rw [compressWords_empty progOf addrOf p starts]
    intro a ha
    cases ha
  unfold compressReplayC
  refine portsInC_closeNodes isIslandC X _ _ hX he0 fun x hx =>
    (nodePortsIn_eliminate isIslandC X _ _ (addrOf p) hX hdual he0 _ ?_ x hx).1
  intro x hx
  unfold drawingNodes at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  have hsub := startPieces_mem progOf addrOf p starts
  have hlet : ∀ st ∈ startPieces progOf addrOf p, readPort (readEnd (compressDeco progOf addrOf p)) st ∈ v.2 →
      good₀ (X.letterOf ((portWordAt (compressWords progOf addrOf p)
        (st.2.2.1, readEnd (compressDeco progOf addrOf p) st.2.2.1)).headD (0, false))) := by
    intro st hst hin
    refine hX _ (good_headD hdef ?_)
    have hw : ∀ b ∈ (compressWords progOf addrOf p).word st.2.2.1, good b := fun b hb =>
      hrib v hv _ hin b (hsub st hst b (List.mem_append_left _ (List.mem_append_right _ hb)))
    exact portWordAt_in _ hdual hw _
  exact ⟨portsInC_withReads isIslandC X _ hX hdual _ _ _ _ v.2 (hrib v hv) he0 _ hsub hlet _ (hnodes v hv),
    fun q hq => hrib v hv q hq⟩

end State

end SymPlGH.Record.Direct

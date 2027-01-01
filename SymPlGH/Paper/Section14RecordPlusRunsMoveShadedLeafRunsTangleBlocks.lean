module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRotBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowRuns

/-!
# Occurrences carried along the runs of an expression (Lemma 14.40, (R3); Lemma 14.22)

The chains of occurrences of a node `Q` in an expression whose leaves are numbered from `o` (`ChainX`) are the classes
of its bands at the composites (`StepO`) and of the steps across its crossings (`CrossO`). A join of two letters
**carries the occurrences** (`GoodJoin`) when every occurrence standing with its letter `p` at the first letter is
chained to one standing with its letter `p` at the second. When every join of an expression carries the occurrences
both ways (`GoodE`), so do any two letters on one run (`GoodE.linked`): an occurrence follows its letters along the
runs of the expression.

The property passes through juxtapositions (`GoodE.tensor`) and composites whose two arms meet with carried joins
(`GoodE.comp`, `IfaceOn`); the joins at a composite are carried where the target of the first arm and the source of
the second are read by the same ports, leaf by leaf (`ifaceOn_runs`), and wherever no occurrence stands at the letters
(`ifaceOn_dead`); an expression with no occurrence of `Q` and the leaves without joins carry their joins vacuously.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Chains with crossings, from the leaf `o` -/

/-- **A step across a crossing** of an expression whose leaves are numbered from `o`. -/
def CrossO (c : CExpr P.R.signature) (o Q : ℕ) (B B' : OccBlock) : Prop :=
  ∃ l s t, (B.leaf, CExpr.table l s t) ∈ leavesFrom c o ∧ B'.leaf = B.leaf ∧ B.port = 0 ∧
    B'.port = (portWordAt (Cat.plusProgram ws) s).length ∧
    ∀ p < ((Cat.plusProgram ws).word Q).length, RunJoins (Cat.plusProgram ws) (CExpr.table (S := P.R.signature) l s t)
      B.leaf (blockLetter (Cat.plusProgram ws) Q B' p) (blockLetter (Cat.plusProgram ws) Q B p) false

/-- **Two occurrences of `Q` on one chain** of an expression whose leaves are numbered from `o`: bands and crossings. -/
def ChainX (c : CExpr P.R.signature) (o Q : ℕ) : OccBlock → OccBlock → Prop :=
  Relation.EqvGen fun B B' => OccAtO Cat ws c o Q B ∧ OccAtO Cat ws c o Q B' ∧
    (StepO Cat ws c o Q B B' ∨ CrossO Cat ws c o Q B B')

variable {Cat ws}

theorem CrossO.mono {c d : CExpr P.R.signature} {o o' Q : ℕ} (hl : ∀ e ∈ leavesFrom c o, e ∈ leavesFrom d o')
    {B B' : OccBlock} (h : CrossO Cat ws c o Q B B') : CrossO Cat ws d o' Q B B' := by
  obtain ⟨l, s, t, hm, h1⟩ := h
  exact ⟨l, s, t, hl _ hm, h1⟩

theorem ChainX.mono {c d : CExpr P.R.signature} {o o' Q : ℕ}
    (hO : ∀ B, OccAtO Cat ws c o Q B → OccAtO Cat ws d o' Q B)
    (hS : ∀ B B', StepO Cat ws c o Q B B' → StepO Cat ws d o' Q B B')
    (hl : ∀ e ∈ leavesFrom c o, e ∈ leavesFrom d o') {B B' : OccBlock}
    (h : ChainX Cat ws c o Q B B') : ChainX Cat ws d o' Q B B' := by
  induction h with
  | rel a b hab =>
    refine Relation.EqvGen.rel _ _ ⟨hO a hab.1, hO b hab.2.1, ?_⟩
    rcases hab.2.2 with h | h
    · exact .inl (hS a b h)
    · exact .inr (h.mono hl)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem ChainX.comp_left {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : ChainX Cat ws f o Q B B') :
    ChainX Cat ws (.comp f g) o Q B B' :=
  h.mono (fun _ h => h.comp_left) (fun _ _ h => h.comp_left)
    (fun e he => by simp only [leavesFrom, List.mem_append]; exact .inl he)

theorem ChainX.comp_right {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock}
    (h : ChainX Cat ws g (o + leafCount f) Q B B') : ChainX Cat ws (.comp f g) o Q B B' :=
  h.mono (fun _ h => h.comp_right) (fun _ _ h => h.comp_right)
    (fun e he => by simp only [leavesFrom, List.mem_append]; exact .inr he)

theorem ChainX.tensor_left {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : ChainX Cat ws f o Q B B') :
    ChainX Cat ws (.tensor f g) o Q B B' :=
  h.mono (fun _ h => h.tensor_left) (fun _ _ h => h.tensor_left)
    (fun e he => by simp only [leavesFrom, List.mem_append]; exact .inl he)

theorem ChainX.tensor_right {f g : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock}
    (h : ChainX Cat ws g (o + leafCount f) Q B B') : ChainX Cat ws (.tensor f g) o Q B B' :=
  h.mono (fun _ h => h.tensor_right) (fun _ _ h => h.tensor_right)
    (fun e he => by simp only [leavesFrom, List.mem_append]; exact .inr he)

theorem ChainX.of_chainO {c : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws c o Q B B') :
    ChainX Cat ws c o Q B B' := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨hab.1, hab.2.1, .inl hab.2.2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **At the first leaf `0`, the chains are chains of the expression.** -/
theorem ChainX.chainLinked {c : CExpr P.R.signature} {Q : ℕ} {B B' : OccBlock} (h : ChainX Cat ws c 0 Q B B') :
    ChainLinked (Cat.plusProgram ws) c Q B B' := by
  induction h with
  | rel a b hab =>
    obtain ⟨h1, h2, h3⟩ := hab
    have o1 : OccAt (Cat.plusProgram ws) c Q a := h1
    have o2 : OccAt (Cat.plusProgram ws) c Q b := h2
    refine Relation.EqvGen.rel _ _ ⟨o1, o2, ?_⟩
    rcases h3 with ⟨T, Sr, hm, hp⟩ | hx
    · exact .inr ⟨T, Sr, hm, hp⟩
    · exact .inl hx
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ## Joins that carry the occurrences -/

variable (Cat ws) in
/-- **A join that carries the occurrences** from the letter `x` to the letter `y` (see the head of the file). -/
def GoodJoin (c : CExpr P.R.signature) (o Q : ℕ) (x y : ℕ × ℕ) : Prop :=
  ∀ B p, OccAtO Cat ws c o Q B → p < Cat.qLen ws Q → blockLetter (Cat.plusProgram ws) Q B p = x →
    ∃ B', OccAtO Cat ws c o Q B' ∧ blockLetter (Cat.plusProgram ws) Q B' p = y ∧ ChainX Cat ws c o Q B B'

variable (Cat ws) in
/-- **Every join of an expression carries the occurrences, both ways.** -/
def GoodE (c : CExpr P.R.signature) (o Q : ℕ) : Prop :=
  ∀ x y φ, RunJoins (Cat.plusProgram ws) c o x y φ → GoodJoin Cat ws c o Q x y ∧ GoodJoin Cat ws c o Q y x

theorem GoodJoin.refl {c : CExpr P.R.signature} {o Q : ℕ} (x : ℕ × ℕ) : GoodJoin Cat ws c o Q x x :=
  fun B _ hB _ hx => ⟨B, hB, hx, Relation.EqvGen.refl _⟩

theorem GoodJoin.trans {c : CExpr P.R.signature} {o Q : ℕ} {x y z : ℕ × ℕ} (h₁ : GoodJoin Cat ws c o Q x y)
    (h₂ : GoodJoin Cat ws c o Q y z) : GoodJoin Cat ws c o Q x z := by
  intro B p hB hp hx
  obtain ⟨B', hB', hy, hc⟩ := h₁ B p hB hp hx
  obtain ⟨B'', hB'', hz, hc'⟩ := h₂ B' p hB' hp hy
  exact ⟨B'', hB'', hz, hc.trans _ _ _ hc'⟩

/-- **Two letters on one run carry the occurrences**, both ways, when every join does. -/
theorem GoodE.linked {c : CExpr P.R.signature} {o Q : ℕ} (h : GoodE Cat ws c o Q) {x y : ℕ × ℕ}
    (hl : LinkedAt (Cat.plusProgram ws) c o x y) : GoodJoin Cat ws c o Q x y ∧ GoodJoin Cat ws c o Q y x := by
  induction hl with
  | rel a b hab => obtain ⟨φ, hj⟩ := hab; exact h a b φ hj
  | refl a => exact ⟨GoodJoin.refl a, GoodJoin.refl a⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₂.2.trans ih₁.2⟩

/-- An expression with no occurrence of `Q` carries its joins. -/
theorem goodE_dead {c : CExpr P.R.signature} {o Q : ℕ} (h : ∀ B, ¬ OccAtO Cat ws c o Q B) : GoodE Cat ws c o Q :=
  fun _ _ _ _ => ⟨fun B _ hB => absurd hB (h B), fun B _ hB => absurd hB (h B)⟩

theorem goodE_identity (w : ℕ × Bool) (o Q : ℕ) : GoodE Cat ws (.identity w) o Q := fun _ _ _ h => h.elim
theorem goodE_cup (w : ℕ × Bool) (o Q : ℕ) : GoodE Cat ws (.cup w) o Q := fun _ _ _ h => h.elim
theorem goodE_cap (w : ℕ × Bool) (o Q : ℕ) : GoodE Cat ws (.cap w) o Q := fun _ _ _ h => h.elim

/-! ## Through juxtapositions and composites -/

theorem occ_leaf_range {c : CExpr P.R.signature} {o Q : ℕ} {B : OccBlock} (h : OccAtO Cat ws c o Q B) :
    o ≤ B.leaf ∧ B.leaf < o + leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  rw [← h1]; exact leavesFrom_range c o e he

theorem tangleBlockLetter_fst (Q : ℕ) (B : OccBlock) (p : ℕ) : (blockLetter (Cat.plusProgram ws) Q B p).1 = B.leaf := rfl

/-- A join of the first part carries the occurrences in the whole, when the whole has no other occurrence at its
letters. -/
theorem GoodJoin.lift {c d : CExpr P.R.signature} {o o' Q : ℕ} {x y : ℕ × ℕ} (h : GoodJoin Cat ws c o Q x y)
    (hback : ∀ B, OccAtO Cat ws d o' Q B → B.leaf = x.1 → OccAtO Cat ws c o Q B)
    (hO : ∀ B, OccAtO Cat ws c o Q B → OccAtO Cat ws d o' Q B)
    (hch : ∀ B B', ChainX Cat ws c o Q B B' → ChainX Cat ws d o' Q B B') : GoodJoin Cat ws d o' Q x y := by
  intro B p hB hp hx
  have hB' := hback B hB (by rw [← hx]; rfl)
  obtain ⟨B', h1, h2, h3⟩ := h B p hB' hp hx
  exact ⟨B', hO B' h1, h2, hch _ _ h3⟩

theorem GoodE.tensor {f g : CExpr P.R.signature} {o Q : ℕ} (hf : GoodE Cat ws f o Q)
    (hg : GoodE Cat ws g (o + leafCount f) Q) : GoodE Cat ws (.tensor f g) o Q := by
  intro x y φ hj
  rcases hj with hj | hj
  · obtain ⟨⟨-, hx⟩, ⟨-, hy⟩⟩ := runJoins_range (Cat.plusProgram ws) f o x y φ hj
    have back : ∀ z : ℕ × ℕ, z.1 < o + leafCount f → ∀ B, OccAtO Cat ws (.tensor f g) o Q B → B.leaf = z.1 →
        OccAtO Cat ws f o Q B := fun z hz B hB hl => by
      rcases hB.of_tensor with h | h
      · exact h
      · have := (occ_leaf_range h).1; omega
    obtain ⟨g1, g2⟩ := hf x y φ hj
    exact ⟨g1.lift (back x hx) (fun _ h => h.tensor_left) (fun _ _ h => h.tensor_left),
      g2.lift (back y hy) (fun _ h => h.tensor_left) (fun _ _ h => h.tensor_left)⟩
  · obtain ⟨⟨hx, -⟩, ⟨hy, -⟩⟩ := runJoins_range (Cat.plusProgram ws) g _ x y φ hj
    have back : ∀ z : ℕ × ℕ, o + leafCount f ≤ z.1 → ∀ B, OccAtO Cat ws (.tensor f g) o Q B → B.leaf = z.1 →
        OccAtO Cat ws g (o + leafCount f) Q B := fun z hz B hB hl => by
      rcases hB.of_tensor with h | h
      · have := (occ_leaf_range h).2; omega
      · exact h
    obtain ⟨g1, g2⟩ := hg x y φ hj
    exact ⟨g1.lift (back x hx) (fun _ h => h.tensor_right) (fun _ _ h => h.tensor_right),
      g2.lift (back y hy) (fun _ h => h.tensor_right) (fun _ _ h => h.tensor_right)⟩

variable (Cat ws) in
/-- **The joins between two lists of letters, place by place, carry the occurrences both ways**, in `c` from `o`. -/
def IfaceOn (c : CExpr P.R.signature) (o Q : ℕ) (T S : List (ℕ × ℕ)) : Prop :=
  ∀ (k : ℕ) (x y : ℕ × ℕ), T[k]? = some x → S[k]? = some y → GoodJoin Cat ws c o Q x y ∧ GoodJoin Cat ws c o Q y x

theorem GoodE.comp {f g : CExpr P.R.signature} {o Q : ℕ} (hf : GoodE Cat ws f o Q)
    (hg : GoodE Cat ws g (o + leafCount f) Q)
    (hi : IfaceOn Cat ws (.comp f g) o Q (tgtL (Cat.plusProgram ws) f o) (srcLs (Cat.plusProgram ws) g (o + leafCount f))) :
    GoodE Cat ws (.comp f g) o Q := by
  intro x y φ hj
  rcases hj with hj | hj | ⟨k, a, b, hx, hy, -⟩
  · obtain ⟨⟨-, hx⟩, ⟨-, hy⟩⟩ := runJoins_range (Cat.plusProgram ws) f o x y φ hj
    have back : ∀ z : ℕ × ℕ, z.1 < o + leafCount f → ∀ B, OccAtO Cat ws (.comp f g) o Q B → B.leaf = z.1 →
        OccAtO Cat ws f o Q B := fun z hz B hB hl => by
      rcases hB.of_comp with h | h
      · exact h
      · have := (occ_leaf_range h).1; omega
    obtain ⟨g1, g2⟩ := hf x y φ hj
    exact ⟨g1.lift (back x hx) (fun _ h => h.comp_left) (fun _ _ h => h.comp_left),
      g2.lift (back y hy) (fun _ h => h.comp_left) (fun _ _ h => h.comp_left)⟩
  · obtain ⟨⟨hx, -⟩, ⟨hy, -⟩⟩ := runJoins_range (Cat.plusProgram ws) g _ x y φ hj
    have back : ∀ z : ℕ × ℕ, o + leafCount f ≤ z.1 → ∀ B, OccAtO Cat ws (.comp f g) o Q B → B.leaf = z.1 →
        OccAtO Cat ws g (o + leafCount f) Q B := fun z hz B hB hl => by
      rcases hB.of_comp with h | h
      · have := (occ_leaf_range h).2; omega
      · exact h
    obtain ⟨g1, g2⟩ := hg x y φ hj
    exact ⟨g1.lift (back x hx) (fun _ h => h.comp_right) (fun _ _ h => h.comp_right),
      g2.lift (back y hy) (fun _ h => h.comp_right) (fun _ _ h => h.comp_right)⟩
  · exact hi k x y (by simp [tgtL, hx]) (by simp [srcLs, hy])

theorem IfaceOn.append {c : CExpr P.R.signature} {o Q : ℕ} {T₁ T₂ S₁ S₂ : List (ℕ × ℕ)}
    (h₁ : IfaceOn Cat ws c o Q T₁ S₁) (h₂ : IfaceOn Cat ws c o Q T₂ S₂) (hl : T₁.length = S₁.length) :
    IfaceOn Cat ws c o Q (T₁ ++ T₂) (S₁ ++ S₂) := by
  intro k x y hx hy
  by_cases hk : k < T₁.length
  · rw [List.getElem?_append_left hk] at hx
    rw [List.getElem?_append_left (by omega)] at hy
    exact h₁ k x y hx hy
  · rw [List.getElem?_append_right (by omega)] at hx
    rw [List.getElem?_append_right (by omega)] at hy
    rw [hl] at hx
    exact h₂ _ x y hx hy

variable (Cat ws) in
/-- **A letter at which no occurrence of `Q` stands.** -/
def Blockless (c : CExpr P.R.signature) (o Q : ℕ) (x : ℕ × ℕ) : Prop :=
  ∀ B p, OccAtO Cat ws c o Q B → p < Cat.qLen ws Q → blockLetter (Cat.plusProgram ws) Q B p ≠ x

theorem ifaceOn_dead {c : CExpr P.R.signature} {o Q : ℕ} {T S : List (ℕ × ℕ)}
    (hT : ∀ x ∈ T, Blockless Cat ws c o Q x) (hS : ∀ y ∈ S, Blockless Cat ws c o Q y) :
    IfaceOn Cat ws c o Q T S := by
  intro k x y hx hy
  exact ⟨fun B p hB hp h => absurd h (hT x (List.mem_of_getElem? hx) B p hB hp),
    fun B p hB hp h => absurd h (hS y (List.mem_of_getElem? hy) B p hB hp)⟩

/-- A letter of a leaf whose ports have no occurrence of `Q` is one at which no occurrence stands. -/
theorem blockless_of_leaf {c d : CExpr P.R.signature} {o Q : ℕ} {x : ℕ × ℕ} (hd : (x.1, d) ∈ leavesFrom c o)
    (hp : ∀ bp ∈ leafPorts (Cat.plusProgram ws) d, portOccs (Cat.plusProgram ws) Q bp.2 = []) :
    Blockless Cat ws c o Q x := by
  rintro B p ⟨e, he, h1, bp, hbp, -, hk⟩ - hx
  have hl : e.1 = x.1 := by rw [h1, ← hx]; rfl
  have he' : (x.1, e.2) ∈ leavesFrom c o := by rw [← hl]; exact he
  rw [leaf_unique he' hd] at hbp
  rw [hp bp hbp] at hk
  simp at hk

/-! ## Joins at composites read by the same ports -/

theorem getElem?_flatMap_some {α β : Type} (g : α → List β) :
    ∀ (l : List α) (k : ℕ) (x : β), (l.flatMap g)[k]? = some x →
      ∃ i a, l[i]? = some a ∧ ∃ m, (g a)[m]? = some x ∧ k = ((l.take i).flatMap g).length + m
  | [], k, x, h => by simp at h
  | a :: l, k, x, h => by
    rw [List.flatMap_cons] at h
    by_cases hk : k < (g a).length
    · rw [List.getElem?_append_left hk] at h
      exact ⟨0, a, rfl, k, h, by simp⟩
    · rw [List.getElem?_append_right (by omega)] at h
      obtain ⟨i, b, hb, m, hm, he⟩ := getElem?_flatMap_some g l _ x h
      refine ⟨i + 1, b, by simpa using hb, m, hm, ?_⟩
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      omega

theorem tangle_nodup_getElem?_inj {α : Type} {l : List α} (hl : l.Nodup) {i j : ℕ} {a : α} (hi : l[i]? = some a)
    (hj : l[j]? = some a) : i = j := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', e⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj_iff hl).mp e.symm

theorem runLetters_nodup (R : PRun) : (Cat.runLetters ws R).Nodup := by
  have h : (lts R.1 (Cat.plen ws R.2.1)).Nodup := by
    unfold lts; exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  unfold PlusCatalogue.runLetters; split
  · exact List.nodup_reverse.mpr h
  · exact h

theorem runLetters_fst (R : PRun) {m : ℕ} {x : ℕ × ℕ} (h : (Cat.runLetters ws R)[m]? = some x) : x.1 = R.1 := by
  have hm := List.mem_of_getElem? h
  unfold PlusCatalogue.runLetters lts at hm
  split at hm <;> simp at hm <;> obtain ⟨_, _, rfl⟩ := hm <;> rfl

variable (Cat ws) in
/-- **A run tied to the occurrences of an expression**: the occurrence `kd` of its port stands at its letters, and
every occurrence with a letter among them is such an occurrence, at its place. -/
def RunTie (c : CExpr P.R.signature) (o Q : ℕ) (R : PRun) : Prop :=
  (∀ kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1, OccAtO Cat ws c o Q (Cat.runBlock ws Q R kd)) ∧
  ∀ (B : OccBlock) (p m : ℕ) (x : ℕ × ℕ), OccAtO Cat ws c o Q B → p < Cat.qLen ws Q →
    blockLetter (Cat.plusProgram ws) Q B p = x → (Cat.runLetters ws R)[m]? = some x →
    ∃ kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1, B = Cat.runBlock ws Q R kd ∧ m = Cat.occPos ws Q kd p

/-- **A run of a leaf with one port is tied to the occurrences.** -/
theorem runTie_of_runLeaf {c : CExpr P.R.signature} {o Q : ℕ} {R : PRun} (hR : RunLeaf Cat ws c o R) :
    RunTie Cat ws c o Q R := by
  refine ⟨fun kd hk => hR.occ Cat ws hk, fun B p m x hB hp hBx hm => ?_⟩
  obtain ⟨d, hd, hpd⟩ := hR
  have hl : B.leaf = R.1 := by rw [← runLetters_fst R hm, ← hBx]; rfl
  obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := hB
  have he' : (R.1, e.2) ∈ leavesFrom c o := by rw [← hl, ← h1]; exact he
  rw [leaf_unique he' hd, hpd, List.mem_singleton] at hbp
  subst hbp
  have hB0 : B = ⟨R.1, 0, B.off, B.rev⟩ := by
    obtain ⟨l, pt, off, rev⟩ := B; simp only at hl h2 ⊢; rw [hl, ← h2]
  obtain ⟨kd, hkd', hBe⟩ : ∃ kd, kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1 ∧ B = Cat.runBlock ws Q R kd := by
    obtain ⟨l, w, bw⟩ := R
    cases bw with
    | false =>
      refine ⟨(B.off, B.rev), by simpa using hkd, ?_⟩
      rw [hB0]; simp [PlusCatalogue.runBlock]
    | true =>
      simp only [↓reduceIte] at hkd
      refine ⟨Cat.flipK ws Q (dualP w) (B.off, B.rev), by
        have := flipK_mem Cat ws hkd; rwa [dualP_dualP] at this, ?_⟩
      have e := runBlock_bwd Cat ws Q l (dualP w) hkd
      rw [dualP_dualP] at e
      rw [e, hB0]; simp [PlusCatalogue.runBlock]
  refine ⟨kd, hkd', hBe, ?_⟩
  have h3 := runBlock_letter Cat ws Q R hkd' hp
  rw [← hBe, hBx] at h3
  exact tangle_nodup_getElem?_inj (runLetters_nodup R) hm h3

/-- **An occurrence with a letter at a tied run is the occurrence of the run**, at its place. -/
theorem run_block_at {c : CExpr P.R.signature} {o Q : ℕ} {Rs : List PRun} (hR : ∀ R ∈ Rs, RunTie Cat ws c o Q R)
    {k : ℕ} {x : ℕ × ℕ} (hx : (Cat.runsLetters ws Rs)[k]? = some x) {B : OccBlock} {p : ℕ}
    (hB : OccAtO Cat ws c o Q B) (hp : p < Cat.qLen ws Q) (hBx : blockLetter (Cat.plusProgram ws) Q B p = x) :
    ∃ i R kd, Rs[i]? = some R ∧ kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1 ∧ B = Cat.runBlock ws Q R kd ∧
      k = (Cat.runsLetters ws (Rs.take i)).length + Cat.occPos ws Q kd p := by
  obtain ⟨i, R, hRi, m, hm, hk⟩ := getElem?_flatMap_some (Cat.runLetters ws) Rs k x hx
  obtain ⟨kd, hkd, hBe, hmm⟩ := (hR R (List.mem_of_getElem? hRi)).2 B p m x hB hp hBx hm
  refine ⟨i, R, kd, hRi, hkd, hBe, ?_⟩
  rw [hk, hmm]
  congr 1

/-- **The joins at a composite between tied runs reading the same ports carry the occurrences.** -/
theorem ifaceOn_ties {c : CExpr P.R.signature} {o Q : ℕ} {T₁ T₂ S₁ S₂ : List (ℕ × ℕ)} {RA RB : List PRun}
    (hc : (T₁ ++ Cat.runsLetters ws RA ++ T₂, S₁ ++ Cat.runsLetters ws RB ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o)
    (hl : T₁.length = S₁.length) (hp : RA.map (·.2.1) = RB.map (·.2.1))
    (hA : ∀ R ∈ RA, RunTie Cat ws c o Q R) (hB : ∀ R ∈ RB, RunTie Cat ws c o Q R) :
    IfaceOn Cat ws c o Q (Cat.runsLetters ws RA) (Cat.runsLetters ws RB) := by
  have side : ∀ (RX RY : List PRun), RX.map (·.2.1) = RY.map (·.2.1) → (∀ R ∈ RX, RunTie Cat ws c o Q R) →
      (∀ R ∈ RY, RunTie Cat ws c o Q R) →
      (∀ (i : ℕ) (R R₂ : PRun) (kd : ℕ × Bool), RX[i]? = some R → RY[i]? = some R₂ →
        kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1 →
        StepO Cat ws c o Q (Cat.runBlock ws Q R kd) (Cat.runBlock ws Q R₂ kd) ∨
        StepO Cat ws c o Q (Cat.runBlock ws Q R₂ kd) (Cat.runBlock ws Q R kd)) →
      ∀ (k : ℕ) (x y : ℕ × ℕ), (Cat.runsLetters ws RX)[k]? = some x → (Cat.runsLetters ws RY)[k]? = some y →
        GoodJoin Cat ws c o Q x y := by
    intro RX RY hpXY hX hY hst k x y hx hy B p hB hp' hBx
    obtain ⟨i, R, kd, hRi, hkd, rfl, rfl⟩ := run_block_at hX hx hB hp' hBx
    have hiY : i < RY.length := by
      have := congrArg List.length hpXY; simp at this
      have := (List.getElem?_eq_some_iff.mp hRi).1; omega
    obtain ⟨R₂, hR₂⟩ : ∃ R₂, RY[i]? = some R₂ := ⟨_, List.getElem?_eq_getElem hiY⟩
    have hport : R₂.2.1 = R.2.1 := by
      have := congrArg (fun l => l[i]?) hpXY
      simp only [List.getElem?_map, hRi, hR₂, Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hkd₂ : kd ∈ portOccs (Cat.plusProgram ws) Q R₂.2.1 := by rw [hport]; exact hkd
    have hBo : OccAtO Cat ws c o Q (Cat.runBlock ws Q R kd) := (hX R (List.mem_of_getElem? hRi)).1 kd hkd
    have hBo₂ : OccAtO Cat ws c o Q (Cat.runBlock ws Q R₂ kd) := (hY R₂ (List.mem_of_getElem? hR₂)).1 kd hkd₂
    refine ⟨_, hBo₂, ?_, ?_⟩
    · have hi₂ := (List.getElem?_eq_some_iff.mp hR₂).1
      have e := runsLetters_split Cat ws RY i hi₂
      have h3 := runBlock_letter Cat ws Q R₂ hkd₂ hp'
      have hRY : RY[i] = R₂ := (List.getElem?_eq_some_iff.mp hR₂).2
      have hlt : Cat.occPos ws Q kd p < (Cat.runLetters ws RY[i]).length := by
        rw [length_runLetters, hRY]; exact runOccPos_lt Cat ws Q hkd₂ hp'
      have hlen' : (Cat.runsLetters ws (RX.take i)).length = (Cat.runsLetters ws (RY.take i)).length :=
        length_runsLetters_take Cat ws RX RY hpXY i
      rw [e, hlen', List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hlt] at hy
      rw [hRY, h3] at hy
      exact Option.some.inj hy
    · rcases hst i R R₂ kd hRi hR₂ hkd with h | h
      · exact Relation.EqvGen.rel _ _ ⟨hBo, hBo₂, .inl h⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hBo₂, hBo, .inl h⟩)
  intro k x y hx hy
  refine ⟨side RA RB hp hA hB (fun i R R₂ kd h1 h2 hk => .inl (stepO_of_runs_mid Cat ws hc hl hp h1 h2 hk))
      k x y hx hy,
    side RB RA hp.symm hB hA (fun i R R₂ kd h1 h2 hk => .inr ?_) k y x hy hx⟩
  have hport : R.2.1 = R₂.2.1 := by
    have := congrArg (fun l => l[i]?) hp
    simp only [List.getElem?_map, h1, h2, Option.map_some, Option.some.injEq] at this
    exact this.symm
  exact stepO_of_runs_mid Cat ws hc hl hp h2 h1 (by rw [← hport]; exact hk)

/-- **The joins at a composite between runs of leaves reading the same ports carry the occurrences.** -/
theorem ifaceOn_runs {c : CExpr P.R.signature} {o Q : ℕ} {T₁ T₂ S₁ S₂ : List (ℕ × ℕ)} {RA RB : List PRun}
    (hc : (T₁ ++ Cat.runsLetters ws RA ++ T₂, S₁ ++ Cat.runsLetters ws RB ++ S₂) ∈ compPairs (Cat.plusProgram ws) c o)
    (hl : T₁.length = S₁.length) (hp : RA.map (·.2.1) = RB.map (·.2.1))
    (hA : ∀ R ∈ RA, RunLeaf Cat ws c o R) (hB : ∀ R ∈ RB, RunLeaf Cat ws c o R) :
    IfaceOn Cat ws c o Q (Cat.runsLetters ws RA) (Cat.runsLetters ws RB) :=
  ifaceOn_ties hc hl hp (fun R h => runTie_of_runLeaf (hA R h)) (fun R h => runTie_of_runLeaf (hB R h))

end SymPlGH.Paper.Section14Record

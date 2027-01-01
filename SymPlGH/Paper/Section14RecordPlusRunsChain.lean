module

public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# The ribbons of `D⁺` as chains of occurrences (Lemma 14.40, (R3))

The printed (R3): the occurrences of a node `q` of the program in `D⁺` are joined by chains of occurrences, each step
two legs of one bend, two sides of one crossing, or the two ends of a band (the wires of the string of `q` side by
side, nothing of the diagram between them).

An **occurrence** of `q` (`OccBlock`) is an occurrence of the string of `q` in a port of a leaf (an identity, a bend, a
side of a crossing): the leaf, the position of the port among the letters of the leaf, the offset of the occurrence in
the port and whether it is read reversed; its letter `p` is `blockLetter`. The two legs of a bend read the same
letters of the leaf, so an occurrence of a bend stands at both its legs. A **step** (`ChainStep`) joins

* the occurrences at the two sides of one crossing whose letters the crossing continues one into the other, letter
  by letter;
* an occurrence in one leaf at the target of the first arm of a composite and an occurrence in one leaf at the source
  of the second, standing at the same places of the composite letter by letter (a band: the block of letters of one
  occurrence passes whole from one leaf to the next).

`Record.RibbonsChain`: for every node of the program other than a shared leaf, any two of its occurrences in `D⁺` are
joined by a chain of steps. It gives the letter-wise ribbons (`Record.ribbons_of_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Blocks

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **An occurrence of a node in a port of a leaf**: the leaf, the position of the port among its letters, the offset
of the occurrence in the port, and `true` when it is read reversed. -/
structure OccBlock where
  leaf : ℕ
  port : ℕ
  off : ℕ
  rev : Bool
  deriving DecidableEq

/-- **The letter `p` of an occurrence of the node `Q`.** -/
def blockLetter (Q : ℕ) (B : OccBlock) (p : ℕ) : ℕ × ℕ :=
  (B.leaf, B.port + if B.rev then B.off + (ws.word Q).length - 1 - p else B.off + p)

/-- **An occurrence of the node `Q` in an expression.** -/
def OccAt (c : CExpr S) (Q : ℕ) (B : OccBlock) : Prop :=
  ∃ e ∈ leavesFrom c 0, e.1 = B.leaf ∧ ∃ bp ∈ leafPorts ws e.2, bp.1 = B.port ∧ (B.off, B.rev) ∈ portOccs ws Q bp.2

/-- **The composites of an expression** whose first leaf is `o`: for each, the letters of the target of its first arm
and those of the source of its second, in order. -/
def compPairs : CExpr S → ℕ → List (List (ℕ × ℕ) × List (ℕ × ℕ))
  | .comp f g, o => ((runTgt ws f o).map Prod.fst, (runSrc ws g (o + leafCount f)).map Prod.fst) ::
      (compPairs f o ++ compPairs g (o + leafCount f))
  | .tensor f g, o => compPairs f o ++ compPairs g (o + leafCount f)
  | _, _ => []

/-- **A step of a chain of occurrences of the node `Q`**: the two sides of one crossing, continued letter by letter;
or the two ends of a band at a composite, at the same places of the target of its first arm and of the source of its
second letter by letter. -/
def ChainStep (c : CExpr S) (Q : ℕ) (B B' : OccBlock) : Prop :=
  (∃ l s t, (B.leaf, CExpr.table l s t) ∈ leavesFrom c 0 ∧ B'.leaf = B.leaf ∧ B.port = 0 ∧
      B'.port = (portWordAt ws s).length ∧
      ∀ p < (ws.word Q).length, RunJoins ws (CExpr.table (S := S) l s t) B.leaf (blockLetter ws Q B' p) (blockLetter ws Q B p) false) ∨
  (∃ T Sr, (T, Sr) ∈ compPairs ws c 0 ∧
      ∀ p < (ws.word Q).length, ∃ k : ℕ, T[k]? = some (blockLetter ws Q B p) ∧ Sr[k]? = some (blockLetter ws Q B' p))

/-- **Two occurrences of `Q` joined by a chain of steps.** -/
def ChainLinked (c : CExpr S) (Q : ℕ) : OccBlock → OccBlock → Prop :=
  Relation.EqvGen fun B B' => OccAt ws c Q B ∧ OccAt ws c Q B' ∧ ChainStep ws c Q B B'

theorem occLetter_iff (c : CExpr S) (Q p : ℕ) (x : ℕ × ℕ) :
    OccLetter ws c Q p x ↔ p < (ws.word Q).length ∧ ∃ B, OccAt ws c Q B ∧ x = blockLetter ws Q B p := by
  constructor
  · rintro ⟨hp, e, he, bp, hbp, kd, hkd, rfl⟩
    exact ⟨hp, ⟨e.1, bp.1, kd.1, kd.2⟩, ⟨e, he, rfl, bp, hbp, rfl, hkd⟩, rfl⟩
  · rintro ⟨hp, B, ⟨e, he, h1, bp, hbp, h2, hkd⟩, rfl⟩
    refine ⟨hp, e, he, bp, hbp, _, hkd, ?_⟩
    simp [blockLetter, h1, h2]

theorem runJoins_of_compPairs : ∀ (c : CExpr S) (o : ℕ) {T Sr : List (ℕ × ℕ)}, (T, Sr) ∈ compPairs ws c o →
    ∀ {k : ℕ} {x y : ℕ × ℕ}, T[k]? = some x → Sr[k]? = some y → ∃ φ, RunJoins ws c o x y φ := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro o T Sr h k x y hx hy
      simp only [compPairs, List.mem_cons, List.mem_append, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h | h
      · simp only [List.getElem?_map, Option.map_eq_some_iff] at hx hy
        obtain ⟨⟨x', a⟩, hx', rfl⟩ := hx
        obtain ⟨⟨y', b⟩, hy', rfl⟩ := hy
        exact ⟨a != b, Or.inr (Or.inr ⟨k, a, b, hx', hy', rfl⟩)⟩
      · obtain ⟨φ, hφ⟩ := ihf o h hx hy
        exact ⟨φ, Or.inl hφ⟩
      · obtain ⟨φ, hφ⟩ := ihg _ h hx hy
        exact ⟨φ, Or.inr (Or.inl hφ)⟩
  | tensor f g ihf ihg =>
      intro o T Sr h k x y hx hy
      simp only [compPairs, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨φ, hφ⟩ := ihf o h hx hy
        exact ⟨φ, Or.inl hφ⟩
      · obtain ⟨φ, hφ⟩ := ihg _ h hx hy
        exact ⟨φ, Or.inr hφ⟩
  | _ => intro o T Sr h; simp [compPairs] at h

theorem runJoins_of_leaf : ∀ (c : CExpr S) (o : ℕ) {o' : ℕ} {l : ℕ} {s t : ℕ × Bool},
    (o', CExpr.table l s t) ∈ leavesFrom c o → ∀ {x y : ℕ × ℕ} {φ : Bool},
      RunJoins ws (CExpr.table (S := S) l s t) o' x y φ → RunJoins ws c o x y φ := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro o o' l s t h x y φ hj
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (ihf o h hj)
      · exact Or.inr (Or.inl (ihg _ h hj))
  | tensor f g ihf ihg =>
      intro o o' l s t h x y φ hj
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (ihf o h hj)
      · exact Or.inr (ihg _ h hj)
  | table l₀ s₀ t₀ =>
      intro o o' l s t h x y φ hj
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact hj
  | _ => intro o o' l s t h; simp [leavesFrom] at h

/-- **A step joins the letters of the two occurrences, letter by letter.** -/
theorem runLinked_of_step {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (h : ChainStep ws c Q B B') {p : ℕ}
    (hp : p < (ws.word Q).length) : RunLinked ws c (blockLetter ws Q B p) (blockLetter ws Q B' p) := by
  rcases h with ⟨l, s, t, hl, -, -, -, hj⟩ | ⟨T, Sr, hT, hk⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨false, runJoins_of_leaf ws c 0 hl (hj p hp)⟩)
  · obtain ⟨k, hx, hy⟩ := hk p hp
    obtain ⟨φ, hφ⟩ := runJoins_of_compPairs ws c 0 hT hx hy
    exact Relation.EqvGen.rel _ _ ⟨φ, hφ⟩

/-- **A chain of occurrences joins their letters, letter by letter.** -/
theorem runLinked_of_chain {c : CExpr S} {Q : ℕ} {B B' : OccBlock} (h : ChainLinked ws c Q B B') {p : ℕ}
    (hp : p < (ws.word Q).length) : RunLinked ws c (blockLetter ws Q B p) (blockLetter ws Q B' p) := by
  induction h with
  | rel _ _ h => exact runLinked_of_step ws h.2.2 hp
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Blocks

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The ribbons as chains** (Lemma 14.40, (R3), as printed): for every node `q` of the program of the record other
than a shared leaf, any two occurrences of `q` in `D⁺` are joined by a chain of steps, each two sides of one crossing
or the two ends of a band. -/
def Record.RibbonsChain (r : Record) : Prop :=
  ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
    0 < ((Record.plusTagged Cat K r).1.word (Cat.flatAddr r.program q)).length → ∀ B B',
    OccAt (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) B →
    OccAt (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) B' →
      ChainLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) B B'

/-- **The chains give the ribbons, letter by letter.** -/
theorem Record.ribbons_of_chain (r : Record) (h : Record.RibbonsChain Cat K r) : Record.Ribbons Cat K r := by
  intro q hq hsh p x y hx hy
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
  obtain ⟨-, B', hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp hy
  exact runLinked_of_chain _ (h q hq hsh (Nat.zero_lt_of_lt hp) B B' hB hB') hp

end SymPlGH.Paper.Section14Record

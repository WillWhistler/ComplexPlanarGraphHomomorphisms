module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSwap
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp
public import SymPlGH.Paper.Section14RecordPlusRunsFormGather
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTargets
public import SymPlGH.Paper.Section14RecordPlusRunsSim
public import SymPlGH.Paper.Section14RecordPlusRunsSimOccParts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTensorRuns

/-!
# A map of a stored form placed inside a new content (Lemma 14.40, (B2), (B5))

The emitted vector of an unshaded doubled leaf is the map `J` of the aligned form of the bigon with a feeding part
before it and an identity beside it: `A ; (J ⊗ I)` or `A ; (I ⊗ J)`. The letters of `J` stand in the new content
after `oJ` leaves (`ExprEmbed`): its letters, joins, runs, markers and occurrences are those of `J` moved by `oJ`, a
join of the new content that meets a letter of `J` from outside reaches a letter of the source of `J`, and the target
of the new content is that of `J` moved, with the target of `I` before it or after it.

When the runs of `J` follow those of the content `C` of the bigon (`FormRunsX`), the letters of the new content
outside `J` and the displacement letters of `J` are created, the displacement letters of `C` are removed, and the
other letters of the new content go back to `C` through `J`: the record with the new content is a content replaced in
its face (`Record.swapContent_of_embed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData}

/-- A letter among the leaves of `J`, which stand after `oJ` leaves and are `nJ` in number. -/
def EmbIn (oJ nJ : ℕ) (x : ℕ × ℕ) : Prop := oJ ≤ x.1 ∧ x.1 < oJ + nJ

/-- **The map `J` placed in the expression `E` after `oJ` leaves** (see the head of the file). -/
structure ExprEmbed (W : WordProgram) (E J : CExpr P.R.signature) (oJ : ℕ) : Prop where
  letter : ∀ x, RunLetter W E x → EmbIn oJ (leafCount J) x → RunLetter W J (unshiftL oJ x)
  letter' : ∀ y, RunLetter W J y → RunLetter W E (shiftL oJ y)
  joins : ∀ x y φ, RunJoins W E 0 x y φ →
    (EmbIn oJ (leafCount J) x ∧ EmbIn oJ (leafCount J) y ∧ RunJoins W J 0 (unshiftL oJ x) (unshiftL oJ y) φ) ∨
    (¬ EmbIn oJ (leafCount J) x ∧ ¬ EmbIn oJ (leafCount J) y) ∨
    (¬ EmbIn oJ (leafCount J) x ∧ EmbIn oJ (leafCount J) y ∧ ExprSrc W J (unshiftL oJ y)) ∨
    (EmbIn oJ (leafCount J) x ∧ ¬ EmbIn oJ (leafCount J) y ∧ ExprSrc W J (unshiftL oJ x))
  linked : ∀ u v, LinkedAt W J 0 u v → LinkedAt W E 0 (shiftL oJ u) (shiftL oJ v)
  marker : ∀ e ∈ markers E, EmbIn oJ (leafCount J) (e.1, 0) → (e.1 - oJ, e.2) ∈ markers J
  marker' : ∀ e ∈ markers J, (e.1 + oJ, e.2) ∈ markers E
  occ : ∀ Q p x, OccLetter W E Q p x → EmbIn oJ (leafCount J) x → OccLetter W J Q p (unshiftL oJ x)
  src_in : ∀ y b, (y, b) ∈ runSrc W E 0 → EmbIn oJ (leafCount J) y → ExprSrc W J (unshiftL oJ y)
  bound : oJ + leafCount J ≤ leafCount E

section Embed

variable {W : WordProgram} {E J : CExpr P.R.signature} {oJ : ℕ}

theorem embIn_shift {J : CExpr P.R.signature} {oJ : ℕ} {y : ℕ × ℕ} (hy : y.1 < leafCount J) :
    EmbIn oJ (leafCount J) (shiftL oJ y) := by
  simp only [EmbIn, shiftL]; omega

theorem shift_unshift_emb {oJ nJ : ℕ} {x : ℕ × ℕ} (hx : EmbIn oJ nJ x) : shiftL oJ (unshiftL oJ x) = x := by
  obtain ⟨h1, -⟩ := hx
  simp only [shiftL, unshiftL]; exact Prod.ext (by simp; omega) rfl

theorem unshift_shift_emb (oJ : ℕ) (y : ℕ × ℕ) : unshiftL oJ (shiftL oJ y) = y := by
  simp only [shiftL, unshiftL]; exact Prod.ext (by simp) rfl

theorem runLetter_lt_leafCount {c : CExpr P.R.signature} {y : ℕ × ℕ} (h : RunLetter W c y) : y.1 < leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  have := leavesFrom_range c 0 e he
  omega

end Embed



/-! ## The runs of a stored form at a record without shared leaves -/

section FormS

variable (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The runs of a stored form on two expressions**, every node of the program counted as a node with occurrences
(as at a record without shared leaves); the clauses of `FormRunsX` other than the absence of occurrences of shared
leaves. -/
structure FormRunsS (r : Record) (Em Ec : CExpr P.R.signature) (back fwd : ℕ × ℕ → ℕ × ℕ)
    (bBack bFwd : ℕ → OccBlock → OccBlock) (NewM NewC : ℕ × ℕ → Prop) : Prop where
  newClosedM : ∀ x y, ExprLinked (Cat.plusProgram r.program) Em x y → NewM x → NewM y
  newClosedC : ∀ x y, ExprLinked (Cat.plusProgram r.program) Ec x y →
    NewC x → NewC y
  newSrc : ∀ x, ExprSrc (Cat.plusProgram r.program) Em x → NewM x
  newTgtM : ∀ vb ∈ runTgt (Cat.plusProgram r.program) Em 0, ¬ NewM vb.1
  newTgtC : ∀ vb ∈ runTgt (Cat.plusProgram r.program) Ec 0, ¬ NewC vb.1
  newRuns : ∀ x, RunLetter (Cat.plusProgram r.program) Em x → NewM x →
    ∃ a b : RunEndPt, a ≠ b ∧
      a.Valid (Cat.plusProgram r.program) Em ∧
      b.Valid (Cat.plusProgram r.program) Em ∧
      ExprLinked (Cat.plusProgram r.program) Em x
        (a.letter (Cat.plusProgram r.program) Em) ∧
      ExprLinked (Cat.plusProgram r.program) Em x
        (b.letter (Cat.plusProgram r.program) Em) ∧
      ∀ c : RunEndPt, c.Valid (Cat.plusProgram r.program) Em →
        ExprLinked (Cat.plusProgram r.program) Em x
          (c.letter (Cat.plusProgram r.program) Em) → c = a ∨ c = b
  newStart : ∀ x, RunLetter (Cat.plusProgram r.program) Em x → NewM x →
    ∃! a, ((∃ e ∈ markers Em, a = (e.1, 0) ∧
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
      SrcStart (Cat.plusProgram r.program) Em
        (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a) ∧
      ExprLinked (Cat.plusProgram r.program) Em x a
  letter : ∀ x, RunLetter (Cat.plusProgram r.program) Em x → ¬ NewM x →
    RunLetter (Cat.plusProgram r.program) Ec (back x) ∧ ¬ NewC (back x)
  join : ∀ a b φ, RunJoins (Cat.plusProgram r.program) Ec 0 a b φ → ¬ NewC a →
    ExprLinked (Cat.plusProgram r.program) Em (fwd a) (fwd b)
  join' : ∀ a b φ, RunJoins (Cat.plusProgram r.program) Em 0 a b φ → ¬ NewM a →
    ExprLinked (Cat.plusProgram r.program) Ec (back a) (back b)
  bf : ∀ x, RunLetter (Cat.plusProgram r.program) Em x → ¬ NewM x →
    ExprLinked (Cat.plusProgram r.program) Em x (fwd (back x))
  tgt : (runTgt (Cat.plusProgram r.program) Em 0).map (fun vb => back vb.1) =
    (runTgt (Cat.plusProgram r.program) Ec 0).map Prod.fst
  tgtFwd : ∀ vb ∈ runTgt (Cat.plusProgram r.program) Em 0, fwd (back vb.1) = vb.1
  marker : ∀ e ∈ markers Em, ¬ NewM (e.1, 0) →
    ∃ e₀ ∈ markers Ec, back (e.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0) ∧
      Record.markerLeaf Cat r e₀ = Record.markerLeaf Cat r e ∧
      Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
      Record.markerAux Cat K r e₀ = Record.markerAux Cat K r e
  marker' : ∀ e₀ ∈ markers Ec, ¬ NewC (e₀.1, 0) →
    ∃ e ∈ markers Em, ¬ NewM (e.1, 0) ∧ back (e.1, 0) = (e₀.1, 0) ∧
      fwd (e₀.1, 0) = (e.1, 0)
  occ : ∀ q p x, IsProgLeaf r.program q →
    OccLetter (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) p x →
    ¬ NewM x ∧ ∃ y, OccLetter (Cat.plusProgram r.program) Ec
      (Cat.flatAddr r.program q) p y ∧ ExprLinked (Cat.plusProgram r.program) Ec y (back x)
  block : ∀ q, q < r.program.length → ∀ B,
    OccAt (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) B →
    OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) (bBack q B)
  step : ∀ q, q < r.program.length → ∀ B B',
    OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B →
    OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B' →
    ChainStep (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B B' →
    ChainLinked (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q)
      (bFwd q B) (bFwd q B')
  backFwd : ∀ q, q < r.program.length → ∀ B,
    OccAt (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) B →
    ChainLinked (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) B
      (bFwd q (bBack q B))
  tgtBlock : ∀ q, q < r.program.length → ∀ B (ks : ℕ → ℕ),
    OccAt (Cat.plusProgram r.program) Ec (Cat.flatAddr r.program q) B →
    (∀ p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length, ∃ a,
      (runTgt (Cat.plusProgram r.program) Ec 0)[ks p]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p, a)) →
    ∃ D, OccAt (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q) D ∧
      (∀ p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length, ∃ a,
        (runTgt (Cat.plusProgram r.program) Em 0)[ks p]? =
          some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) D p, a)) ∧
      ChainLinked (Cat.plusProgram r.program) Em (Cat.flatAddr r.program q)
        (bFwd q B) D


variable {Cat K}

/-- The runs of a stored form at a record without shared leaves hold at every record with its program and its
expressions. -/
theorem FormRunsX.toS {R s : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K R Em Ec back fwd bBack bFwd NewM NewC) (hp : R.program = s.program)
    (he : R.exprs = s.exprs) (hsh : ∀ q, ¬ Record.SharedLeaf K R q) :
    FormRunsS Cat K s Em Ec back fwd bBack bFwd NewM NewC := by
  have e1 := runStarts_congr_sw (Cat := Cat) (K := K) hp he
  have e2 := markerLeaf_congr_sw (Cat := Cat) hp he
  have e3 := markerAux_congr_sw (Cat := Cat) (K := K) hp he
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, -, f18, f19, f20, f21⟩ := X
  rw [hp] at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f16 f18 f19 f20 f21
  rw [e1] at f7 f14
  rw [e2, e3] at f14
  exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
    fun q p x hq h => f16 q p x hq (hsh q) h, fun q hq B h => f18 q hq (hsh q) B h,
    fun q hq B B' h h' hs => f19 q hq (hsh q) B B' h h' hs, fun q hq B h => f20 q hq (hsh q) B h,
    fun q hq B ks h hk => f21 q hq (hsh q) B ks h hk⟩

end FormS

/-! ## Building the embedding -/

theorem unshift_add_emb (L o : ℕ) (x : ℕ × ℕ) : unshiftL (L + o) x = unshiftL o (unshiftL L x) := by
  simp only [unshiftL]; exact Prod.ext (by simp; omega) rfl

theorem shift_add_emb (L o : ℕ) (y : ℕ × ℕ) : shiftL (L + o) y = shiftL L (shiftL o y) := by
  simp only [shiftL]; exact Prod.ext (by simp; omega) rfl

theorem embIn_unshift {L o n : ℕ} {x : ℕ × ℕ} (h : EmbIn (L + o) n x) : EmbIn o n (unshiftL L x) := by
  obtain ⟨h1, h2⟩ := h; simp only [EmbIn, unshiftL]; omega

theorem embIn_of_unshift {L o n : ℕ} {x : ℕ × ℕ} (hL : L ≤ x.1) (h : EmbIn o n (unshiftL L x)) : EmbIn (L + o) n x := by
  obtain ⟨h1, h2⟩ := h; simp only [EmbIn, unshiftL] at h1 h2 ⊢; omega

/-- A letter read from the leaf `L` on stands at its place moved by `L`. -/
theorem shiftL_unshiftL_of_le {L : ℕ} {x : ℕ × ℕ} (h : L ≤ x.1) : shiftL L (unshiftL L x) = x := by
  simp only [shiftL, unshiftL]; exact Prod.ext (by simp; omega) rfl

section Build

variable {W : WordProgram} {J : CExpr P.R.signature}

/-- **`J` placed in itself.** -/
theorem exprEmbed_self : ExprEmbed W J J 0 where
  letter x hx _ := by simpa [unshiftL] using hx
  letter' y hy := by simpa [shiftL] using hy
  joins x y φ h := by
    have r := joinsAt_range (ws := W) J 0 ⟨φ, h⟩
    left
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    simpa [unshiftL] using h
  linked u v h := by simpa [shiftL] using h
  marker e he _ := by simpa using he
  marker' e he := by simpa using he
  occ Q p x h _ := by simpa [unshiftL] using h
  src_in y b h _ := ⟨b, by simpa [unshiftL] using h⟩
  bound := by omega

/-- **`J` placed in the first factor of a tensor.** -/
theorem ExprEmbed.tensorL {g : CExpr P.R.signature} {o : ℕ} (H : ExprEmbed W g J o) (k : CExpr P.R.signature) :
    ExprEmbed W (.tensor g k) J o where
  letter x hx hin := by
    rcases (runLetter_tensor0 g k x).mp hx with ⟨-, h⟩ | ⟨h1, -⟩
    · exact H.letter x h hin
    · have := H.bound; have := hin.2; omega
  letter' y hy := (runLetter_tensor0 g k _).mpr (.inl ⟨by
      have := runLetter_lt_leafCount hy; have := H.bound; simp only [shiftL]; omega, H.letter' y hy⟩)
  joins x y φ h := by
    rcases h with h | h
    · exact H.joins x y φ h
    · have r := joinsAt_range (ws := W) k _ ⟨φ, h⟩
      have := H.bound
      right; left
      exact ⟨fun hx => by have := hx.2; omega, fun hy => by have := hy.2; omega⟩
  linked u v h := LinkedAt.tensor_left (H.linked u v h)
  marker e he hin := by
    rw [markers_tensor] at he
    rcases List.mem_append.mp he with he | he
    · exact H.marker e he hin
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := leavesFrom_range k 0
      have hb := H.bound
      exfalso
      have := hin.2
      simp only at this
      omega
  marker' e he := by
    rw [markers_tensor]; exact List.mem_append_left _ (H.marker' e he)
  occ Q p x h hin := by
    rcases occLetter_tensor0 h with ⟨-, h⟩ | ⟨h1, -⟩
    · exact H.occ Q p x h hin
    · have := H.bound; have := hin.2; omega
  src_in y b h hin := by
    simp only [runSrc, List.mem_append] at h
    rcases h with h | h
    · exact H.src_in y b h hin
    · have h3 : 0 + leafCount g ≤ y.1 := (letterAt_range (runSrc_letter (ws := W) k _ _ h)).1
      have := H.bound; have := hin.2; omega
  bound := by have := H.bound; simp only [leafCount]; omega

/-- **`J` placed in the second factor of a tensor.** -/
theorem ExprEmbed.tensorR {k : CExpr P.R.signature} {o : ℕ} (H : ExprEmbed W k J o) (g : CExpr P.R.signature) :
    ExprEmbed W (.tensor g k) J (leafCount g + o) where
  letter x hx hin := by
    rcases (runLetter_tensor0 g k x).mp hx with ⟨h1, -⟩ | ⟨-, h⟩
    · have := hin.1; omega
    · rw [unshift_add_emb]; exact H.letter _ h (embIn_unshift hin)
  letter' y hy := by
    refine (runLetter_tensor0 g k _).mpr (.inr ⟨by simp only [shiftL]; omega, ?_⟩)
    have := H.letter' y hy
    convert this using 1
    simp only [shiftL]; exact Prod.ext (by simp; omega) rfl
  joins x y φ h := by
    rcases h with h | h
    · have r := joinsAt_range (ws := W) g 0 ⟨φ, h⟩
      right; left
      exact ⟨fun hx => by have := hx.1; omega, fun hy => by have := hy.1; omega⟩
    · have r := joinsAt_range (ws := W) k _ ⟨φ, h⟩
      rw [Nat.zero_add] at r h
      rw [← shiftL_unshiftL_of_le (L := leafCount g) (x := x) (by omega),
        ← shiftL_unshiftL_of_le (L := leafCount g) (x := y) (by omega), runJoins_offset] at h
      have hx0 : leafCount g ≤ x.1 := by omega
      have hy0 : leafCount g ≤ y.1 := by omega
      rcases H.joins _ _ φ h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left
        refine ⟨embIn_of_unshift hx0 h1, embIn_of_unshift hy0 h2, ?_⟩
        rw [unshift_add_emb, unshift_add_emb]; exact h3
      · right; left
        exact ⟨fun h => h1 (embIn_unshift h), fun h => h2 (embIn_unshift h)⟩
      · right; right; left
        refine ⟨fun h => h1 (embIn_unshift h), embIn_of_unshift hy0 h2, ?_⟩
        rw [unshift_add_emb]; exact h3
      · right; right; right
        refine ⟨embIn_of_unshift hx0 h1, fun h => h2 (embIn_unshift h), ?_⟩
        rw [unshift_add_emb]; exact h3
  linked u v h := by
    refine LinkedAt.tensor_right ?_
    rw [shift_add_emb, shift_add_emb, Nat.zero_add, linkedAt_offset]
    exact H.linked u v h
  marker e he hin := by
    rw [markers_tensor] at he
    rcases List.mem_append.mp he with he | he
    · exfalso
      unfold markers at he
      obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
      have hr := leavesFrom_range g 0 l hl
      have : e.1 = l.1 := by
        split at hle
        · split at hle
          · cases hle; rfl
          · cases hle
        · cases hle
      have := hin.1; simp only at this; omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have h1 := H.marker e' he' (by
        have := embIn_unshift (L := leafCount g) (x := (e'.1 + leafCount g, 0)) hin
        simpa [unshiftL] using this)
      convert h1 using 2
      simp only; omega
  marker' e he := by
    rw [markers_tensor]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_, H.marker' e he, ?_⟩)
    simp only; exact Prod.ext (by omega) rfl
  occ Q p x h hin := by
    rcases occLetter_tensor0 h with ⟨h1, -⟩ | ⟨-, h⟩
    · have := hin.1; omega
    · rw [unshift_add_emb]; exact H.occ Q p _ h (embIn_unshift hin)
  src_in y b h hin := by
    simp only [runSrc, List.mem_append] at h
    rcases h with h | h
    · have h3 : y.1 < 0 + leafCount g := (letterAt_range (runSrc_letter (ws := W) g _ _ h)).2
      have := hin.1; omega
    · rw [Nat.zero_add, runSrc_offset] at h
      obtain ⟨vb, hvb, he⟩ := List.mem_map.mp h
      simp only [shiftLB, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hin' : EmbIn o (leafCount J) vb.1 := by
        have := embIn_unshift (L := leafCount g) hin
        simpa [unshiftL, shiftL] using this
      have := H.src_in vb.1 vb.2 hvb hin'
      rw [unshift_add_emb]
      simpa [unshiftL, shiftL] using this
  bound := by have := H.bound; simp only [leafCount]; omega

/-- **`J` placed in the second arm of a composite.** -/
theorem ExprEmbed.compR {g : CExpr P.R.signature} {o : ℕ} (H : ExprEmbed W g J o) (f : CExpr P.R.signature) :
    ExprEmbed W (.comp f g) J (leafCount f + o) where
  letter x hx hin := by
    rcases (runLetter_comp0 W f g x).mp hx with ⟨h1, -⟩ | ⟨-, h⟩
    · have := hin.1; omega
    · rw [unshift_add_emb]; exact H.letter _ h (embIn_unshift hin)
  letter' y hy := by
    refine (runLetter_comp0 W f g _).mpr (.inr ⟨by simp only [shiftL]; omega, ?_⟩)
    have := H.letter' y hy
    convert this using 1
    simp only [shiftL]; exact Prod.ext (by simp; omega) rfl
  joins x y φ h := by
    rcases h with h | h | ⟨kk, a, b, hx, hy, -⟩
    · have r := joinsAt_range (ws := W) f 0 ⟨φ, h⟩
      right; left
      exact ⟨fun hx => by have := hx.1; omega, fun hy => by have := hy.1; omega⟩
    · have r := joinsAt_range (ws := W) g _ ⟨φ, h⟩
      rw [Nat.zero_add] at r h
      rw [← shiftL_unshiftL_of_le (L := leafCount f) (x := x) (by omega),
        ← shiftL_unshiftL_of_le (L := leafCount f) (x := y) (by omega), runJoins_offset] at h
      have hx0 : leafCount f ≤ x.1 := by omega
      have hy0 : leafCount f ≤ y.1 := by omega
      rcases H.joins _ _ φ h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left
        refine ⟨embIn_of_unshift hx0 h1, embIn_of_unshift hy0 h2, ?_⟩
        rw [unshift_add_emb, unshift_add_emb]; exact h3
      · right; left
        exact ⟨fun h => h1 (embIn_unshift h), fun h => h2 (embIn_unshift h)⟩
      · right; right; left
        refine ⟨fun h => h1 (embIn_unshift h), embIn_of_unshift hy0 h2, ?_⟩
        rw [unshift_add_emb]; exact h3
      · right; right; right
        refine ⟨embIn_of_unshift hx0 h1, fun h => h2 (embIn_unshift h), ?_⟩
        rw [unshift_add_emb]; exact h3
    · have hxr := letterAt_range (runTgt_letter (ws := W) f 0 _ (List.mem_of_getElem? hx))
      rw [Nat.zero_add, runSrc_offset] at hy
      rw [List.getElem?_map] at hy
      cases hy' : (runSrc W g 0)[kk]? with
      | none => rw [hy'] at hy; cases hy
      | some vb =>
        rw [hy'] at hy
        simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq] at hy
        obtain ⟨rfl, -⟩ := hy
        have hxn : ¬ EmbIn (leafCount f + o) (leafCount J) x := fun h => by have := h.1; simp at hxr; omega
        by_cases hin : EmbIn (leafCount f + o) (leafCount J) (shiftL (leafCount f) vb.1)
        · right; right; left
          refine ⟨hxn, hin, ?_⟩
          have hin' : EmbIn o (leafCount J) vb.1 := by
            have := embIn_unshift (L := leafCount f) hin
            simpa [unshiftL, shiftL] using this
          have := H.src_in vb.1 vb.2 (List.mem_of_getElem? hy') hin'
          rw [unshift_add_emb]
          simpa [unshiftL, shiftL] using this
        · right; left; exact ⟨hxn, hin⟩
  linked u v h := by
    refine LinkedAt.comp_right ?_
    rw [shift_add_emb, shift_add_emb, Nat.zero_add, linkedAt_offset]
    exact H.linked u v h
  marker e he hin := by
    rw [markers_comp] at he
    rcases List.mem_append.mp he with he | he
    · exfalso
      unfold markers at he
      obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
      have hr := leavesFrom_range f 0 l hl
      have : e.1 = l.1 := by
        split at hle
        · split at hle
          · cases hle; rfl
          · cases hle
        · cases hle
      have := hin.1; simp only at this; omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have h1 := H.marker e' he' (by
        have := embIn_unshift (L := leafCount f) (x := (e'.1 + leafCount f, 0)) hin
        simpa [unshiftL] using this)
      convert h1 using 2
      simp only; omega
  marker' e he := by
    rw [markers_comp]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_, H.marker' e he, ?_⟩)
    simp only; exact Prod.ext (by omega) rfl
  occ Q p x h hin := by
    rcases occLetter_comp0 h with ⟨h1, -⟩ | ⟨-, h⟩
    · have := hin.1; omega
    · rw [unshift_add_emb]; exact H.occ Q p _ h (embIn_unshift hin)
  src_in y b h hin := by
    simp only [runSrc] at h
    have h3 : y.1 < 0 + leafCount f := (letterAt_range (runSrc_letter (ws := W) f 0 _ h)).2
    have := hin.1; omega
  bound := by have := H.bound; simp only [leafCount]; omega

end Build

/-! ## The swap of the content -/

section Swap

variable {Cat : PlusCatalogue P} {K : RecordKit}

/-- The created letters of the new content: the letters outside `J`, and the displacement letters of `J`. -/
def embNew (oJ nJ : ℕ) (NewM : ℕ × ℕ → Prop) (x : ℕ × ℕ) : Prop :=
  ¬ EmbIn oJ nJ x ∨ NewM (unshiftL oJ x)

theorem not_embNew {oJ nJ : ℕ} {NewM : ℕ × ℕ → Prop} {x : ℕ × ℕ} (h : ¬ embNew oJ nJ NewM x) :
    EmbIn oJ nJ x ∧ ¬ NewM (unshiftL oJ x) := by
  simp only [embNew, not_or, not_not] at h; exact h

variable {s : Record} {E J C : CExpr P.R.signature} {oJ : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
  (M : ExprEmbed (Cat.plusProgram s.program) E J oJ)
  (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
include M X

theorem embNew_join {x y : ℕ × ℕ} {φ : Bool} (h : RunJoins (Cat.plusProgram s.program) E 0 x y φ) :
    (embNew oJ (leafCount J) NewM x ↔ embNew oJ (leafCount J) NewM y) := by
  rcases M.joins x y φ h with ⟨hx, hy, hj⟩ | ⟨hx, hy⟩ | ⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩
  · have hl : ExprLinked (Cat.plusProgram s.program) J (unshiftL oJ x) (unshiftL oJ y) :=
      Relation.EqvGen.rel _ _ ⟨φ, hj⟩
    unfold embNew
    simp only [hx, hy, not_true_eq_false, false_or]
    exact ⟨X.newClosedM _ _ hl, X.newClosedM _ _ (Relation.EqvGen.symm _ _ hl)⟩
  · exact ⟨fun _ => .inl hy, fun _ => .inl hx⟩
  · exact ⟨fun _ => .inr (X.newSrc _ hs), fun _ => .inl hx⟩
  · exact ⟨fun _ => .inl hy, fun _ => .inr (X.newSrc _ hs)⟩

omit X in
theorem embNew_linked_lift {u v : ℕ × ℕ} (h : ExprLinked (Cat.plusProgram s.program) J u v) :
    ExprLinked (Cat.plusProgram s.program) E (shiftL oJ u) (shiftL oJ v) :=
  M.linked u v h


/-- **The map of a stored form placed inside a new content gives a content replaced in its face** (see the head of
the file). -/
theorem Record.swapContent_of_embed {s' : Record} {fi κ₀ pD : ℕ} {side : Bool} {TE : List ((ℕ × ℕ) × Bool)}
    (hp : s'.program = s.program) (he : s'.exprs = s.exprs) (hl : s'.faces.length = s.faces.length)
    (hfi : fi < s.faces.length) (hother : ∀ f, f ≠ fi → s'.faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0))
    (hnewC : Record.nodeTagged Cat K s (Record.faceContent s' fi) = E)
    (holdC : Record.nodeTagged Cat K s (Record.faceContent s fi) = C)
    (hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems s' ↔ (κ, p) ∈ Record.crossingItems s)
    (hinvs : ∀ κ, (Record.crossingInvs s').lookup κ = (Record.crossingInvs s).lookup κ)
    (hread : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems s' ↔
      (κ, p, d) ∈ Record.readoutItems s ∨ (κ = κ₀ ∧ p = pD ∧ d = 0))
    (hfc : ∀ p, (κ₀, p) ∉ Record.crossingItems s) (hfr : ∀ p d, (κ₀, p, d) ∉ Record.readoutItems s)
    (hff : ∀ f, ∀ it ∈ Record.faceReading (s.faces.getD f ([], [], 0)), it.key ≠ κ₀)
    (hslots : Record.readingSlots Cat s' fi =
      if side then swapSlots Cat s κ₀ pD ++ Record.readingSlots Cat s fi
      else Record.readingSlots Cat s fi ++ swapSlots Cat s κ₀ pD)
    (htgt : runTgt (Cat.plusProgram s.program) E 0 =
      if side then TE ++ (runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)
      else (runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ) ++ TE)
    (hTE : ∀ vb ∈ TE, ¬ EmbIn oJ (leafCount J) vb.1) (hTl : TE.length = Record.itemLen Cat s pD)
    (hCl : (runTgt (Cat.plusProgram s.program) C 0).length = (Record.readingSlots Cat s fi).length) :
    Record.SwapContent Cat K s s' fi κ₀ pD side E C (embNew oJ (leafCount J) NewM) NewC
      (fun x => back (unshiftL oJ x)) (fun y => shiftL oJ (fwd y)) TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)) := by
  have tgtJ : ∀ vb ∈ runTgt (Cat.plusProgram s.program) J 0, vb.1.1 < leafCount J := by
    intro vb hvb
    have := letterAt_range (runTgt_letter (ws := Cat.plusProgram s.program) J 0 vb hvb)
    omega
  refine
    { program := hp, exprs := he, length := hl, fi_lt := hfi, other := hother, newC := hnewC, oldC := holdC,
      cross := hcross, invs := hinvs, readouts := hread, freshCross := hfc, freshRead := hfr, freshFaces := hff,
      slots := hslots, tgt := htgt, tgtLenT := hTl, tgtLenC := hCl
      tgtNew := fun vb hvb => .inl (hTE vb hvb)
      tgtOld := ?_
      tgtBack := ?_
      tgtFwd := ?_
      tgtGone := X.newTgtC
      newJoin := fun x y φ h => embNew_join M X h
      goneJoin := fun x y φ h => ⟨X.newClosedC _ _ (Relation.EqvGen.rel _ _ ⟨φ, h⟩),
        X.newClosedC _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, h⟩))⟩
      letter := ?_
      join := ?_
      join' := ?_
      bf := ?_
      marker := ?_
      marker' := ?_ }
  · intro vb hvb h
    obtain ⟨vb', hvb', rfl⟩ := List.mem_map.mp hvb
    rcases h with h | h
    · exact h (embIn_shift (tgtJ vb' hvb'))
    · change NewM (unshiftL oJ (shiftL oJ vb'.1)) at h
      rw [unshift_shift_emb] at h
      exact X.newTgtM vb' hvb' h
  · rw [List.map_map, ← X.tgt]
    apply List.map_congr_left
    intro vb _
    simp only [Function.comp_apply, shiftLB, unshift_shift_emb]
  · intro vb hvb
    obtain ⟨vb', hvb', rfl⟩ := List.mem_map.mp hvb
    simp only [shiftLB, unshift_shift_emb, X.tgtFwd vb' hvb']
  · intro x hx hn
    obtain ⟨hin, hnm⟩ := not_embNew hn
    exact X.letter _ (M.letter x hx hin) hnm
  · intro a b φ h hn
    exact M.linked _ _ (X.join a b φ h hn)
  · intro a b φ h hn
    obtain ⟨hin, hnm⟩ := not_embNew hn
    rcases M.joins a b φ h with ⟨-, -, hj⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨-, -, hs⟩
    · exact X.join' _ _ φ hj hnm
    · exact absurd hin hx
    · exact absurd hin hx
    · exact absurd (X.newSrc _ hs) hnm
  · intro x hx hn
    obtain ⟨hin, hnm⟩ := not_embNew hn
    have := M.linked _ _ (X.bf _ (M.letter x hx hin) hnm)
    rw [shift_unshift_emb hin] at this
    exact this
  · intro e he hn
    obtain ⟨hin, hnm⟩ := not_embNew hn
    have heJ := M.marker e he hin
    obtain ⟨e₀, he₀, hb, hf, hleaf, hst, hax⟩ := X.marker _ heJ hnm
    refine ⟨e₀, he₀, hb, ?_, hleaf, hst, hax⟩
    simp only at hf
    rw [hf]
    exact shift_unshift_emb hin
  · intro e₀ he₀ hn
    obtain ⟨e, he, hne, hb, hf⟩ := X.marker' e₀ he₀ hn
    have hlt : e.1 < leafCount J := by
      unfold markers at he
      obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
      have hr := leavesFrom_range J 0 l hl
      have : e.1 = l.1 := by
        split at hle
        · split at hle
          · cases hle; rfl
          · cases hle
        · cases hle
      omega
    refine ⟨(e.1 + oJ, e.2), M.marker' e he, ?_, ?_, ?_⟩
    · intro h
      rcases h with h | h
      · exact h (embIn_shift (y := (e.1, 0)) hlt)
      · exact hne (by simpa [unshiftL] using h)
    · simp only [unshiftL, Nat.add_sub_cancel]; exact hb
    · simp only [hf, shiftL]

end Swap

end SymPlGH.Paper.Section14Record

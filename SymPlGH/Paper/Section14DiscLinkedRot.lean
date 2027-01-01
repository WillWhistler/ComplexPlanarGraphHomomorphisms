module

public import SymPlGH.Paper.Section14DiscAtomShapes
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs

/-!
# The exterior legs of the local tensors of the discs (Section 14.10, Lemma 14.55)

A local tensor of the expansion along the discs is a block `Cat.wrapOcc` (the coupon with a leg on each of its letters).
A marking of the letters of an expression that passes from the source of a reader to its target and misses the
letters of the readers of the variables marks no outgoing leg of a block (a source letter read as its dual or a target
letter read forwards) that is off the colour wires, once the legs there are readers or selections: a reader at a source
is joined to its letter of a variable, and a reader or a selection at a target is that letter itself
(`wrapOcc_exterior_src`, `wrapOcc_exterior_tgt`).

The legs of the discs (`Record.discLeg`) are readers or selections at the outgoing auxiliary legs of every local tensor
whose words are those of `Record.legWords`, and at the map of a rotated form at the sources `o = 0` of its two
inclusions (`discLeg_rotMap_incl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

/-! ## The letters of the readers -/

section Generic

variable {n : ℕ} {S : CouponSignature n}

theorem varLetters_of_read : ∀ (c : CExpr S) (vb o : ℕ) {o' : ℕ} {a : Fin n},
    (o', CExpr.read a) ∈ leavesFrom c o → ∃ v, ((o', 1), v) ∈ varLetters c vb o
  | .comp f g, vb, o, o', a, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨v, hv⟩ := varLetters_of_read f vb o h; exact ⟨v, by simp [varLetters, hv]⟩
      · obtain ⟨v, hv⟩ := varLetters_of_read g (vb + nVars f) (o + leafCount f) h; exact ⟨v, by simp [varLetters, hv]⟩
  | .tensor f g, vb, o, o', a, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨v, hv⟩ := varLetters_of_read f vb o h; exact ⟨v, by simp [varLetters, hv]⟩
      · obtain ⟨v, hv⟩ := varLetters_of_read g (vb + nVars f) (o + leafCount f) h; exact ⟨v, by simp [varLetters, hv]⟩
  | .read b, vb, o, o', a, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨vb, by simp [varLetters]⟩
  | .occ _, _, _, _, _, h => by simp [leavesFrom] at h
  | .select _, _, _, _, _, h => by simp [leavesFrom] at h
  | .identity _, _, _, _, _, h => by simp [leavesFrom] at h
  | .cup _, _, _, _, _, h => by simp [leavesFrom] at h
  | .cap _, _, _, _, _, h => by simp [leavesFrom] at h
  | .table _ _ _, _, _, _, _, h => by simp [leavesFrom] at h

theorem varLetters_of_select1 : ∀ (c : CExpr S) (vb o : ℕ) {o' : ℕ} {a : Fin n},
    (o', CExpr.select [a]) ∈ leavesFrom c o → ∃ v, ((o', 1), v) ∈ varLetters c vb o
  | .comp f g, vb, o, o', a, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨v, hv⟩ := varLetters_of_select1 f vb o h; exact ⟨v, by simp [varLetters, hv]⟩
      · obtain ⟨v, hv⟩ := varLetters_of_select1 g (vb + nVars f) (o + leafCount f) h
        exact ⟨v, by simp [varLetters, hv]⟩
  | .tensor f g, vb, o, o', a, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨v, hv⟩ := varLetters_of_select1 f vb o h; exact ⟨v, by simp [varLetters, hv]⟩
      · obtain ⟨v, hv⟩ := varLetters_of_select1 g (vb + nVars f) (o + leafCount f) h
        exact ⟨v, by simp [varLetters, hv]⟩
  | .select ls, vb, o, o', a, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.select.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨vb, by simp [varLetters]⟩
  | .read _, _, _, _, _, h => by simp [leavesFrom] at h
  | .occ _, _, _, _, _, h => by simp [leavesFrom] at h
  | .identity _, _, _, _, _, h => by simp [leavesFrom] at h
  | .cup _, _, _, _, _, h => by simp [leavesFrom] at h
  | .cap _, _, _, _, _, h => by simp [leavesFrom] at h
  | .table _ _ _, _, _, _, _, h => by simp [leavesFrom] at h

theorem cexpr_leafCount_pos : ∀ c : CExpr S, 0 < leafCount c
  | .comp f g => by have := cexpr_leafCount_pos f; simp only [leafCount]; omega
  | .tensor f g => by have := cexpr_leafCount_pos f; simp only [leafCount]; omega
  | .read _ | .occ _ | .select _ | .identity _ | .cup _ | .cap _ | .table _ _ _ => by simp [leafCount]

theorem leavesFrom_of_leafCount_one {c : CExpr S} (h : leafCount c = 1) (o : ℕ) : leavesFrom c o = [(o, c)] := by
  cases c with
  | comp f g => have := cexpr_leafCount_pos f; have := cexpr_leafCount_pos g; simp only [leafCount] at h; omega
  | tensor f g => have := cexpr_leafCount_pos f; have := cexpr_leafCount_pos g; simp only [leafCount] at h; omega
  | _ => rfl

end Generic

/-! ## The legs of a block -/

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The letters of the source of the legs of a word, one leaf and one letter per leg. -/
theorem readsAt_src (lg : ℕ → Letter → CExpr P.R.signature) (h1 : ∀ o a, leafCount (lg o a) = 1) :
    ∀ (w : Word), (∀ a ∈ w, ∀ o o', (runSrc (Cat.plusProgram ws) (lg o a) o').length = 1) → ∀ (off o p : ℕ)
      {y : (ℕ × ℕ) × Bool}, (runSrc (Cat.plusProgram ws) (Cat.readsAt ws lg off w) o)[p]? = some y →
      ∃ a, w[p]? = some a ∧ (o + p, lg (off + p) a) ∈ leavesFrom (Cat.readsAt ws lg off w) o ∧
        y ∈ runSrc (Cat.plusProgram ws) (lg (off + p) a) (o + p)
  | [], _, off, o, p, y, h => by
      simp [PlusCatalogue.readsAt, runSrc, portWordAt, PlusCatalogue.word_emptyAddr, lettersAt] at h
  | a :: w, hw, off, o, p, y, h => by
      have hl := hw a (by simp) off o
      have hlf := h1 off a
      simp only [PlusCatalogue.readsAt, runSrc] at h
      rcases p with _ | p
      · rw [List.getElem?_append_left (by omega)] at h
        have hm := List.mem_of_getElem? h
        refine ⟨a, rfl, ?_, by simpa using hm⟩
        simp [PlusCatalogue.readsAt, leavesFrom, leavesFrom_of_leafCount_one hlf]
      · rw [List.getElem?_append_right (by omega), hl, hlf] at h
        obtain ⟨b, hb, hm, hy⟩ := readsAt_src lg h1 w (fun b hb => hw b (by simp [hb])) (off + 1) (o + 1) p
          (by simpa using h)
        refine ⟨b, by simpa using hb, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1 p] using hy⟩
        simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append, hlf]
        right; simpa [Nat.add_assoc, Nat.add_comm 1 p] using hm

/-- The letters of the target of the legs of a word, one leaf and one letter per leg. -/
theorem readsAt_tgt (lg : ℕ → Letter → CExpr P.R.signature) (h1 : ∀ o a, leafCount (lg o a) = 1) :
    ∀ (w : Word), (∀ a ∈ w, ∀ o o', (runTgt (Cat.plusProgram ws) (lg o a) o').length = 1) → ∀ (off o p : ℕ)
      {y : (ℕ × ℕ) × Bool}, (runTgt (Cat.plusProgram ws) (Cat.readsAt ws lg off w) o)[p]? = some y →
      ∃ a, w[p]? = some a ∧ (o + p, lg (off + p) a) ∈ leavesFrom (Cat.readsAt ws lg off w) o ∧
        y ∈ runTgt (Cat.plusProgram ws) (lg (off + p) a) (o + p)
  | [], _, off, o, p, y, h => by
      simp [PlusCatalogue.readsAt, runTgt, portWordAt, PlusCatalogue.word_emptyAddr, lettersAt] at h
  | a :: w, hw, off, o, p, y, h => by
      have hl := hw a (by simp) off o
      have hlf := h1 off a
      simp only [PlusCatalogue.readsAt, runTgt] at h
      rcases p with _ | p
      · rw [List.getElem?_append_left (by omega)] at h
        have hm := List.mem_of_getElem? h
        refine ⟨a, rfl, ?_, by simpa using hm⟩
        simp [PlusCatalogue.readsAt, leavesFrom, leavesFrom_of_leafCount_one hlf]
      · rw [List.getElem?_append_right (by omega), hl, hlf] at h
        obtain ⟨b, hb, hm, hy⟩ := readsAt_tgt lg h1 w (fun b hb => hw b (by simp [hb])) (off + 1) (o + 1) p
          (by simpa using h)
        refine ⟨b, by simpa using hb, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1 p] using hy⟩
        simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append, hlf]
        right; simpa [Nat.add_assoc, Nat.add_comm 1 p] using hm

/-! ## A marking misses the outgoing legs of a block -/

section Block

variable (root : CExpr P.R.signature) (M : ℕ × ℕ → Prop)
  (hM : ∀ o' a, (o', CExpr.read a) ∈ leavesFrom root 0 → M (o', 0) → M (o', 1))
  (hvar : ∀ y v, (y, v) ∈ varLetters root 0 0 → ¬ M y)
  (lg : ℕ → Letter → CExpr P.R.signature) (h1 : ∀ o a, leafCount (lg o a) = 1)
  (k : Fin P.R.signature.coupons) (u v : Word) (o : ℕ)
  (hsub : ∀ e ∈ leavesFrom (Cat.wrapOcc ws lg k u v) o, e ∈ leavesFrom root 0)

include hM hvar h1 hsub in
/-- **No outgoing source leg of a block off the colour wires is marked**, when the outgoing source legs off the colour
wires are readers and the marking passes from the source of a reader to its target. -/
theorem wrapOcc_exterior_src (hlen : ∀ a ∈ u, ∀ o o', (runSrc (Cat.plusProgram ws) (lg o a) o').length = 1)
    (hst : ∀ p a, u[p]? = some a → a.2 = true → Cat.isColour a = false → lg p a = .read (P.X.letterOf a))
    {p : ℕ} {a : Letter} {y : (ℕ × ℕ) × Bool} (ha : u[p]? = some a)
    (hy : (runSrc (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) o)[p]? = some y) (hm : M y.1) :
    a.2 = false ∨ Cat.isColour a = true := by
  obtain ⟨b, hb, hleaf, hyb⟩ := readsAt_src Cat ws lg h1 u hlen 0 o p (by simpa [PlusCatalogue.wrapOcc, runSrc] using hy)
  rw [ha] at hb; cases hb
  by_contra hc
  simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at hc
  have hr := hst p a ha hc.1 hc.2
  rw [Nat.zero_add, hr] at hleaf hyb
  simp [runSrc, lettersAt] at hyb
  have hl : (o + p, CExpr.read (P.X.letterOf a)) ∈ leavesFrom root 0 :=
    hsub _ (by simp [PlusCatalogue.wrapOcc, leavesFrom, hleaf])
  obtain ⟨w, hw⟩ := varLetters_of_read root 0 0 hl
  exact hvar _ _ hw (hM _ _ hl (by simpa [hyb] using hm))

include hvar h1 hsub in
/-- **No outgoing target leg of a block off the colour wires is marked**, when the outgoing target legs off the colour
wires are readers or selections. -/
theorem wrapOcc_exterior_tgt (hlen : ∀ a ∈ v, ∀ o o', (runTgt (Cat.plusProgram ws) (lg o a) o').length = 1)
    (hst : ∀ p a, v[p]? = some a → a.2 = false → Cat.isColour a = false →
      lg (u.length + p) a = .read (P.X.letterOf a) ∨ lg (u.length + p) a = .select [P.X.letterOf a])
    {p : ℕ} {a : Letter} {y : (ℕ × ℕ) × Bool} (ha : v[p]? = some a)
    (hy : (runTgt (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) o)[p]? = some y) (hm : M y.1) :
    a.2 = true ∨ Cat.isColour a = true := by
  obtain ⟨b, hb, hleaf, hyb⟩ := readsAt_tgt Cat ws lg h1 v hlen u.length _ p
    (by simpa [PlusCatalogue.wrapOcc, runTgt] using hy)
  rw [ha] at hb; cases hb
  by_contra hc
  simp only [not_or, Bool.not_eq_true] at hc
  have hin : ∀ e, e ∈ leavesFrom (Cat.readsAt ws lg u.length v)
      (o + leafCount (Cat.readsAt ws lg 0 u) + leafCount (CExpr.occ (S := P.R.signature) k)) →
      e ∈ leavesFrom root 0 := fun e h =>
    hsub _ (by simp only [PlusCatalogue.wrapOcc, leavesFrom, List.mem_append, Nat.add_assoc] at h ⊢; exact Or.inr (Or.inr h))
  rcases hst p a ha hc.1 hc.2 with hr | hr
  · rw [hr] at hleaf hyb
    simp [runTgt] at hyb
    obtain ⟨w, hw⟩ := varLetters_of_read root 0 0 (hin _ hleaf)
    exact hvar _ _ hw (by simpa [hyb] using hm)
  · rw [hr] at hleaf hyb
    simp [runTgt] at hyb
    obtain ⟨w, hw⟩ := varLetters_of_select1 root 0 0 (hin _ hleaf)
    exact hvar _ _ hw (by simpa [hyb] using hm)

end Block

/-! ## The legs of the discs at the outgoing auxiliary legs -/

theorem isColour_colourLetter (s c : Bool) : Cat.isColour (Cat.colourLetter s c) = true := by
  cases s <;> cases c <;> simp [PlusCatalogue.isColour, PlusCatalogue.colourLetter]

/-- A block on colour letters only has its outgoing legs off the colour wires read. -/
theorem legStarts_of_colour (lg : ℕ → Letter → CExpr P.R.signature) {u v : Word}
    (hu : ∀ a ∈ u, Cat.isColour a = true) (hv : ∀ a ∈ v, Cat.isColour a = true) : LegStarts Cat lg u v :=
  ⟨fun _ a ha _ hc => absurd (hu a (List.mem_of_getElem? ha)) (by simp [hc]),
    fun _ a ha _ hc => absurd (hv a (List.mem_of_getElem? ha)) (by simp [hc]),
    fun _ a ha _ hc => absurd (hu a (List.mem_of_getElem? ha)) (by simp [hc]),
    fun _ a ha _ hc => absurd (hv a (List.mem_of_getElem? ha)) (by simp [hc])⟩

theorem stdLegS_leafCount (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    leafCount (Cat.stdLegS ws sel starts i j o a) = 1 := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg; split_ifs <;> rfl

theorem runSrc_stdLegS_length (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) {a : Letter} (ha : a ∈ Cat.letters)
    (o' : ℕ) : (runSrc (Cat.plusProgram ws) (Cat.stdLegS ws sel starts i j o a) o').length = 1 := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> simp [runSrc, lettersAt, portWordAt, Cat.word_leafAddr ws a ha]

theorem runTgt_stdLegS_length (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) {a : Letter} (ha : a ∈ Cat.letters)
    (o' : ℕ) : (runTgt (Cat.plusProgram ws) (Cat.stdLegS ws sel starts i j o a) o').length = 1 := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> simp [runTgt, lettersAt, portWordAt, Cat.word_leafAddr ws a ha]

variable (K : RecordKit)

theorem exprs_getD_of_get {r : Record} {i : ℕ} {e : ENode} (he : r.exprs[i]? = some e) :
    r.exprs.getD i (.cup 0) = e := by
  rw [List.getD_eq_getElem?_getD, he]; rfl

/-- Where the words of a local tensor are given, the starts of the discs are those of the runs. -/
theorem discStarts_of_legWords {r : Record} {i j : ℕ} {uv : Word × Word} (h : Record.legWords Cat K r i j = some uv)
    (o : ℕ) : Record.discStarts Cat K r i j o = Record.runStarts Cat K r i j o := by
  unfold Record.discStarts
  split
  · rename_i heq
    unfold Record.legWords at h; rw [heq] at h; exact absurd h (by simp)
  · rfl

/-- **The legs of the discs at a local tensor with its words**: readers at the outgoing auxiliary sources, readers or
selections at the outgoing auxiliary targets. -/
theorem legStarts_of_legWords {r : Record} {i j : ℕ} {u v : Word} (h : Record.legWords Cat K r i j = some (u, v)) :
    LegStarts Cat (Record.discLeg Cat K r i j) u v := by
  constructor
  · intro p a ha h2 hc
    have hp : p < u.length := (List.getElem?_eq_some_iff.mp ha).1
    have hget : (u ++ v).getD p (0, false) = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp, ha]; rfl
    have hpa : u[p] = a := (List.getElem?_eq_some_iff.mp ha).2
    have hs : Record.runStarts Cat K r i j p = true := by
      simp [Record.runStarts, Record.legLeaving, Record.legAux, Record.legLetter, h, hp, hpa, h2,
        List.getElem?_append_left hp, ha, hc]
    have hf : Record.fwdOut Cat K r i j p = false := by
      simp [Record.fwdOut, h, fwdOutLeg, Nat.not_le.mpr hp]
    simp [Record.discLeg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, hf, discStarts_of_legWords Cat K h, hs]
  · intro p a ha h2 hc
    have hp : p < v.length := (List.getElem?_eq_some_iff.mp ha).1
    have hget : (u ++ v).getD (u.length + p) (0, false) = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [ha]
    have hg2 : (u ++ v)[u.length + p]? = some a := by rw [List.getElem?_append_right (by omega)]; simpa using ha
    by_cases hf : Record.fwdOut Cat K r i j (u.length + p) = true
    · right; simp [Record.discLeg, PlusCatalogue.stdLegS, hf]
    · left
      have hs : Record.runStarts Cat K r i j (u.length + p) = true := by
        simp [Record.runStarts, Record.legLeaving, Record.legAux, Record.legLetter, h, hget, h2, hg2, hc]
      simp [Record.discLeg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, hf, discStarts_of_legWords Cat K h, hs]
  · intro p a ha h2 _
    have hp : p < u.length := (List.getElem?_eq_some_iff.mp ha).1
    have hf : Record.fwdOut Cat K r i j p = false := by
      simp [Record.fwdOut, h, fwdOutLeg, Nat.not_le.mpr hp]
    have hs : Record.runStarts Cat K r i j p = false := by
      have hget : (u ++ v).getD p (0, false) = a := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp, ha]; rfl
      simp only [Record.runStarts, Record.legLeaving, h, hp, hget, h2]; simp
    exact ⟨(Cat.leafAddr r.program a, false), by simp [Record.discLeg, PlusCatalogue.stdLegS,
      PlusCatalogue.stdLeg, hf, discStarts_of_legWords Cat K h, hs]⟩
  · intro p a ha h2 _
    have hget : (u ++ v).getD (u.length + p) (0, false) = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [ha]
    have hf : Record.fwdOut Cat K r i j (u.length + p) = false := by
      simp only [Record.fwdOut, h, fwdOutLeg, hget, h2]; simp
    have hs : Record.runStarts Cat K r i j (u.length + p) = false := by
      simp only [Record.runStarts, Record.legLeaving, h, hget, h2]; simp
    exact ⟨(Cat.leafAddr r.program a, false), by simp [Record.discLeg, PlusCatalogue.stdLegS,
      PlusCatalogue.stdLeg, hf, discStarts_of_legWords Cat K h, hs]⟩

/-! ## The map of a rotated form -/

/-- No output of the map of a rotated form is selected. -/
theorem fwdOut_rotMap {r : Record} {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) (jj o : ℕ) :
    Record.fwdOut Cat K r i jj o = false := by
  unfold Record.fwdOut Record.fwdNode; rw [exprs_getD_of_get he]; simp

theorem discStarts_rotMap {r : Record} {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) (jj o : ℕ) :
    Record.discStarts Cat K r i jj o = decide (jj < 2 ∧ o = 0) := by
  simp only [Record.discStarts, exprs_getD_of_get he]

/-- **The sources of the inclusions of a rotated form are read.** -/
theorem discLeg_rotMap_incl {r : Record} {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k))
    {jj : ℕ} (hj : jj < 2) (a : Letter) :
    Record.discLeg Cat K r i jj 0 a = .read (P.X.letterOf a) := by
  simp [Record.discLeg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, fwdOut_rotMap Cat K he,
    discStarts_rotMap Cat K he, hj]

/-- **Every other leg of a rotated form is the identity of its letter.** -/
theorem discLeg_rotMap_other {r : Record} {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k))
    {jj o : ℕ} (h : ¬ (jj < 2 ∧ o = 0)) (a : Letter) :
    Record.discLeg Cat K r i jj o a = .identity (Cat.leafAddr r.program a, false) := by
  simp only [Record.discLeg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg, fwdOut_rotMap Cat K he,
    discStarts_rotMap Cat K he, decide_eq_true_eq, h, if_false]
  rfl

/-- **The inclusion of a side of a rotated form** (the local tensor `(i, 0)` or `(i, 1)`, from a wire `[N^∨]` to
`A^∨ A`): its source is read, its targets are colour letters. -/
theorem legStarts_rotMap_incl {r : Record} {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k))
    {jj : ℕ} (hj : jj < 2) {M : ℕ} (s : Bool) :
    LegStarts Cat (Record.discLeg Cat K r i jj) [(M, true)] (colourPair Cat s) := by
  refine ⟨fun p b hb _ _ => ?_, fun p b hb _ hc => ?_, ?_, ?_⟩
  · rcases p with _ | p
    · simp at hb; subst hb; exact discLeg_rotMap_incl Cat K he hj _
    · simp at hb
  · have := isColour_colourLetter Cat
    rcases p with _ | _ | p <;> simp [colourPair] at hb <;> subst hb <;> simp [this] at hc
  · intro p b hb h₂ _
    rcases p with _ | p <;> simp at hb; subst b; cases h₂
  · intro p b hb _ hc
    have := isColour_colourLetter Cat
    rcases p with _ | _ | p <;> simp [colourPair] at hb <;> subst hb <;> simp [this] at hc

/-- **The adjoint of the inclusion of a side of a rotated form** (from `A^∨ A` to a wire `[M^∨]`): its sources are
colour letters and its target is read as its dual, so that it has no outgoing leg off the colour wires. -/
theorem legStarts_rotMap_adj {r : Record} {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k))
    {jj M : ℕ} (s : Bool) :
    LegStarts Cat (Record.discLeg Cat K r i jj) (colourPair Cat s) [(M, true)] := by
  refine ⟨fun p b hb _ hc => ?_, fun p b hb h2 _ => ?_, ?_, ?_⟩
  · have := isColour_colourLetter Cat
    rcases p with _ | _ | p <;> simp [colourPair] at hb <;> subst hb <;> simp [this] at hc
  · rcases p with _ | p <;> simp at hb; subst hb; simp at h2
  · intro p b hb _ hc
    have := isColour_colourLetter Cat
    rcases p with _ | _ | p <;> simp [colourPair] at hb <;> subst hb <;> simp [this] at hc
  · intro p b _ _ _
    exact ⟨_, discLeg_rotMap_other Cat K he (by simp [colourPair]) b⟩

/-! ## Expressions built from blocks with their starts -/

theorem LegForm.leafCount {lg : ℕ → Letter → CExpr P.R.signature} (h : LegForm Cat ws lg) (o : ℕ) (a : Letter) :
    leafCount (lg o a) = 1 := by
  rcases h o a with h | h | h <;> rw [h] <;> rfl

theorem LegForm.src_length {lg : ℕ → Letter → CExpr P.R.signature} (h : LegForm Cat ws lg) {a : Letter}
    (ha : a ∈ Cat.letters) (o o' : ℕ) : (runSrc (Cat.plusProgram ws) (lg o a) o').length = 1 := by
  rcases h o a with h | h | h <;> rw [h] <;> simp [runSrc, lettersAt, portWordAt, Cat.word_leafAddr ws a ha]

theorem LegForm.tgt_length {lg : ℕ → Letter → CExpr P.R.signature} (h : LegForm Cat ws lg) {a : Letter}
    (ha : a ∈ Cat.letters) (o o' : ℕ) : (runTgt (Cat.plusProgram ws) (lg o a) o').length = 1 := by
  rcases h o a with h | h | h <;> rw [h] <;> simp [runTgt, lettersAt, portWordAt, Cat.word_leafAddr ws a ha]

theorem legForm_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j : ℕ) :
    LegForm Cat ws (Cat.stdLegS ws sel starts i j) := fun o a => by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> simp

theorem startBlocks_idPorts : ∀ ps : List (ℕ × Bool), StartBlocks Cat ws (Cat.idPorts ws ps)
  | [] => .identity _
  | [_] => .identity _
  | _ :: _ :: ps => .tensor (.identity _) (startBlocks_idPorts (_ :: ps))

theorem startBlocks_cupPorts : ∀ ps : List (ℕ × Bool), StartBlocks Cat ws (Cat.cupPorts ws ps)
  | [] => .identity _
  | [_] => .cup _
  | _ :: _ :: ps => .comp (.cup _) (.tensor (.identity _) (.tensor (startBlocks_cupPorts (_ :: ps)) (.identity _)))

theorem startBlocks_capPorts : ∀ ps : List (ℕ × Bool), StartBlocks Cat ws (Cat.capPorts ws ps)
  | [] => .identity _
  | [_] => .cap _
  | _ :: _ :: ps => .comp (.tensor (startBlocks_idPorts Cat ws _) (.tensor (.cap _) (startBlocks_idPorts Cat ws _)))
      (startBlocks_capPorts (_ :: ps))

theorem startBlocks_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, q.1 < Cat.n1 ws) →
    StartBlocks Cat ws (Cat.crossLeftRev ws s c ps)
  | [], _ => .identity _
  | q :: rest, h => .comp (.tensor (startBlocks_idPorts Cat ws _) (.cross _ _ _ (h q (by simp))))
      (.tensor (startBlocks_crossLeftRev s c rest (fun q' hq => h q' (by simp [hq]))) (.identity _))

theorem startBlocks_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) (h : ∀ q ∈ ps, q.1 < Cat.n1 ws) :
    StartBlocks Cat ws (Cat.crossLeft ws s c ps) :=
  startBlocks_crossLeftRev Cat ws s c _ (fun q hq => h q (List.mem_reverse.mp hq))

theorem startBlocks_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, q.1 < Cat.n1 ws) →
    StartBlocks Cat ws (Cat.crossRight ws s c ps)
  | [], _ => .identity _
  | q :: ps, h => .comp (.tensor (.comp (.tensor (.cup _) (.tensor (.identity _) (.identity _)))
        (.comp (.tensor (.identity _) (.tensor (.cross _ _ _ (h q (by simp))) (.identity _)))
          (.tensor (.identity _) (.tensor (.identity _) (.cap _))))) (startBlocks_idPorts Cat ws ps))
      (.tensor (.identity _) (startBlocks_crossRight s c ps (fun q' hq => h q' (by simp [hq]))))

theorem startBlocks_crossDualExpr (s : Bool) (ps : List (ℕ × Bool)) (h : ∀ q ∈ ps, q.1 < Cat.n1 ws) :
    StartBlocks Cat ws (crossDualExpr Cat ws s ps) :=
  .comp (.tensor (.identity _) (.tensor (startBlocks_idPorts Cat ws ps) (.cup _)))
    (.comp (.tensor (.identity _) (.tensor (startBlocks_crossLeft Cat ws s false ps h) (.identity _)))
      (.tensor (.cap _) (.tensor (startBlocks_idPorts Cat ws ps) (.identity _))))

theorem termBlocks_ident (w : Word) : TermBlocks Cat ws (.ident w) := startBlocks_idPorts Cat ws _

theorem termBlocks_cup (X : Word) : TermBlocks Cat ws (.atom ((plusKinds Cat ws).cup X)) := startBlocks_cupPorts Cat ws _

theorem termBlocks_comp {f g : Term Letter (Piece P)} (hf : TermBlocks Cat ws f) (hg : TermBlocks Cat ws g) :
    TermBlocks Cat ws (.comp f g) := StartBlocks.comp hf hg

theorem termBlocks_tensor {f g : Term Letter (Piece P)} (hf : TermBlocks Cat ws f) (hg : TermBlocks Cat ws g) :
    TermBlocks Cat ws (.tensor f g) := StartBlocks.tensor hf hg

theorem termBlocks_atom {a : Piece P} (h : StartBlocks Cat ws a.expr) : TermBlocks Cat ws (.atom a) := h

/-- **The discs of a construction (C1) and its legs**: built from blocks with their starts when its discs are. -/
theorem termBlocks_wrap {p X : Word} {chi : Term Letter (Piece P)} {D : Disc Letter (Piece P)}
    (hc : TermBlocks Cat ws chi) (hD : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) D)) :
    TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (.wrap p X chi D)) := by
  simp only [Disc.term]
  exact termBlocks_comp Cat ws (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _) (termBlocks_cup Cat ws _))
    (termBlocks_comp Cat ws (termBlocks_tensor Cat ws hc (termBlocks_ident Cat ws _))
      (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _) (termBlocks_tensor Cat ws hD (termBlocks_ident Cat ws _))))

theorem termBlocks_pairing {D : Disc Letter (Piece P)} {L Y R : Word} {p : Piece P}
    (hD : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) D)) (hp : StartBlocks Cat ws p.expr) :
    TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (.pairing D L Y R p)) := by
  simp only [Disc.term]
  exact termBlocks_comp Cat ws hD (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _)
    (termBlocks_tensor Cat ws (termBlocks_atom Cat ws hp) (termBlocks_ident Cat ws _)))

/-! ## The detached trees -/

section Detached

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ)

theorem termBlocks_chiTerm (s : Bool) (ps : List (ℕ × Bool)) (h : ∀ q ∈ ps, q.1 < Cat.n1 ws) :
    TermBlocks Cat ws (chiTerm Cat ws s ps) :=
  termBlocks_comp Cat ws (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _)
      (termBlocks_atom Cat ws (startBlocks_crossRight Cat ws s false ps h)))
    (termBlocks_comp Cat ws (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _)
        (termBlocks_tensor Cat ws (termBlocks_atom Cat ws (startBlocks_crossRight Cat ws s false ps h))
          (termBlocks_ident Cat ws _)))
      (termBlocks_tensor Cat ws (termBlocks_atom Cat ws (startBlocks_crossDualExpr Cat ws s ps h))
        (termBlocks_ident Cat ws _)))

theorem flatAddr_lt_n1_of {q : ℕ} (hq : q < ws.length) : Cat.flatAddr ws q < Cat.n1 ws := by
  have := Cat.flatAddr_lt ws q hq
  simp only [PlusCatalogue.n1, PlusCatalogue.n0] at *; omega

theorem termBlocks_crossWraps (s : Bool) : ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)),
    (∀ r ∈ rs, r.1 < ws.length) → TermBlocks Cat ws (Disc.term (plusKinds Cat ws) D) →
      TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (crossWraps Cat ws s rs D))
  | [], D, _, h => h
  | r :: rs, D, hr, h => termBlocks_wrap Cat ws
      (termBlocks_chiTerm Cat ws s _ (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq; exact flatAddr_lt_n1_of Cat ws (hr r (by simp))))
      (termBlocks_crossWraps s rs D (fun r' h' => hr r' (by simp [h'])) h)

/-- **The blocks of the string of a node** are nodes of a program whose nodes refer to earlier nodes. -/
theorem refsCut_lt (hB : Backward ws) : ∀ (f q : ℕ) (b : Bool) (cuts : List ℕ), q < ws.length →
    ∀ r ∈ refsCut Cat ws f q b cuts, r.1 < ws.length
  | 0, q, b, cuts, hq, r, hr => by
      simp only [refsCut, List.mem_singleton] at hr; subst hr; exact hq
  | f + 1, q, b, cuts, hq, r, hr => by
      rw [refsCut] at hr
      by_cases hc : (cuts.any fun c => decide (0 < c ∧ c < (oflat Cat ws q b).length)) = true
      · rw [if_pos hc] at hr
        have hBq := hB q hq
        rw [List.getD_eq_getElem _ _ hq] at hr
        split at hr
        · rename_i x y heq
          rw [heq] at hBq
          cases b
          · rcases List.mem_append.mp hr with hr | hr
            · exact refsCut_lt hB f x false _ (by simp at hBq; omega) r hr
            · exact refsCut_lt hB f y false _ (by simp at hBq; omega) r hr
          · rcases List.mem_append.mp hr with hr | hr
            · exact refsCut_lt hB f y true _ (by simp at hBq; omega) r hr
            · exact refsCut_lt hB f x true _ (by simp at hBq; omega) r hr
        · rename_i x heq
          rw [heq] at hBq
          exact refsCut_lt hB f x (!b) cuts (by simp at hBq; omega) r hr
        · rw [List.mem_singleton.mp hr]; exact hq
      · rw [if_neg hc] at hr
        rw [List.mem_singleton.mp hr]; exact hq

theorem startBlocks_occAt {j : ℕ} {k : Option (Fin P.R.signature.coupons)} {u v : Word} {x : CExpr P.R.signature}
    (h : Cat.occAt ws leg i j k u v = some x) (hk : ∀ k', k = some k' → BlockLegsOK Cat ws (leg i j) u v) :
    StartBlocks Cat ws x := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at h
  obtain ⟨k', rfl, rfl⟩ := h
  exact .block _ _ _ _ (hk k' rfl)

/-- **The listed readout with its absorbed crossings** is built from blocks with their starts, when its readout is. -/
theorem termBlocks_detRead (hB : Backward ws) (s : Bool) (k : ℕ) (j : ℕ)
    (hR : BlockLegsOK Cat ws (leg i j) [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))) :
    ∀ (d p : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      p < ws.length → TermBlocks Cat ws (Disc.term (plusKinds Cat ws) D)
  | 0, p, G, D, hD, hp => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, he, rfl⟩ := hD
      have hb := startBlocks_occAt Cat ws leg i he (fun _ _ => hR)
      simp only [readDisc0, Disc.term, Body.term]
      exact termBlocks_comp Cat ws (termBlocks_atom Cat ws (.comp (.tensor (.identity _)
          (.comp (.tensor hb (.identity _)) (startBlocks_crossLeft Cat ws _ _ _
            (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact flatAddr_lt_n1_of Cat ws hp))))
          (.tensor (.cap _) (.identity _))))
        (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _) (termBlocks_ident Cat ws _))
  | d + 1, p, G, D, hD, hp => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D', hD', rfl⟩ := hD
      obtain ⟨-, hx, hz⟩ := readoutSplit_lt hB hxz
      exact termBlocks_crossWraps Cat ws s _ _ (refsCut_lt Cat ws hB _ _ _ _ hx)
        (termBlocks_detRead hB s k j hR d xz.2 _ D' hD' hz)

mutual
/-- **The disc of a subtree** is built from blocks with their starts when the local tensors of the subtree are, and its
counter ends where that of the local tensors of the subtree does. -/
theorem termBlocks_detTree (hB : Backward ws) (s : Bool)
    (hdup : ∀ j, BlockLegsOK Cat ws (leg i j) [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (D, j') → t.NodesBelow ws.length →
      (∀ e ∈ (RTree.localWords Cat s t j).1, BlockLegsOK Cat ws (leg i e.1) e.2.1 e.2.2) →
      j' = (RTree.localWords Cat s t j).2 ∧ TermBlocks Cat ws (Disc.term (plusKinds Cat ws) D)
  | .equality cs, j, G, D, j', hD, hb, hT => by
      simp only [detTree] at hD
      simp only [RTree.localWords] at hT ⊢
      exact termBlocks_detForest hB s hdup cs j G D j' hD hb hT
  | .crossing _ p inv c, j, G, D, j', hD, hb, hT => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨dc, hdc, hdd⟩ := hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdd
      obtain ⟨hp, hbc⟩ := hb
      simp only [RTree.localWords] at hT ⊢
      obtain ⟨h1, h2⟩ := termBlocks_detTree hB s hdup c j _ dc.1 dc.2 hdc hbc hT
      exact ⟨h1, termBlocks_crossWraps Cat ws s _ _ (refsCut_lt Cat ws hB _ _ _ _ hp) h2⟩
  | .readout _ k p d, j, G, D, j', hD, hb, hT => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, rfl⟩ := hD
      simp only [RTree.localWords, List.mem_singleton, forall_eq] at hT ⊢
      exact ⟨trivial, termBlocks_detRead Cat ws leg i hB s k j hT d p G D' hD' hb⟩
  | .corner _, j, G, D, j', hD, _, _ => by simp [detTree] at hD

theorem termBlocks_detForest (hB : Backward ws) (s : Bool)
    (hdup : ∀ j, BlockLegsOK Cat ws (leg i j) [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (D, j') → cs.NodesBelow ws.length →
      (∀ e ∈ (RForest.localWords Cat s cs j).1, BlockLegsOK Cat ws (leg i e.1) e.2.1 e.2.2) →
      j' = (RForest.localWords Cat s cs j).2 ∧ TermBlocks Cat ws (Disc.term (plusKinds Cat ws) D)
  | .nil, j, G, D, j', hD, _, _ => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD, hb, hT => by
      simp only [detForest] at hD
      simp only [RForest.localWords] at hT ⊢
      exact termBlocks_detTree hB s hdup t j G D j' hD hb.1 hT
  | .cons t (.cons t' rest), j, G, D, j', hD, hb, hT => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, hdp, tj, htj, rj, hrj, hDD⟩ := hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hDD
      simp only [RForest.localWords, List.mem_cons, List.mem_append, forall_eq_or_imp] at hT ⊢
      obtain ⟨ht1, ht2⟩ := termBlocks_detTree hB s hdup t (j + 1) _ tj.1 tj.2 htj hb.1 (fun e he => hT.2 e (Or.inl he))
      obtain ⟨hr1, hr2⟩ := termBlocks_detForest hB s hdup (.cons t' rest) tj.2 G rj.1 rj.2 hrj hb.2
        (fun e he => hT.2 e (Or.inr (by rw [← ht1]; exact he)))
      refine ⟨by rw [hr1, ht1], ?_⟩
      have hb := startBlocks_occAt Cat ws leg i hdp (fun _ _ => hdup j)
      simp only [eqDisc, Disc.term, Body.term]
      exact termBlocks_comp Cat ws (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _)
          (termBlocks_tensor Cat ws (termBlocks_atom Cat ws (.comp hb (.tensor (.identity _)
            (.tensor (.cup _) (.identity _))))) (termBlocks_ident Cat ws _)))
        (termBlocks_tensor Cat ws hr2 (termBlocks_tensor Cat ws ht2 (termBlocks_ident Cat ws _)))
end

/-- **The disc of a detached tree is built from blocks with their starts**: the inclusion of the wire, the two equality
tensors of the top and the local tensors of the tree. -/
theorem termBlocks_detachedDisc (hB : Backward ws) {m : Letter} {t : RTree} {G : List ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : detachedDisc Cat ws leg i m t G = some Δ) (hb : t.NodesBelow ws.length)
    (hincl : BlockLegsOK Cat ws (leg i 0) (Cat.wl m) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
    (hone : BlockLegsOK Cat ws (leg i 1) [] [Cat.colourLetter (Cat.side m) false])
    (htwo : ∀ j, BlockLegsOK Cat ws (leg i j) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [])
    (hdup : ∀ j, BlockLegsOK Cat ws (leg i j) [Cat.colourLetter (Cat.side m) false]
      [Cat.colourLetter (Cat.side m) false, Cat.colourLetter (Cat.side m) false])
    (hT : ∀ e ∈ (RTree.localWords Cat (Cat.side m) t 2).1, BlockLegsOK Cat ws (leg i e.1) e.2.1 e.2.2) :
    TermBlocks Cat ws (Disc.term (plusKinds Cat ws) Δ) := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, hi, one, ho, dt, hdt, two, htw, rfl⟩ := hΔ
  have bi := startBlocks_occAt Cat ws leg i hi (fun _ _ => hincl)
  have bo := startBlocks_occAt Cat ws leg i ho (fun _ _ => hone)
  have bt := startBlocks_occAt Cat ws leg i htw (fun _ _ => htwo dt.2)
  obtain ⟨-, hd⟩ := termBlocks_detTree Cat ws leg i hB _ hdup t 2 G dt.1 dt.2 hdt hb hT
  simp only [Disc.term, Body.term]
  exact termBlocks_comp Cat ws (termBlocks_atom Cat ws (.comp bi (.comp (.tensor (.identity _) (.tensor bo (.identity _)))
      (.tensor (.comp (.tensor (.identity _) (.cup _)) (.tensor bt (.identity _))) (.tensor (.identity _) (.identity _))))))
    (termBlocks_tensor Cat ws hd (termBlocks_ident Cat ws _))

end Detached

/-! ## The map of a rotated form -/

section Rot

/-- The parts of a side of a rotation are built from blocks with their starts. -/
def SideBlocks : Option (RotSide P) → Prop
  | none => True
  | some sp => StartBlocks Cat ws sp.incl.expr ∧ StartBlocks Cat ws sp.adj.expr

theorem termBlocks_sideChi {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws) :
    ∀ o : Option (RotSide P), TermBlocks Cat ws (sideChi Cat ws q o)
  | none => termBlocks_ident Cat ws _
  | some sp =>
      have h : ∀ q' ∈ [q], q'.1 < Cat.n1 ws := fun q' h' => by simp only [List.mem_singleton] at h'; subst h'; exact hq
      termBlocks_comp Cat ws (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _)
        (termBlocks_atom Cat ws (startBlocks_crossRight Cat ws _ _ _ h)))
      (termBlocks_tensor Cat ws (termBlocks_atom Cat ws (startBlocks_crossDualExpr Cat ws _ _ h)) (termBlocks_ident Cat ws _))

theorem termBlocks_rotWraps (oR oL : Option (RotSide P)) : ∀ (D : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)),
    (∀ q ∈ D, q.1 < Cat.n1 ws) → TermBlocks Cat ws (Disc.term (plusKinds Cat ws) Δ) →
      TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (rotWraps Cat ws oR oL D Δ))
  | [], Δ, _, h => h
  | q :: D, Δ, hD, h => termBlocks_wrap Cat ws
      (termBlocks_comp Cat ws (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _)
          (termBlocks_sideChi Cat ws (hD q (by simp)) oL))
        (termBlocks_tensor Cat ws (termBlocks_sideChi Cat ws (hD q (by simp)) oR) (termBlocks_ident Cat ws _)))
      (termBlocks_rotWraps oR oL D Δ (fun q' h' => hD q' (by simp [h'])) h)

/-- **The disc of the map of a rotated form is built from blocks with their starts**, when the disc of the map of the
form and the inclusions and adjoints of its sides are. -/
theorem termBlocks_rotDisc {oR oL : Option (RotSide P)} (hR : SideBlocks Cat ws oR) (hL : SideBlocks Cat ws oL)
    (c₁ c₂ : List Item) (hc : ∀ q ∈ rotPorts Cat ws c₁, q.1 < Cat.n1 ws) {dJ : Disc Letter (Piece P)} (hJ : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) dJ)) :
    TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (rotDisc Cat ws oR oL c₁ c₂ dJ)) := by
  have hloc : ∀ (p : Word) (l : Term Letter (Piece P)) (D : Disc Letter (Piece P)), TermBlocks Cat ws l →
      TermBlocks Cat ws (Disc.term (plusKinds Cat ws) D) →
      TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (.local p (some l) (.disc D .nil))) := fun p l D hl hD => by
    simp only [Disc.term, Body.term]
    exact termBlocks_comp Cat ws hl (termBlocks_tensor Cat ws hD (termBlocks_ident Cat ws _))
  have hadjR : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (adjR Cat oR oL dJ)) := by
    cases oR with
    | none => exact hJ
    | some sp => exact hloc _ _ _ (termBlocks_tensor Cat ws (termBlocks_atom Cat ws hR.2) (termBlocks_ident Cat ws _)) hJ
  have hadjL : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ))) := by
    cases oL with
    | none => exact hadjR
    | some sp =>
        exact hloc _ _ _ (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _) (termBlocks_atom Cat ws hL.2)) hadjR
  have hw := termBlocks_rotWraps Cat ws oR oL (rotPorts Cat ws c₁) _ hc hadjL
  have hinclL : TermBlocks Cat ws (Disc.term (plusKinds Cat ws)
      (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ))))) := by
    cases oL with
    | none => exact hw
    | some sp => exact hloc _ _ _ (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _) (termBlocks_atom Cat ws hL.1)) hw
  have hinclR : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (inclR oR oL
      (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ)))))) := by
    cases oR with
    | none => exact hinclL
    | some sp =>
        exact hloc _ _ _ (termBlocks_tensor Cat ws (termBlocks_atom Cat ws hR.1) (termBlocks_ident Cat ws _)) hinclL
  exact termBlocks_pairing Cat ws hinclR (startBlocks_capPorts Cat ws _)

end Rot

/-! ## The nodes of the expressions with the legs of the discs -/

section Nodes

theorem nodeBlocks_discParts {Δ : Disc Letter (Piece P)} (h : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) Δ)) :
    NodeBlocks Cat ws (discParts Δ) := by
  refine ⟨fun Δ' h' => ?_, fun b h' => ?_, fun t h' => ?_⟩
  · simp only [discParts, Option.some.injEq] at h'; subst h'; exact h
  · simp only [discParts, Option.some.injEq] at h'; subst h'
    exact termBlocks_tensor Cat ws h (termBlocks_ident Cat ws _)
  · simp [discParts] at h'

theorem nodeBlocks_none : NodeBlocks Cat ws (⟨none, none, none⟩ : NodeParts P) := by
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp at h

theorem colourLetter_in_letters (s c : Bool) : Cat.colourLetter s c ∈ Cat.letters := by
  cases c
  · simpa [PlusCatalogue.colourLetter] using (Cat.colour_mem s).1
  · simpa [PlusCatalogue.colourLetter] using (Cat.colour_mem s).2

variable (K : RecordKit) (r : Record)

/-- The legs of the discs at a block on listed letters with its starts. -/
theorem legsOK_discLeg {i j : ℕ} {u v : Word} (hS : LegStarts Cat (Record.discLeg Cat K r i j) u v)
    (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters) :
    BlockLegsOK Cat r.program (Record.discLeg Cat K r i j) u v :=
  ⟨hS, legForm_stdLegS Cat r.program _ _ i j, hu, hv⟩

theorem legsOK_discLeg_colour {i j : ℕ} {u v : Word} (hu : ∀ a ∈ u, ∃ s c, a = Cat.colourLetter s c)
    (hv : ∀ a ∈ v, ∃ s c, a = Cat.colourLetter s c) : BlockLegsOK Cat r.program (Record.discLeg Cat K r i j) u v :=
  legsOK_discLeg Cat K r
    (legStarts_of_colour Cat _ (fun a ha => by obtain ⟨s, c, rfl⟩ := hu a ha; exact isColour_colourLetter Cat s c)
      (fun a ha => by obtain ⟨s, c, rfl⟩ := hv a ha; exact isColour_colourLetter Cat s c))
    (fun a ha => by obtain ⟨s, c, rfl⟩ := hu a ha; exact colourLetter_in_letters Cat s c)
    (fun a ha => by obtain ⟨s, c, rfl⟩ := hv a ha; exact colourLetter_in_letters Cat s c)

mutual
theorem localWords_listed (s : Bool) : ∀ (t : RTree) (j : ℕ), ∀ e ∈ (RTree.localWords Cat s t j).1,
    (∀ a ∈ e.2.1, a ∈ Cat.letters) ∧ ∀ a ∈ e.2.2, a ∈ Cat.letters
  | .equality cs, j => by simp only [RTree.localWords]; exact forest_localWords_listed s cs j
  | .crossing _ _ _ c, j => by simp only [RTree.localWords]; exact localWords_listed s c j
  | .readout _ k _ d, j => by
      simp only [RTree.localWords]
      intro e he
      rw [List.mem_singleton.mp he]
      exact ⟨fun a ha => by rw [List.mem_singleton.mp ha]; exact colourLetter_in_letters Cat s false,
        fun a ha => Cat.wl_listed _ a ha⟩
  | .corner _, j => by simp [RTree.localWords]

theorem forest_localWords_listed (s : Bool) : ∀ (f : RForest) (j : ℕ), ∀ e ∈ (RForest.localWords Cat s f j).1,
    (∀ a ∈ e.2.1, a ∈ Cat.letters) ∧ ∀ a ∈ e.2.2, a ∈ Cat.letters
  | .nil, j => by simp [RForest.localWords]
  | .cons t .nil, j => by simp only [RForest.localWords]; exact localWords_listed s t j
  | .cons t (.cons t' rest), j => by
      simp only [RForest.localWords]
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rw [List.mem_singleton.mp ha]; exact colourLetter_in_letters Cat s false
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
          rcases ha with ha | ha <;> rw [ha] <;> exact colourLetter_in_letters Cat s false
      · rcases List.mem_append.mp he with he | he
        · exact localWords_listed s t _ e he
        · exact forest_localWords_listed s _ _ e he
end

/-- **The parts of a map of a detached tree are built from blocks with their starts**, at the legs of the discs. -/
theorem nodeBlocks_detached (hB : Backward r.program) {i : ℕ} {t : RTree} {w : ℕ}
    (he : r.exprs[i]? = some (.detached t w)) (hb : t.NodesBelow r.program.length)
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) :
    NodeBlocks Cat r.program (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i (.detached t w)) := by
  have hi := exprs_getD_of_get he
  simp only [nodeParts]
  split
  · rename_i m hm
    split
    · rename_i Δ hΔ
      refine nodeBlocks_discParts Cat _ (termBlocks_detachedDisc Cat r.program _ i hB hΔ hb ?_ ?_ ?_ ?_ ?_)
      · have hw : Record.legWords Cat K r i 0 =
            some (Cat.wl m, [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) := by
          unfold Record.legWords; rw [hi]; simp only [hm]; rfl
        exact legsOK_discLeg Cat K r (legStarts_of_legWords Cat K hw) (fun a ha => Cat.wl_listed m a ha)
          (fun a ha => by
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
            rcases ha with ha | ha <;> rw [ha] <;> exact colourLetter_in_letters Cat _ _)
      · exact legsOK_discLeg_colour Cat K r (by simp) (fun a ha => by simp only [List.mem_singleton] at ha; exact ⟨_, _, ha⟩)
      · intro j; exact legsOK_discLeg_colour Cat K r (fun a ha => by simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> exact ⟨_, _, rfl⟩) (by simp)
      · intro j; exact legsOK_discLeg_colour Cat K r (fun a ha => by simp only [List.mem_singleton] at ha; exact ⟨_, _, ha⟩) (fun a ha => by simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> exact ⟨_, _, rfl⟩)
      · intro e hmem
        have hl := localWords_listed Cat _ t 2 e hmem
        exact legsOK_discLeg Cat K r (legStarts_of_legWords Cat K (legWords_of_mem_localWords Cat K r hi hm hmem))
          hl.1 hl.2
    · exact nodeBlocks_none Cat _
  · exact nodeBlocks_none Cat _

/-- The ports wrapped in a rotation by items that are nodes of the program lie in the program of the expansion. -/
theorem rotPorts_lt {c₁ : List Item} (h : c₁.all (itemIsNode r.program) = true) :
    ∀ q ∈ rotPorts Cat r.program c₁, q.1 < Cat.n1 r.program := by
  intro q hq
  rcases hD0 : dualPorts (Cat.ports r.program c₁) with _ | ⟨q0, D0⟩
  · simp only [rotPorts, hD0, List.mem_singleton] at hq; subst hq
    simp only [PlusCatalogue.emptyAddr, PlusCatalogue.n1]; omega
  · simp only [rotPorts, hD0] at hq
    rw [← hD0] at hq
    simp only [dualPorts, List.mem_map, List.mem_reverse] at hq
    obtain ⟨p', hp', rfl⟩ := hq
    exact ports_lt_of_nodes (Cat := Cat) h p' hp'

/-- **The sides of a rotated form are built from blocks with their starts**, at the legs of the discs: the inclusion
`(i, ji)` with `ji < 2` has its source read, the adjoint has no outgoing leg off the colour wires. -/
theorem sideBlocks_of_spec {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) {ji ja : ℕ} (hji : ji < 2)
    {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o) : SideBlocks Cat r.program o := by
  cases o with
  | none => trivial
  | some sp =>
      obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, hb, hx, hy, rfl⟩ := h
      have hcol : ∀ c ∈ colourPair Cat (Cat.side a), c ∈ Cat.letters := fun c hc => by
        simp only [colourPair, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc <;> rw [hc] <;> exact colourLetter_in_letters Cat _ _
      refine ⟨startBlocks_occAt Cat r.program _ i hx (fun _ _ => ?_), startBlocks_occAt Cat r.program _ i hy (fun _ _ => ?_)⟩
      · refine legsOK_discLeg Cat K r ?_ (fun c hc => Cat.wl_listed a c hc) hcol
        rw [ha]; exact legStarts_rotMap_incl Cat K he hji _
      · refine legsOK_discLeg Cat K r ?_ hcol (fun c hc => Cat.wl_listed b c hc)
        rw [hb]; exact legStarts_rotMap_adj Cat K he _

/-- **The parts of the map of a rotated form are built from blocks with their starts**, at the legs of the discs, when
those of the map of the form are. -/
theorem nodeBlocks_rotMap {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P)
    (hJ : ∀ Δ, (env j).disc = some Δ → TermBlocks Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) :
    NodeBlocks Cat r.program
      (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i (.rotMap tR tL j k)) := by
  simp only [nodeParts]
  split
  · rename_i Δ hΔ
    obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, hd, -, -, -, -, -, -, -, -, hn, hsR, hsL, rfl⟩ :=
      rotMapDisc_eq_some Cat r.program _ hΔ
    exact nodeBlocks_discParts Cat _ (termBlocks_rotDisc Cat r.program (sideBlocks_of_spec Cat K r he (by omega) hsR)
      (sideBlocks_of_spec Cat K r he (by omega) hsL) _ _ (rotPorts_lt Cat r hn) (hJ dJ' hd))
  · exact nodeBlocks_none Cat _

theorem flatW_in_letters (w : Word) : ∀ a ∈ Cat.flatW w, a ∈ Cat.letters := fun a ha => by
  simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
  obtain ⟨b, -, hb⟩ := ha
  exact Cat.wl_listed b a hb

theorem nodeBlocks_localParts {lg : ℕ → Letter → CExpr P.R.signature} {kk : Fin P.R.signature.coupons} {U V : Word}
    (h : BlockLegsOK Cat r.program lg U V) :
    NodeBlocks Cat r.program (localParts (Cat.wrapOcc r.program lg kk U V) U V) := by
  have ha : TermBlocks Cat r.program (.atom (localPiece (Cat.wrapOcc r.program lg kk U V) U V)) :=
    termBlocks_atom Cat r.program (.block _ _ _ _ h)
  have hd : TermBlocks Cat r.program (Disc.term (plusKinds Cat r.program)
      (.local U (some (.atom (localPiece (Cat.wrapOcc r.program lg kk U V) U V))) (.leg V .nil))) := by
    simp only [Disc.term, Body.term]
    exact termBlocks_comp Cat _ ha (termBlocks_tensor Cat _ (termBlocks_ident Cat _ _) (termBlocks_ident Cat _ _))
  refine ⟨fun Δ h' => ?_, fun b h' => ?_, fun t h' => ?_⟩
  · simp only [localParts, Option.some.injEq] at h'; subst h'; exact hd
  · simp only [localParts, Option.some.injEq] at h'; subst h'
    exact termBlocks_tensor Cat _ hd (termBlocks_ident Cat _ _)
  · simp only [localParts, Option.some.injEq] at h'; subst h'; exact ha

/-- **The parts of a fixed tensor are built from blocks with their starts**, at the legs of the discs. -/
theorem nodeBlocks_fixed {i t : ℕ} {s g : List ℕ} (he : r.exprs[i]? = some (.fixed t s g))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) :
    NodeBlocks Cat r.program (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i (.fixed t s g)) := by
  simp only [nodeParts]
  split
  · rename_i x hx
    simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hx
    obtain ⟨kk, hk, rfl⟩ := hx
    have hw : Record.legWords Cat K r i 0 =
        some (Cat.flatW (legWord r.program s), Cat.flatW (legWord r.program g)) := by
      unfold Record.legWords; rw [exprs_getD_of_get he]; simp [hk]
    exact nodeBlocks_localParts Cat r (legsOK_discLeg Cat K r (legStarts_of_legWords Cat K hw)
      (flatW_in_letters Cat _) (flatW_in_letters Cat _))
  · exact nodeBlocks_none Cat _

/-- **The parts of a fixed map are built from blocks with their starts**, at the legs of the discs. -/
theorem nodeBlocks_fixedMap {i t : ℕ} {s g : List ℕ} (he : r.exprs[i]? = some (.fixedMap t s g))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) :
    NodeBlocks Cat r.program (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i (.fixedMap t s g)) := by
  simp only [nodeParts]
  split
  · rename_i x hx
    simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hx
    obtain ⟨kk, hk, rfl⟩ := hx
    have hw : Record.legWords Cat K r i 0 =
        some (Cat.flatW (legWord r.program s), Cat.flatW (legWord r.program g)) := by
      unfold Record.legWords; rw [exprs_getD_of_get he]; simp [hk]
    exact nodeBlocks_localParts Cat r (legsOK_discLeg Cat K r (legStarts_of_legWords Cat K hw)
      (flatW_in_letters Cat _) (flatW_in_letters Cat _))
  · exact nodeBlocks_none Cat _

end Nodes

end SymPlGH.Paper.Section14Composite

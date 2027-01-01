module

public import SymPlGH.Paper.Section14RecordPlusRunsR1
public import SymPlGH.Paper.Section14RecordPlusRunsChainFirstExit
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc

/-!
# The runs of two expansions that differ at their legs (Section 14.10, Lemmas 14.40 and 14.47)

Let two expressions agree except at their legs (`LegRel`), a leg being a crossing of a one-letter dualized port with
itself on one side, and a reader, a one-letter selection or an identity of a one-letter port on the other. The letters
correspond, place by place, under the map `legLetterMap Q` that sends the two letters of a leg that is an identity on the
other side (the leaves `Q`) to the one letter of the identity and fixes every other letter (`runSrc_legMap`,
`runTgt_legMap`). So a join of the first expression is a join of the second between the images of its letters, or its
two letters have one image (`runJoins_legMap`), and letters on one run have images on one run (`runLinked_legMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Transfer

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The shapes of the legs**: a crossing of a one-letter dualized port with itself, against a reader, a one-letter
selection or an identity of a one-letter port. -/
def LegShapes (R : CExpr S → CExpr S → Prop) : Prop :=
  ∀ c d, R c d → (∃ l q, c = .table l (q, true) (q, true) ∧ (ws.word q).length = 1) ∧
    ((∃ a, d = .read a) ∨ (∃ a, d = .select [a]) ∨ ∃ w, d = .identity w ∧ (ws.word w.1).length = 1)

open Classical in
/-- **The map of the letters**: the letters of the leaves `Q` to the letter `0` of their leaf, the others fixed. -/
def legLetterMap (Q : ℕ → Prop) (x : ℕ × ℕ) : ℕ × ℕ := if Q x.1 then (x.1, 0) else x

/-- **The leaves `Q` are the legs that are identities on the other side**, among the leaves from `o`. -/
def LegsQ (Q : ℕ → Prop) (c d : CExpr S) (o : ℕ) : Prop :=
  ∀ o' c' d', (o', c') ∈ leavesFrom c o → (o', d') ∈ leavesFrom d o →
    (Q o' ↔ (¬ PlainLeaf c' ∧ ∃ w, d' = .identity w))

theorem LegsQ.left {Q : ℕ → Prop} {f g f' g' : CExpr S} {o : ℕ} (tensor : Bool)
    (h : LegsQ Q (if tensor then .tensor f g else .comp f g) (if tensor then .tensor f' g' else .comp f' g') o) :
    LegsQ Q f f' o := fun o' c' d' hc hd => h o' c' d'
  (by cases tensor <;> simp only [leavesFrom, List.mem_append, Bool.false_eq_true, ↓reduceIte] <;> exact Or.inl hc)
  (by cases tensor <;> simp only [leavesFrom, List.mem_append, Bool.false_eq_true, ↓reduceIte] <;> exact Or.inl hd)

theorem leafCount_legRel {R : CExpr S → CExpr S → Prop} (hR : ∀ c d, R c d → IsLeaf c ∧ IsLeaf d) :
    ∀ {c d : CExpr S}, LegRel R c d → leafCount c = leafCount d
  | _, _, .plain _ => rfl
  | _, _, .leg h => by
      rw [(leavesFrom_leaf (hR _ _ h).1 0).2, (leavesFrom_leaf (hR _ _ h).2 0).2]
  | _, _, .comp hf hg => by simp only [leafCount, leafCount_legRel hR hf, leafCount_legRel hR hg]
  | _, _, .tensor hf hg => by simp only [leafCount, leafCount_legRel hR hf, leafCount_legRel hR hg]

theorem LegsQ.right {R : CExpr S → CExpr S → Prop} (hR : ∀ c d, R c d → IsLeaf c ∧ IsLeaf d) {Q : ℕ → Prop}
    {f g f' g' : CExpr S} {o : ℕ} (tensor : Bool) (hf : LegRel R f f')
    (h : LegsQ Q (if tensor then .tensor f g else .comp f g) (if tensor then .tensor f' g' else .comp f' g') o) :
    LegsQ Q g g' (o + leafCount f) := fun o' c' d' hc hd => h o' c' d'
  (by cases tensor <;> simp only [leavesFrom, List.mem_append, Bool.false_eq_true, ↓reduceIte] <;> exact Or.inr hc)
  (by
    rw [leafCount_legRel hR hf] at hd
    cases tensor <;> simp only [leavesFrom, List.mem_append, Bool.false_eq_true, ↓reduceIte] <;> exact Or.inr hd)

theorem legMap_of_not {Q : ℕ → Prop} {x : ℕ × ℕ} (h : ¬ Q x.1) : legLetterMap Q x = x := by
  unfold legLetterMap; rw [if_neg h]

theorem legMap_of_pos {Q : ℕ → Prop} {x : ℕ × ℕ} (h : Q x.1) : legLetterMap Q x = (x.1, 0) := by
  unfold legLetterMap; rw [if_pos h]

variable {R : CExpr S → CExpr S → Prop} (hS : LegShapes ws R)
include hS

theorem legShapes_leaf {c d : CExpr S} (h : R c d) : IsLeaf c ∧ IsLeaf d := by
  obtain ⟨⟨l, q, rfl, -⟩, hd⟩ := hS c d h
  refine ⟨trivial, ?_⟩
  rcases hd with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨w, rfl, -⟩ <;> trivial

/-- The letters of the two sides of a leg, under the map. -/
theorem leg_letters {Q : ℕ → Prop} {c d : CExpr S} (h : R c d) {o : ℕ}
    (hQ : Q o ↔ ∃ w, d = .identity w) :
    (runSrc ws d o = (runSrc ws c o).map fun p => (legLetterMap Q p.1, p.2)) ∧
      runTgt ws d o = (runTgt ws c o).map fun p => (legLetterMap Q p.1, p.2) := by
  obtain ⟨⟨l, q, rfl, hq⟩, hd⟩ := hS c d h
  have hp : (portWordAt ws (q, true)).length = 1 := by rw [length_portWordAt]; exact hq
  rcases hd with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨w, rfl, hw⟩
  · have hn : ¬ Q o := fun h' => by obtain ⟨w, hw⟩ := hQ.mp h'; cases hw
    simp [runSrc, runTgt, lettersAt, hp, legMap_of_not (x := (o, 0)) hn, legMap_of_not (x := (o, 1)) hn]
  · have hn : ¬ Q o := fun h' => by obtain ⟨w, hw⟩ := hQ.mp h'; cases hw
    simp [runSrc, runTgt, lettersAt, hp, legMap_of_not (x := (o, 0)) hn, legMap_of_not (x := (o, 1)) hn]
  · have hy : Q o := hQ.mpr ⟨w, rfl⟩
    have hw' : (portWordAt ws w).length = 1 := by rw [length_portWordAt]; exact hw
    simp [runSrc, runTgt, lettersAt, hp, hw', legMap_of_pos (x := (o, 0)) hy, legMap_of_pos (x := (o, 1)) hy]

omit hS in
theorem plain_letters_fst {c : CExpr S} (hc : PlainLeaf c) (o : ℕ) :
    (∀ p ∈ runSrc ws c o, p.1.1 = o) ∧ ∀ p ∈ runTgt ws c o, p.1.1 = o := by
  cases c <;> simp_all [PlainLeaf, runSrc, runTgt, lettersAt]

/-- **The letters of the sources and the targets correspond under the map.** -/
theorem sides_legMap {Q : ℕ → Prop} : ∀ {c d : CExpr S}, LegRel R c d → ∀ o, LegsQ Q c d o →
    runSrc ws d o = (runSrc ws c o).map (fun p => (legLetterMap Q p.1, p.2)) ∧
      runTgt ws d o = (runTgt ws c o).map (fun p => (legLetterMap Q p.1, p.2))
  | _, _, .plain (c := c) hc, o, hQ => by
      have hn : ¬ Q o := fun h => ((hQ o c c (by
        rw [(leavesFrom_leaf (by cases c <;> simp_all [PlainLeaf, IsLeaf]) o).1]; simp)
        (by rw [(leavesFrom_leaf (by cases c <;> simp_all [PlainLeaf, IsLeaf]) o).1]; simp)).mp h).1 hc
      obtain ⟨h1, h2⟩ := plain_letters_fst ws hc o
      constructor
      · conv_lhs => rw [← List.map_id (runSrc ws c o)]
        refine List.map_congr_left fun p hp => ?_
        rw [legMap_of_not (by rw [h1 p hp]; exact hn)]; rfl
      · conv_lhs => rw [← List.map_id (runTgt ws c o)]
        refine List.map_congr_left fun p hp => ?_
        rw [legMap_of_not (by rw [h2 p hp]; exact hn)]; rfl
  | _, _, .leg (c := c) (d := d) h, o, hQ => by
      obtain ⟨hc, hd⟩ := legShapes_leaf ws hS h
      have hl := (leavesFrom_leaf hc o).1
      have hl' := (leavesFrom_leaf hd o).1
      have hq := hQ o c d (by rw [hl]; simp) (by rw [hl']; simp)
      have hnp : ¬ PlainLeaf c := by obtain ⟨⟨l, q, rfl, -⟩, -⟩ := hS c d h; simp [PlainLeaf]
      exact leg_letters ws hS h (by rw [hq]; simp [hnp])
  | _, _, .comp (f := f) (g := g) hf hg, o, hQ => by
      have h1 := sides_legMap hf o (LegsQ.left false hQ)
      have h2 := sides_legMap hg _ (LegsQ.right (fun _ _ h => legShapes_leaf ws hS h) false hf hQ)
      have hlc := leafCount_legRel (fun _ _ h => legShapes_leaf ws hS h) hf
      simp only [runSrc, runTgt]
      rw [← hlc]
      exact ⟨h1.1, h2.2⟩
  | _, _, .tensor (f := f) (g := g) hf hg, o, hQ => by
      have h1 := sides_legMap hf o (LegsQ.left true hQ)
      have h2 := sides_legMap hg _ (LegsQ.right (fun _ _ h => legShapes_leaf ws hS h) true hf hQ)
      have hlc := leafCount_legRel (fun _ _ h => legShapes_leaf ws hS h) hf
      simp only [runSrc, runTgt, List.map_append]
      rw [← hlc, h1.1, h1.2, h2.1, h2.2]
      exact ⟨rfl, rfl⟩

/-- **A join of the first expression is a join of the second between the images, or has one image.** -/
theorem runJoins_legMap {Q : ℕ → Prop} : ∀ {c d : CExpr S}, LegRel R c d → ∀ o, LegsQ Q c d o →
    ∀ {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws c o x y φ →
      legLetterMap Q x = legLetterMap Q y ∨ ∃ φ', RunJoins ws d o (legLetterMap Q x) (legLetterMap Q y) φ'
  | _, _, .plain (c := c) hc, o, hQ, x, y, φ, h => by
      have hn : ¬ Q o := fun h' => ((hQ o c c (by
        rw [(leavesFrom_leaf (by cases c <;> simp_all [PlainLeaf, IsLeaf]) o).1]; simp)
        (by rw [(leavesFrom_leaf (by cases c <;> simp_all [PlainLeaf, IsLeaf]) o).1]; simp)).mp h').1 hc
      right
      have hx : x.1 = o ∧ y.1 = o := by
        cases c <;> simp_all [PlainLeaf, RunJoins] <;>
          first | (obtain ⟨j, -, rfl, rfl, -⟩ := h; simp) | skip
      rw [legMap_of_not (by rw [hx.1]; exact hn), legMap_of_not (by rw [hx.2]; exact hn)]
      exact ⟨φ, h⟩
  | _, _, .leg (c := c) (d := d) hcd, o, hQ, x, y, φ, h => by
      obtain ⟨hc, hd⟩ := legShapes_leaf ws hS hcd
      have hq := hQ o c d (by rw [(leavesFrom_leaf hc o).1]; simp) (by rw [(leavesFrom_leaf hd o).1]; simp)
      obtain ⟨⟨l, q, rfl, hqq⟩, hd'⟩ := hS _ d hcd
      have hp : (portWordAt ws (q, true)).length = 1 := by rw [length_portWordAt]; exact hqq
      simp only [RunJoins, hp, Nat.lt_one_iff] at h
      obtain ⟨j, rfl, rfl, rfl, rfl⟩ := h
      simp only [tableCont, ↓reduceIte, Nat.add_zero] at *
      rcases hd' with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨w, rfl, -⟩
      · have hn : ¬ Q o := fun h' => by obtain ⟨-, w, hw⟩ := hq.mp h'; cases hw
        right
        rw [legMap_of_not hn, legMap_of_not hn]
        exact ⟨false, rfl, rfl, rfl⟩
      · have hn : ¬ Q o := fun h' => by obtain ⟨-, w, hw⟩ := hq.mp h'; cases hw
        right
        rw [legMap_of_not hn, legMap_of_not hn]
        exact ⟨false, 0, by simp, by simp, rfl, rfl⟩
      · have hy : Q o := hq.mpr ⟨by simp [PlainLeaf], w, rfl⟩
        left
        rw [legMap_of_pos (x := (o, 1)) hy, legMap_of_pos (x := (o, 0)) hy]
  | _, _, .comp (f := f) (g := g) (f' := f') (g' := g') hf hg, o, hQ, x, y, φ, h => by
      have hQf := LegsQ.left false hQ
      have hQg := LegsQ.right (fun _ _ h => legShapes_leaf ws hS h) false hf hQ
      have hlc := leafCount_legRel (fun _ _ h => legShapes_leaf ws hS h) hf
      rcases h with h | h | ⟨k, a, b, hx, hy, rfl⟩
      · rcases runJoins_legMap hf o hQf h with e | ⟨φ', h'⟩
        · exact Or.inl e
        · exact Or.inr ⟨φ', Or.inl h'⟩
      · rcases runJoins_legMap hg _ hQg h with e | ⟨φ', h'⟩
        · exact Or.inl e
        · exact Or.inr ⟨φ', Or.inr (Or.inl (by rw [← hlc]; exact h'))⟩
      · right
        refine ⟨a != b, Or.inr (Or.inr ⟨k, a, b, ?_, ?_, rfl⟩)⟩
        · rw [(sides_legMap ws hS hf o hQf).2, List.getElem?_map, hx]; rfl
        · rw [← hlc, (sides_legMap ws hS hg _ hQg).1, List.getElem?_map, hy]; rfl
  | _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') hf hg, o, hQ, x, y, φ, h => by
      have hQf := LegsQ.left true hQ
      have hQg := LegsQ.right (fun _ _ h => legShapes_leaf ws hS h) true hf hQ
      have hlc := leafCount_legRel (fun _ _ h => legShapes_leaf ws hS h) hf
      rcases h with h | h
      · rcases runJoins_legMap hf o hQf h with e | ⟨φ', h'⟩
        · exact Or.inl e
        · exact Or.inr ⟨φ', Or.inl h'⟩
      · rcases runJoins_legMap hg _ hQg h with e | ⟨φ', h'⟩
        · exact Or.inl e
        · exact Or.inr ⟨φ', Or.inr (by rw [← hlc]; exact h')⟩

/-- **Letters on one run have images on one run.** -/
theorem runLinked_legMap {Q : ℕ → Prop} {c d : CExpr S} (hcd : LegRel R c d) (hQ : LegsQ Q c d 0) {x y : ℕ × ℕ}
    (h : RunLinked ws c x y) : RunLinked ws d (legLetterMap Q x) (legLetterMap Q y) := by
  induction h with
  | rel a b hab =>
      obtain ⟨φ, hj⟩ := hab
      rcases runJoins_legMap ws hS hcd 0 hQ hj with e | ⟨φ', h'⟩
      · rw [e]; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ⟨φ', h'⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Transfer

end SymPlGH.Paper.Section14Record

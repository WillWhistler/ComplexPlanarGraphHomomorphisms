module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksReach

/-!
# Occurrences carried along the runs between paired places (Lemma 14.40, (R3); Lemma 14.22)

The joins of an expression **carry the occurrences on a set `S` of letters** (`GoodOn`) when every join from a letter
of `S` carries them both ways. When the joins keep `S` (`SClosed`), so do any two letters of `S` on one run
(`GoodOn.linked`). The property passes through juxtapositions and composites whose arms meet with joins carrying the
occurrences on `S` (`GoodOn.tensor`, `GoodOn.comp`, `IfaceS`).

In a tangle, the letters on no run with an end (`NoEnd`) form such a set, and the letter of a place of the target
paired with a place of the target lies in it. So when the joins carry the occurrences on it, an occurrence standing at
a place of the target is chained to one standing, letter by letter, at the partner place (`pair_of_tangleS`). A letter
of a part of the expression on a run of the part with an end of the part is on no such run of the whole (`EndFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- **The joins carry the occurrences on the letters `S`** (see the head of the file). -/
def GoodOn (c : CExpr P.R.signature) (o Q : ℕ) (S : ℕ × ℕ → Prop) : Prop :=
  ∀ x y φ, RunJoins (Cat.plusProgram ws) c o x y φ → S x → GoodJoin Cat ws c o Q x y ∧ GoodJoin Cat ws c o Q y x

variable (Cat ws) in
/-- **The joins keep the letters `S`.** -/
def SClosed (c : CExpr P.R.signature) (o : ℕ) (S : ℕ × ℕ → Prop) : Prop :=
  ∀ x y φ, RunJoins (Cat.plusProgram ws) c o x y φ → (S x ↔ S y)

variable (Cat ws) in
/-- **The joins at a composite between two lists of letters, from the letters `S`.** -/
def IfaceS (c : CExpr P.R.signature) (o Q : ℕ) (S : ℕ × ℕ → Prop) (T Sr : List (ℕ × ℕ)) : Prop :=
  ∀ (k : ℕ) (x y : ℕ × ℕ), T[k]? = some x → Sr[k]? = some y → S x →
    GoodJoin Cat ws c o Q x y ∧ GoodJoin Cat ws c o Q y x

theorem GoodOn.of_goodE {c : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} (h : GoodE Cat ws c o Q) :
    GoodOn Cat ws c o Q S := fun x y φ hj _ => h x y φ hj

theorem IfaceS.of_ifaceOn {c : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} {T Sr : List (ℕ × ℕ)}
    (h : IfaceOn Cat ws c o Q T Sr) : IfaceS Cat ws c o Q S T Sr := fun k x y hx hy _ => h k x y hx hy

theorem IfaceS.append {c : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} {T₁ T₂ S₁ S₂ : List (ℕ × ℕ)}
    (h₁ : IfaceS Cat ws c o Q S T₁ S₁) (h₂ : IfaceS Cat ws c o Q S T₂ S₂) (hl : T₁.length = S₁.length) :
    IfaceS Cat ws c o Q S (T₁ ++ T₂) (S₁ ++ S₂) := by
  intro k x y hx hy hS
  by_cases hk : k < T₁.length
  · rw [List.getElem?_append_left hk] at hx
    rw [List.getElem?_append_left (by omega)] at hy
    exact h₁ k x y hx hy hS
  · rw [List.getElem?_append_right (by omega)] at hx
    rw [List.getElem?_append_right (by omega)] at hy
    rw [hl] at hx
    exact h₂ _ x y hx hy hS

theorem GoodOn.tensor {f g : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} (hf : GoodOn Cat ws f o Q S)
    (hg : GoodOn Cat ws g (o + leafCount f) Q S) : GoodOn Cat ws (.tensor f g) o Q S := by
  intro x y φ hj hS
  rcases hj with hj | hj
  · obtain ⟨⟨-, hx⟩, ⟨-, hy⟩⟩ := runJoins_range (Cat.plusProgram ws) f o x y φ hj
    have back : ∀ z : ℕ × ℕ, z.1 < o + leafCount f → ∀ B, OccAtO Cat ws (.tensor f g) o Q B → B.leaf = z.1 →
        OccAtO Cat ws f o Q B := fun z hz B hB hl => by
      rcases hB.of_tensor with h | h
      · exact h
      · have := (occ_leaf_range h).1; omega
    obtain ⟨g1, g2⟩ := hf x y φ hj hS
    exact ⟨g1.lift (back x hx) (fun _ h => h.tensor_left) (fun _ _ h => h.tensor_left),
      g2.lift (back y hy) (fun _ h => h.tensor_left) (fun _ _ h => h.tensor_left)⟩
  · obtain ⟨⟨hx, -⟩, ⟨hy, -⟩⟩ := runJoins_range (Cat.plusProgram ws) g _ x y φ hj
    have back : ∀ z : ℕ × ℕ, o + leafCount f ≤ z.1 → ∀ B, OccAtO Cat ws (.tensor f g) o Q B → B.leaf = z.1 →
        OccAtO Cat ws g (o + leafCount f) Q B := fun z hz B hB hl => by
      rcases hB.of_tensor with h | h
      · have := (occ_leaf_range h).2; omega
      · exact h
    obtain ⟨g1, g2⟩ := hg x y φ hj hS
    exact ⟨g1.lift (back x hx) (fun _ h => h.tensor_right) (fun _ _ h => h.tensor_right),
      g2.lift (back y hy) (fun _ h => h.tensor_right) (fun _ _ h => h.tensor_right)⟩

theorem GoodOn.comp {f g : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} (hf : GoodOn Cat ws f o Q S)
    (hg : GoodOn Cat ws g (o + leafCount f) Q S)
    (hi : IfaceS Cat ws (.comp f g) o Q S (tgtL (Cat.plusProgram ws) f o)
      (srcLs (Cat.plusProgram ws) g (o + leafCount f))) :
    GoodOn Cat ws (.comp f g) o Q S := by
  intro x y φ hj hS
  rcases hj with hj | hj | ⟨k, a, b, hx, hy, -⟩
  · obtain ⟨⟨-, hx⟩, ⟨-, hy⟩⟩ := runJoins_range (Cat.plusProgram ws) f o x y φ hj
    have back : ∀ z : ℕ × ℕ, z.1 < o + leafCount f → ∀ B, OccAtO Cat ws (.comp f g) o Q B → B.leaf = z.1 →
        OccAtO Cat ws f o Q B := fun z hz B hB hl => by
      rcases hB.of_comp with h | h
      · exact h
      · have := (occ_leaf_range h).1; omega
    obtain ⟨g1, g2⟩ := hf x y φ hj hS
    exact ⟨g1.lift (back x hx) (fun _ h => h.comp_left) (fun _ _ h => h.comp_left),
      g2.lift (back y hy) (fun _ h => h.comp_left) (fun _ _ h => h.comp_left)⟩
  · obtain ⟨⟨hx, -⟩, ⟨hy, -⟩⟩ := runJoins_range (Cat.plusProgram ws) g _ x y φ hj
    have back : ∀ z : ℕ × ℕ, o + leafCount f ≤ z.1 → ∀ B, OccAtO Cat ws (.comp f g) o Q B → B.leaf = z.1 →
        OccAtO Cat ws g (o + leafCount f) Q B := fun z hz B hB hl => by
      rcases hB.of_comp with h | h
      · have := (occ_leaf_range h).2; omega
      · exact h
    obtain ⟨g1, g2⟩ := hg x y φ hj hS
    exact ⟨g1.lift (back x hx) (fun _ h => h.comp_right) (fun _ _ h => h.comp_right),
      g2.lift (back y hy) (fun _ h => h.comp_right) (fun _ _ h => h.comp_right)⟩
  · exact hi k x y (by simp [tgtL, hx]) (by simp [srcLs, hy]) hS

theorem SClosed.linked {c : CExpr P.R.signature} {o : ℕ} {S : ℕ × ℕ → Prop} (hcl : SClosed Cat ws c o S)
    {x y : ℕ × ℕ} (hl : LinkedAt (Cat.plusProgram ws) c o x y) : S x ↔ S y := by
  induction hl with
  | rel a b hab => obtain ⟨φ, hj⟩ := hab; exact hcl a b φ hj
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Two letters of `S` on one run carry the occurrences**, both ways. -/
theorem GoodOn.linked {c : CExpr P.R.signature} {o Q : ℕ} {S : ℕ × ℕ → Prop} (h : GoodOn Cat ws c o Q S)
    (hcl : SClosed Cat ws c o S) {x y : ℕ × ℕ} (hl : LinkedAt (Cat.plusProgram ws) c o x y) (hx : S x) :
    GoodJoin Cat ws c o Q x y ∧ GoodJoin Cat ws c o Q y x := by
  induction hl with
  | rel a b hab => obtain ⟨φ, hj⟩ := hab; exact h a b φ hj hx
  | refl a => exact ⟨GoodJoin.refl a, GoodJoin.refl a⟩
  | symm a b hab ih =>
    have hb : S a := (hcl.linked hab).mpr hx
    obtain ⟨g1, g2⟩ := ih hb
    exact ⟨g2, g1⟩
  | trans a b d hab hbd ih₁ ih₂ =>
    have hb : S b := (hcl.linked hab).mp hx
    obtain ⟨g1, g2⟩ := ih₁ hx
    obtain ⟨g3, g4⟩ := ih₂ hb
    exact ⟨g1.trans g3, g4.trans g2⟩

/-! ## The letters on no run with an end -/

variable (Cat ws) in
/-- **A letter on no run with an end.** -/
def NoEnd (c : CExpr P.R.signature) (o : ℕ) (x : ℕ × ℕ) : Prop :=
  ¬ ∃ z ∈ endsAt c o, LinkedAt (Cat.plusProgram ws) c o x z

theorem sClosed_noEnd (c : CExpr P.R.signature) (o : ℕ) : SClosed Cat ws c o (NoEnd Cat ws c o) := by
  intro x y φ hj
  have hxy : LinkedAt (Cat.plusProgram ws) c o x y := Relation.EqvGen.rel _ _ ⟨φ, hj⟩
  constructor
  · rintro hx ⟨z, hz, hl⟩; exact hx ⟨z, hz, hxy.trans _ _ _ hl⟩
  · rintro hy ⟨z, hz, hl⟩; exact hy ⟨z, hz, (Relation.EqvGen.symm _ _ hxy).trans _ _ _ hl⟩

/-- **The letter of a place of the target paired with a place of the target is on no run with an end.** -/
theorem noEnd_tgt {e : CExpr P.R.signature} {o : ℕ} {π : TPt → TPt} (hT : Tangle (Cat.plusProgram ws) e o π)
    {j j' : ℕ} (hj : j < (runTgt (Cat.plusProgram ws) e o).length) (hπ : π (.t j) = .t j') :
    NoEnd Cat ws e o (TPt.letter (Cat.plusProgram ws) e o (.t j)) := by
  rintro ⟨z, hz, hl⟩
  rcases hT.exact (b := .t j) (b' := .e z) hj hz hl with h | h
  · cases h
  · rw [hπ] at h; cases h

/-- **An occurrence at a place of the target is chained to one at the partner place**, when the joins carry the
occurrences on the letters on no run with an end. -/
theorem pair_of_tangleS {e : CExpr P.R.signature} {o Q : ℕ} {π : TPt → TPt} (hT : Tangle (Cat.plusProgram ws) e o π)
    (hG : GoodOn Cat ws e o Q (NoEnd Cat ws e o)) {j j' : ℕ} (hj : j < (runTgt (Cat.plusProgram ws) e o).length)
    (hπ : π (.t j) = .t j') {B : OccBlock} (hB : OccAtO Cat ws e o Q B) {p : ℕ} (hp : p < Cat.qLen ws Q)
    (hx : (tgtL (Cat.plusProgram ws) e o)[j]? = some (blockLetter (Cat.plusProgram ws) Q B p)) :
    ∃ B', OccAtO Cat ws e o Q B' ∧
      (tgtL (Cat.plusProgram ws) e o)[j']? = some (blockLetter (Cat.plusProgram ws) Q B' p) ∧
      ChainX Cat ws e o Q B B' := by
  have hl := hT.link (.t j) hj
  rw [hπ] at hl
  have hv := hT.valid (.t j) hj
  rw [hπ] at hv
  have hj' : j' < (tgtL (Cat.plusProgram ws) e o).length := by rw [length_tgtL]; exact hv
  have hk : j < (tgtL (Cat.plusProgram ws) e o).length := by rw [length_tgtL]; exact hj
  have hS := noEnd_tgt hT hj hπ
  have hxj : TPt.letter (Cat.plusProgram ws) e o (.t j) = blockLetter (Cat.plusProgram ws) Q B p := by
    simp only [TPt.letter, List.getD_eq_getElem?_getD, hx, Option.getD_some]
  rw [hxj] at hl hS
  obtain ⟨B', hB', hx', hc⟩ := (hG.linked (sClosed_noEnd e o) hl hS).1 B p hB hp rfl
  refine ⟨B', hB', ?_, hc⟩
  rw [List.getElem?_eq_getElem hj', hx']
  simp only [TPt.letter, List.getD_eq_getElem _ _ hj']

/-! ## Parts of an expression -/

variable (Cat ws) in
/-- **The letters on a run of `c` with an end of `c` lie outside `S`.** -/
def EndFree (c : CExpr P.R.signature) (o : ℕ) (S : ℕ × ℕ → Prop) : Prop :=
  ∀ x z, LinkedAt (Cat.plusProgram ws) c o x z → z ∈ endsAt c o → ¬ S x

theorem endFree_noEnd (c : CExpr P.R.signature) (o : ℕ) : EndFree Cat ws c o (NoEnd Cat ws c o) :=
  fun _ z hl hz h => h ⟨z, hz, hl⟩

theorem EndFree.comp_left {f g : CExpr P.R.signature} {o : ℕ} {S : ℕ × ℕ → Prop}
    (h : EndFree Cat ws (.comp f g) o S) : EndFree Cat ws f o S :=
  fun x z hl hz => h x z hl.comp_left (by rw [endsAt_comp]; exact List.mem_append_left _ hz)

theorem EndFree.comp_right {f g : CExpr P.R.signature} {o : ℕ} {S : ℕ × ℕ → Prop}
    (h : EndFree Cat ws (.comp f g) o S) : EndFree Cat ws g (o + leafCount f) S :=
  fun x z hl hz => h x z hl.comp_right (by rw [endsAt_comp]; exact List.mem_append_right _ hz)

theorem EndFree.tensor_left {f g : CExpr P.R.signature} {o : ℕ} {S : ℕ × ℕ → Prop}
    (h : EndFree Cat ws (.tensor f g) o S) : EndFree Cat ws f o S :=
  fun x z hl hz => h x z hl.tensor_left (by rw [endsAt_tensor]; exact List.mem_append_left _ hz)

theorem EndFree.tensor_right {f g : CExpr P.R.signature} {o : ℕ} {S : ℕ × ℕ → Prop}
    (h : EndFree Cat ws (.tensor f g) o S) : EndFree Cat ws g (o + leafCount f) S :=
  fun x z hl hz => h x z hl.tensor_right (by rw [endsAt_tensor]; exact List.mem_append_right _ hz)

end SymPlGH.Paper.Section14Record

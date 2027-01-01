module

public import SymPlGH.Paper.Section14RecordZstarGateOrient
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveMatch

/-!
# The readers and the selections of an expression built from legs and transports (Section 14.10,
Lemma 14.46; Lemma 14.37)

An expression is **read well** (`RdGood`) when it is built by composites and tensor products from leaves that are no
readers, from chains of legs of dual readers and identities of one letter before a root leaf (`LegsDual`), and from
transport tables followed by a forward reader beside an identity. Then every reader of the expression, typed by its
letters, has one of two shapes (`rdShapeAt_of_rdGood`): its target is joined by a band to a dual letter of the source
of a root leaf, or its source is joined by a band to the first letter of the target of a transport table, read
forwards.

An expression **selects well** (`SelGood`) when every selection is empty or directly after a local tensor; then its
free selections are empty (`freeSelects_nil_of_selGood`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (ob : Fin R.letters → Bool) (trL : ℕ) (rootK : CExpr R.signature → Prop)

/-- **A chain of legs of dual readers and identities of one letter**, closed by the identity of the empty word. -/
inductive LegsDual : CExpr R.signature → Prop
  | nil {q : ℕ × Bool} : portWordAt ws q = [] → LegsDual (.identity q)
  | read {a : Fin R.letters} {rest : CExpr R.signature} : ob a = true → LegsDual rest →
      LegsDual (.tensor (.read a) rest)
  | ident {q : ℕ × Bool} {rest : CExpr R.signature} : (portWordAt ws q).length = 1 → LegsDual rest →
      LegsDual (.tensor (.identity q) rest)

/-- **An expression read well.** -/
inductive RdGood : CExpr R.signature → Prop
  | comp {f g : CExpr R.signature} : RdGood f → RdGood g → RdGood (.comp f g)
  | tensor {f g : CExpr R.signature} : RdGood f → RdGood g → RdGood (.tensor f g)
  | atom {d : CExpr R.signature} : (∀ a, d ≠ .read a) → (∀ f g, d ≠ .comp f g) → (∀ f g, d ≠ .tensor f g) →
      RdGood d
  | legs {Rl d rest : CExpr R.signature} : LegsDual ws ob Rl → rootK d → RdGood rest →
      RdGood (.comp Rl (.comp d rest))
  | trans {s t w : ℕ × Bool} {a : Fin R.letters} : ob a = false →
      RdGood (.comp (.table trL s t) (.tensor (.read a) (.identity w)))

/-- **The two shapes of a reader**, at the first leaf `o` of the expression. -/
def RdShapeAt (c : CExpr R.signature) (o q : ℕ) (a : Fin R.letters) : Prop :=
  (∃ (Tl Sr : List (ℕ × ℕ)) (k p : ℕ) (d : CExpr R.signature) (m : ℕ),
      (Tl, Sr) ∈ compPairs ws c o ∧ Tl[k]? = some (q, 1) ∧ Sr[k]? = some (p, m) ∧ (p, d) ∈ leavesFrom c o ∧
      rootK d ∧ BitIn X ws ob true d m) ∨
    (∃ (Tl Sr : List (ℕ × ℕ)) (k p : ℕ) (s t : ℕ × Bool), (Tl, Sr) ∈ compPairs ws c o ∧
      Tl[k]? = some (p, (portWordAt ws s).length) ∧ Sr[k]? = some (q, 0) ∧
      (p, CExpr.table trL s t) ∈ leavesFrom c o ∧ BitOut X ws ob false (.table trL s t) 0 ∧ ob a = false)

variable {X ws ob trL rootK}

theorem rdShapeAt_mono {c c' : CExpr R.signature} {o o' q : ℕ} {a : Fin R.letters}
    (hp : ∀ p, p ∈ compPairs ws c o → p ∈ compPairs ws c' o') (hl : ∀ e, e ∈ leavesFrom c o → e ∈ leavesFrom c' o')
    (h : RdShapeAt X ws ob trL rootK c o q a) : RdShapeAt X ws ob trL rootK c' o' q a := by
  rcases h with ⟨Tl, Sr, k, p, d, m, h1, h2, h3, h4, h5, h6⟩ | ⟨Tl, Sr, k, p, s, t, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨Tl, Sr, k, p, d, m, hp _ h1, h2, h3, hl _ h4, h5, h6⟩
  · exact Or.inr ⟨Tl, Sr, k, p, s, t, hp _ h1, h2, h3, hl _ h4, h5, h6⟩

theorem compPairs_comp_left (f g : CExpr R.signature) (o : ℕ) :
    ∀ p, p ∈ compPairs ws f o → p ∈ compPairs ws (.comp f g) o := fun p hp => by
  simp [compPairs, hp]

theorem compPairs_comp_right (f g : CExpr R.signature) (o : ℕ) :
    ∀ p, p ∈ compPairs ws g (o + leafCount f) → p ∈ compPairs ws (.comp f g) o := fun p hp => by
  simp [compPairs, hp]

theorem compPairs_tensor_left (f g : CExpr R.signature) (o : ℕ) :
    ∀ p, p ∈ compPairs ws f o → p ∈ compPairs ws (.tensor f g) o := fun p hp => by
  simp [compPairs, hp]

theorem compPairs_tensor_right (f g : CExpr R.signature) (o : ℕ) :
    ∀ p, p ∈ compPairs ws g (o + leafCount f) → p ∈ compPairs ws (.tensor f g) o := fun p hp => by
  simp [compPairs, hp]

theorem leaves_comp_left (f g : CExpr R.signature) (o : ℕ) :
    ∀ e, e ∈ leavesFrom f o → e ∈ leavesFrom (.comp f g) o := fun e he => by
  simp [leavesFrom, he]

theorem leaves_comp_right (f g : CExpr R.signature) (o : ℕ) :
    ∀ e, e ∈ leavesFrom g (o + leafCount f) → e ∈ leavesFrom (.comp f g) o := fun e he => by
  simp [leavesFrom, he]

theorem leaves_tensor_left (f g : CExpr R.signature) (o : ℕ) :
    ∀ e, e ∈ leavesFrom f o → e ∈ leavesFrom (.tensor f g) o := fun e he => by
  simp [leavesFrom, he]

theorem leaves_tensor_right (f g : CExpr R.signature) (o : ℕ) :
    ∀ e, e ∈ leavesFrom g (o + leafCount f) → e ∈ leavesFrom (.tensor f g) o := fun e he => by
  simp [leavesFrom, he]

/-- **The readers of a chain of legs**: the leg `m` at the leaf `o + m`, with the target letter at the place `m` and
the letter of the output at the place `m`. -/
theorem legsDual_read : ∀ {Rl : CExpr R.signature}, LegsDual ws ob Rl → ∀ (o q : ℕ) (a : Fin R.letters),
    (q, CExpr.read a) ∈ leavesFrom Rl o →
      ∃ m : ℕ, ((runTgt ws Rl o).map Prod.fst)[m]? = some (q, 1) ∧ (outLettersC X ws Rl)[m]? = some a ∧ ob a = true
  | _, .nil _, o, q, a, h => by simp [leavesFrom] at h
  | _, .read (a := b) hb hr, o, q, a, h => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h⟩ | h
      · cases h
        exact ⟨0, by simp [runTgt], by simp [outLettersC], hb⟩
      · obtain ⟨m, h1, h2, h3⟩ := legsDual_read hr (o + 1) q a (by simpa [leafCount] using h)
        refine ⟨m + 1, ?_, ?_, h3⟩
        · simpa [runTgt, leafCount] using h1
        · simpa [outLettersC] using h2
  | _, .ident (q := q') hq hr, o, q, a, h => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨-, h⟩ | h
      · cases h
      · obtain ⟨m, h1, h2, h3⟩ := legsDual_read hr (o + 1) q a (by simpa [leafCount] using h)
        refine ⟨m + 1, ?_, ?_, h3⟩
        · simp only [runTgt, lettersAt, List.map_append, List.map_map]
          rw [List.getElem?_append_right (by simp [hq])]
          simpa [hq, leafCount] using h1
        · simp only [outLettersC]
          rw [List.getElem?_append_right (by simp [hq])]
          simpa [hq] using h2

/-- **The leaves of a chain of legs are readers and identities.** -/
theorem legsDual_leaf : ∀ {Rl : CExpr R.signature}, LegsDual ws ob Rl → ∀ (o : ℕ) (e : ℕ × CExpr R.signature),
    e ∈ leavesFrom Rl o → (∃ a, e.2 = .read a) ∨ ∃ q, e.2 = .identity q
  | _, .nil _, o, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h; subst h; exact Or.inr ⟨_, rfl⟩
  | _, .read _ hr, o, e, h => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton] at h
      rcases h with rfl | h
      · exact Or.inl ⟨_, rfl⟩
      · exact legsDual_leaf hr _ e h
  | _, .ident _ hr, o, e, h => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton] at h
      rcases h with rfl | h
      · exact Or.inr ⟨_, rfl⟩
      · exact legsDual_leaf hr _ e h

theorem legsDual_not_comp : ∀ {Rl : CExpr R.signature}, LegsDual ws ob Rl → ∀ f g, Rl ≠ .comp f g
  | _, .nil _, _, _, h => by cases h
  | _, .read _ _, _, _, h => by cases h
  | _, .ident _ _, _, _, h => by cases h

/-- **Every reader of an expression read well and typed by letters has one of the two shapes.** -/
theorem rdShapeAt_of_rdGood (hroot : ∀ d, rootK d → isAtomL d = true ∧ ∀ a, d ≠ .read a) :
    ∀ {c : CExpr R.signature}, RdGood ws ob trL rootK c → LetTyped X ws c → ∀ (o q : ℕ) (a : Fin R.letters),
      (q, CExpr.read a) ∈ leavesFrom c o → RdShapeAt X ws ob trL rootK c o q a
  | _, .comp (f := f) (g := g) hf hg, ht, o, q, a, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact rdShapeAt_mono (compPairs_comp_left f g o) (leaves_comp_left f g o)
          (rdShapeAt_of_rdGood hroot hf ht.1 o q a h)
      · exact rdShapeAt_mono (compPairs_comp_right f g o) (leaves_comp_right f g o)
          (rdShapeAt_of_rdGood hroot hg ht.2.1 _ q a h)
  | _, .tensor (f := f) (g := g) hf hg, ht, o, q, a, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact rdShapeAt_mono (compPairs_tensor_left f g o) (leaves_tensor_left f g o)
          (rdShapeAt_of_rdGood hroot hf ht.1 o q a h)
      · exact rdShapeAt_mono (compPairs_tensor_right f g o) (leaves_tensor_right f g o)
          (rdShapeAt_of_rdGood hroot hg ht.2 _ q a h)
  | d, .atom hr hc ht, _, o, q, a, h => by
      have e : leavesFrom d o = [(o, d)] := by cases d <;> simp_all [leavesFrom]
      rw [e, List.mem_singleton] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      exact absurd rfl (hr a)
  | _, .legs (Rl := Rl) (d := d) (rest := rest) hR hd hrest, ht, o, q, a, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h | h
      · obtain ⟨m, h1, h2, h3⟩ := legsDual_read (X := X) hR o q a h
        have hat := (hroot d hd).1
        have hlt : m < (inLettersC X ws d).length := by
          have e2 : outLettersC X ws Rl = inLettersC X ws d := ht.2.2
          rw [← e2]; exact (List.getElem?_eq_some_iff.mp h2).1
        have hsl : m < (runSrc ws d (o + leafCount Rl)).length := by
          rw [length_runSrc_inL (X := X)]; exact hlt
        refine Or.inl ⟨(runTgt ws Rl o).map Prod.fst, (runSrc ws (.comp d rest) (o + leafCount Rl)).map Prod.fst, m,
          o + leafCount Rl, d, m, by simp [compPairs], h1, ?_,
          leaves_comp_right Rl _ o _ (leaves_comp_left d rest _ _ (by
            have := (hroot d hd).1; cases d <;> simp_all [leavesFrom, isAtomL])), hd, ⟨a, ?_, h3⟩⟩
        · have hs := srcV_atom (X := X) (o := o + leafCount Rl) hat hlt
          unfold srcV at hs
          simp only [runSrc, List.getElem?_map]
          rw [List.getElem?_eq_getElem hsl]
          rw [List.getD_eq_getElem _ _ hsl] at hs
          simp [hs]
        · have e2 : outLettersC X ws Rl = inLettersC X ws d := ht.2.2
          rw [← e2]; exact h2
      · have e : leavesFrom d (o + leafCount Rl) = [(o + leafCount Rl, d)] := by
          have := (hroot d hd).1
          cases d <;> simp_all [leavesFrom, isAtomL]
        rw [e, List.mem_singleton] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj h
        exact absurd rfl ((hroot _ hd).2 a)
      · refine rdShapeAt_mono (fun p hp => ?_) (fun e he => ?_)
          (rdShapeAt_of_rdGood hroot hrest ht.2.1.2.1 _ q a h)
        · exact compPairs_comp_right Rl _ o p (compPairs_comp_right d rest _ p hp)
        · exact leaves_comp_right Rl _ o e (leaves_comp_right d rest _ e he)
  | _, .trans (s := s) (t := t) (w := w) (a := b) hb, ht, o, q, a, h => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨-, h⟩ | ⟨rfl, h⟩ | ⟨-, h⟩
      · cases h
      · cases h
        have e2 : outLettersC X ws (CExpr.table trL s t) = inLettersC X ws (.tensor (.read b) (.identity w)) := ht.2.2
        have h0 : (outLettersC X ws (CExpr.table trL s t))[0]? = some b := by rw [e2]; simp [inLettersC]
        have hlt : 0 < (portWordAt ws t).length := by
          have := (List.getElem?_eq_some_iff.mp h0).1
          simpa [outLettersC] using this
        refine Or.inr ⟨(runTgt ws (.table trL s t) o).map Prod.fst,
          (runSrc ws (.tensor (.read b) (.identity w)) (o + 1)).map Prod.fst, 0, o, s, t, List.mem_cons_self, ?_, ?_,
          by simp [leavesFrom], ⟨b, h0, hb⟩, hb⟩
        · simp [runTgt, hlt]
        · simp [runSrc, lettersAt]; rfl
      · cases h

/-- **An expression selecting well**: its selections are empty or directly after a local tensor. -/
inductive SelGood : CExpr R.signature → Prop
  | comp {f g : CExpr R.signature} : SelGood f → SelGood g → SelGood (.comp f g)
  | tensor {f g : CExpr R.signature} : SelGood f → SelGood g → SelGood (.tensor f g)
  | atom {d : CExpr R.signature} : (∀ ls, d ≠ .select ls) → (∀ f g, d ≠ .comp f g) → (∀ f g, d ≠ .tensor f g) →
      SelGood d
  | empty : SelGood (.select [])
  | afterOcc {k : Fin R.signature.coupons} {ls : List (Fin R.letters)} : SelGood (.comp (.occ k) (.select ls))
  | afterOccId {k : Fin R.signature.coupons} {ls : List (Fin R.letters)} {w : ℕ × Bool} :
      SelGood (.comp (.occ k) (.tensor (.select ls) (.identity w)))

/-- **The free selections of an expression selecting well are empty.** -/
theorem freeSelects_nil_of_selGood : ∀ {c : CExpr R.signature}, SelGood c → ∀ (o q : ℕ) (ls : List (Fin R.letters)),
    (q, CExpr.select ls) ∈ freeSelects c o → ls = []
  | _, .comp (f := f) (g := g) hf hg, o, q, ls, h => by
      simp only [freeSelects, List.mem_append] at h
      rcases h with h | h
      · exact freeSelects_nil_of_selGood hf o q ls h
      · split at h
        · simp at h
        · exact freeSelects_nil_of_selGood hg _ q ls h
  | _, .tensor hf hg, o, q, ls, h => by
      simp only [freeSelects, List.mem_append] at h
      rcases h with h | h
      · exact freeSelects_nil_of_selGood hf o q ls h
      · exact freeSelects_nil_of_selGood hg _ q ls h
  | d, .atom hs hc ht, o, q, ls, h => by
      cases d <;> simp_all [freeSelects]
  | _, .empty, o, q, ls, h => by
      simp only [freeSelects, List.mem_singleton, Prod.mk.injEq, CExpr.select.injEq] at h
      exact h.2
  | _, .afterOcc, o, q, ls, h => by simp [freeSelects, selAfterOcc] at h
  | _, .afterOccId, o, q, ls, h => by simp [freeSelects, selAfterOcc] at h

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangle

/-!
# A composite of two tangles is a tangle (Lemma 14.40, Lemma 14.22)

In a composite `f ; g` the target of `f` is read at the source of `g`, place by place. When `f` pairs no two places of
its target (no cup reaches the target of `f` at both ends) or `g` pairs no two places of its source (no cap), a run of
the composite that starts at a boundary point crosses from one part to the other at most twice: from a boundary point
of `f` to a place of the target of `f`, on through `g` to a boundary point of `g` or back to the target of `f`, and on
through `f` to a boundary point of `f` (`tangleCompF`), and likewise from a boundary point of `g` (`tangleCompG`). The composite is
a tangle with the pairing that follows these runs (`Tangle.comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Comp

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram}

/-- A boundary point that is no position of a target. -/
def TPt.NotT : TPt → Prop
  | .t _ => False
  | _ => True

/-- A boundary point that is no position of a source. -/
def TPt.NotS : TPt → Prop
  | .s _ => False
  | _ => True

/-- **The partner in a composite of a boundary point of the first part**: its partner in `f`, followed, when that is
a place of the target of `f`, through `g`, and once more through `f` when it comes back. -/
def tangleCompF (πf πg : TPt → TPt) (b : TPt) : TPt :=
  match πf b with
  | .t k => (match πg (.s k) with
    | .s j => πf (.t j)
    | c => c)
  | c => c

/-- **The partner in a composite of a boundary point of the second part.** -/
def tangleCompG (πf πg : TPt → TPt) (b : TPt) : TPt :=
  match πg b with
  | .s k => (match πf (.t k) with
    | .t j => πg (.s j)
    | c => c)
  | c => c

/-- **The pairing of a composite**: the ends of `f` (numbered below `o'`) and the source follow `tangleCompF`, the ends of
`g` and the target follow `tangleCompG`. -/
def tangleCompPi (o' : ℕ) (πf πg : TPt → TPt) : TPt → TPt
  | .e x => if x.1 < o' then tangleCompF πf πg (.e x) else tangleCompG πf πg (.e x)
  | .s k => tangleCompF πf πg (.s k)
  | .t k => tangleCompG πf πg (.t k)

variable {f g : CExpr S} {o : ℕ}

/-- A boundary point of the first part away from its target. -/
def FExt (f : CExpr S) (o : ℕ) (b : TPt) : Prop := b.Valid ws f o ∧ b.NotT

/-- A boundary point of the second part away from its source. -/
def GExt (f g : CExpr S) (o : ℕ) (b : TPt) : Prop := b.Valid ws g (o + leafCount f) ∧ b.NotS

theorem comp_valid_iff {b : TPt} : b.Valid ws (.comp f g) o ↔ FExt (ws := ws) f o b ∨ GExt (ws := ws) f g o b := by
  cases b with
  | e x => simp [TPt.Valid, FExt, GExt, endsAt_comp, TPt.NotT, TPt.NotS]
  | s k => simp [TPt.Valid, FExt, GExt, runSrc, TPt.NotT, TPt.NotS]
  | t k => simp [TPt.Valid, FExt, GExt, runTgt, TPt.NotT, TPt.NotS]

theorem FExt.valid {b : TPt} (h : FExt (ws := ws) f o b) : b.Valid ws (.comp f g) o :=
  comp_valid_iff.mpr (Or.inl h)

theorem GExt.valid {b : TPt} (h : GExt (ws := ws) f g o b) : b.Valid ws (.comp f g) o :=
  comp_valid_iff.mpr (Or.inr h)

theorem FExt.letter {b : TPt} (h : FExt (ws := ws) f o b) : b.letter ws (.comp f g) o = b.letter ws f o := by
  obtain ⟨-, hn⟩ := h
  cases b with
  | e x => rfl
  | s k => rfl
  | t k => exact hn.elim

theorem GExt.letter {b : TPt} (h : GExt (ws := ws) f g o b) :
    b.letter ws (.comp f g) o = b.letter ws g (o + leafCount f) := by
  obtain ⟨-, hn⟩ := h
  cases b with
  | e x => rfl
  | s k => exact hn.elim
  | t k => rfl

theorem FExt.lt {b : TPt} (h : FExt (ws := ws) f o b) : ∀ x, b = .e x → x.1 < o + leafCount f := by
  rintro x rfl; exact (endsAt_range h.1).2

theorem GExt.ge {b : TPt} (h : GExt (ws := ws) f g o b) : ∀ x, b = .e x → ¬ x.1 < o + leafCount f := by
  rintro x rfl; have := (endsAt_range h.1).1; omega

theorem fext_gext_ne {b b' : TPt} (hb : FExt (ws := ws) f o b) (hb' : GExt (ws := ws) f g o b') : b ≠ b' := by
  rintro rfl
  cases b with
  | e x => exact hb'.ge x rfl (hb.lt x rfl)
  | s k => exact hb'.2
  | t k => exact hb.2

theorem tangleCompPi_F {o' : ℕ} {πf πg : TPt → TPt} {b : TPt} (h : ∀ x, b = .e x → x.1 < o') (hn : b.NotT) :
    tangleCompPi o' πf πg b = tangleCompF πf πg b := by
  cases b with
  | e x => simp [tangleCompPi, h x rfl]
  | s k => rfl
  | t k => exact hn.elim

theorem tangleCompPi_G {o' : ℕ} {πf πg : TPt → TPt} {b : TPt} (h : ∀ x, b = .e x → ¬ x.1 < o') (hn : b.NotS) :
    tangleCompPi o' πf πg b = tangleCompG πf πg b := by
  cases b with
  | e x => simp [tangleCompPi, h x rfl]
  | s k => exact hn.elim
  | t k => rfl

theorem TPt.NotT.elim' {b : TPt} {k : ℕ} (h : b.NotT) (e : TPt.t k = b) {α : Prop} : α := by
  subst e; exact h.elim

theorem TPt.NotS.elim'' {b : TPt} {k : ℕ} (h : b.NotS) (e : TPt.s k = b) {α : Prop} : α := by
  subst e; exact h.elim

theorem notT_or (b : TPt) : b.NotT ∨ ∃ k, b = .t k := by
  cases b with
  | t k => exact Or.inr ⟨k, rfl⟩
  | _ => exact Or.inl trivial

theorem notS_or (b : TPt) : b.NotS ∨ ∃ k, b = .s k := by
  cases b with
  | s k => exact Or.inr ⟨k, rfl⟩
  | _ => exact Or.inl trivial

theorem tangleCompF_of_notT {πf πg : TPt → TPt} {b : TPt} (h : (πf b).NotT) : tangleCompF πf πg b = πf b := by
  unfold tangleCompF
  split
  · next k hk => rw [hk] at h; exact h.elim
  · rfl

theorem tangleCompF_of_t {πf πg : TPt → TPt} {b : TPt} {k : ℕ} (h : πf b = .t k) (h2 : (πg (.s k)).NotS) :
    tangleCompF πf πg b = πg (.s k) := by
  unfold tangleCompF
  rw [h]
  dsimp only
  split
  · next j hj => rw [hj] at h2; exact h2.elim
  · rfl

theorem tangleCompF_of_ts {πf πg : TPt → TPt} {b : TPt} {k j : ℕ} (h : πf b = .t k) (h2 : πg (.s k) = .s j) :
    tangleCompF πf πg b = πf (.t j) := by
  unfold tangleCompF
  rw [h]
  dsimp only
  rw [h2]

theorem tangleCompG_of_notS {πf πg : TPt → TPt} {b : TPt} (h : (πg b).NotS) : tangleCompG πf πg b = πg b := by
  unfold tangleCompG
  split
  · next k hk => rw [hk] at h; exact h.elim
  · rfl

theorem tangleCompG_of_s {πf πg : TPt → TPt} {b : TPt} {k : ℕ} (h : πg b = .s k) (h2 : (πf (.t k)).NotT) :
    tangleCompG πf πg b = πf (.t k) := by
  unfold tangleCompG
  rw [h]
  dsimp only
  split
  · next j hj => rw [hj] at h2; exact h2.elim
  · rfl

theorem tangleCompG_of_st {πf πg : TPt → TPt} {b : TPt} {k j : ℕ} (h : πg b = .s k) (h2 : πf (.t k) = .t j) :
    tangleCompG πf πg b = πg (.s j) := by
  unfold tangleCompG
  rw [h]
  dsimp only
  rw [h2]

/-- **A boundary point of the first part on the path of the boundary point `B` of the composite.** -/
def OnF (f g : CExpr S) (o : ℕ) (πf πg : TPt → TPt) (B p : TPt) : Prop :=
  (FExt (ws := ws) f o B ∧ (p = B ∨ p = πf B ∨
    ∃ k j, πf B = .t k ∧ πg (.s k) = .s j ∧ (p = .t j ∨ p = πf (.t j)))) ∨
  (GExt (ws := ws) f g o B ∧ ∃ k, πg B = .s k ∧ (p = .t k ∨ p = πf (.t k)))

/-- **A boundary point of the second part on the path of the boundary point `B` of the composite.** -/
def OnG (f g : CExpr S) (o : ℕ) (πf πg : TPt → TPt) (B p : TPt) : Prop :=
  (FExt (ws := ws) f o B ∧ ∃ k, πf B = .t k ∧ (p = .s k ∨ p = πg (.s k))) ∨
  (GExt (ws := ws) f g o B ∧ (p = B ∨ p = πg B ∨
    ∃ k j, πg B = .s k ∧ πf (.t k) = .t j ∧ (p = .s j ∨ p = πg (.s j))))

theorem tgt_letter_of {c : CExpr S} {o' k : ℕ} {x : ℕ × ℕ} {a : Bool} (h : (runTgt ws c o')[k]? = some (x, a)) :
    (TPt.t k).letter ws c o' = x := by
  simp [TPt.letter, tgtL, List.getD_eq_getElem?_getD, h]

theorem src_letter_of {c : CExpr S} {o' k : ℕ} {x : ℕ × ℕ} {a : Bool} (h : (runSrc ws c o')[k]? = some (x, a)) :
    (TPt.s k).letter ws c o' = x := by
  simp [TPt.letter, srcLs, List.getD_eq_getElem?_getD, h]

section Main

variable {πf πg : TPt → TPt} (hf : Tangle ws f o πf) (hg : Tangle ws g (o + leafCount f) πg)
  (hm : (runTgt ws f o).length = (runSrc ws g (o + leafCount f)).length)
  (hC : (∀ k, k < (runTgt ws f o).length → (πf (.t k)).NotT) ∨
    (∀ k, k < (runSrc ws g (o + leafCount f)).length → (πg (.s k)).NotS))
include hf hg hm hC

/-- The place `k` of the target of `f` and of the source of `g` lie on one run of the composite. -/
theorem comp_zip_link {k : ℕ} (hk : k < (runTgt ws f o).length) :
    LinkedAt ws (.comp f g) o ((TPt.t k).letter ws f o) ((TPt.s k).letter ws g (o + leafCount f)) :=
  linkedAt_zipL (by rw [length_tgtL]; exact hk) (by rw [length_srcLs, ← hm]; exact hk)

/-- **The path of a boundary point of the first part** (the cases of `tangleCompF`). -/
theorem tangleCompF_cases {b : TPt} (hb : FExt (ws := ws) f o b) :
    ((πf b).NotT ∧ FExt (ws := ws) f o (πf b) ∧ tangleCompF πf πg b = πf b) ∨
    (∃ k, πf b = .t k ∧ k < (runTgt ws f o).length ∧ (πg (.s k)).NotS ∧ GExt (ws := ws) f g o (πg (.s k)) ∧
      tangleCompF πf πg b = πg (.s k)) ∨
    (∃ k j, πf b = .t k ∧ k < (runTgt ws f o).length ∧ πg (.s k) = .s j ∧ j < (runTgt ws f o).length ∧
      (πf (.t j)).NotT ∧ FExt (ws := ws) f o (πf (.t j)) ∧ tangleCompF πf πg b = πf (.t j)) := by
  have hv := hf.valid b hb.1
  rcases notT_or (πf b) with h1 | ⟨k, h1⟩
  · exact Or.inl ⟨h1, ⟨hv, h1⟩, tangleCompF_of_notT h1⟩
  · have hk : k < (runTgt ws f o).length := by rw [h1] at hv; exact hv
    have hv2 := hg.valid (.s k) (show k < _ by rw [← hm]; exact hk)
    rcases notS_or (πg (.s k)) with h2 | ⟨j, h2⟩
    · exact Or.inr (Or.inl ⟨k, h1, hk, h2, ⟨hv2, h2⟩, tangleCompF_of_t h1 h2⟩)
    · have hj : j < (runTgt ws f o).length := by rw [h2] at hv2; rw [hm]; exact hv2
      have hv3 := hf.valid (.t j) hj
      have h3 : (πf (.t j)).NotT := by
        rcases hC with hC | hC
        · exact hC j hj
        · have := hC k (by rw [← hm]; exact hk); rw [h2] at this; exact this.elim
      exact Or.inr (Or.inr ⟨k, j, h1, hk, h2, hj, h3, ⟨hv3, h3⟩, tangleCompF_of_ts h1 h2⟩)

/-- **The path of a boundary point of the second part** (the cases of `tangleCompG`). -/
theorem tangleCompG_cases {b : TPt} (hb : GExt (ws := ws) f g o b) :
    ((πg b).NotS ∧ GExt (ws := ws) f g o (πg b) ∧ tangleCompG πf πg b = πg b) ∨
    (∃ k, πg b = .s k ∧ k < (runTgt ws f o).length ∧ (πf (.t k)).NotT ∧ FExt (ws := ws) f o (πf (.t k)) ∧
      tangleCompG πf πg b = πf (.t k)) ∨
    (∃ k j, πg b = .s k ∧ k < (runTgt ws f o).length ∧ πf (.t k) = .t j ∧ j < (runTgt ws f o).length ∧
      (πg (.s j)).NotS ∧ GExt (ws := ws) f g o (πg (.s j)) ∧ tangleCompG πf πg b = πg (.s j)) := by
  have hv := hg.valid b hb.1
  rcases notS_or (πg b) with h1 | ⟨k, h1⟩
  · exact Or.inl ⟨h1, ⟨hv, h1⟩, tangleCompG_of_notS h1⟩
  · have hk : k < (runTgt ws f o).length := by rw [h1] at hv; rw [hm]; exact hv
    have hv2 := hf.valid (.t k) hk
    rcases notT_or (πf (.t k)) with h2 | ⟨j, h2⟩
    · exact Or.inr (Or.inl ⟨k, h1, hk, h2, ⟨hv2, h2⟩, tangleCompG_of_s h1 h2⟩)
    · have hj : j < (runTgt ws f o).length := by rw [h2] at hv2; exact hv2
      have hv3 := hg.valid (.s j) (show j < _ by rw [← hm]; exact hj)
      have h3 : (πg (.s j)).NotS := by
        rcases hC with hC | hC
        · have := hC k hk; rw [h2] at this; exact this.elim
        · exact hC j (by rw [← hm]; exact hj)
      exact Or.inr (Or.inr ⟨k, j, h1, hk, h2, hj, h3, ⟨hv3, h3⟩, tangleCompG_of_st h1 h2⟩)

theorem FExt.tangleCompPi {b : TPt} (hb : FExt (ws := ws) f o b) :
    tangleCompPi (o + leafCount f) πf πg b = tangleCompF πf πg b := tangleCompPi_F hb.lt hb.2

theorem GExt.tangleCompPi {b : TPt} (hb : GExt (ws := ws) f g o b) :
    tangleCompPi (o + leafCount f) πf πg b = tangleCompG πf πg b := tangleCompPi_G hb.ge hb.2

/-- **The partner in the composite of a boundary point of the first part**, its partner back, and the run joining
them. -/
theorem comp_F_facts {b : TPt} (hb : FExt (ws := ws) f o b) :
    (tangleCompPi (o + leafCount f) πf πg b).Valid ws (.comp f g) o ∧
    tangleCompPi (o + leafCount f) πf πg (tangleCompPi (o + leafCount f) πf πg b) = b ∧
    tangleCompPi (o + leafCount f) πf πg b ≠ b ∧
    LinkedAt ws (.comp f g) o (b.letter ws (.comp f g) o)
      ((tangleCompPi (o + leafCount f) πf πg b).letter ws (.comp f g) o) := by
  rw [hb.tangleCompPi hf hg hm hC]
  have hbv := hb.1
  rcases tangleCompF_cases hf hg hm hC hb with ⟨h1, he, hc⟩ | ⟨k, h1, hk, h2, he, hc⟩ |
      ⟨k, j, h1, hk, h2, hj, h3, he, hc⟩ <;> rw [hc]
  · refine ⟨he.valid, ?_, hf.ne b hbv, ?_⟩
    · rw [he.tangleCompPi hf hg hm hC, tangleCompF_of_notT (by rw [hf.invol b hbv]; exact hb.2), hf.invol b hbv]
    · rw [hb.letter, he.letter]; exact (hf.link b hbv).comp_left
  · refine ⟨he.valid, ?_, ?_, ?_⟩
    · rw [he.tangleCompPi hf hg hm hC]
      have hsv : (TPt.s k).Valid ws g (o + leafCount f) := by show k < _; rw [← hm]; exact hk
      have e1 := hg.invol (.s k) hsv
      rw [tangleCompG_of_s e1 (by rw [← h1, hf.invol b hbv]; exact hb.2), ← h1, hf.invol b hbv]
    · exact fun h => fext_gext_ne hb (h ▸ he) rfl
    · rw [hb.letter, he.letter]
      have l1 := (hf.link b hbv).comp_left (g := g)
      rw [h1] at l1
      exact l1.trans' ((comp_zip_link hf hg hm hC hk).trans' (hg.link (.s k) (by show k < _; rw [← hm]; exact hk)).comp_right)
  · have hsk : (TPt.s k).Valid ws g (o + leafCount f) := by show k < _; rw [← hm]; exact hk
    have hsj : (TPt.s j).Valid ws g (o + leafCount f) := by show j < _; rw [← hm]; exact hj
    have hbk : πf (.t k) = b := by rw [← h1, hf.invol b hbv]
    have hjk : πg (.s j) = .s k := by rw [← h2, hg.invol _ hsk]
    refine ⟨he.valid, ?_, ?_, ?_⟩
    · rw [he.tangleCompPi hf hg hm hC, tangleCompF_of_ts (hf.invol _ hj) hjk, hbk]
    · intro h
      have e1 : πf (πf (.t j)) = πf b := by rw [h]
      rw [hf.invol (.t j) hj, h1] at e1
      cases e1
      exact hg.ne _ hsk h2
    · rw [hb.letter, he.letter]
      have l1 := (hf.link b hbv).comp_left (g := g)
      rw [h1] at l1
      have l2 := (hg.link (.s k) hsk).comp_right (f := f) (o := o)
      rw [h2] at l2
      exact l1.trans' ((comp_zip_link hf hg hm hC hk).trans' (l2.trans'
        ((comp_zip_link hf hg hm hC hj).symm'.trans' (hf.link (.t j) hj).comp_left)))

/-- **The partner in the composite of a boundary point of the second part**, its partner back, and the run joining
them. -/
theorem comp_G_facts {b : TPt} (hb : GExt (ws := ws) f g o b) :
    (tangleCompPi (o + leafCount f) πf πg b).Valid ws (.comp f g) o ∧
    tangleCompPi (o + leafCount f) πf πg (tangleCompPi (o + leafCount f) πf πg b) = b ∧
    tangleCompPi (o + leafCount f) πf πg b ≠ b ∧
    LinkedAt ws (.comp f g) o (b.letter ws (.comp f g) o)
      ((tangleCompPi (o + leafCount f) πf πg b).letter ws (.comp f g) o) := by
  rw [hb.tangleCompPi hf hg hm hC]
  have hbv := hb.1
  rcases tangleCompG_cases hf hg hm hC hb with ⟨h1, he, hc⟩ | ⟨k, h1, hk, h2, he, hc⟩ |
      ⟨k, j, h1, hk, h2, hj, h3, he, hc⟩ <;> rw [hc]
  · refine ⟨he.valid, ?_, hg.ne b hbv, ?_⟩
    · rw [he.tangleCompPi hf hg hm hC, tangleCompG_of_notS (by rw [hg.invol b hbv]; exact hb.2), hg.invol b hbv]
    · rw [hb.letter, he.letter]; exact (hg.link b hbv).comp_right
  · have hsk : (TPt.s k).Valid ws g (o + leafCount f) := by show k < _; rw [← hm]; exact hk
    refine ⟨he.valid, ?_, ?_, ?_⟩
    · rw [he.tangleCompPi hf hg hm hC]
      have e1 := hf.invol (.t k) hk
      rw [tangleCompF_of_t e1 (by rw [← h1, hg.invol b hbv]; exact hb.2), ← h1, hg.invol b hbv]
    · exact fun h => fext_gext_ne (h ▸ he) hb rfl
    · rw [hb.letter, he.letter]
      have l1 := (hg.link b hbv).comp_right (f := f) (o := o)
      rw [h1] at l1
      exact l1.trans' ((comp_zip_link hf hg hm hC hk).symm'.trans' (hf.link (.t k) hk).comp_left)
  · have hsk : (TPt.s k).Valid ws g (o + leafCount f) := by show k < _; rw [← hm]; exact hk
    have hsj : (TPt.s j).Valid ws g (o + leafCount f) := by show j < _; rw [← hm]; exact hj
    have hbk : πg (.s k) = b := by rw [← h1, hg.invol b hbv]
    have hjk : πf (.t j) = .t k := by rw [← h2, hf.invol (.t k) hk]
    refine ⟨he.valid, ?_, ?_, ?_⟩
    · rw [he.tangleCompPi hf hg hm hC, tangleCompG_of_st (hg.invol _ hsj) hjk, hbk]
    · intro h
      have e1 : πg (πg (.s j)) = πg b := by rw [h]
      rw [hg.invol _ hsj, h1] at e1
      cases e1
      exact hf.ne (.t k) hk h2
    · rw [hb.letter, he.letter]
      have l1 := (hg.link b hbv).comp_right (f := f) (o := o)
      rw [h1] at l1
      have l2 := (hf.link (.t k) hk).comp_left (g := g)
      rw [h2] at l2
      exact l1.trans' ((comp_zip_link hf hg hm hC hk).symm'.trans' (l2.trans'
        ((comp_zip_link hf hg hm hC hj).trans' (hg.link (.s j) hsj).comp_right)))

/-! ### Every letter lies on the run of a boundary point -/

theorem comp_iface_f {k : ℕ} (hk : k < (runTgt ws f o).length) :
    ∃ B : TPt, B.Valid ws (.comp f g) o ∧
      LinkedAt ws (.comp f g) o ((TPt.t k).letter ws f o) (B.letter ws (.comp f g) o) := by
  have hsk : (TPt.s k).Valid ws g (o + leafCount f) := by show k < _; rw [← hm]; exact hk
  have z := comp_zip_link hf hg hm hC hk
  have hv2 := hg.valid (.s k) hsk
  rcases notS_or (πg (.s k)) with h2 | ⟨j, h2⟩
  · have he : GExt (ws := ws) f g o (πg (.s k)) := ⟨hv2, h2⟩
    exact ⟨_, he.valid, by rw [he.letter]; exact z.trans' (hg.link _ hsk).comp_right⟩
  · have hj : j < (runTgt ws f o).length := by rw [h2] at hv2; rw [hm]; exact hv2
    have hsj : (TPt.s j).Valid ws g (o + leafCount f) := by show j < _; rw [← hm]; exact hj
    have h3 : (πf (.t j)).NotT := by
      rcases hC with hC | hC
      · exact hC j hj
      · have := hC k (by rw [← hm]; exact hk); rw [h2] at this; exact this.elim
    have he : FExt (ws := ws) f o (πf (.t j)) := ⟨hf.valid _ hj, h3⟩
    have l2 := (hg.link (.s k) hsk).comp_right (f := f) (o := o)
    rw [h2] at l2
    exact ⟨_, he.valid, by
      rw [he.letter]
      exact z.trans' (l2.trans' ((comp_zip_link hf hg hm hC hj).symm'.trans' (hf.link (.t j) hj).comp_left))⟩

theorem comp_cover {x : ℕ × ℕ} (hx : LetterAt ws (.comp f g) o x) :
    ∃ b : TPt, b.Valid ws (.comp f g) o ∧ LinkedAt ws (.comp f g) o x (b.letter ws (.comp f g) o) := by
  rcases letterAt_comp.mp hx with hx | hx
  · obtain ⟨b, hb, hl⟩ := hf.cover x hx
    rcases notT_or b with hn | ⟨k, rfl⟩
    · have he : FExt (ws := ws) f o b := ⟨hb, hn⟩
      exact ⟨b, he.valid, by rw [he.letter]; exact hl.comp_left⟩
    · obtain ⟨B, hB, hl'⟩ := comp_iface_f hf hg hm hC hb
      exact ⟨B, hB, hl.comp_left.trans' hl'⟩
  · obtain ⟨b, hb, hl⟩ := hg.cover x hx
    rcases notS_or b with hn | ⟨k, rfl⟩
    · have he : GExt (ws := ws) f g o b := ⟨hb, hn⟩
      exact ⟨b, he.valid, by rw [he.letter]; exact hl.comp_right⟩
    · have hk : k < (runTgt ws f o).length := by rw [hm]; exact hb
      obtain ⟨B, hB, hl'⟩ := comp_iface_f hf hg hm hC hk
      exact ⟨B, hB, hl.comp_right.trans' ((comp_zip_link hf hg hm hC hk).symm'.trans' hl')⟩

/-! ### The labels of the composite -/

theorem onF_pi {B p : TPt} (h : OnF (ws := ws) f g o πf πg B p) :
    OnF (ws := ws) f g o πf πg B (πf p) := by
  rcases h with ⟨hB, rfl | rfl | ⟨k, j, h1, h2, rfl | rfl⟩⟩ | ⟨hB, k, h1, rfl | rfl⟩
  · exact Or.inl ⟨hB, Or.inr (Or.inl rfl)⟩
  · exact Or.inl ⟨hB, Or.inl (hf.invol _ hB.1)⟩
  · exact Or.inl ⟨hB, Or.inr (Or.inr ⟨k, j, h1, h2, Or.inr rfl⟩)⟩
  · have hk : k < (runTgt ws f o).length := by have := hf.valid _ hB.1; rw [h1] at this; exact this
    have hj : (TPt.t j).Valid ws f o := by
      have := hg.valid (.s k) (show k < _ by rw [← hm]; exact hk); rw [h2] at this
      show j < _; rw [hm]; exact this
    exact Or.inl ⟨hB, Or.inr (Or.inr ⟨k, j, h1, h2, Or.inl (hf.invol _ hj)⟩)⟩
  · exact Or.inr ⟨hB, k, h1, Or.inr rfl⟩
  · have hk : (TPt.t k).Valid ws f o := by
      have := hg.valid _ hB.1; rw [h1] at this; show k < _; rw [hm]; exact this
    exact Or.inr ⟨hB, k, h1, Or.inl (hf.invol _ hk)⟩

theorem onF_pi_iff {B p : TPt} (hp : p.Valid ws f o) :
    OnF (ws := ws) f g o πf πg B (πf p) ↔ OnF (ws := ws) f g o πf πg B p := by
  refine ⟨fun h => ?_, onF_pi hf hg hm hC⟩
  have := onF_pi hf hg hm hC h
  rwa [hf.invol p hp] at this

theorem onG_pi {B p : TPt} (h : OnG (ws := ws) f g o πf πg B p) :
    OnG (ws := ws) f g o πf πg B (πg p) := by
  rcases h with ⟨hB, k, h1, rfl | rfl⟩ | ⟨hB, rfl | rfl | ⟨k, j, h1, h2, rfl | rfl⟩⟩
  · exact Or.inl ⟨hB, k, h1, Or.inr rfl⟩
  · have hk : (TPt.s k).Valid ws g (o + leafCount f) := by
      have := hf.valid _ hB.1; rw [h1] at this; show k < _; rw [← hm]; exact this
    exact Or.inl ⟨hB, k, h1, Or.inl (hg.invol _ hk)⟩
  · exact Or.inr ⟨hB, Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨hB, Or.inl (hg.invol _ hB.1)⟩
  · exact Or.inr ⟨hB, Or.inr (Or.inr ⟨k, j, h1, h2, Or.inr rfl⟩)⟩
  · have hk : k < (runTgt ws f o).length := by have := hg.valid _ hB.1; rw [h1] at this; rw [hm]; exact this
    have hj : (TPt.s j).Valid ws g (o + leafCount f) := by
      have := hf.valid (.t k) hk; rw [h2] at this; show j < _; rw [← hm]; exact this
    exact Or.inr ⟨hB, Or.inr (Or.inr ⟨k, j, h1, h2, Or.inl (hg.invol _ hj)⟩)⟩

theorem onG_pi_iff {B p : TPt} (hp : p.Valid ws g (o + leafCount f)) :
    OnG (ws := ws) f g o πf πg B (πg p) ↔ OnG (ws := ws) f g o πf πg B p := by
  refine ⟨fun h => ?_, onG_pi hf hg hm hC⟩
  have := onG_pi hf hg hm hC h
  rwa [hg.invol p hp] at this

theorem notT_of_back {k j : ℕ} (hk : k < (runTgt ws f o).length) (h2 : πg (.s k) = .s j)
    (hj : j < (runTgt ws f o).length) : (πf (.t j)).NotT := by
  rcases hC with hC | hC
  · exact hC j hj
  · have := hC k (by rw [← hm]; exact hk); rw [h2] at this; exact this.elim

theorem notS_of_back {k j : ℕ} (hk : k < (runTgt ws f o).length) (h2 : πf (.t k) = .t j)
    (hj : j < (runTgt ws f o).length) : (πg (.s j)).NotS := by
  rcases hC with hC | hC
  · have := hC k hk; rw [h2] at this; exact this.elim
  · exact hC j (by rw [← hm]; exact hj)

theorem onF_t_iff_onG_s {B : TPt} {k : ℕ} (hk : k < (runTgt ws f o).length) :
    OnF (ws := ws) f g o πf πg B (.t k) ↔ OnG (ws := ws) f g o πf πg B (.s k) := by
  constructor
  · rintro (⟨hB, h | h | ⟨k', j, h1, h2, h | h⟩⟩ | ⟨hB, k', h1, h | h⟩)
    · exact hB.2.elim' h
    · exact Or.inl ⟨hB, k, h.symm, Or.inl rfl⟩
    · cases h; exact Or.inl ⟨hB, k', h1, Or.inr h2.symm⟩
    · have hk' : k' < (runTgt ws f o).length := by have := hf.valid _ hB.1; rw [h1] at this; exact this
      have hj : j < (runTgt ws f o).length := by
        have := hg.valid (.s k') (show k' < _ by rw [← hm]; exact hk'); rw [h2] at this; rw [hm]; exact this
      have := notT_of_back hf hg hm hC hk' h2 hj
      rw [← h] at this; exact this.elim
    · cases h; exact Or.inr ⟨hB, Or.inr (Or.inl h1.symm)⟩
    · have hk' : k' < (runTgt ws f o).length := by
        have := hg.valid _ hB.1; rw [h1] at this; rw [hm]; exact this
      exact Or.inr ⟨hB, Or.inr (Or.inr ⟨k', k, h1, h.symm, Or.inl rfl⟩)⟩
  · rintro (⟨hB, k', h1, h | h⟩ | ⟨hB, h | h | ⟨k', j, h1, h2, h | h⟩⟩)
    · cases h; exact Or.inl ⟨hB, Or.inr (Or.inl h1.symm)⟩
    · exact Or.inl ⟨hB, Or.inr (Or.inr ⟨k', k, h1, h.symm, Or.inl rfl⟩)⟩
    · exact hB.2.elim'' h
    · exact Or.inr ⟨hB, k, h.symm, Or.inl rfl⟩
    · cases h; exact Or.inr ⟨hB, k', h1, Or.inr h2.symm⟩
    · have hk' : k' < (runTgt ws f o).length := by
        have := hg.valid _ hB.1; rw [h1] at this; rw [hm]; exact this
      have hj : j < (runTgt ws f o).length := by have := hf.valid (.t k') hk'; rw [h2] at this; exact this
      have := notS_of_back hf hg hm hC hk' h2 hj
      rw [← h] at this; exact this.elim

theorem onF_ext_iff {b B : TPt} (hb : FExt (ws := ws) f o b) (hB : B.Valid ws (.comp f g) o) :
    OnF (ws := ws) f g o πf πg B b ↔ B = b ∨ B = tangleCompPi (o + leafCount f) πf πg b := by
  have hbF := comp_F_facts hf hg hm hC hb
  constructor
  · rintro (⟨hBF, h | h | ⟨k, j, h1, h2, h | h⟩⟩ | ⟨hBG, k, h1, h | h⟩)
    · exact Or.inl h.symm
    · have e : tangleCompPi (o + leafCount f) πf πg B = b := by
        rw [hBF.tangleCompPi hf hg hm hC, tangleCompF_of_notT (h ▸ hb.2), h]
      right; rw [← e, (comp_F_facts hf hg hm hC hBF).2.1]
    · exact hb.2.elim' h.symm
    · have e : tangleCompPi (o + leafCount f) πf πg B = b := by
        rw [hBF.tangleCompPi hf hg hm hC, tangleCompF_of_ts h1 h2, h]
      right; rw [← e, (comp_F_facts hf hg hm hC hBF).2.1]
    · exact hb.2.elim' h.symm
    · have e : tangleCompPi (o + leafCount f) πf πg B = b := by
        rw [hBG.tangleCompPi hf hg hm hC, tangleCompG_of_s h1 (h ▸ hb.2), h]
      right; rw [← e, (comp_G_facts hf hg hm hC hBG).2.1]
  · rintro (rfl | rfl)
    · exact Or.inl ⟨hb, Or.inl rfl⟩
    · have e := hbF.2.1
      rcases comp_valid_iff.mp hB with hBF | hBG
      · rw [hBF.tangleCompPi hf hg hm hC] at e
        rcases tangleCompF_cases hf hg hm hC hBF with ⟨-, -, hc⟩ | ⟨k, h1, hk, h2, he, hc⟩ |
            ⟨k, j, h1, hk, h2, hj, h3, he, hc⟩ <;> rw [hc] at e
        · exact Or.inl ⟨hBF, Or.inr (Or.inl e.symm)⟩
        · exact (fext_gext_ne hb he e.symm).elim
        · exact Or.inl ⟨hBF, Or.inr (Or.inr ⟨k, j, h1, h2, Or.inr e.symm⟩)⟩
      · rw [hBG.tangleCompPi hf hg hm hC] at e
        rcases tangleCompG_cases hf hg hm hC hBG with ⟨-, he, hc⟩ | ⟨k, h1, hk, h2, he, hc⟩ |
            ⟨k, j, h1, hk, h2, hj, h3, he, hc⟩ <;> rw [hc] at e
        · exact (fext_gext_ne hb he e.symm).elim
        · exact Or.inr ⟨hBG, k, h1, Or.inr e.symm⟩
        · exact (fext_gext_ne hb he e.symm).elim

theorem onG_ext_iff {b B : TPt} (hb : GExt (ws := ws) f g o b) (hB : B.Valid ws (.comp f g) o) :
    OnG (ws := ws) f g o πf πg B b ↔ B = b ∨ B = tangleCompPi (o + leafCount f) πf πg b := by
  have hbG := comp_G_facts hf hg hm hC hb
  constructor
  · rintro (⟨hBF, k, h1, h | h⟩ | ⟨hBG, h | h | ⟨k, j, h1, h2, h | h⟩⟩)
    · exact hb.2.elim'' h.symm
    · have e : tangleCompPi (o + leafCount f) πf πg B = b := by
        rw [hBF.tangleCompPi hf hg hm hC, tangleCompF_of_t h1 (h ▸ hb.2), h]
      right; rw [← e, (comp_F_facts hf hg hm hC hBF).2.1]
    · exact Or.inl h.symm
    · have e : tangleCompPi (o + leafCount f) πf πg B = b := by
        rw [hBG.tangleCompPi hf hg hm hC, tangleCompG_of_notS (h ▸ hb.2), h]
      right; rw [← e, (comp_G_facts hf hg hm hC hBG).2.1]
    · exact hb.2.elim'' h.symm
    · have e : tangleCompPi (o + leafCount f) πf πg B = b := by
        rw [hBG.tangleCompPi hf hg hm hC, tangleCompG_of_st h1 h2, h]
      right; rw [← e, (comp_G_facts hf hg hm hC hBG).2.1]
  · rintro (rfl | rfl)
    · exact Or.inr ⟨hb, Or.inl rfl⟩
    · have e := hbG.2.1
      rcases comp_valid_iff.mp hB with hBF | hBG
      · rw [hBF.tangleCompPi hf hg hm hC] at e
        rcases tangleCompF_cases hf hg hm hC hBF with ⟨-, he, hc⟩ | ⟨k, h1, hk, h2, he, hc⟩ |
            ⟨k, j, h1, hk, h2, hj, h3, he, hc⟩ <;> rw [hc] at e
        · exact (fext_gext_ne he hb e).elim
        · exact Or.inl ⟨hBF, k, h1, Or.inr e.symm⟩
        · exact (fext_gext_ne he hb e).elim
      · rw [hBG.tangleCompPi hf hg hm hC] at e
        rcases tangleCompG_cases hf hg hm hC hBG with ⟨-, -, hc⟩ | ⟨k, h1, hk, h2, he, hc⟩ |
            ⟨k, j, h1, hk, h2, hj, h3, he, hc⟩ <;> rw [hc] at e
        · exact Or.inr ⟨hBG, Or.inr (Or.inl e.symm)⟩
        · exact (fext_gext_ne he hb e).elim
        · exact Or.inr ⟨hBG, Or.inr (Or.inr ⟨k, j, h1, h2, Or.inr e.symm⟩)⟩

/-- **A composite of two tangles is a tangle**, when the first pairs no two places of its target or the second no
two places of its source. -/
theorem Tangle.comp : Tangle ws (.comp f g) o (tangleCompPi (o + leafCount f) πf πg) := by
  set o' := o + leafCount f
  set πC := tangleCompPi o' πf πg
  have hfacts : ∀ b, b.Valid ws (.comp f g) o → (πC b).Valid ws (.comp f g) o ∧ πC (πC b) = b ∧ πC b ≠ b ∧
      LinkedAt ws (.comp f g) o (b.letter ws (.comp f g) o) ((πC b).letter ws (.comp f g) o) := by
    intro b hb
    rcases comp_valid_iff.mp hb with h | h
    · exact comp_F_facts hf hg hm hC h
    · exact comp_G_facts hf hg hm hC h
  refine ⟨fun b hb => (hfacts b hb).1, fun b hb => (hfacts b hb).2.1, fun b hb => (hfacts b hb).2.2.1,
    fun b hb => (hfacts b hb).2.2.2, fun x hx => comp_cover hf hg hm hC hx, ?_⟩
  obtain ⟨Lf, hLf, hLfb⟩ := hf.lab
  obtain ⟨Lg, hLg, hLgb⟩ := hg.lab
  refine ⟨fun x B => B.Valid ws (.comp f g) o ∧
    (if x.1 < o' then ∃ p, Lf x p ∧ OnF (ws := ws) f g o πf πg B p
      else ∃ p, Lg x p ∧ OnG (ws := ws) f g o πf πg B p), ?_, ?_⟩
  · intro x y hxy
    obtain ⟨φ, hj⟩ := hxy
    rcases hj with hj | hj | ⟨k, a, b, hx, hy, -⟩
    · have hr := joinsAt_range f o ⟨φ, hj⟩
      have e := hLf x y ⟨φ, hj⟩
      funext B
      dsimp only
      rw [if_pos (show x.1 < o' by omega), if_pos (show y.1 < o' by omega), e]
    · have hr := joinsAt_range g o' ⟨φ, hj⟩
      have e := hLg x y ⟨φ, hj⟩
      funext B
      dsimp only
      rw [if_neg (show ¬ x.1 < o' by omega), if_neg (show ¬ y.1 < o' by omega), e]
    · have hk : k < (runTgt ws f o).length := (List.getElem?_eq_some_iff.mp hx).1
      have hsk : (TPt.s k).Valid ws g o' := (List.getElem?_eq_some_iff.mp hy).1
      have ex := tgt_letter_of hx
      have ey := src_letter_of hy
      have rx := letter_range (show (TPt.t k).Valid ws f o from hk)
      have ry := letter_range hsk
      rw [ex] at rx; rw [ey] at ry
      funext B
      dsimp only
      rw [if_pos (show x.1 < o' by omega), if_neg (show ¬ y.1 < o' by omega)]
      rw [← ex, ← ey, hLfb (.t k) hk, hLgb _ hsk]
      apply propext
      simp only [tanglePair]
      constructor
      · rintro ⟨hB, p, rfl | rfl, hp⟩
        · exact ⟨hB, _, Or.inl rfl, (onF_t_iff_onG_s hf hg hm hC hk).mp hp⟩
        · exact ⟨hB, _, Or.inl rfl, (onF_t_iff_onG_s hf hg hm hC hk).mp ((onF_pi_iff (p := .t k) hf hg hm hC hk).mp hp)⟩
      · rintro ⟨hB, p, rfl | rfl, hp⟩
        · exact ⟨hB, _, Or.inl rfl, (onF_t_iff_onG_s hf hg hm hC hk).mpr hp⟩
        · exact ⟨hB, _, Or.inl rfl, (onF_t_iff_onG_s hf hg hm hC hk).mpr ((onG_pi_iff hf hg hm hC hsk).mp hp)⟩
  · intro b hb
    funext B
    have hv := (hfacts b hb).1
    dsimp only
    apply propext
    rcases comp_valid_iff.mp hb with hbF | hbG
    · have hr := letter_range hbF.1
      rw [hbF.letter, if_pos (show (b.letter ws f o).1 < o' by omega), hLfb _ hbF.1]
      simp only [tanglePair]
      constructor
      · rintro ⟨hB, p, rfl | rfl, hp⟩
        · exact (onF_ext_iff hf hg hm hC hbF hB).mp hp
        · exact (onF_ext_iff hf hg hm hC hbF hB).mp ((onF_pi_iff hf hg hm hC hbF.1).mp hp)
      · intro h
        have hB : B.Valid ws (.comp f g) o := by rcases h with rfl | rfl; exacts [hb, hv]
        exact ⟨hB, b, Or.inl rfl, (onF_ext_iff hf hg hm hC hbF hB).mpr h⟩
    · have hr : o' ≤ (b.letter ws g o').1 := (letter_range hbG.1).1
      rw [hbG.letter, if_neg (show ¬ (b.letter ws g o').1 < o' by omega), hLgb _ hbG.1]
      simp only [tanglePair]
      constructor
      · rintro ⟨hB, p, rfl | rfl, hp⟩
        · exact (onG_ext_iff hf hg hm hC hbG hB).mp hp
        · exact (onG_ext_iff hf hg hm hC hbG hB).mp ((onG_pi_iff hf hg hm hC hbG.1).mp hp)
      · intro h
        have hB : B.Valid ws (.comp f g) o := by rcases h with rfl | rfl; exacts [hb, hv]
        exact ⟨hB, b, Or.inl rfl, (onG_ext_iff hf hg hm hC hbG hB).mpr h⟩

end Main

end Comp

end SymPlGH.Paper.Section14Record

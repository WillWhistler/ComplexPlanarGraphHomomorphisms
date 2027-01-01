module

public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowAnchor
public import SymPlGH.Paper.Section14RecordPlusRunsGraph

/-!
# The runs of a compressed expression in its strand graph (Section 14.10, Lemmas 14.40 and 14.46)

Every letter of a compressed expression, at the source or the target of one of its leaves, carries a position whose
origin, read in the whole expression, is a letter of its input, a turn slot, a text variable, or the output of an
occurrence (`letterOrigs`: the origins of the outputs of a leaf, carried through the composites and the tensor
products as `outOrigins` carries them). Two letters next to each other on a run (`RunJoins`) have origins joined in the
strand graph by a path whose inner nodes are no input letters, or one of them is the output of an occurrence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-! ## The origins of the letters -/

/-- **The origins of the letters of a leaf**: the letter `k` of its source has the origin `inp k`, the letter `k` of
its target the origin `k` of its outputs. -/
def leafOrigs (c : CExpr R.signature) (vb tb o : ℕ) : List ((ℕ × ℕ) × PosSrc) :=
  ((runSrc ws c o).map Prod.fst).zip ((List.range (inLen ws c)).map PosSrc.inp) ++
    ((runTgt ws c o).map Prod.fst).zip (outOrigins X ws letterCup tabOrig c vb tb)

/-- **The origins of the letters of an expression** whose variables start at `vb`, whose turn slots start at `tb` and
whose first leaf is `o`, read in the expression: those of the second factor of a composite through the outputs of the
first, those of the second factor of a tensor product after the input of the first. -/
def letterOrigs : CExpr R.signature → ℕ → ℕ → ℕ → List ((ℕ × ℕ) × PosSrc)
  | .comp f g, vb, tb, o => letterOrigs f vb tb o ++
      (letterOrigs g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f)).map
        fun p => (p.1, PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.2)
  | .tensor f g, vb, tb, o => letterOrigs f vb tb o ++
      (letterOrigs g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f)).map
        fun p => (p.1, PosSrc.shiftInp (inLen ws f) p.2)
  | .occ k, vb, tb, o => leafOrigs X ws letterCup tabOrig (.occ k) vb tb o
  | .read a, vb, tb, o => leafOrigs X ws letterCup tabOrig (.read a) vb tb o
  | .select ls, vb, tb, o => leafOrigs X ws letterCup tabOrig (.select ls) vb tb o
  | .identity q, vb, tb, o => leafOrigs X ws letterCup tabOrig (.identity q) vb tb o
  | .cup q, vb, tb, o => leafOrigs X ws letterCup tabOrig (.cup q) vb tb o
  | .cap q, vb, tb, o => leafOrigs X ws letterCup tabOrig (.cap q) vb tb o
  | .table l s t, vb, tb, o => leafOrigs X ws letterCup tabOrig (.table l s t) vb tb o

/-! ## The lengths of the letters at the ends -/

theorem length_runSrc : ∀ (c : CExpr R.signature) (o : ℕ), (runSrc ws c o).length = inLen ws c
  | .occ _, _ => by simp [runSrc, lettersAt, inLen]
  | .read _, _ => by simp [runSrc, lettersAt, inLen]
  | .select _, _ => by simp [runSrc, lettersAt, inLen]
  | .table _ _ _, _ => by simp [runSrc, lettersAt, inLen]
  | .identity _, _ => by simp [runSrc, lettersAt, inLen]
  | .cup _, _ => rfl
  | .cap _, _ => by simp [runSrc, lettersAt, inLen]
  | .comp f _, o => length_runSrc f o
  | .tensor f g, o => by simp [runSrc, inLen, length_runSrc f, length_runSrc g]

theorem length_runTgt (htab : ∀ l s t, (tabOrig l s t).length = (portWordAt ws t).length) :
    ∀ (c : CExpr R.signature) (vb tb o : ℕ),
      (runTgt ws c o).length = (outOrigins X ws letterCup tabOrig c vb tb).length
  | .occ _, _, _, _ => by simp [runTgt, outOrigins]
  | .read _, _, _, _ => rfl
  | .select _, _, _, _ => by simp [runTgt, outOrigins]
  | .table l s t, _, _, _ => by simp [runTgt, outOrigins, htab]
  | .identity _, _, _, _ => by simp [runTgt, outOrigins, lettersAt]
  | .cup _, _, _, _ => by simp [runTgt, outOrigins, lettersAt]
  | .cap _, _, _, _ => rfl
  | .comp f g, vb, tb, o => by
      simp only [runTgt, outOrigins, List.length_map]
      exact length_runTgt htab g _ _ _
  | .tensor f g, vb, tb, o => by
      simp only [runTgt, outOrigins, List.length_append, List.length_map]
      rw [length_runTgt htab f vb tb o, length_runTgt htab g _ _ _]

/-! ## The letters at the ends carry the origins of the ends -/

theorem mem_zip_getElem {α β : Type} {l₁ : List α} {l₂ : List β} (h : l₁.length = l₂.length) {k : ℕ}
    (hk : k < l₁.length) : (l₁[k], l₂[k]'(h ▸ hk)) ∈ l₁.zip l₂ := by
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp [hk, ← h], by simp⟩

theorem leafOrigs_eq (c : CExpr R.signature) (vb tb o : ℕ)
    (hc : ∀ f g, c ≠ .comp f g) (hc' : ∀ f g, c ≠ .tensor f g) :
    letterOrigs X ws letterCup tabOrig c vb tb o = leafOrigs X ws letterCup tabOrig c vb tb o := by
  cases c with
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (hc' f g)
  | _ => rfl

theorem src_mem_leafOrigs (c : CExpr R.signature) (vb tb o k : ℕ) (hk : k < (runSrc ws c o).length) :
    ((runSrc ws c o)[k].1, PosSrc.inp k) ∈ leafOrigs X ws letterCup tabOrig c vb tb o := by
  unfold leafOrigs
  refine List.mem_append_left _ ?_
  have hl : ((runSrc ws c o).map Prod.fst).length = ((List.range (inLen ws c)).map PosSrc.inp).length := by
    simp [length_runSrc]
  have h := mem_zip_getElem hl (k := k) (by simpa using hk)
  convert h using 2 <;> simp

/-- **The letter `k` of the source of an expression carries the origin `inp k`.** -/
theorem src_mem_letterOrigs : ∀ (c : CExpr R.signature) (vb tb o k : ℕ) (hk : k < (runSrc ws c o).length),
    ((runSrc ws c o)[k].1, PosSrc.inp k) ∈ letterOrigs X ws letterCup tabOrig c vb tb o
  | .comp f g, vb, tb, o, k, hk => by
      simp only [letterOrigs]
      exact List.mem_append_left _ (src_mem_letterOrigs f vb tb o k hk)
  | .tensor f g, vb, tb, o, k, hk => by
      simp only [letterOrigs]
      simp only [runSrc, List.length_append] at hk
      by_cases h : k < (runSrc ws f o).length
      · have e : (runSrc ws (.tensor f g) o)[k]'(by simp [runSrc]; omega) = (runSrc ws f o)[k] := by
          simp only [runSrc]; exact List.getElem_append_left h
        simp only [e]
        exact List.mem_append_left _ (src_mem_letterOrigs f vb tb o k h)
      · have h' : k - (runSrc ws f o).length < (runSrc ws g (o + leafCount f)).length := by omega
        have e : (runSrc ws (.tensor f g) o)[k]'(by simp [runSrc]; omega) =
            (runSrc ws g (o + leafCount f))[k - (runSrc ws f o).length] := by
          simp only [runSrc]; exact List.getElem_append_right (by omega)
        simp only [e]
        refine List.mem_append_right _ (List.mem_map.mpr ⟨_, src_mem_letterOrigs g _ _ _ _ h', ?_⟩)
        simp only [PosSrc.shiftInp, Prod.mk.injEq, true_and, PosSrc.inp.injEq]
        rw [length_runSrc] at h ⊢
        omega
  | .occ k', vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact src_mem_leafOrigs X ws letterCup tabOrig _ vb tb o k hk
  | .read a, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact src_mem_leafOrigs X ws letterCup tabOrig _ vb tb o k hk
  | .select ls, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact src_mem_leafOrigs X ws letterCup tabOrig _ vb tb o k hk
  | .identity q, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact src_mem_leafOrigs X ws letterCup tabOrig _ vb tb o k hk
  | .cup q, vb, tb, o, k, hk => by simp [runSrc] at hk
  | .cap q, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact src_mem_leafOrigs X ws letterCup tabOrig _ vb tb o k hk
  | .table l s t, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact src_mem_leafOrigs X ws letterCup tabOrig _ vb tb o k hk


theorem tgt_mem_leafOrigs (htab : ∀ l s t, (tabOrig l s t).length = (portWordAt ws t).length)
    (c : CExpr R.signature) (vb tb o k : ℕ) (hk : k < (runTgt ws c o).length) :
    ((runTgt ws c o)[k].1, (outOrigins X ws letterCup tabOrig c vb tb)[k]'(by
      rw [← length_runTgt X ws letterCup tabOrig htab c vb tb o]; exact hk)) ∈
      leafOrigs X ws letterCup tabOrig c vb tb o := by
  unfold leafOrigs
  refine List.mem_append_right _ ?_
  have hl : ((runTgt ws c o).map Prod.fst).length = (outOrigins X ws letterCup tabOrig c vb tb).length := by
    simp [length_runTgt X ws letterCup tabOrig htab c vb tb o]
  have h := mem_zip_getElem hl (k := k) (by simpa using hk)
  convert h using 2
  simp

/-- **The letter `k` of the target of an expression carries the origin `k` of its outputs.** -/
theorem tgt_mem_letterOrigs (htab : ∀ l s t, (tabOrig l s t).length = (portWordAt ws t).length) :
    ∀ (c : CExpr R.signature) (vb tb o k : ℕ) (hk : k < (runTgt ws c o).length),
    ((runTgt ws c o)[k].1, (outOrigins X ws letterCup tabOrig c vb tb)[k]'(by
      rw [← length_runTgt X ws letterCup tabOrig htab c vb tb o]; exact hk)) ∈
      letterOrigs X ws letterCup tabOrig c vb tb o
  | .comp f g, vb, tb, o, k, hk => by
      simp only [letterOrigs]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨_, tgt_mem_letterOrigs htab g _ _ _ k hk, ?_⟩)
      simp [runTgt, outOrigins]
      try rfl
  | .tensor f g, vb, tb, o, k, hk => by
      simp only [letterOrigs]
      have hf := length_runTgt X ws letterCup tabOrig htab f vb tb o
      simp only [runTgt, List.length_append] at hk
      by_cases h : k < (runTgt ws f o).length
      · have e₁ : (runTgt ws (.tensor f g) o)[k]'(by simp [runTgt]; omega) = (runTgt ws f o)[k] := by
          simp only [runTgt]; exact List.getElem_append_left h
        have e₂ : (outOrigins X ws letterCup tabOrig (.tensor f g) vb tb)[k]'(by
            rw [← length_runTgt X ws letterCup tabOrig htab]; simp [runTgt]; omega) =
            (outOrigins X ws letterCup tabOrig f vb tb)[k]'(by omega) := by
          simp only [outOrigins]; exact List.getElem_append_left (by omega)
        simp only [e₁, e₂]
        exact List.mem_append_left _ (tgt_mem_letterOrigs htab f vb tb o k h)
      · have h' : k - (runTgt ws f o).length < (runTgt ws g (o + leafCount f)).length := by omega
        have e₁ : (runTgt ws (.tensor f g) o)[k]'(by simp [runTgt]; omega) =
            (runTgt ws g (o + leafCount f))[k - (runTgt ws f o).length] := by
          simp only [runTgt]; exact List.getElem_append_right (by omega)
        have e₂ : (outOrigins X ws letterCup tabOrig (.tensor f g) vb tb)[k]'(by
            rw [← length_runTgt X ws letterCup tabOrig htab]; simp [runTgt]; omega) =
            PosSrc.shiftInp (inLen ws f) ((outOrigins X ws letterCup tabOrig g (vb + nVars f)
              (tb + nTurns X ws letterCup f))[k - (runTgt ws f o).length]'(by
                rw [← length_runTgt X ws letterCup tabOrig htab g _ _ (o + leafCount f)]; exact h')) := by
          simp only [outOrigins]
          rw [List.getElem_append_right (by rw [← hf]; omega)]
          simp [List.getElem_map, ← hf]
        simp only [e₁, e₂]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, tgt_mem_letterOrigs htab g _ _ _ _ h', rfl⟩)
  | .occ k', vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact tgt_mem_leafOrigs X ws letterCup tabOrig htab _ vb tb o k hk
  | .read a, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact tgt_mem_leafOrigs X ws letterCup tabOrig htab _ vb tb o k hk
  | .select ls, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact tgt_mem_leafOrigs X ws letterCup tabOrig htab _ vb tb o k hk
  | .identity q, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact tgt_mem_leafOrigs X ws letterCup tabOrig htab _ vb tb o k hk
  | .cup q, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact tgt_mem_leafOrigs X ws letterCup tabOrig htab _ vb tb o k hk
  | .cap q, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact tgt_mem_leafOrigs X ws letterCup tabOrig htab _ vb tb o k hk
  | .table l s t, vb, tb, o, k, hk => by
      rw [leafOrigs_eq X ws letterCup tabOrig _ vb tb o (by simp) (by simp)]
      exact tgt_mem_leafOrigs X ws letterCup tabOrig htab _ vb tb o k hk

/-! ## The leaves of the letters -/

theorem lettersAt_fst {o m : ℕ} {b : Bool} {p : (ℕ × ℕ) × Bool} (h : p ∈ lettersAt o m b) : p.1.1 = o := by
  simp only [lettersAt, List.mem_map, List.mem_range] at h
  obtain ⟨i, -, rfl⟩ := h
  rfl

theorem runSrc_range : ∀ (c : CExpr R.signature) (o : ℕ) (p : (ℕ × ℕ) × Bool), p ∈ runSrc ws c o →
    o ≤ p.1.1 ∧ p.1.1 < o + leafCount c
  | .comp f _, o, p, h => by
      have := runSrc_range f o p h
      simp only [leafCount]; omega
  | .tensor f g, o, p, h => by
      simp only [runSrc, List.mem_append] at h
      rcases h with h | h
      · have := runSrc_range f o p h
        simp only [leafCount]; omega
      · have := runSrc_range g _ p h
        simp only [leafCount]; omega
  | .occ _, o, p, h => by
      rw [lettersAt_fst h]; simp [leafCount]
  | .read _, o, p, h => by
      rw [lettersAt_fst h]; simp [leafCount]
  | .select _, o, p, h => by
      rw [lettersAt_fst h]; simp [leafCount]
  | .table _ _ _, o, p, h => by
      rw [lettersAt_fst h]; simp [leafCount]
  | .identity _, o, p, h => by
      rw [lettersAt_fst h]; simp [leafCount]
  | .cup _, o, p, h => by simp [runSrc] at h
  | .cap _, o, p, h => by
      simp only [runSrc, List.mem_append, List.mem_reverse] at h
      rcases h with h | h <;> (rw [lettersAt_fst h]; simp [leafCount])

theorem runTgt_range : ∀ (c : CExpr R.signature) (o : ℕ) (p : (ℕ × ℕ) × Bool), p ∈ runTgt ws c o →
    o ≤ p.1.1 ∧ p.1.1 < o + leafCount c
  | .comp f g, o, p, h => by
      have := runTgt_range g _ p h
      simp only [leafCount]; omega
  | .tensor f g, o, p, h => by
      simp only [runTgt, List.mem_append] at h
      rcases h with h | h
      · have := runTgt_range f o p h
        simp only [leafCount]; omega
      · have := runTgt_range g _ p h
        simp only [leafCount]; omega
  | .occ _, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨j, -, rfl⟩ := h
      simp [leafCount]
  | .read _, o, p, h => by
      simp only [runTgt, List.mem_singleton] at h
      subst h; simp [leafCount]
  | .select _, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨j, -, rfl⟩ := h
      simp [leafCount]
  | .table _ _ _, o, p, h => by
      simp only [runTgt, List.mem_map, List.mem_range] at h
      obtain ⟨j, -, rfl⟩ := h
      simp [leafCount]
  | .identity _, o, p, h => by
      rw [lettersAt_fst h]; simp [leafCount]
  | .cup _, o, p, h => by
      simp only [runTgt, List.mem_append, List.mem_reverse] at h
      rcases h with h | h <;> (rw [lettersAt_fst h]; simp [leafCount])
  | .cap _, o, p, h => by simp [runTgt] at h

theorem fst_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} {p : α × β} (h : p ∈ l₁.zip l₂) : p.1 ∈ l₁ :=
  (List.of_mem_zip h).1

theorem leafOrigs_range (c : CExpr R.signature) (vb tb o : ℕ) (p : (ℕ × ℕ) × PosSrc)
    (h : p ∈ leafOrigs X ws letterCup tabOrig c vb tb o) : o ≤ p.1.1 ∧ p.1.1 < o + leafCount c := by
  rw [leafOrigs, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨q, hq, e⟩ := List.mem_map.mp (fst_mem_zip h)
    rw [← e]
    exact runSrc_range ws c o q hq
  · obtain ⟨q, hq, e⟩ := List.mem_map.mp (fst_mem_zip h)
    rw [← e]
    exact runTgt_range ws c o q hq

/-- **The letters of an expression lie at its leaves.** -/
theorem letterOrigs_range : ∀ (c : CExpr R.signature) (vb tb o : ℕ) (p : (ℕ × ℕ) × PosSrc),
    p ∈ letterOrigs X ws letterCup tabOrig c vb tb o → o ≤ p.1.1 ∧ p.1.1 < o + leafCount c
  | .comp f g, vb, tb, o, p, h => by
      simp only [letterOrigs, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨q, hq, rfl⟩
      · have := letterOrigs_range f vb tb o p h
        simp only [leafCount]; omega
      · have := letterOrigs_range g _ _ _ q hq
        simp only [leafCount]; omega
  | .tensor f g, vb, tb, o, p, h => by
      simp only [letterOrigs, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨q, hq, rfl⟩
      · have := letterOrigs_range f vb tb o p h
        simp only [leafCount]; omega
      · have := letterOrigs_range g _ _ _ q hq
        simp only [leafCount]; omega
  | .occ _, vb, tb, o, p, h => leafOrigs_range X ws letterCup tabOrig _ vb tb o p h
  | .read _, vb, tb, o, p, h => leafOrigs_range X ws letterCup tabOrig _ vb tb o p h
  | .select _, vb, tb, o, p, h => leafOrigs_range X ws letterCup tabOrig _ vb tb o p h
  | .identity _, vb, tb, o, p, h => leafOrigs_range X ws letterCup tabOrig _ vb tb o p h
  | .cup _, vb, tb, o, p, h => leafOrigs_range X ws letterCup tabOrig _ vb tb o p h
  | .cap _, vb, tb, o, p, h => leafOrigs_range X ws letterCup tabOrig _ vb tb o p h
  | .table _ _ _, vb, tb, o, p, h => leafOrigs_range X ws letterCup tabOrig _ vb tb o p h


/-! ## Paths of links whose inner nodes are no input letters -/

/-- An origin that is no letter of the input. -/
def NotInp : PosSrc → Prop
  | .inp _ => False
  | _ => True

/-- Two origins linked by one link of `S`, in either direction. -/
def AdjL (S : List (PosSrc × PosSrc)) (a b : PosSrc) : Prop := (a, b) ∈ S ∨ (b, a) ∈ S

/-- **Two origins joined by links of `S` through origins that are neither input letters nor outputs of
occurrences.** -/
inductive PathI (S : List (PosSrc × PosSrc)) : PosSrc → PosSrc → Prop
  | refl (a : PosSrc) : PathI S a a
  | single {a b : PosSrc} : AdjL S a b → PathI S a b
  | join {a m b : PosSrc} : PathI S a m → PathI S m b → NotInp m → m ≠ .occOut → PathI S a b

theorem PathI.symm {S : List (PosSrc × PosSrc)} {a b : PosSrc} (h : PathI S a b) : PathI S b a := by
  induction h with
  | refl a => exact .refl a
  | single h => exact .single h.symm
  | join _ _ hm hm' ih₁ ih₂ => exact .join ih₂ ih₁ hm hm'

/-- **Paths map along a map of origins** that fixes the origins that are no input letters and takes every link with
two ends off the outputs of occurrences to a link. -/
theorem PathI.map {S S' : List (PosSrc × PosSrc)} (θ : PosSrc → PosSrc) (hθ : ∀ u, NotInp u → θ u = u)
    (hS : ∀ p ∈ S, θ p.1 ≠ .occOut → θ p.2 ≠ .occOut → (θ p.1, θ p.2) ∈ S') {a b : PosSrc} (h : PathI S a b) :
    θ a ≠ .occOut → θ b ≠ .occOut → PathI S' (θ a) (θ b) := by
  induction h with
  | refl a => exact fun _ _ => .refl _
  | single h =>
      intro ha hb
      rcases h with h | h
      · exact .single (Or.inl (hS _ h ha hb))
      · exact .single (Or.inr (hS _ h hb ha))
  | @join a m b _ _ hm hm' ih₁ ih₂ =>
      intro ha hb
      have e : θ m = m := hθ m hm
      exact .join (ih₁ ha (by rw [e]; exact hm')) (ih₂ (by rw [e]; exact hm') hb) (by rw [e]; exact hm)
        (by rw [e]; exact hm')

/-- A path of `S` is a path of every list holding `S`. -/
theorem PathI.mono {S S' : List (PosSrc × PosSrc)} (hS : ∀ p ∈ S, p ∈ S') {a b : PosSrc} (h : PathI S a b) :
    PathI S' a b := by
  induction h with
  | refl a => exact .refl a
  | single h => exact .single (h.imp (hS _) (hS _))
  | join _ _ hm hm' ih₁ ih₂ => exact .join ih₁ ih₂ hm hm'

/-- A path is a path of the equivalence closure of the links. -/
theorem PathI.eqvGen {S : List (PosSrc × PosSrc)} {a b : PosSrc} (h : PathI S a b) :
    Relation.EqvGen (fun x y => (x, y) ∈ S) a b := by
  induction h with
  | refl a => exact .refl _
  | single h =>
      rcases h with h | h
      · exact .rel _ _ h
      · exact .symm _ _ (.rel _ _ h)
  | join _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-! ## The origins of the letters of the leaves -/

theorem zip_range_map {α β : Type} (n : ℕ) (F : ℕ → α) (G : ℕ → β) :
    ((List.range n).map F).zip ((List.range n).map G) = (List.range n).map fun i => (F i, G i) := by
  apply List.ext_getElem <;> simp

theorem map_fst_lettersAt (o m : ℕ) (b : Bool) :
    (lettersAt o m b).map Prod.fst = (List.range m).map fun i => (o, i) := by
  simp [lettersAt]

theorem mem_range_map {α : Type} {n : ℕ} {F : ℕ → α} {x : α} :
    x ∈ (List.range n).map F ↔ ∃ i < n, F i = x := by
  simp [List.mem_map, List.mem_range]

variable (htabO : ∀ l s t, tabOrig l s t =
  (List.range (portWordAt ws t).length).map fun j => PosSrc.inp (tableCont ws s (portWordAt ws s).length j))

theorem leafOrigs_occ (k : Fin R.signature.coupons) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.occ k) vb tb o =
      (List.range (R.signature.input k).length).map (fun i => ((o, i), PosSrc.inp i)) ++
      (List.range (R.signature.output k).length).map
        (fun j => ((o, (R.signature.input k).length + j), PosSrc.occOut)) := by
  have e : List.replicate (R.signature.output k).length PosSrc.occOut =
      (List.range (R.signature.output k).length).map fun _ => PosSrc.occOut := by
    simp [List.map_const']
  simp only [leafOrigs, runSrc, runTgt, outOrigins, inLen, map_fst_lettersAt, e, List.map_map, zip_range_map]
  rfl

theorem leafOrigs_read (a : Fin R.letters) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.read a) vb tb o = [((o, 0), PosSrc.inp 0), ((o, 1), PosSrc.var vb)] := by
  simp [leafOrigs, runSrc, runTgt, outOrigins, inLen, lettersAt]

theorem leafOrigs_select (ls : List (Fin R.letters)) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.select ls) vb tb o =
      (List.range ls.length).map (fun i => ((o, i), PosSrc.inp i)) ++
      (List.range ls.length).map (fun j => ((o, ls.length + j), PosSrc.var (vb + j))) := by
  simp only [leafOrigs, runSrc, runTgt, outOrigins, inLen, map_fst_lettersAt, List.map_map, zip_range_map]
  rfl

theorem leafOrigs_identity (q : ℕ × Bool) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.identity q) vb tb o =
      (List.range (portWordAt ws q).length).map (fun i => ((o, i), PosSrc.inp i)) ++
      (List.range (portWordAt ws q).length).map (fun i => ((o, i), PosSrc.inp i)) := by
  simp only [leafOrigs, runSrc, runTgt, outOrigins, inLen, map_fst_lettersAt, zip_range_map]

include htabO in
theorem leafOrigs_table (l : ℕ) (s t : ℕ × Bool) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.table l s t) vb tb o =
      (List.range (portWordAt ws s).length).map (fun i => ((o, i), PosSrc.inp i)) ++
      (List.range (portWordAt ws t).length).map (fun j => ((o, (portWordAt ws s).length + j),
        PosSrc.inp (tableCont ws s (portWordAt ws s).length j))) := by
  simp only [leafOrigs, runSrc, runTgt, outOrigins, inLen, map_fst_lettersAt, List.map_map]
  rw [htabO, List.map_map]
  simp only [Function.comp_def, PosSrc.shiftTurn, zip_range_map]

theorem leafOrigs_cup (q : ℕ × Bool) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.cup q) vb tb o =
      ((lettersAt o (portWordAt ws q).length false ++ (lettersAt o (portWordAt ws q).length true).reverse).map
        Prod.fst).zip ((List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map
          fun i => PosSrc.turn (tb + i)) := by
  simp [leafOrigs, runSrc, runTgt, outOrigins, inLen]

theorem leafOrigs_cap (q : ℕ × Bool) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.cap q) vb tb o =
      (((lettersAt o (portWordAt ws q).length true).reverse ++ lettersAt o (portWordAt ws q).length false).map
        Prod.fst).zip ((List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map PosSrc.inp) := by
  simp [leafOrigs, runSrc, runTgt, outOrigins, inLen]

theorem leafOrigs_cup' (q : ℕ × Bool) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.cup q) vb tb o =
      (List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map fun p =>
        ((o, if p < (portWordAt ws q).length then p else (portWordAt ws q).length + (portWordAt ws q).length - 1 - p),
          PosSrc.turn (tb + p)) := by
  rw [leafOrigs_cup]
  apply List.ext_getElem
  · simp [lettersAt]
  · intro p h₁ h₂
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, Prod.mk.injEq, and_true]
    simp only [List.length_zip, List.length_map, List.length_append, List.length_reverse, lettersAt,
      List.length_range, Nat.min_self] at h₁
    by_cases hp : p < (portWordAt ws q).length
    · rw [List.getElem_append_left (by simp [lettersAt]; exact hp)]
      simp [lettersAt, hp]
    · rw [List.getElem_append_right (by simp [lettersAt]; omega)]
      simp only [lettersAt, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range, hp, ↓reduceIte, Prod.mk.injEq, true_and]
      omega

theorem leafOrigs_cap' (q : ℕ × Bool) (vb tb o : ℕ) :
    leafOrigs X ws letterCup tabOrig (.cap q) vb tb o =
      (List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map fun p =>
        ((o, if p < (portWordAt ws q).length then (portWordAt ws q).length - 1 - p else p - (portWordAt ws q).length),
          PosSrc.inp p) := by
  rw [leafOrigs_cap]
  apply List.ext_getElem
  · simp [lettersAt]
  · intro p h₁ h₂
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, Prod.mk.injEq, and_true]
    simp only [List.length_zip, List.length_map, List.length_append, List.length_reverse, lettersAt,
      List.length_range, Nat.min_self] at h₁
    by_cases hp : p < (portWordAt ws q).length
    · rw [List.getElem_append_left (by simp [lettersAt]; exact hp)]
      simp only [lettersAt, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range, hp, ↓reduceIte, Prod.mk.injEq, true_and]
    · rw [List.getElem_append_right (by simp [lettersAt]; omega)]
      simp [lettersAt, hp]

/-! ## The letters of one leaf -/

/-- **The tables continue every letter of their target from a letter of their source.** -/
def TablesCont : CExpr R.signature → Prop
  | .table _ s t => ∀ j < (portWordAt ws t).length, tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length
  | .comp f g => TablesCont f ∧ TablesCont g
  | .tensor f g => TablesCont f ∧ TablesCont g
  | _ => True

/-- **The caps whose words have letters read their slots.** -/
def CapsReadC : CExpr R.signature → Prop
  | .cap q => portWordAt ws q ≠ [] → turnCoords X letterCup ws (.cap q) ≠ []
  | .comp f g => CapsReadC f ∧ CapsReadC g
  | .tensor f g => CapsReadC f ∧ CapsReadC g
  | _ => True

omit X letterCup tabOrig in
theorem mem_two_ranges {α : Type} {n m : ℕ} {F G : ℕ → α} {x : α} :
    x ∈ (List.range n).map F ++ (List.range m).map G ↔ (∃ i < n, F i = x) ∨ ∃ j < m, G j = x := by
  simp [List.mem_append, List.mem_map, List.mem_range]

include htabO in
/-- **Two entries of one letter of a leaf have origins joined by a path of the links of the leaf.** -/
theorem leaf_entries_path (c : CExpr R.signature) (hcap : CapsReadC X ws letterCup c)
    (hc : ∀ f g, c ≠ .comp f g) (hc' : ∀ f g, c ≠ .tensor f g) (vb tb o : ℕ)
    (x : ℕ × ℕ) (a b : PosSrc) (ha : (x, a) ∈ leafOrigs X ws letterCup tabOrig c vb tb o)
    (hb : (x, b) ∈ leafOrigs X ws letterCup tabOrig c vb tb o) :
    PathI (strandSteps X ws letterCup carries tabOrig tabSteps c vb tb) a b := by
  cases c with
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (hc' f g)
  | occ k =>
      rw [leafOrigs_occ, mem_two_ranges] at ha hb
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩ <;> rcases hb with ⟨j, hj, hjb⟩ | ⟨j, hj, hjb⟩ <;>
        simp only [Prod.mk.injEq] at hia hjb
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; subst hx; exact .refl _
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; omega
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; omega
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨-, rfl⟩ := hjb; exact .refl _
  | read r =>
      rw [leafOrigs_read] at ha hb
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha hb
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact .refl _
      · simp at h
      · simp at h
      · exact .refl _
  | select ls =>
      rw [leafOrigs_select, mem_two_ranges] at ha hb
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩ <;> rcases hb with ⟨j, hj, hjb⟩ | ⟨j, hj, hjb⟩ <;>
        simp only [Prod.mk.injEq] at hia hjb
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; subst hx; exact .refl _
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; omega
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; omega
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx
        have : i = j := by omega
        subst this; exact .refl _
  | identity q =>
      rw [leafOrigs_identity, mem_two_ranges] at ha hb
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩ <;> rcases hb with ⟨j, hj, hjb⟩ | ⟨j, hj, hjb⟩ <;>
        simp only [Prod.mk.injEq] at hia hjb <;>
        (obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
         simp only [Prod.mk.injEq, true_and] at hx; subst hx; exact .refl _)
  | table l s t =>
      rw [leafOrigs_table X ws letterCup tabOrig htabO, mem_two_ranges] at ha hb
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩ <;> rcases hb with ⟨j, hj, hjb⟩ | ⟨j, hj, hjb⟩ <;>
        simp only [Prod.mk.injEq] at hia hjb
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; subst hx; exact .refl _
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; omega
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx; omega
      · obtain ⟨rfl, rfl⟩ := hia; obtain ⟨hx, rfl⟩ := hjb
        simp only [Prod.mk.injEq, true_and] at hx
        have : i = j := by omega
        subst this; exact .refl _
  | cup q =>
      rw [leafOrigs_cup', mem_range_map] at ha hb
      obtain ⟨i, hi, hia⟩ := ha
      obtain ⟨j, hj, hjb⟩ := hb
      simp only [Prod.mk.injEq] at hia hjb
      obtain ⟨rfl, rfl⟩ := hia
      obtain ⟨hx, rfl⟩ := hjb
      simp only [Prod.mk.injEq, true_and] at hx
      by_cases hij : i = j
      · subst hij; exact .refl _
      have hd : ∀ i' < (portWordAt ws q).length, AdjL (strandSteps X ws letterCup carries tabOrig tabSteps
          (.cup q) vb tb) (.turn (tb + i')) (.turn (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1
            - i'))) := fun i' hi' => Or.inl (by
        simp only [strandSteps, turnDiagPairs, List.mem_map, List.mem_range]
        exact ⟨i', hi', rfl⟩)
      by_cases hi' : i < (portWordAt ws q).length <;> by_cases hj' : j < (portWordAt ws q).length <;>
        simp only [hi', hj', ↓reduceIte] at hx
      · exact absurd hx.symm hij
      · have e : j = (portWordAt ws q).length + (portWordAt ws q).length - 1 - i := by omega
        subst e; exact .single (hd i hi')
      · have e : i = (portWordAt ws q).length + (portWordAt ws q).length - 1 - j := by omega
        subst e; exact (PathI.single (hd j hj')).symm
      · omega
  | cap q =>
      rw [leafOrigs_cap', mem_range_map] at ha hb
      obtain ⟨i, hi, hia⟩ := ha
      obtain ⟨j, hj, hjb⟩ := hb
      simp only [Prod.mk.injEq] at hia hjb
      obtain ⟨rfl, rfl⟩ := hia
      obtain ⟨hx, rfl⟩ := hjb
      simp only [Prod.mk.injEq, true_and] at hx
      by_cases hij : i = j
      · subst hij; exact .refl _
      have hne : portWordAt ws q ≠ [] := by
        intro h; rw [h] at hi; simp at hi
      have hT : turnCoords X letterCup ws (.cap q) ≠ [] := hcap hne
      have hstep : ∀ i' < (portWordAt ws q).length + (portWordAt ws q).length,
          AdjL (strandSteps X ws letterCup carries tabOrig tabSteps (.cap q) vb tb) (.inp i') (.turn (tb + i')) :=
        fun i' hi' => Or.inr (by
          simp only [strandSteps, hT, ↓reduceIte, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl ⟨i', hi', rfl⟩)
      have hd : ∀ i' < (portWordAt ws q).length, AdjL (strandSteps X ws letterCup carries tabOrig tabSteps
          (.cap q) vb tb) (.turn (tb + i')) (.turn (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1
            - i'))) := fun i' hi' => Or.inl (by
        simp only [strandSteps, hT, ↓reduceIte, List.mem_append, turnDiagPairs, List.mem_map, List.mem_range]
        exact Or.inr ⟨i', hi', rfl⟩)
      have key : ∀ i' < (portWordAt ws q).length, PathI (strandSteps X ws letterCup carries tabOrig tabSteps (.cap q)
          vb tb) (.inp i') (.inp ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i')) := fun i' hi' =>
        .join (.join (.single (hstep i' (by omega))) (.single (hd i' hi')) trivial (by simp))
          (PathI.single (hstep _ (by omega))).symm trivial (by simp)
      by_cases hi' : i < (portWordAt ws q).length <;> by_cases hj' : j < (portWordAt ws q).length <;>
        simp only [hi', hj', ↓reduceIte] at hx
      · omega
      · have e : j = (portWordAt ws q).length + (portWordAt ws q).length - 1 - i := by omega
        subst e; exact key i hi'
      · have e : i = (portWordAt ws q).length + (portWordAt ws q).length - 1 - j := by omega
        subst e; exact (key j hj').symm
      · omega

include htabO in
/-- **Two letters next to each other on a run inside a leaf have origins joined by a link of the leaf**, or equal
origins at a table. -/
theorem leaf_joins_path (c : CExpr R.signature) (hcont : TablesCont ws c)
    (hc : ∀ f g, c ≠ .comp f g) (hc' : ∀ f g, c ≠ .tensor f g) (vb tb o : ℕ) (x y : ℕ × ℕ) (φ : Bool)
    (hj : RunJoins ws c o x y φ) (a b : PosSrc) (ha : (x, a) ∈ leafOrigs X ws letterCup tabOrig c vb tb o)
    (hb : (y, b) ∈ leafOrigs X ws letterCup tabOrig c vb tb o) :
    PathI (strandSteps X ws letterCup carries tabOrig tabSteps c vb tb) a b := by
  cases c with
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (hc' f g)
  | read r =>
      obtain ⟨rfl, rfl, -⟩ := hj
      rw [leafOrigs_read] at ha hb
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha hb
      rcases ha with ⟨h, -⟩ | ⟨-, rfl⟩
      · simp at h
      rcases hb with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact .single (Or.inl (by simp [strandSteps]))
      · simp at h
  | select ls =>
      obtain ⟨j, hjl, rfl, rfl, -⟩ := hj
      rw [leafOrigs_select, mem_two_ranges] at ha hb
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩
      · simp only [Prod.mk.injEq] at hia; omega
      rcases hb with ⟨i', hi', hib⟩ | ⟨i', hi', hib⟩
      · simp only [Prod.mk.injEq] at hia hib
        obtain ⟨hx, rfl⟩ := hia
        obtain ⟨hy, rfl⟩ := hib
        have e1 : i = j := by omega
        have e2 : i' = j := by omega
        refine .single (Or.inl ?_)
        simp only [strandSteps, List.mem_map, List.mem_range]
        exact ⟨j, hjl, by simp [e1, e2]⟩
      · simp only [Prod.mk.injEq] at hib; omega
  | table l s t =>
      obtain ⟨j, hjl, rfl, rfl, -⟩ := hj
      rw [leafOrigs_table X ws letterCup tabOrig htabO, mem_two_ranges] at ha hb
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩
      · simp only [Prod.mk.injEq] at hia; omega
      rcases hb with ⟨i', hi', hib⟩ | ⟨i', hi', hib⟩
      · simp only [Prod.mk.injEq] at hia hib
        obtain ⟨hx, rfl⟩ := hia
        obtain ⟨hy, rfl⟩ := hib
        have e1 : i = j := by omega
        subst e1
        rw [hy.2]
        exact .refl _
      · simp only [Prod.mk.injEq] at hib
        have := hcont j hjl
        omega
  | occ k => exact hj.elim
  | identity q => exact hj.elim
  | cup q => exact hj.elim
  | cap q => exact hj.elim

include htabO in
/-- **The entries of a letter of the target of a leaf**: every origin it carries is the origin of its output, or that
origin is a turn slot. -/
theorem leaf_target_entry (htab : ∀ l s t, (tabOrig l s t).length = (portWordAt ws t).length)
    (c : CExpr R.signature) (hc : ∀ f g, c ≠ .comp f g) (hc' : ∀ f g, c ≠ .tensor f g) (vb tb o k : ℕ)
    (hk : k < (runTgt ws c o).length) (a : PosSrc)
    (ha : ((runTgt ws c o)[k].1, a) ∈ leafOrigs X ws letterCup tabOrig c vb tb o) :
    a = (outOrigins X ws letterCup tabOrig c vb tb)[k]'(by
      rw [← length_runTgt X ws letterCup tabOrig htab c vb tb o]; exact hk) ∨
      ∃ i, (outOrigins X ws letterCup tabOrig c vb tb)[k]'(by
        rw [← length_runTgt X ws letterCup tabOrig htab c vb tb o]; exact hk) = .turn i := by
  cases c with
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (hc' f g)
  | cup q =>
      right
      exact ⟨tb + k, by simp [outOrigins]⟩
  | cap q => simp [runTgt] at hk
  | occ k' =>
      left
      rw [leafOrigs_occ, mem_two_ranges] at ha
      simp only [runTgt, List.getElem_map, List.getElem_range] at ha
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩ <;> simp only [Prod.mk.injEq] at hia
      · omega
      · rw [← hia.2]; simp [outOrigins]
  | read r =>
      left
      rw [leafOrigs_read] at ha
      simp only [runTgt, List.length_singleton] at hk
      obtain rfl : k = 0 := by omega
      simp only [runTgt, List.getElem_singleton, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ha
      rcases ha with ⟨h, -⟩ | ⟨-, rfl⟩
      · simp at h
      · rfl
  | select ls =>
      left
      rw [leafOrigs_select, mem_two_ranges] at ha
      simp only [runTgt, List.getElem_map, List.getElem_range] at ha
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩ <;> simp only [Prod.mk.injEq] at hia
      · omega
      · obtain ⟨h1, rfl⟩ := hia
        have : i = k := by omega
        subst this
        simp [outOrigins]
  | table l s t =>
      left
      rw [leafOrigs_table X ws letterCup tabOrig htabO, mem_two_ranges] at ha
      simp only [runTgt, List.getElem_map, List.getElem_range] at ha
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩ <;> simp only [Prod.mk.injEq] at hia
      · omega
      · obtain ⟨h1, rfl⟩ := hia
        have : i = k := by omega
        subst this
        simp [outOrigins, htabO, PosSrc.shiftTurn]
  | identity q =>
      left
      rw [leafOrigs_identity, mem_two_ranges] at ha
      simp only [runTgt, lettersAt, List.getElem_map, List.getElem_range] at ha
      rcases ha with ⟨i, hi, hia⟩ | ⟨i, hi, hia⟩ <;> simp only [Prod.mk.injEq] at hia <;>
        (obtain ⟨h1, rfl⟩ := hia
         have : i = k := by omega
         subst this
         simp [outOrigins])

/-! ## Paths along the runs of an expression -/

omit X letterCup tabOrig in
/-- The letters joined on a run lie at the leaves of the expression. -/
theorem runJoins_range : ∀ (c : CExpr R.signature) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool), RunJoins ws c o x y φ →
    (o ≤ x.1 ∧ x.1 < o + leafCount c) ∧ (o ≤ y.1 ∧ y.1 < o + leafCount c)
  | .read _, o, x, y, φ, h => by obtain ⟨rfl, rfl, -⟩ := h; simp [leafCount]
  | .select _, o, x, y, φ, h => by obtain ⟨j, -, rfl, rfl, -⟩ := h; simp [leafCount]
  | .table _ _ _, o, x, y, φ, h => by obtain ⟨j, -, rfl, rfl, -⟩ := h; simp [leafCount]
  | .comp f g, o, x, y, φ, h => by
      rcases h with h | h | ⟨k, a, b, ha, hb, -⟩
      · have := runJoins_range f o x y φ h
        simp only [leafCount]; omega
      · have := runJoins_range g _ x y φ h
        simp only [leafCount]; omega
      · have h1 := runTgt_range ws f o _ (List.mem_of_getElem? ha)
        have h2 := runSrc_range ws g _ _ (List.mem_of_getElem? hb)
        simp only at h1 h2
        simp only [leafCount]; omega
  | .tensor f g, o, x, y, φ, h => by
      rcases h with h | h
      · have := runJoins_range f o x y φ h
        simp only [leafCount]; omega
      · have := runJoins_range g _ x y φ h
        simp only [leafCount]; omega
  | .occ _, _, _, _, _, h => h.elim
  | .identity _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, h => h.elim

theorem through_notInp (inner : List PosSrc) (u : PosSrc) (hu : NotInp u) : PosSrc.through inner u = u := by
  cases u <;> first | rfl | exact hu.elim

theorem shiftInp_notInp (n : ℕ) (u : PosSrc) (hu : NotInp u) : PosSrc.shiftInp n u = u := by
  cases u <;> first | rfl | exact hu.elim

theorem through_occOut (inner : List PosSrc) : PosSrc.through inner .occOut = .occOut := rfl

theorem ne_occOut_of_through {inner : List PosSrc} {u : PosSrc} (h : PosSrc.through inner u ≠ .occOut) :
    u ≠ .occOut := by
  rintro rfl; exact h rfl

theorem ne_occOut_of_shiftInp {n : ℕ} {u : PosSrc} (h : PosSrc.shiftInp n u ≠ .occOut) : u ≠ .occOut := by
  rintro rfl; exact h rfl

theorem shiftInp_ne_occOut {n : ℕ} {u : PosSrc} (h : u ≠ .occOut) : PosSrc.shiftInp n u ≠ .occOut := by
  cases u <;> simp_all [PosSrc.shiftInp]

/-- The links of the first factor of a composite are links of the composite. -/
theorem steps_comp_left (f g : CExpr R.signature) (vb tb : ℕ) :
    ∀ p ∈ strandSteps X ws letterCup carries tabOrig tabSteps f vb tb,
      p ∈ strandSteps X ws letterCup carries tabOrig tabSteps (.comp f g) vb tb := by
  intro p hp
  by_cases h : occReadNode carries f g = true
  · obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode h
    simp [strandSteps] at hp
  · simp only [strandSteps, Bool.not_eq_true] at h ⊢
    rw [h]
    exact List.mem_append_left _ hp

/-- The links of the second factor of a composite, read through the outputs of the first, are links of the
composite where both their ends are no outputs of occurrences. -/
theorem steps_comp_right (f g : CExpr R.signature) (vb tb : ℕ) :
    ∀ p ∈ strandSteps X ws letterCup carries tabOrig tabSteps g (vb + nVars f) (tb + nTurns X ws letterCup f),
      PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.1 ≠ .occOut →
      PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.2 ≠ .occOut →
      (PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.1,
        PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.2) ∈
        strandSteps X ws letterCup carries tabOrig tabSteps (.comp f g) vb tb := by
  intro p hp h1 h2
  by_cases h : occReadNode carries f g = true
  · obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode h
    simp only [strandSteps, List.mem_map, List.mem_range] at hp
    obtain ⟨j, -, rfl⟩ := hp
    exfalso
    apply h2
    simp only [PosSrc.through, outOrigins, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  · simp only [strandSteps, Bool.not_eq_true] at h ⊢
    rw [h]
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩)
    simp [h1, h2]

theorem steps_tensor_left (f g : CExpr R.signature) (vb tb : ℕ) :
    ∀ p ∈ strandSteps X ws letterCup carries tabOrig tabSteps f vb tb,
      p ∈ strandSteps X ws letterCup carries tabOrig tabSteps (.tensor f g) vb tb :=
  fun p hp => List.mem_append_left _ hp

theorem steps_tensor_right (f g : CExpr R.signature) (vb tb : ℕ) :
    ∀ p ∈ strandSteps X ws letterCup carries tabOrig tabSteps g (vb + nVars f) (tb + nTurns X ws letterCup f),
      PosSrc.shiftInp (inLen ws f) p.1 ≠ .occOut → PosSrc.shiftInp (inLen ws f) p.2 ≠ .occOut →
      (PosSrc.shiftInp (inLen ws f) p.1, PosSrc.shiftInp (inLen ws f) p.2) ∈
        strandSteps X ws letterCup carries tabOrig tabSteps (.tensor f g) vb tb :=
  fun p hp _ _ => List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- An entry of a composite at a letter of its first factor is an entry of the first factor. -/
theorem mem_comp_left {f g : CExpr R.signature} {vb tb o : ℕ} {p : (ℕ × ℕ) × PosSrc}
    (hp : p ∈ letterOrigs X ws letterCup tabOrig (.comp f g) vb tb o) (hx : p.1.1 < o + leafCount f) :
    p ∈ letterOrigs X ws letterCup tabOrig f vb tb o := by
  simp only [letterOrigs, List.mem_append, List.mem_map] at hp
  rcases hp with hp | ⟨q, hq, rfl⟩
  · exact hp
  · have := letterOrigs_range X ws letterCup tabOrig g _ _ _ q hq
    simp at hx; omega

theorem mem_comp_right {f g : CExpr R.signature} {vb tb o : ℕ} {p : (ℕ × ℕ) × PosSrc}
    (hp : p ∈ letterOrigs X ws letterCup tabOrig (.comp f g) vb tb o) (hx : o + leafCount f ≤ p.1.1) :
    ∃ a', (p.1, a') ∈ letterOrigs X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)
      (o + leafCount f) ∧ p.2 = PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) a' := by
  simp only [letterOrigs, List.mem_append, List.mem_map] at hp
  rcases hp with hp | ⟨q, hq, rfl⟩
  · have := letterOrigs_range X ws letterCup tabOrig f _ _ _ p hp
    omega
  · exact ⟨q.2, hq, rfl⟩

theorem mem_tensor_left {f g : CExpr R.signature} {vb tb o : ℕ} {p : (ℕ × ℕ) × PosSrc}
    (hp : p ∈ letterOrigs X ws letterCup tabOrig (.tensor f g) vb tb o) (hx : p.1.1 < o + leafCount f) :
    p ∈ letterOrigs X ws letterCup tabOrig f vb tb o := by
  simp only [letterOrigs, List.mem_append, List.mem_map] at hp
  rcases hp with hp | ⟨q, hq, rfl⟩
  · exact hp
  · have := letterOrigs_range X ws letterCup tabOrig g _ _ _ q hq
    simp at hx; omega

theorem mem_tensor_right {f g : CExpr R.signature} {vb tb o : ℕ} {p : (ℕ × ℕ) × PosSrc}
    (hp : p ∈ letterOrigs X ws letterCup tabOrig (.tensor f g) vb tb o) (hx : o + leafCount f ≤ p.1.1) :
    ∃ a', (p.1, a') ∈ letterOrigs X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)
      (o + leafCount f) ∧ p.2 = PosSrc.shiftInp (inLen ws f) a' := by
  simp only [letterOrigs, List.mem_append, List.mem_map] at hp
  rcases hp with hp | ⟨q, hq, rfl⟩
  · have := letterOrigs_range X ws letterCup tabOrig f _ _ _ p hp
    omega
  · exact ⟨q.2, hq, rfl⟩

/-- **The paths along the runs of an expression**: two entries of one letter, and the entries of two letters next to
each other on a run, have origins joined by a path of the links whose inner nodes are no input letters, when both are
no outputs of occurrences; and every entry of a letter of the target carries the origin of its output, or that origin
is a turn slot. -/
def RunsPathsAt (c : CExpr R.signature) (vb tb o : ℕ) : Prop :=
  (∀ x a b, (x, a) ∈ letterOrigs X ws letterCup tabOrig c vb tb o →
      (x, b) ∈ letterOrigs X ws letterCup tabOrig c vb tb o → a ≠ .occOut → b ≠ .occOut →
      PathI (strandSteps X ws letterCup carries tabOrig tabSteps c vb tb) a b) ∧
    (∀ x y φ, RunJoins ws c o x y φ → ∀ a b, (x, a) ∈ letterOrigs X ws letterCup tabOrig c vb tb o →
      (y, b) ∈ letterOrigs X ws letterCup tabOrig c vb tb o → a ≠ .occOut → b ≠ .occOut →
      PathI (strandSteps X ws letterCup carries tabOrig tabSteps c vb tb) a b) ∧
    ∀ k (hk : k < (runTgt ws c o).length) a, ((runTgt ws c o)[k].1, a) ∈ letterOrigs X ws letterCup tabOrig c vb tb o →
      a = (outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut ∨
        ∃ i, (outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut = .turn i

theorem getD_map_through (inner l : List PosSrc) (k : ℕ) :
    (l.map (PosSrc.through inner)).getD k .occOut = PosSrc.through inner (l.getD k .occOut) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

theorem getD_map_shiftInp (n : ℕ) (l : List PosSrc) (k : ℕ) :
    (l.map (PosSrc.shiftInp n)).getD k .occOut = PosSrc.shiftInp n (l.getD k .occOut) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

theorem through_inp (inner : List PosSrc) (k : ℕ) : PosSrc.through inner (.inp k) = inner.getD k .occOut := rfl

include htabO in
theorem leafPaths (c : CExpr R.signature) (hc : ∀ f g, c ≠ .comp f g) (hc' : ∀ f g, c ≠ .tensor f g)
    (hT : TablesCont ws c) (hC : CapsReadC X ws letterCup c) (vb tb o : ℕ) :
    RunsPathsAt X ws letterCup carries tabOrig tabSteps c vb tb o := by
  have htab : ∀ l s t, (tabOrig l s t).length = (portWordAt ws t).length := fun l s t => by simp [htabO]
  rw [RunsPathsAt, leafOrigs_eq X ws letterCup tabOrig c vb tb o hc hc']
  refine ⟨fun x a b ha hb _ _ => leaf_entries_path X ws letterCup carries tabOrig tabSteps htabO c hC hc hc' vb tb o
    x a b ha hb, fun x y φ hj a b ha hb _ _ => leaf_joins_path X ws letterCup carries tabOrig tabSteps htabO c hT hc hc'
    vb tb o x y φ hj a b ha hb, fun k hk a ha => ?_⟩
  have hkO : k < (outOrigins X ws letterCup tabOrig c vb tb).length := by
    rw [← length_runTgt X ws letterCup tabOrig htab c vb tb o]; exact hk
  rw [List.getD_eq_getElem _ _ hkO]
  exact leaf_target_entry X ws letterCup tabOrig htabO htab c hc hc' vb tb o k hk a ha

include htabO in
/-- **The runs of an expression have paths in its strand graph** (`RunsPathsAt`), when its tables continue their
letters and its caps with letters read their slots. -/
theorem runsPathsAt : ∀ (c : CExpr R.signature), TablesCont ws c → CapsReadC X ws letterCup c → ∀ vb tb o,
    RunsPathsAt X ws letterCup carries tabOrig tabSteps c vb tb o := by
  have htab : ∀ l s t, (tabOrig l s t).length = (portWordAt ws t).length := fun l s t => by simp [htabO]
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro hT hC vb tb o
      obtain ⟨F₁, F₂, F₃⟩ := ihf hT.1 hC.1 vb tb o
      obtain ⟨G₁, G₂, G₃⟩ := ihg hT.2 hC.2 (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f)
      set Of := outOrigins X ws letterCup tabOrig f vb tb with hOf
      have mapG : ∀ {a' b' : PosSrc}, PathI (strandSteps X ws letterCup carries tabOrig tabSteps g (vb + nVars f)
          (tb + nTurns X ws letterCup f)) a' b' → PosSrc.through Of a' ≠ .occOut → PosSrc.through Of b' ≠ .occOut →
          PathI (strandSteps X ws letterCup carries tabOrig tabSteps (.comp f g) vb tb) (PosSrc.through Of a')
            (PosSrc.through Of b') :=
        fun h h₁ h₂ => PathI.map _ (through_notInp Of) (steps_comp_right X ws letterCup carries tabOrig tabSteps f g
          vb tb) h h₁ h₂
      have monoF : ∀ {a b : PosSrc}, PathI (strandSteps X ws letterCup carries tabOrig tabSteps f vb tb) a b →
          PathI (strandSteps X ws letterCup carries tabOrig tabSteps (.comp f g) vb tb) a b :=
        fun h => h.mono (steps_comp_left X ws letterCup carries tabOrig tabSteps f g vb tb)
      refine ⟨fun x a b ha hb han hbn => ?_, fun x y φ hj a b ha hb han hbn => ?_, fun k hk a ha => ?_⟩
      · by_cases hx : x.1 < o + leafCount f
        · exact monoF (F₁ x a b (mem_comp_left X ws letterCup tabOrig ha hx) (mem_comp_left X ws letterCup tabOrig hb hx)
            han hbn)
        · obtain ⟨a', ha', rfl⟩ := mem_comp_right X ws letterCup tabOrig ha (by simp only; omega)
          obtain ⟨b', hb', rfl⟩ := mem_comp_right X ws letterCup tabOrig hb (by simp only; omega)
          exact mapG (G₁ x a' b' ha' hb' (ne_occOut_of_through han) (ne_occOut_of_through hbn)) han hbn
      · rcases hj with h | h | ⟨k, a₀, b₀, hka, hkb, -⟩
        · have hr := runJoins_range ws f o x y φ h
          exact monoF (F₂ x y φ h a b (mem_comp_left X ws letterCup tabOrig ha hr.1.2)
            (mem_comp_left X ws letterCup tabOrig hb hr.2.2) han hbn)
        · have hr := runJoins_range ws g _ x y φ h
          obtain ⟨a', ha', rfl⟩ := mem_comp_right X ws letterCup tabOrig ha hr.1.1
          obtain ⟨b', hb', rfl⟩ := mem_comp_right X ws letterCup tabOrig hb hr.2.1
          exact mapG (G₂ x y φ h a' b' ha' hb' (ne_occOut_of_through han) (ne_occOut_of_through hbn)) han hbn
        · obtain ⟨hk₁, ex⟩ := List.getElem?_eq_some_iff.mp hka
          obtain ⟨hk₂, ey⟩ := List.getElem?_eq_some_iff.mp hkb
          have hxr := runTgt_range ws f o _ (List.getElem_mem hk₁)
          have hyr := runSrc_range ws g _ _ (List.getElem_mem hk₂)
          rw [ex] at hxr
          rw [ey] at hyr
          have hxe := tgt_mem_letterOrigs X ws letterCup tabOrig htab f vb tb o k hk₁
          have hye := src_mem_letterOrigs X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) k hk₂
          rw [ex] at hxe
          rw [ey] at hye
          have hkO : k < Of.length := by
            rw [hOf, ← length_runTgt X ws letterCup tabOrig htab f vb tb o]; exact hk₁
          have eO : Of[k] = Of.getD k .occOut := by rw [List.getD_eq_getElem _ _ hkO]
          rw [eO] at hxe
          have haf := mem_comp_left X ws letterCup tabOrig ha hxr.2
          have hT3 := F₃ k hk₁ a (by rw [ex]; exact haf)
          have hOn : Of.getD k .occOut ≠ .occOut := by
            rcases hT3 with h | ⟨i, h⟩
            · rw [← h]; exact han
            · rw [h]; simp
          obtain ⟨b', hb', rfl⟩ := mem_comp_right X ws letterCup tabOrig hb hyr.1
          have p₂ := mapG (G₁ y _ b' hye hb' (by simp) (ne_occOut_of_through hbn)) (by rw [through_inp]; exact hOn) hbn
          rw [through_inp] at p₂
          rcases hT3 with h | ⟨i, h⟩
          · rw [h]; exact p₂
          · have p₁ := monoF (F₁ x a _ haf hxe han hOn)
            exact .join p₁ p₂ (by rw [h]; trivial) hOn
      · have hk' : k < (runTgt ws g (o + leafCount f)).length := hk
        have hxr := runTgt_range ws g _ _ (List.getElem_mem hk')
        obtain ⟨a', ha', rfl⟩ := mem_comp_right X ws letterCup tabOrig ha hxr.1
        have := G₃ k hk' a' ha'
        simp only [outOrigins, getD_map_through]
        rcases this with h | ⟨i, h⟩
        · exact Or.inl (by rw [h])
        · exact Or.inr ⟨i, by rw [h]; rfl⟩
  | tensor f g ihf ihg =>
      intro hT hC vb tb o
      obtain ⟨F₁, F₂, F₃⟩ := ihf hT.1 hC.1 vb tb o
      obtain ⟨G₁, G₂, G₃⟩ := ihg hT.2 hC.2 (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f)
      have mapG : ∀ {a' b' : PosSrc}, PathI (strandSteps X ws letterCup carries tabOrig tabSteps g (vb + nVars f)
          (tb + nTurns X ws letterCup f)) a' b' → PosSrc.shiftInp (inLen ws f) a' ≠ .occOut →
          PosSrc.shiftInp (inLen ws f) b' ≠ .occOut →
          PathI (strandSteps X ws letterCup carries tabOrig tabSteps (.tensor f g) vb tb)
            (PosSrc.shiftInp (inLen ws f) a') (PosSrc.shiftInp (inLen ws f) b') :=
        fun h h₁ h₂ => PathI.map _ (shiftInp_notInp _) (steps_tensor_right X ws letterCup carries tabOrig tabSteps f g
          vb tb) h h₁ h₂
      have monoF : ∀ {a b : PosSrc}, PathI (strandSteps X ws letterCup carries tabOrig tabSteps f vb tb) a b →
          PathI (strandSteps X ws letterCup carries tabOrig tabSteps (.tensor f g) vb tb) a b :=
        fun h => h.mono (steps_tensor_left X ws letterCup carries tabOrig tabSteps f g vb tb)
      refine ⟨fun x a b ha hb han hbn => ?_, fun x y φ hj a b ha hb han hbn => ?_, fun k hk a ha => ?_⟩
      · by_cases hx : x.1 < o + leafCount f
        · exact monoF (F₁ x a b (mem_tensor_left X ws letterCup tabOrig ha hx)
            (mem_tensor_left X ws letterCup tabOrig hb hx) han hbn)
        · obtain ⟨a', ha', rfl⟩ := mem_tensor_right X ws letterCup tabOrig ha (by simp only; omega)
          obtain ⟨b', hb', rfl⟩ := mem_tensor_right X ws letterCup tabOrig hb (by simp only; omega)
          exact mapG (G₁ x a' b' ha' hb' (ne_occOut_of_shiftInp han) (ne_occOut_of_shiftInp hbn)) han hbn
      · rcases hj with h | h
        · have hr := runJoins_range ws f o x y φ h
          exact monoF (F₂ x y φ h a b (mem_tensor_left X ws letterCup tabOrig ha hr.1.2)
            (mem_tensor_left X ws letterCup tabOrig hb hr.2.2) han hbn)
        · have hr := runJoins_range ws g _ x y φ h
          obtain ⟨a', ha', rfl⟩ := mem_tensor_right X ws letterCup tabOrig ha hr.1.1
          obtain ⟨b', hb', rfl⟩ := mem_tensor_right X ws letterCup tabOrig hb hr.2.1
          exact mapG (G₂ x y φ h a' b' ha' hb' (ne_occOut_of_shiftInp han) (ne_occOut_of_shiftInp hbn)) han hbn
      · have hlf := length_runTgt X ws letterCup tabOrig htab f vb tb o
        by_cases hkf : k < (runTgt ws f o).length
        · have e : (runTgt ws (.tensor f g) o)[k] = (runTgt ws f o)[k] := by
            simp only [runTgt]; exact List.getElem_append_left hkf
          rw [e] at ha
          have hxr := runTgt_range ws f o _ (List.getElem_mem hkf)
          have := F₃ k hkf a (mem_tensor_left X ws letterCup tabOrig ha hxr.2)
          have eg : (outOrigins X ws letterCup tabOrig (.tensor f g) vb tb).getD k .occOut =
              (outOrigins X ws letterCup tabOrig f vb tb).getD k .occOut := by
            simp only [outOrigins, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [← hlf]; exact hkf)]
          rw [eg]; exact this
        · have hk' : k - (runTgt ws f o).length < (runTgt ws g (o + leafCount f)).length := by
            simp only [runTgt, List.length_append] at hk; omega
          have e : (runTgt ws (.tensor f g) o)[k] = (runTgt ws g (o + leafCount f))[k - (runTgt ws f o).length] := by
            simp only [runTgt]; exact List.getElem_append_right (by omega)
          rw [e] at ha
          have hxr := runTgt_range ws g _ _ (List.getElem_mem hk')
          obtain ⟨a', ha', rfl⟩ := mem_tensor_right X ws letterCup tabOrig ha hxr.1
          have := G₃ _ hk' a' ha'
          have eg : (outOrigins X ws letterCup tabOrig (.tensor f g) vb tb).getD k .occOut =
              PosSrc.shiftInp (inLen ws f) ((outOrigins X ws letterCup tabOrig g (vb + nVars f)
                (tb + nTurns X ws letterCup f)).getD (k - (runTgt ws f o).length) .occOut) := by
            simp only [outOrigins, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by rw [← hlf]; omega), List.getElem?_map, ← hlf]
            cases (outOrigins X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f))[k -
              (runTgt ws f o).length]? <;> rfl
          rw [eg]
          rcases this with h | ⟨i, h⟩
          · exact Or.inl (by rw [h])
          · exact Or.inr ⟨i, by rw [h]; rfl⟩
  | occ k' => exact fun hT hC vb tb o => leafPaths X ws letterCup carries tabOrig tabSteps htabO _ (by simp) (by simp) hT hC vb tb o
  | read r => exact fun hT hC vb tb o => leafPaths X ws letterCup carries tabOrig tabSteps htabO _ (by simp) (by simp) hT hC vb tb o
  | select ls => exact fun hT hC vb tb o => leafPaths X ws letterCup carries tabOrig tabSteps htabO _ (by simp) (by simp) hT hC vb tb o
  | identity q => exact fun hT hC vb tb o => leafPaths X ws letterCup carries tabOrig tabSteps htabO _ (by simp) (by simp) hT hC vb tb o
  | cup q => exact fun hT hC vb tb o => leafPaths X ws letterCup carries tabOrig tabSteps htabO _ (by simp) (by simp) hT hC vb tb o
  | cap q => exact fun hT hC vb tb o => leafPaths X ws letterCup carries tabOrig tabSteps htabO _ (by simp) (by simp) hT hC vb tb o
  | table l s t => exact fun hT hC vb tb o => leafPaths X ws letterCup carries tabOrig tabSteps htabO _ (by simp) (by simp) hT hC vb tb o

/-! ## The letters on a run have entries -/

theorem mem_letterOrigs_comp_left {f g : CExpr R.signature} {vb tb o : ℕ} {p : (ℕ × ℕ) × PosSrc}
    (hp : p ∈ letterOrigs X ws letterCup tabOrig f vb tb o) : p ∈ letterOrigs X ws letterCup tabOrig (.comp f g) vb tb o := by
  simp only [letterOrigs]; exact List.mem_append_left _ hp

theorem mem_letterOrigs_comp_right {f g : CExpr R.signature} {vb tb o : ℕ} {p : (ℕ × ℕ) × PosSrc}
    (hp : p ∈ letterOrigs X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f)) :
    (p.1, PosSrc.through (outOrigins X ws letterCup tabOrig f vb tb) p.2) ∈
      letterOrigs X ws letterCup tabOrig (.comp f g) vb tb o := by
  simp only [letterOrigs]; exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem mem_letterOrigs_tensor_left {f g : CExpr R.signature} {vb tb o : ℕ} {p : (ℕ × ℕ) × PosSrc}
    (hp : p ∈ letterOrigs X ws letterCup tabOrig f vb tb o) :
    p ∈ letterOrigs X ws letterCup tabOrig (.tensor f g) vb tb o := by
  simp only [letterOrigs]; exact List.mem_append_left _ hp

theorem mem_letterOrigs_tensor_right {f g : CExpr R.signature} {vb tb o : ℕ} {p : (ℕ × ℕ) × PosSrc}
    (hp : p ∈ letterOrigs X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f)) :
    (p.1, PosSrc.shiftInp (inLen ws f) p.2) ∈ letterOrigs X ws letterCup tabOrig (.tensor f g) vb tb o := by
  simp only [letterOrigs]; exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

include htabO in
/-- **The two letters of a join on a run carry origins.** -/
theorem entries_of_runJoins : ∀ (c : CExpr R.signature), TablesCont ws c → ∀ (vb tb o : ℕ) (x y : ℕ × ℕ) (φ : Bool),
    RunJoins ws c o x y φ → (∃ a, (x, a) ∈ letterOrigs X ws letterCup tabOrig c vb tb o) ∧
      ∃ b, (y, b) ∈ letterOrigs X ws letterCup tabOrig c vb tb o
  | .read r, _, vb, tb, o, x, y, φ, h => by
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨⟨PosSrc.var vb, by simp [letterOrigs, leafOrigs_read]⟩,
        ⟨PosSrc.inp 0, by simp [letterOrigs, leafOrigs_read]⟩⟩
  | .select ls, _, vb, tb, o, x, y, φ, h => by
      obtain ⟨j, hj, rfl, rfl, -⟩ := h
      refine ⟨⟨PosSrc.var (vb + j), ?_⟩, ⟨PosSrc.inp j, ?_⟩⟩ <;>
        simp only [letterOrigs, leafOrigs_select, mem_two_ranges]
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
  | .table l s t, hT, vb, tb, o, x, y, φ, h => by
      obtain ⟨j, hj, rfl, rfl, -⟩ := h
      refine ⟨⟨PosSrc.inp (tableCont ws s (portWordAt ws s).length j), ?_⟩,
        ⟨PosSrc.inp (tableCont ws s (portWordAt ws s).length j), ?_⟩⟩ <;>
        simp only [letterOrigs, leafOrigs_table X ws letterCup tabOrig htabO, mem_two_ranges]
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl ⟨_, hT j hj, rfl⟩
  | .comp f g, hT, vb, tb, o, x, y, φ, h => by
      rcases h with h | h | ⟨k, a₀, b₀, hka, hkb, -⟩
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := entries_of_runJoins f hT.1 vb tb o x y φ h
        exact ⟨⟨a, mem_letterOrigs_comp_left X ws letterCup tabOrig ha⟩,
          ⟨b, mem_letterOrigs_comp_left X ws letterCup tabOrig hb⟩⟩
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := entries_of_runJoins g hT.2 _ _ _ x y φ h
        exact ⟨⟨_, mem_letterOrigs_comp_right X ws letterCup tabOrig ha⟩,
          ⟨_, mem_letterOrigs_comp_right X ws letterCup tabOrig hb⟩⟩
      · have htab : ∀ l s t, (tabOrig l s t).length = (portWordAt ws t).length := fun l s t => by simp [htabO]
        obtain ⟨hk₁, ex⟩ := List.getElem?_eq_some_iff.mp hka
        obtain ⟨hk₂, ey⟩ := List.getElem?_eq_some_iff.mp hkb
        have hxe := tgt_mem_letterOrigs X ws letterCup tabOrig htab f vb tb o k hk₁
        have hye := src_mem_letterOrigs X ws letterCup tabOrig g (vb + nVars f) (tb + nTurns X ws letterCup f)
          (o + leafCount f) k hk₂
        rw [ex] at hxe
        rw [ey] at hye
        exact ⟨⟨_, mem_letterOrigs_comp_left X ws letterCup tabOrig hxe⟩,
          ⟨_, mem_letterOrigs_comp_right X ws letterCup tabOrig hye⟩⟩
  | .tensor f g, hT, vb, tb, o, x, y, φ, h => by
      rcases h with h | h
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := entries_of_runJoins f hT.1 vb tb o x y φ h
        exact ⟨⟨a, mem_letterOrigs_tensor_left X ws letterCup tabOrig ha⟩,
          ⟨b, mem_letterOrigs_tensor_left X ws letterCup tabOrig hb⟩⟩
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := entries_of_runJoins g hT.2 _ _ _ x y φ h
        exact ⟨⟨_, mem_letterOrigs_tensor_right X ws letterCup tabOrig ha⟩,
          ⟨_, mem_letterOrigs_tensor_right X ws letterCup tabOrig hb⟩⟩
  | .occ _, _, _, _, _, _, _, _, h => h.elim
  | .identity _, _, _, _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, _, _, _, h => h.elim

/-! ## Letters anchored at a text variable -/

/-- **A letter anchored at the text variables**: every origin it carries that is no output of an occurrence is joined in
the strand graph to a text variable. -/
def LetterAnchored (c : CExpr R.signature) (x : ℕ × ℕ) : Prop :=
  ∀ a, (x, a) ∈ letterOrigs X ws letterCup tabOrig c 0 0 0 → a ≠ .occOut →
    ∃ i, Relation.EqvGen (fun u v => (u, v) ∈ strandSteps X ws letterCup carries tabOrig tabSteps c 0 0) a (.var i)

/-- **Outputs of occurrences meet the other origins only at text variables** along the runs: at a join of two
letters on a run, an origin that is no output of an occurrence next to an entry that is one is a text variable. -/
def OccOutMeetsVars (c : CExpr R.signature) : Prop :=
  ∀ x y φ, RunJoins ws c 0 x y φ → ∀ a b, (x, a) ∈ letterOrigs X ws letterCup tabOrig c 0 0 0 →
    (y, b) ∈ letterOrigs X ws letterCup tabOrig c 0 0 0 →
    (a = .occOut → b ≠ .occOut → ∃ i, b = .var i) ∧ (b = .occOut → a ≠ .occOut → ∃ i, a = .var i)

include htabO in
/-- **Anchoring passes along a join of a run.** -/
theorem letterAnchored_join (c : CExpr R.signature) (hT : TablesCont ws c) (hC : CapsReadC X ws letterCup c)
    (hm : OccOutMeetsVars X ws letterCup tabOrig c) {x y : ℕ × ℕ} {φ : Bool} (hj : RunJoins ws c 0 x y φ) :
    LetterAnchored X ws letterCup carries tabOrig tabSteps c x ↔
      LetterAnchored X ws letterCup carries tabOrig tabSteps c y := by
  have P := (runsPathsAt X ws letterCup carries tabOrig tabSteps htabO c hT hC 0 0 0).2.1
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := entries_of_runJoins X ws letterCup tabOrig htabO c hT 0 0 0 x y φ hj
  constructor
  · intro hx b hb hbn
    by_cases ha : a₀ = .occOut
    · obtain ⟨i, rfl⟩ := (hm x y φ hj a₀ b ha₀ hb).1 ha hbn
      exact ⟨i, .refl _⟩
    · obtain ⟨i, hi⟩ := hx a₀ ha₀ ha
      exact ⟨i, .trans _ _ _ (.symm _ _ (P x y φ hj a₀ b ha₀ hb ha hbn).eqvGen) hi⟩
  · intro hy a ha han
    by_cases hb : b₀ = .occOut
    · obtain ⟨i, rfl⟩ := (hm x y φ hj a b₀ ha hb₀).2 hb han
      exact ⟨i, .refl _⟩
    · obtain ⟨i, hi⟩ := hy b₀ hb₀ hb
      exact ⟨i, .trans _ _ _ (P x y φ hj a b₀ ha hb₀ han hb).eqvGen hi⟩

include htabO in
/-- **Anchoring passes along a run.** -/
theorem letterAnchored_runLinked (c : CExpr R.signature) (hT : TablesCont ws c) (hC : CapsReadC X ws letterCup c)
    (hm : OccOutMeetsVars X ws letterCup tabOrig c) {x z : ℕ × ℕ} (hxz : RunLinked ws c x z) :
    LetterAnchored X ws letterCup carries tabOrig tabSteps c x ↔
      LetterAnchored X ws letterCup carries tabOrig tabSteps c z := by
  induction hxz with
  | rel _ _ h => obtain ⟨φ, hj⟩ := h; exact letterAnchored_join X ws letterCup carries tabOrig tabSteps htabO c hT hC hm hj
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit htabO in
theorem eqvGen_strandLink {c : CExpr R.signature} {a b : PosSrc}
    (h : Relation.EqvGen (fun u v => (u, v) ∈ strandSteps X ws letterCup carries tabOrig tabSteps c 0 0) a b) :
    Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl a) (.inl b) := by
  induction h with
  | rel u v h => exact .rel _ _ h
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

include htabO in
/-- **Every turn slot is joined to a text variable** (the hypothesis `hlink` of `anchoredCL_of_turnsLinked`;
Lemmas 14.40 and 14.46): when every turn slot is joined in the strand graph to an origin, no output of
an occurrence, carried by a letter whose run reaches an anchored letter (a reader at the start of the run), and the
outputs of occurrences meet the other origins only at text variables. -/
theorem turnsLinked_of_runs (c : CExpr R.signature) (hT : TablesCont ws c) (hC : CapsReadC X ws letterCup c)
    (hm : OccOutMeetsVars X ws letterCup tabOrig c)
    (hturn : ∀ k < nTurns X ws letterCup c, ∃ x a, (x, a) ∈ letterOrigs X ws letterCup tabOrig c 0 0 0 ∧
      a ≠ .occOut ∧
      Relation.EqvGen (fun u v => (u, v) ∈ strandSteps X ws letterCup carries tabOrig tabSteps c 0 0) (.turn k) a ∧
      ∃ z, RunLinked ws c x z ∧ LetterAnchored X ws letterCup carries tabOrig tabSteps c z) :
    ∀ k < nTurns X ws letterCup c, ∃ i,
      Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn k)) (.inl (.var i)) := by
  intro k hk
  obtain ⟨x, a, ha, han, hka, z, hxz, hz⟩ := hturn k hk
  obtain ⟨i, hi⟩ := (letterAnchored_runLinked X ws letterCup carries tabOrig tabSteps htabO c hT hC hm hxz).mpr hz
    a ha han
  exact ⟨i, eqvGen_strandLink X ws letterCup carries tabOrig tabSteps (.trans _ _ _ hka hi)⟩

end SymPlGH.Paper.Section14Record

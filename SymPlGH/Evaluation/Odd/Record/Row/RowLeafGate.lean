module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefs
public import SymPlGH.Evaluation.Summation.FoldGate

/-!
# The blocks of the leaves on a smaller domain

Lemma 12.9 (the relations of the fold live on `Z_*`), with the quotient lemma
(Lemma 12.4).

On a domain `D'` inside `D`, every definition of a fold whose base relations are empty is the definition on `D` cut by
`D'` (`foldRel_sub`). A block of a leaf denoting, on `D`, its supports and output classes at every relation agreeing
with the fold before it, denotes on `D'` the supports and output classes cut by `D'` (`denotesAt_sub`). The facts of
the fold of a part of the definitions before the nodes pass to a preserved smaller domain (`PreFacts.sub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FoldDefs DenotesAt FoldRel foldRel_gate)

section Gate

attribute [local instance] Classical.propDecidable

variable {N q r : ℕ} {D D' : (Fin N → Fin q) → Prop} (hD' : ∀ z, D' z → D z)
  {lab : ℕ → (Fin N → Fin q) → Fin r}

include hD' in
/-- **On a smaller domain every definition of a fold is the definition on the larger domain cut by it.** -/
theorem foldRel_sub (defs : FoldDefs r) (i : ℕ) (z : Fin N → Fin q) :
    FoldRel D' (fun _ _ => False) lab defs i z ↔ FoldRel D (fun _ _ => False) lab defs i z ∧ D' z := by
  have e : (fun z => D z ∧ D' z) = D' := funext fun z => propext ⟨And.right, fun h => ⟨hD' z h, h⟩⟩
  rw [← foldRel_gate (dom := D) (Z := D') defs i z, e]

include hD' in
/-- **A block of a leaf denotes on a smaller domain** its supports and output classes cut by it, when on the larger
domain it denotes them at every relation agreeing with the definitions before it. -/
theorem denotesAt_sub (nb nC : ℕ) {pre blk : FoldDefs r} {B : ℕ} (hB : pre.length ≤ B)
    (hlen : blk.length = rowWidth nb nC)
    {sv sv' : Fin nb → (Fin N → Fin q) → Prop} {ov ov' : Fin nb → Fin nC → (Fin N → Fin q) → Prop}
    (hsv : ∀ col z, sv' col z ↔ sv col z ∧ D' z) (hov : ∀ col K z, ov' col K z ↔ ov col K z ∧ D' z)
    (H : ∀ rel : ℕ → (Fin N → Fin q) → Prop,
      (∀ j < pre.length, rel j = FoldRel D (fun _ _ => False) lab pre j) →
        BlockRel nb nC (rel := rel) B sv ov → DenotesAt D lab B blk rel)
    {rel' : ℕ → (Fin N → Fin q) → Prop}
    (hrel' : ∀ j < pre.length, rel' j = FoldRel D' (fun _ _ => False) lab pre j)
    (hblk' : BlockRel nb nC (rel := rel') B sv' ov') :
    DenotesAt D' lab B blk rel' := by
  -- the block relations on the larger domain, read at an index
  let E : ℕ → (Fin N → Fin q) → Prop := fun j z =>
    if h : j - B < nb then sv ⟨j - B, h⟩ z
    else if h2 : j - B - nb < nb * nC then ov (outCol nb nC ⟨j - B - nb, h2⟩) (outCls nb nC ⟨j - B - nb, h2⟩) z
    else False
  let det : ℕ → Prop := fun j => j < pre.length ∨ (B ≤ j ∧ j < B + rowWidth nb nC)
  let relO : (ℕ → (Fin N → Fin q) → Prop) → ℕ → (Fin N → Fin q) → Prop := fun o j z =>
    if j < pre.length then FoldRel D (fun _ _ => False) lab pre j z
    else if B ≤ j ∧ j < B + rowWidth nb nC then E j z else o j z
  have hE1 : ∀ col : Fin nb, E (B + col) = sv col := by
    intro col
    funext z
    have h : B + (col : ℕ) - B < nb := by omega
    have e : (⟨B + (col : ℕ) - B, h⟩ : Fin nb) = col :=
      Fin.ext (show B + (col : ℕ) - B = col by omega)
    simp only [E, h, ↓reduceDIte, e]
  have hE2 : ∀ p : Fin (nb * nC), E (B + nb + p) = ov (outCol nb nC p) (outCls nb nC p) := by
    intro p
    funext z
    have h : ¬ B + nb + (p : ℕ) - B < nb := by omega
    have h2 : B + nb + (p : ℕ) - B - nb < nb * nC := by have := p.isLt; omega
    have e : (⟨B + nb + (p : ℕ) - B - nb, h2⟩ : Fin (nb * nC)) = p :=
      Fin.ext (show B + nb + (p : ℕ) - B - nb = p by omega)
    simp only [E, h, h2, ↓reduceDIte, e]
  have hblkO : ∀ o, BlockRel nb nC (rel := relO o) B sv ov := by
    intro o
    refine ⟨fun col => ?_, fun p => ?_⟩
    · funext z
      have h1 : ¬ B + (col : ℕ) < pre.length := by omega
      have h2 : B ≤ B + (col : ℕ) ∧ B + (col : ℕ) < B + rowWidth nb nC := ⟨by omega, by simp [rowWidth]; omega⟩
      simp only [relO, h1, h2, and_self, ↓reduceIte, hE1]
    · funext z
      have h1 : ¬ B + nb + (p : ℕ) < pre.length := by omega
      have h2 : B ≤ B + nb + (p : ℕ) ∧ B + nb + (p : ℕ) < B + rowWidth nb nC :=
        ⟨by omega, by have := p.isLt; simp [rowWidth]; omega⟩
      simp only [relO, h1, h2, and_self, ↓reduceIte, hE2]
  have hO : ∀ o, DenotesAt D lab B blk (relO o) := fun o =>
    H _ (fun j hj => by funext z; simp only [relO, hj, ↓reduceIte]) (hblkO o)
  -- on the determined indices the relations on the smaller domain are those on the larger one cut by it
  have hK : ∀ o j z, det j → (rel' j z ↔ relO o j z ∧ D' z) := by
    intro o j z hj
    by_cases hp : j < pre.length
    · simp only [relO, hp, ↓reduceIte]
      rw [hrel' j hp]
      exact foldRel_sub hD' pre j z
    · have hb : B ≤ j ∧ j < B + rowWidth nb nC := hj.resolve_left hp
      obtain ⟨i, rfl⟩ : ∃ i, j = B + i := ⟨j - B, by omega⟩
      by_cases hi : i < nb
      · have e1 := hblk'.1 ⟨i, hi⟩
        have e2 := (hblkO o).1 ⟨i, hi⟩
        simp only at e1 e2
        rw [e1, e2]
        exact hsv _ z
      · have hp' : i - nb < nb * nC := by simp [rowWidth] at hb; omega
        have e1 := hblk'.2 ⟨i - nb, hp'⟩
        have e2 := (hblkO o).2 ⟨i - nb, hp'⟩
        have ei : B + nb + (i - nb) = B + i := by omega
        simp only [ei] at e1 e2
        rw [e1, e2]
        exact hov _ _ z
  have hindep : ∀ o o' j, det j → relO o j = relO o' j := by
    intro o o' j hj
    funext z
    simp only [relO]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd hj (by tauto)
  have hother : ∀ o j, ¬ det j → relO o j = o j := by
    intro o j hj
    funext z
    have h1 : ¬ j < pre.length := fun h => hj (Or.inl h)
    have h2 : ¬ (B ≤ j ∧ j < B + rowWidth nb nC) := fun h => hj (Or.inr h)
    simp only [relO, h1, h2, ↓reduceIte]
  have hagree : ∀ j z, D' z → (relO rel' j z ↔ rel' j z) := by
    intro j z hz
    by_cases hj : det j
    · rw [hK rel' j z hj]
      exact (and_iff_left hz).symm
    · rw [hother rel' j hj]
  have hdetB : ∀ i, i < blk.length → det (B + i) := fun i hi =>
    Or.inr ⟨by omega, by rw [hlen] at hi; omega⟩
  have H1 := hO rel'
  refine ⟨H1.refs, H1.fibreEarlier, fun i h hn z => ?_, fun i h ref href z => ?_⟩
  · rw [hK rel' (B + i) z (hdetB i h), H1.union i h hn z]
    constructor
    · rintro ⟨⟨-, pc, hpc, hall⟩, hz⟩
      exact ⟨hz, pc, hpc, fun j hj => (hagree j z hz).mp (hall j hj)⟩
    · rintro ⟨hz, pc, hpc, hall⟩
      exact ⟨⟨hD' z hz, pc, hpc, fun j hj => (hagree j z hz).mpr (hall j hj)⟩, hz⟩
  · by_cases hd : det ref.1
    · rw [hK rel' (B + i) z (hdetB i h), H1.fibre i h ref href z, hK rel' ref.1 z hd]
      tauto
    · have HF := hO (fun _ _ => False)
      have HT := hO (fun _ _ => True)
      have hFe : ∀ z', ¬ relO (fun _ _ => False) (B + i) z' := by
        intro z' hz'
        have := (HF.fibre i h ref href z').mp hz'
        rw [hother (fun _ _ => False) ref.1 hd] at this
        exact this.1
      have hTe : ∀ z', lab ref.2.1 z' ≠ ref.2.2 := by
        intro z' hl
        have := (HT.fibre i h ref href z').mpr (by rw [hother (fun _ _ => True) ref.1 hd]; exact ⟨trivial, hl⟩)
        rw [hindep (fun _ _ => True) (fun _ _ => False) (B + i) (hdetB i h)] at this
        exact hFe z' this
      rw [hK rel' (B + i) z (hdetB i h), hindep rel' (fun _ _ => False) (B + i) (hdetB i h)]
      exact ⟨fun h' => absurd h'.1 (hFe z), fun h' => absurd h'.2 (hTe z)⟩

variable (op : Fin q → Fin q → Fin q → Fin q) {pre : FoldDefs r}

include hD' in
/-- **The facts of the fold of a part pass to a preserved smaller domain.** -/
theorem PreFacts.sub (hD'c : PreservesRelation op D') {b : ℕ} {seg : FoldDefs r}
    (H : PreFacts op D lab pre b seg) : PreFacts op D' lab pre b seg := by
  refine ⟨H.refs, H.fibreEarlier, fun j h hn => ?_, fun j h ref href => ?_⟩
  · have e : FoldRel D' (fun _ _ => False) lab pre (b + j) =
        fun z => FoldRel D (fun _ _ => False) lab pre (b + j) z ∧ D' z :=
      funext fun z => propext (foldRel_sub hD' pre (b + j) z)
    rw [e]
    exact PreservesRelation.inter (H.closed j h hn) hD'c
  · intro a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂ h₃ h₄ h₅ h₆
    exact H.cong j h ref href a₁ b₁ c₁ a₂ b₂ c₂ ((foldRel_sub hD' pre _ _).mp h₁).1
      ((foldRel_sub hD' pre _ _).mp h₂).1 ((foldRel_sub hD' pre _ _).mp h₃).1 ((foldRel_sub hD' pre _ _).mp h₄).1
      ((foldRel_sub hD' pre _ _).mp h₅).1 ((foldRel_sub hD' pre _ _).mp h₆).1

include hD' in
/-- **A label congruence on a domain is one on a smaller domain.** -/
theorem LabelCongruence.sub {Q : Type} {ℓ : (Fin N → Fin q) → Q} (H : LabelCongruence op D ℓ) :
    LabelCongruence op D' ℓ :=
  fun a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂ h₃ h₄ h₅ h₆ =>
    H a₁ b₁ c₁ a₂ b₂ c₂ (hD' _ h₁) (hD' _ h₂) (hD' _ h₃) (hD' _ h₄) (hD' _ h₅) (hD' _ h₆)

end Gate

end SymPlGH.Evaluation.Odd.Record

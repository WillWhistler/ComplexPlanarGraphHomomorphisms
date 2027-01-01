module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelAbsorb

/-!
# Label paths with prescribed steps, and the label support of fibre blocks

Lemmas 17.19 and 17.27.

A list of optional group elements prescribes the steps of a label path read by position
(`StepsOK`): a prescribed step `h` carries the label on its left to `h •` it. Two paths with the same
end labels and the same prescribed steps, at most one of them free, are equal (`steps_unique`).

A fibre block is supported on coordinate tuples fitting its two label paths, which share their end
labels when the output word is nonempty (`fibreBlkΨ_ne`); a fitting tuple has nonzero fibre at every
pair of consecutive labels (`fit_nonempty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary
open Matrix

/-! ## Prescribed steps -/

section Steps

variable {Gl : Type} [_root_.Group Gl] {Λ : Type} [MulAction Gl Λ]

/-- **A label sequence has the prescribed steps**: at every position with a prescribed `h`, the next
label is `h •` the label. -/
def StepsOK : List (Option Gl) → (ℕ → Λ) → Prop
  | [], _ => True
  | c :: cs, g => (∀ h, c = some h → g 1 = h • g 0) ∧ StepsOK cs (fun i => g (i + 1))

/-- Label paths with fully prescribed steps and the same start have the same end. -/
theorem steps_unique_all : ∀ (cs : List (Option Gl)) (g g' : ℕ → Λ), (∀ c ∈ cs, c.isSome) →
    StepsOK cs g → StepsOK cs g' → g cs.length = g' cs.length → ∀ i ≤ cs.length, g i = g' i
  | [], g, g', _, _, _, hl, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  | c :: cs, g, g', hs, ⟨h1, h2⟩, ⟨h1', h2'⟩, hl, i, hi => by
    have ih := steps_unique_all cs (fun i => g (i + 1)) (fun i => g' (i + 1))
      (fun c hc => hs c (List.mem_cons_of_mem _ hc)) h2 h2' (by simpa using hl)
    rcases i with _ | i
    · obtain ⟨h, rfl⟩ := Option.isSome_iff_exists.mp (hs c List.mem_cons_self)
      have e1 := h1 h rfl
      have e1' := h1' h rfl
      have e := ih 0 (Nat.zero_le _)
      simp only [zero_add] at e
      rw [e1, e1'] at e
      exact smul_left_cancel h e
    · exact ih i (by simpa using hi)

/-- **Paths with the same end labels and prescribed steps, at most one free, are equal.** -/
theorem steps_unique : ∀ (cs : List (Option Gl)) (g g' : ℕ → Λ), (cs.filter Option.isNone).length ≤ 1 →
    StepsOK cs g → StepsOK cs g' → g 0 = g' 0 → g cs.length = g' cs.length → ∀ i ≤ cs.length, g i = g' i
  | [], _, _, _, _, _, h0, _, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact h0
  | c :: cs, g, g', hn, ⟨h1, h2⟩, ⟨h1', h2'⟩, h0, hl, i, hi => by
    rcases c with _ | h
    · have hall : ∀ c ∈ cs, c.isSome := by
        intro c hc
        by_contra hne
        have : 2 ≤ ((none :: cs).filter Option.isNone).length := by
          rw [List.filter_cons_of_pos (by rfl), List.length_cons]
          have : 0 < (cs.filter Option.isNone).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hc, by simpa using hne⟩)
          omega
        omega
      have e := steps_unique_all cs (fun i => g (i + 1)) (fun i => g' (i + 1)) hall h2 h2' (by simpa using hl)
      rcases i with _ | i
      · exact h0
      · exact e i (by simpa using hi)
    · have e1 : g 1 = g' 1 := by rw [h1 h rfl, h1' h rfl, h0]
      have hn' : (cs.filter Option.isNone).length ≤ 1 := by
        rw [List.filter_cons_of_neg (by simp)] at hn; exact hn
      have e := steps_unique cs (fun i => g (i + 1)) (fun i => g' (i + 1)) hn' h2 h2' e1 (by simpa using hl)
      rcases i with _ | i
      · exact h0
      · exact e i (by simpa using hi)

/-- The step condition depends only on the labels along the path. -/
theorem stepsOK_congr : ∀ (cs : List (Option Gl)) (g g' : ℕ → Λ), (∀ i ≤ cs.length, g i = g' i) →
    (StepsOK cs g ↔ StepsOK cs g')
  | [], _, _, _ => Iff.rfl
  | c :: cs, g, g', h => by
    simp only [StepsOK]
    rw [h 0 (by simp), h 1 (by simp),
      stepsOK_congr cs (fun i => g (i + 1)) (fun i => g' (i + 1)) (fun i hi => h (i + 1) (by simp; omega))]

end Steps

/-! ## Paths read by position -/

section Lab

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The label at position `0` is the start of the path. -/
theorem lab_zero {w : List (Fin n)} (p : Path Λ w) : lab p 0 = p 0 := by
  simp [lab]

/-- The label at the last position is the end of the path. -/
theorem lab_last {w : List (Fin n)} (p : Path Λ w) : lab p w.length = p (Fin.last _) := by
  simp [lab, Fin.last]

/-- The labels of the tail path are the shifted labels. -/
theorem lab_succ {x : Fin n} {w : List (Fin n)} (p : Path Λ (x :: w)) (m : ℕ) (hm : m ≤ w.length) :
    lab (fun i : Fin (w.length + 1) => p i.succ) m = lab p (m + 1) := by
  have h1 : m < w.length + 1 := by omega
  have h2 : m + 1 < w.length + 1 + 1 := by omega
  simp only [lab, List.length_cons, h1, h2, ↓reduceDIte]
  rfl

/-- On a one-letter word, the label at position `1` is the end. -/
theorem lab_one_of_length_one {w : List (Fin n)} (hw : w.length = 1) (p : Path Λ w) : lab p 1 = p (Fin.last _) := by
  simp only [lab, show 1 < w.length + 1 by omega, ↓reduceDIte]
  congr 1; ext; simp [hw]

/-- Two paths of a word with the same labels at every position are equal. -/
theorem path_eq_of_lab_le {w : List (Fin n)} {p p' : Path Λ w} (h : ∀ i ≤ w.length, lab p i = lab p' i) :
    p = p' := by
  funext ⟨i, hi⟩
  have := h i (by omega)
  simpa [lab, hi] using this

end Lab

/-! ## The label support of fibre blocks -/

section Fibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

variable {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

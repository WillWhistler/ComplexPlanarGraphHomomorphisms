module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscTotalSim

/-!
# The matching of the steps from the matching of the root (Section 14.10, Lemma 14.47)

When the text `cT` is matched with the text `cD` as a whole (`NodeSim` at the root: both at the leaf `0`, variables from
`0`, right lift `1`), every step of `cT` between letters of `U` is matched by a chain of `cD` between the images of its
ends with the move of the step (`letterStepSimOn_of_nodeSim`): a band by the clause `bands`, a crossing and a reader
step by the clause `leaves`, their moves being `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Bounds

variable {n : ℕ} {S : CouponSignature n}

/-- The leaves of an expression lie in its range of leaves. -/
theorem leavesFrom_idx_bound : ∀ (c : CExpr S) (b : ℕ) (e : ℕ × CExpr S), e ∈ leavesFrom c b →
    b ≤ e.1 ∧ e.1 < b + leafCount c
  | .comp f g, b, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · have := leavesFrom_idx_bound f b e h; simp only [leafCount]; omega
      · have := leavesFrom_idx_bound g _ e h; simp only [leafCount]; omega
  | .tensor f g, b, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · have := leavesFrom_idx_bound f b e h; simp only [leafCount]; omega
      · have := leavesFrom_idx_bound g _ e h; simp only [leafCount]; omega
  | .occ _, b, e, h => by simp [leavesFrom] at h; subst h; simp [leafCount]
  | .read _, b, e, h => by simp [leavesFrom] at h; subst h; simp [leafCount]
  | .select _, b, e, h => by simp [leavesFrom] at h; subst h; simp [leafCount]
  | .identity _, b, e, h => by simp [leavesFrom] at h; subst h; simp [leafCount]
  | .cup _, b, e, h => by simp [leavesFrom] at h; subst h; simp [leafCount]
  | .cap _, b, e, h => by simp [leavesFrom] at h; subst h; simp [leafCount]
  | .table _ _ _, b, e, h => by simp [leavesFrom] at h; subst h; simp [leafCount]

/-- The free selections of an expression lie in its range of leaves. -/
theorem freeSelects_bound : ∀ (c : CExpr S) (b : ℕ) (e : ℕ × CExpr S), e ∈ freeSelects c b →
    b ≤ e.1 ∧ e.1 < b + leafCount c
  | .comp f g, b, e, h => by
      simp only [freeSelects, List.mem_append] at h
      rcases h with h | h
      · have := freeSelects_bound f b e h; simp only [leafCount]; omega
      · split_ifs at h
        · simp at h
        · have := freeSelects_bound g _ e h; simp only [leafCount]; omega
  | .tensor f g, b, e, h => by
      simp only [freeSelects, List.mem_append] at h
      rcases h with h | h
      · have := freeSelects_bound f b e h; simp only [leafCount]; omega
      · have := freeSelects_bound g _ e h; simp only [leafCount]; omega
  | .select _, b, e, h => by simp [freeSelects] at h; subst h; simp [leafCount]
  | .occ _, b, e, h => by simp [freeSelects] at h
  | .read _, b, e, h => by simp [freeSelects] at h
  | .identity _, b, e, h => by simp [freeSelects] at h
  | .cup _, b, e, h => by simp [freeSelects] at h
  | .cap _, b, e, h => by simp [freeSelects] at h
  | .table _ _ _, b, e, h => by simp [freeSelects] at h

end Bounds

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}

/-- **The steps of a text matched as a whole are matched**: from `NodeSim` at the root, every step of `cT` between
letters of `U` is matched by a chain of `cD` between the images of its ends with the move of the step, at the right
lift `1`. -/
theorem step_of_nodeSim {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {cT cD : CExpr R₀.signature}
    {yT yD : List (Fin d)}
    (h : NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD cT cD 0 0 0 0 1 1) :
    ∀ st x z, U x → U z → StepJoins ws passes cT st x z → ∃ s, LetterChainOK ws passes cD (lm x) s (lm z) ∧
      chainTransport T code act inProgram outP X ws 1 cD yD s = stepPerm T code act inProgram outP X ws 1 cT yT st true := by
  intro st x z hx hz hs
  cases st with
  | band i k =>
      obtain ⟨A, B, hi, ha, hb⟩ := hs
      obtain ⟨s, hs', he⟩ := h.bands i A B k x z hi ha hb hx hz
      refine ⟨s, hs', he.trans ?_⟩
      simp only [stepPerm, ↓reduceIte, stepMoves, bandMoves]
  | cross o j =>
      have hr : x.1 < 0 + leafCount cT := by
        obtain ⟨l, s, t, hl, -, -, rfl, -⟩ := hs
        exact (leavesFrom_idx_bound cT 0 _ hl).2
      obtain ⟨s, hs', he⟩ := h.leaves _ x z hs (fun _ _ h => by cases h) (Nat.zero_le _) hr hx hz
      exact ⟨s, hs', by rw [he]; simp [stepPerm, stepMoves, movesPerm]⟩
  | read o =>
      have hr : x.1 < 0 + leafCount cT := by
        obtain ⟨⟨a, hl | hl⟩, rfl, -⟩ := hs
        · exact (leavesFrom_idx_bound cT 0 _ hl).2
        · exact (freeSelects_bound cT 0 _ hl).2
      obtain ⟨s, hs', he⟩ := h.leaves _ x z hs (fun _ _ h => by cases h) (Nat.zero_le _) hr hx hz
      exact ⟨s, hs', by rw [he]; simp [stepPerm, stepMoves, movesPerm]⟩

/-- **The matching of the steps of a text matched as a whole**, with equal typed letters at the images. -/
theorem letterStepSimOn_of_nodeSim {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {cT cD : CExpr R₀.signature}
    {yT yD : List (Fin d)}
    (h : NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD cT cD 0 0 0 0 1 1)
    (hent : ∀ x a, U x → LeafEntry T inProgram outP X ws 1 cT 0 x a → LeafEntry T inProgram outP X ws 1 cD 0 (lm x) a) :
    LetterStepSimOn T code act inProgram outP X ws passes 1 cT cD yT yD lm U :=
  ⟨hent, step_of_nodeSim h⟩

/-- **The matching of the steps of a text matched as a whole, up to sorts**: the typed letters of the images have the
sorts of the typed letters of the letters. -/
theorem letterStepSimOnS_of_nodeSim {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {cT cD : CExpr R₀.signature}
    {yT yD : List (Fin d)}
    (h : NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD cT cD 0 0 0 0 1 1)
    (hent : ∀ x a, U x → LeafEntry T inProgram outP X ws 1 cT 0 x a →
      ∃ a', LeafEntry T inProgram outP X ws 1 cD 0 (lm x) a' ∧ RT.letterSort a' = RT.letterSort a) :
    LetterStepSimOnS T code act inProgram outP X ws passes 1 cT cD yT yD lm U :=
  ⟨hent, step_of_nodeSim h⟩

end SymPlGH.Paper.Section14Record

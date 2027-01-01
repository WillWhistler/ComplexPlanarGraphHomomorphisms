module

public import SymPlGH.Paper.Section14PlusDiscNamesCorr

/-!
# Every letter off the colour wires has a corresponding letter, from a matching of the steps (Section 14.10, Lemma 14.47)

Let `c` and `c'` be two expressions of one word program with a map `lm` of the letters of `c` to the letters of `c'`,
`y`, `y'` tuples of their variables, and `U` a set of letters of `c` closed under the steps of the chains of letters.
When every typed letter of a letter of `U` is a typed letter of its image, and every step of `c` between letters of `U`
is matched by a chain of `c'` between the images of its ends whose move at `y'` is the move of the step at `y`
(`LetterStepSimOn`), every chain of letters of `c` with its pair that ends in `U` is carried to a chain of `c'` with the
same pair (`pairChainOK_simOn`).

At a closed record, with `U` the letters joined by steps to a letter off the colour wires of an occurrence of a node
(`Record.labRun`), this gives the corresponding letters of `Record.TotalD` (`totalD_of_sim`), when the readers of the
variables in `U` are carried to readers of variables related by `κrel` and every letter off the colour wires of an
occurrence is reached in `D⁺` from the reader of a variable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Sim

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **The steps of the chains of letters of `c` in the set `U` are matched in `c'`** through the map `lm` of the
letters: every typed letter of a letter of `U` is a typed letter of its image, and every step of `c` from `x` to `z`,
both in `U`, is matched by a chain of `c'` from the image of `x` to the image of `z` whose move at `y'` is the move of
the step at `y`. -/
structure LetterStepSimOn (ρ : H) (c c' : CExpr R₀.signature) (y y' : List (Fin d)) (lm : ℕ × ℕ → ℕ × ℕ)
    (U : ℕ × ℕ → Prop) : Prop where
  entry : ∀ x a, U x → LeafEntry T inProgram outP X ws ρ c 0 x a → LeafEntry T inProgram outP X ws ρ c' 0 (lm x) a
  step : ∀ st x z, U x → U z → StepJoins ws passes c st x z → ∃ s, LetterChainOK ws passes c' (lm x) s (lm z) ∧
    chainTransport T code act inProgram outP X ws ρ c' y' s = stepPerm T code act inProgram outP X ws ρ c y st true

variable {T code act inProgram outP X ws passes}

/-- The first letter of a chain lies in a set closed under the steps when its last letter does. -/
theorem mem_of_letterChainOK {c : CExpr R₀.signature} {U : ℕ × ℕ → Prop}
    (hU : ∀ st x z, StepJoins ws passes c st x z → (U x ↔ U z)) :
    ∀ (s : List (FlowStep × Bool)) (x x' : ℕ × ℕ), LetterChainOK ws passes c x s x' → U x' → U x
  | [], x, x', hs, h => by
      have e : x = x' := hs
      rw [e]; exact h
  | (st, true) :: s, x, x', hs, h => by
      obtain ⟨z, hz, hr⟩ := hs
      exact (hU st x z hz).mpr (mem_of_letterChainOK hU s z x' hr h)
  | (st, false) :: s, x, x', hs, h => by
      obtain ⟨z, hz, hr⟩ := hs
      exact (hU st z x hz).mp (mem_of_letterChainOK hU s z x' hr h)

/-- **A chain of letters of `c` ending in `U` is carried to a chain of `c'` with the same move.** -/
theorem letterChainOK_simOn {ρ : H} {c c' : CExpr R₀.signature} {y y' : List (Fin d)} {lm : ℕ × ℕ → ℕ × ℕ}
    {U : ℕ × ℕ → Prop} (hU : ∀ st x z, StepJoins ws passes c st x z → (U x ↔ U z))
    (h : LetterStepSimOn T code act inProgram outP X ws passes ρ c c' y y' lm U) :
    ∀ (s : List (FlowStep × Bool)) (x x' : ℕ × ℕ), LetterChainOK ws passes c x s x' → U x' →
      ∃ s', LetterChainOK ws passes c' (lm x) s' (lm x') ∧
        chainTransport T code act inProgram outP X ws ρ c' y' s' = chainTransport T code act inProgram outP X ws ρ c y s
  | [], x, x', hs, _ => ⟨[], congrArg lm hs, rfl⟩
  | (st, true) :: s, x, x', hs, hx' => by
      obtain ⟨z, hz, hr⟩ := hs
      have hUz := mem_of_letterChainOK hU s z x' hr hx'
      obtain ⟨s₁, h₁, e₁⟩ := h.step st x z ((hU st x z hz).mpr hUz) hUz hz
      obtain ⟨s₂, h₂, e₂⟩ := letterChainOK_simOn hU h s z x' hr hx'
      refine ⟨s₁ ++ s₂, letterChainOK_append passes c' s₁ s₂ _ _ _ h₁ h₂, ?_⟩
      rw [chainTransport_append, e₁, e₂]
      rfl
  | (st, false) :: s, x, x', hs, hx' => by
      obtain ⟨z, hz, hr⟩ := hs
      have hUz := mem_of_letterChainOK hU s z x' hr hx'
      obtain ⟨s₁, h₁, e₁⟩ := h.step st z x hUz ((hU st z x hz).mp hUz) hz
      obtain ⟨s₂, h₂, e₂⟩ := letterChainOK_simOn hU h s z x' hr hx'
      refine ⟨revSteps s₁ ++ s₂, letterChainOK_append passes c' _ s₂ _ _ _ (letterChainOK_rev passes c' s₁ _ _ h₁) h₂,
        ?_⟩
      rw [chainTransport_append, chainTransport_rev, e₁, e₂]
      simp [chainTransport, stepPerm]

/-- **A chain of letters of `c` with its pair ending in `U` is carried to a chain of `c'` with the same pair**; its
first letter lies in `U`. -/
theorem pairChainOK_simOn {ρ : H} {c c' : CExpr R₀.signature} {y y' : List (Fin d)} {lm : ℕ × ℕ → ℕ × ℕ}
    {U : ℕ × ℕ → Prop} (hU : ∀ st x z, StepJoins ws passes c st x z → (U x ↔ U z))
    (h : LetterStepSimOn T code act inProgram outP X ws passes ρ c c' y y' lm U) {x x' : ℕ × ℕ}
    {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))} (hx' : U x')
    (hp : PairChainOK T code act inProgram outP X ws passes ρ c y x x' Φ) :
    U x ∧ PairChainOK T code act inProgram outP X ws passes ρ c' y' (lm x) (lm x') Φ := by
  obtain ⟨s, hs, a, a', ha, ha', hsl, hf⟩ := hp
  have hx := mem_of_letterChainOK hU s x x' hs hx'
  obtain ⟨s', hs', e⟩ := letterChainOK_simOn hU h s x x' hs hx'
  exact ⟨hx, s', hs', a, a', h.entry x a hx ha, h.entry x' a' hx' ha', hsl, by rw [e]; exact hf⟩

variable (T code act inProgram outP X ws passes) in
/-- **The steps of `c` in `U` are matched in `c'`, the typed letters up to their sort**: as `LetterStepSimOn`, every
typed letter of a letter of `U` having a typed letter of the same sort at its image (a wire read in the other
orientation carries the dual typed letters, of one sort). -/
structure LetterStepSimOnS (ρ : H) (c c' : CExpr R₀.signature) (y y' : List (Fin d)) (lm : ℕ × ℕ → ℕ × ℕ)
    (U : ℕ × ℕ → Prop) : Prop where
  entry : ∀ x a, U x → LeafEntry T inProgram outP X ws ρ c 0 x a →
    ∃ a', LeafEntry T inProgram outP X ws ρ c' 0 (lm x) a' ∧ RT.letterSort a' = RT.letterSort a
  step : ∀ st x z, U x → U z → StepJoins ws passes c st x z → ∃ s, LetterChainOK ws passes c' (lm x) s (lm z) ∧
    chainTransport T code act inProgram outP X ws ρ c' y' s = stepPerm T code act inProgram outP X ws ρ c y st true

/-- A matching with equal typed letters is a matching up to sorts. -/
theorem LetterStepSimOn.toS {ρ : H} {c c' : CExpr R₀.signature} {y y' : List (Fin d)} {lm : ℕ × ℕ → ℕ × ℕ}
    {U : ℕ × ℕ → Prop} (h : LetterStepSimOn T code act inProgram outP X ws passes ρ c c' y y' lm U) :
    LetterStepSimOnS T code act inProgram outP X ws passes ρ c c' y y' lm U :=
  ⟨fun x a hx ha => ⟨a, h.entry x a hx ha, rfl⟩, h.step⟩

/-- **A chain of letters of `c` ending in `U` is carried to a chain of `c'` with the same move**, from the matching of
the steps alone. -/
theorem letterChainOK_simStep {ρ : H} {c c' : CExpr R₀.signature} {y y' : List (Fin d)} {lm : ℕ × ℕ → ℕ × ℕ}
    {U : ℕ × ℕ → Prop} (hU : ∀ st x z, StepJoins ws passes c st x z → (U x ↔ U z))
    (h : ∀ st x z, U x → U z → StepJoins ws passes c st x z → ∃ s, LetterChainOK ws passes c' (lm x) s (lm z) ∧
      chainTransport T code act inProgram outP X ws ρ c' y' s = stepPerm T code act inProgram outP X ws ρ c y st true) :
    ∀ (s : List (FlowStep × Bool)) (x x' : ℕ × ℕ), LetterChainOK ws passes c x s x' → U x' →
      ∃ s', LetterChainOK ws passes c' (lm x) s' (lm x') ∧
        chainTransport T code act inProgram outP X ws ρ c' y' s' = chainTransport T code act inProgram outP X ws ρ c y s
  | [], x, x', hs, _ => ⟨[], congrArg lm hs, rfl⟩
  | (st, true) :: s, x, x', hs, hx' => by
      obtain ⟨z, hz, hr⟩ := hs
      have hUz := mem_of_letterChainOK hU s z x' hr hx'
      obtain ⟨s₁, h₁, e₁⟩ := h st x z ((hU st x z hz).mpr hUz) hUz hz
      obtain ⟨s₂, h₂, e₂⟩ := letterChainOK_simStep hU h s z x' hr hx'
      refine ⟨s₁ ++ s₂, letterChainOK_append passes c' s₁ s₂ _ _ _ h₁ h₂, ?_⟩
      rw [chainTransport_append, e₁, e₂]
      rfl
  | (st, false) :: s, x, x', hs, hx' => by
      obtain ⟨z, hz, hr⟩ := hs
      have hUz := mem_of_letterChainOK hU s z x' hr hx'
      obtain ⟨s₁, h₁, e₁⟩ := h st z x hUz ((hU st z x hz).mp hUz) hz
      obtain ⟨s₂, h₂, e₂⟩ := letterChainOK_simStep hU h s z x' hr hx'
      refine ⟨revSteps s₁ ++ s₂, letterChainOK_append passes c' _ s₂ _ _ _ (letterChainOK_rev passes c' s₁ _ _ h₁) h₂,
        ?_⟩
      rw [chainTransport_append, chainTransport_rev, e₁, e₂]
      simp [chainTransport, stepPerm]

/-- **A chain of letters of `c` with its pair ending in `U` is carried to a chain of `c'` with the same pair**, under a
matching up to sorts; its first letter lies in `U`. -/
theorem pairChainOK_simOnS {ρ : H} {c c' : CExpr R₀.signature} {y y' : List (Fin d)} {lm : ℕ × ℕ → ℕ × ℕ}
    {U : ℕ × ℕ → Prop} (hU : ∀ st x z, StepJoins ws passes c st x z → (U x ↔ U z))
    (h : LetterStepSimOnS T code act inProgram outP X ws passes ρ c c' y y' lm U) {x x' : ℕ × ℕ}
    {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))} (hx' : U x')
    (hp : PairChainOK T code act inProgram outP X ws passes ρ c y x x' Φ) :
    U x ∧ PairChainOK T code act inProgram outP X ws passes ρ c' y' (lm x) (lm x') Φ := by
  obtain ⟨s, hs, a, a', ha, ha', hsl, hf⟩ := hp
  have hx := mem_of_letterChainOK hU s x x' hs hx'
  obtain ⟨s', hs', e⟩ := letterChainOK_simStep hU h.step s x x' hs hx'
  obtain ⟨b, hb, eb⟩ := h.entry x a hx ha
  obtain ⟨b', hb', eb'⟩ := h.entry x' a' hx' ha'
  exact ⟨hx, s', hs', b, b', hb, hb', by rw [eb, eb', hsl], by rw [e]; exact hf.congr_sort eb.symm eb'.symm⟩

end Sim

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The letters on the runs of the letters off the colour wires of the occurrences**: the letters of `D⁺` joined by
steps of chains to the letter of a node `Y` at a place off the colour wires at an occurrence on its path. -/
def Record.labRun (x : ℕ × ℕ) : Prop :=
  ∃ Y x', x' ∈ (Record.ribbonDiagram Cat K r).path Y ∧ ∃ p < ((Record.tws Cat K r).word Y).length,
    Record.labD Cat K r Y p ∧
    Relation.EqvGen (fun a b => ∃ st, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r))
      (Record.plusD Cat K r) st a b) x (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x') p)

variable {Cat K r}

/-- The letters on the runs are closed under the steps. -/
theorem labRun_step {st : FlowStep} {x z : ℕ × ℕ}
    (h : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st x z) :
    Record.labRun Cat K r x ↔ Record.labRun Cat K r z := by
  have hxz : Relation.EqvGen (fun a b => ∃ st, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r))
      (Record.plusD Cat K r) st a b) x z := Relation.EqvGen.rel _ _ ⟨st, h⟩
  constructor
  · rintro ⟨Y, x', hx', p, hp, hl, he⟩
    exact ⟨Y, x', hx', p, hp, hl, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxz) he⟩
  · rintro ⟨Y, x', hx', p, hp, hl, he⟩
    exact ⟨Y, x', hx', p, hp, hl, Relation.EqvGen.trans _ _ _ hxz he⟩

/-- The letters off the colour wires of the occurrences lie on the runs. -/
theorem labRun_block {Y : ℕ} {x : Occ} (hx : x ∈ (Record.ribbonDiagram Cat K r).path Y) {p : ℕ}
    (hp : p < ((Record.tws Cat K r).word Y).length) (hl : Record.labD Cat K r Y p) :
    Record.labRun Cat K r (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p) :=
  ⟨Y, x, hx, p, hp, hl, Relation.EqvGen.refl _⟩

variable {RT : RecordDatum P.L} {G : Type} [Group G] {TL : LiftedLetters RT P.R.letters G}
  {act : G → RT.Perms → RT.Perms} {d : ℕ} {code : RT.Perms ↪ Fin d} {κrel : ℕ → ℕ → Prop}
  {c : CExpr P.R.signature} {y yT : List (Fin d)} {lm : ℕ × ℕ → ℕ × ℕ}

/-- **Every letter off the colour wires of an occurrence has a corresponding letter in `c`**, when it is reached in
`D⁺` from the reader of a variable (`hreach`), the steps of `D⁺` on the runs of these letters are matched in `c` through
`lm` (`hsim`), and the readers of the variables on these runs are carried to readers of variables of `c` related by
`κrel` (`hvar`). -/
theorem totalD_of_sim
    (hreach : ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
      Record.labD Cat K r Y p →
      ∃ x₀T vT Φ, (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) yT x₀T
          (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p) Φ)
    (hsim : LetterStepSimOn TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) c yT y lm
      (Record.labRun Cat K r))
    (hvar : ∀ x v, Record.labRun Cat K r x → (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters c 0 0 ∧ κrel vD v) :
    Record.TotalD Cat K r TL act code κrel c y yT := by
  intro Y x hx p hp hl
  refine ⟨hreach Y x hx p hp hl, lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p), ?_⟩
  intro x₀T vT Φ hv hpc
  obtain ⟨hU, hD⟩ := pairChainOK_simOn (fun _ _ _ h => labRun_step h) hsim (labRun_block hx hp hl) hpc
  obtain ⟨vD, hvD, hκ⟩ := hvar x₀T vT hU hv
  exact ⟨lm x₀T, vD, hvD, hκ, hD⟩

/-- **Every letter off the colour wires of an occurrence has a letter in `c` corresponding at every admissible pair**,
when it is reached in `D⁺` at every admissible pair (`hreach`), the steps of `D⁺` on the runs of these letters are
matched in `c` through one map `lm` at every admissible pair (`hsim`), and the readers of the variables on these runs
are carried to readers of variables of `c` related by `κrel` (`hvar`). -/
theorem totalA_of_sim {Adm : List (Fin d) → List (Fin d) → Prop}
    (hreach : ∀ y yT, Adm y yT → ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y →
      ∀ p < ((Record.tws Cat K r).word Y).length, Record.labD Cat K r Y p →
      ∃ x₀T vT Φ, (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) yT x₀T
          (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p) Φ)
    (hsim : ∀ y yT, Adm y yT → LetterStepSimOn TL code act (inPC TL P.X (Record.tws Cat K r))
      (outPC TL P.X (Record.tws Cat K r)) P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1
      (Record.plusD Cat K r) c yT y lm (Record.labRun Cat K r))
    (hvar : ∀ x v, Record.labRun Cat K r x → (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters c 0 0 ∧ κrel vD v) :
    Record.TotalA Cat K r TL act code κrel c Adm := by
  intro Y x hx p hp hl
  refine ⟨fun y yT hA => hreach y yT hA Y x hx p hp hl,
    lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p), ?_⟩
  intro y yT hA x₀T vT Φ hv hpc
  obtain ⟨hU, hD⟩ := pairChainOK_simOn (fun _ _ _ h => labRun_step h) (hsim y yT hA) (labRun_block hx hp hl) hpc
  obtain ⟨vD, hvD, hκ⟩ := hvar x₀T vT hU hv
  exact ⟨lm x₀T, vD, hvD, hκ, hD⟩

/-- The first letter of a chain of `D⁺` ending at a letter on the runs lies on the runs. -/
theorem labRun_of_letterChainOK {x x' : ℕ × ℕ} {s : List (FlowStep × Bool)}
    (hs : LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x s x')
    (hx' : Record.labRun Cat K r x') : Record.labRun Cat K r x :=
  mem_of_letterChainOK (fun _ _ _ h => labRun_step h) s x x' hs hx'

variable (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
  (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

include hσ hdualL hds in
/-- **The readers of related variables have typed letters of one sort**: a reader `x₀T` of a variable `vT` of `D⁺` on
the runs and the reader `x₀D` of a variable `vD` of `c` with `κrel vD vT`, when `κrel` relates at most one variable of
`c` to a variable of `D⁺`, the steps are matched (`hsim`) and the readers carried (`hvar`). -/
theorem startSort_of_sim {yT' y' : List (Fin d)}
    (hsim : LetterStepSimOn TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) c yT' y' lm
      (Record.labRun Cat K r))
    (hvar : ∀ x v, Record.labRun Cat K r x → (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters c 0 0 ∧ κrel vD v)
    (hκ : ∀ vD vD' vT, κrel vD vT → κrel vD' vT → vD = vD')
    {x₀T x₀D : ℕ × ℕ} {vT vD : ℕ} (hU : Record.labRun Cat K r x₀T)
    (hT : (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0) (hD : (x₀D, vD) ∈ varLetters c 0 0) (hrel : κrel vD vT)
    {a a' : Fin RT.letters}
    (ha : LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀T a)
    (ha' : LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) 1 c 0 x₀D a') :
    RT.letterSort a = RT.letterSort a' := by
  obtain ⟨vD', hvD', hκ'⟩ := hvar x₀T vT hU hT
  have e1 : vD' = vD := hκ vD' vD vT hκ' hrel
  subst e1
  have e2 : lm x₀T = x₀D := varLetters_reader_unique c 0 0 hvD' hD
  have hb := hsim.entry x₀T a hU ha
  rw [e2] at hb
  exact leafEntry_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 c 0 hb ha'

/-- **Every letter off the colour wires of an occurrence has a letter in `c` corresponding at every admissible pair**,
from a matching of the steps up to sorts (`LetterStepSimOnS`), as `totalA_of_sim`. -/
theorem totalA_of_simS {Adm : List (Fin d) → List (Fin d) → Prop}
    (hreach : ∀ y yT, Adm y yT → ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y →
      ∀ p < ((Record.tws Cat K r).word Y).length, Record.labD Cat K r Y p →
      ∃ x₀T vT Φ, (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) yT x₀T
          (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p) Φ)
    (hsim : ∀ y yT, Adm y yT → LetterStepSimOnS TL code act (inPC TL P.X (Record.tws Cat K r))
      (outPC TL P.X (Record.tws Cat K r)) P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1
      (Record.plusD Cat K r) c yT y lm (Record.labRun Cat K r))
    (hvar : ∀ x v, Record.labRun Cat K r x → (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters c 0 0 ∧ κrel vD v) :
    Record.TotalA Cat K r TL act code κrel c Adm := by
  intro Y x hx p hp hl
  refine ⟨fun y yT hA => hreach y yT hA Y x hx p hp hl,
    lm (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p), ?_⟩
  intro y yT hA x₀T vT Φ hv hpc
  obtain ⟨hU, hD⟩ := pairChainOK_simOnS (fun _ _ _ h => labRun_step h) (hsim y yT hA) (labRun_block hx hp hl) hpc
  obtain ⟨vD, hvD, hκ⟩ := hvar x₀T vT hU hv
  exact ⟨lm x₀T, vD, hvD, hκ, hD⟩

include hσ hdualL hds in
/-- **The readers of related variables have typed letters of one sort**, from a matching up to sorts, as
`startSort_of_sim`. -/
theorem startSort_of_simS {yT' y' : List (Fin d)}
    (hsim : LetterStepSimOnS TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) c yT' y' lm
      (Record.labRun Cat K r))
    (hvar : ∀ x v, Record.labRun Cat K r x → (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      ∃ vD, (lm x, vD) ∈ varLetters c 0 0 ∧ κrel vD v)
    (hκ : ∀ vD vD' vT, κrel vD vT → κrel vD' vT → vD = vD')
    {x₀T x₀D : ℕ × ℕ} {vT vD : ℕ} (hU : Record.labRun Cat K r x₀T)
    (hT : (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0) (hD : (x₀D, vD) ∈ varLetters c 0 0) (hrel : κrel vD vT)
    {a a' : Fin RT.letters}
    (ha : LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀T a)
    (ha' : LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
      (Record.tws Cat K r) 1 c 0 x₀D a') :
    RT.letterSort a = RT.letterSort a' := by
  obtain ⟨vD', hvD', hκ'⟩ := hvar x₀T vT hU hT
  have e1 : vD' = vD := hκ vD' vD vT hκ' hrel
  subst e1
  have e2 : lm x₀T = x₀D := varLetters_reader_unique c 0 0 hvD' hD
  obtain ⟨b, hb, eb⟩ := hsim.entry x₀T a hU ha
  rw [e2] at hb
  rw [← eb]
  exact leafEntry_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 c 0 hb ha'

end SymPlGH.Paper.Decorations

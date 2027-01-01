module

public import SymPlGH.Paper.Section14PlusDetachedEqColour
public import SymPlGH.Paper.Section14PlusDiscTSide
public import SymPlGH.Paper.Section14PlusRunLetterColour

/-!
# The equality tensor of three legs of a detached tree carries only colour letters (Section 14.10, Lemma 14.47)

The equality tensor of three legs with its legs (`Cat.occAt … (Cat.eqDup s) [A] [A, A]`) has colour letters at all its
legs: its source and its target are colour letters, and so are the letters of its composites and its reader steps.
None of them is followed (they are not in `U`, whose letters carry no colour bit), so its steps are matched in any text
(`tside_dup`), and its source and target letters are not followed (`dup_src_notU`, `dup_tgt_notU`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐋𝐯" => leavesFrom (Record.plusD Cat K r) 0

theorem colF_colourLetter (s c : Bool) : colF Cat (P.X.letterOf (Cat.colourLetter s c)) = true := by
  have hc : Cat.isColour (Cat.colourLetter s c) = true := by
    cases s <;> cases c <;> simp [PlusCatalogue.isColour, PlusCatalogue.colourLetter]
  have h1 : colourW Cat (P.X.letterOf (Cat.colourLetter s c)) = 1 := by
    unfold colourW; rw [ite_eq_left_iff.mpr]; intro h; exact absurd ⟨_, Cat.colourLetter_mem s c, rfl, hc⟩ h
  simp [colF, h1]

theorem isLeaf_stdLegSD (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    IsLeaf (Cat.stdLegS r.program sel starts i j o a) := by
  simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
  split_ifs <;> trivial

/-- **A letter of a colour leg of `D⁺` carries the colour bit.** -/
theorem colAt_colourLeg {i j o o' : ℕ} {s c : Bool} {x : ℕ × ℕ}
    (he : (o', rleg i j o (Cat.colourLetter s c)) ∈ 𝐋𝐯)
    (hx : x ∈ leafRunLetters (𝐖) (rleg i j o (Cat.colourLetter s c)) o') :
    colAt Cat r.program 𝐋𝐯 x = true := by
  have hfst := leafRunLetters_fst (𝐖) (isLeaf_stdLegSD _ _ i j o _) hx
  obtain ⟨x1, x2⟩ := x
  simp only at hfst
  subst hfst
  rw [colAt_of_leaf (leavesFrom_nodup _ 0) he x2]
  rw [colour_legD (K := K) (r := r) (Cat.colourLetter_mem s c) hx, colF_colourLetter]

/-- The leaves of the legs of a word of colour letters: legs of colour letters, and one identity of the empty string. -/
theorem leavesFrom_readsAt_colour {i j : ℕ} {s : Bool} :
    ∀ (w : Word) (off o : ℕ), (∀ a ∈ w, a = Cat.colourLetter s false) → ∀ e ∈ leavesFrom (Cat.readsAt r.program (rleg i j) off w) o,
      (∃ p, e.2 = rleg i j p (Cat.colourLetter s false)) ∨ e.2 = .identity (Cat.emptyAddr r.program, false)
  | [], _, o, _, e, he => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at he
      exact Or.inr (by rw [he])
  | a :: w, off, o, hw, e, he => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append] at he
      rcases he with he | he
      · rw [(leavesFrom_leaf (isLeaf_stdLegSD _ _ i j off a) o).1, List.mem_singleton] at he
        rw [he, hw a (by simp)]
        exact Or.inl ⟨off, rfl⟩
      · exact leavesFrom_readsAt_colour w (off + 1) _ (fun b hb => hw b (by simp [hb])) e he

variable {U : ℕ × ℕ → Prop}

/-- **The letters of the legs of a colour word at their place in `D⁺` are not followed.** -/
theorem readsAt_colour_notU (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false) {i j : ℕ} {s : Bool} {w : Word}
    {off o iR vbR : ℕ} (hw : ∀ a ∈ w, a = Cat.colourLetter s false)
    (hp : PosAt (Record.plusD Cat K r) (Cat.readsAt r.program (rleg i j) off w) o iR vbR) :
    ∀ e ∈ leavesFrom (Cat.readsAt r.program (rleg i j) off w) o, ∀ x ∈ leafRunLetters (𝐖) e.2 e.1, ¬ U x := by
  intro e he x hx hu
  have he' := leavesFrom_posAt hp e he
  rcases leavesFrom_readsAt_colour w off o hw e he with ⟨p, hp2⟩ | hid
  · obtain ⟨e1, e2⟩ := e
    simp only at hp2 hx
    subst hp2
    have := colAt_colourLeg he' hx
    rw [hU x hu] at this
    cases this
  · rw [hid] at hx
    simp [leafRunLetters, runSrc, runTgt, lettersAt, word_emptyPort] at hx

theorem compPairs_readsAt {i j : ℕ} : ∀ (w : Word) (off o : ℕ),
    compPairs (𝐖) (Cat.readsAt r.program (rleg i j) off w) o = []
  | [], _, _ => rfl
  | a :: w, off, o => by
      simp only [PlusCatalogue.readsAt, compPairs, compPairs_readsAt w (off + 1), List.append_nil]
      have := isLeaf_stdLegSD (Cat := Cat) (r := r) (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j off a
      revert this
      cases Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j off a <;>
        simp [IsLeaf, compPairs]

/-- The equality tensor of three legs with its legs, written out. -/
theorem occAt_eqDup_eq {i j : ℕ} {s : Bool} {dup : CExpr P.R.signature}
    (hdup : Cat.occAt r.program rleg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some dup) :
    ∃ k, dup = .comp (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false])
      (.comp (.occ k) (Cat.readsAt r.program (rleg i j) 1 [Cat.colourLetter s false, Cat.colourLetter s false])) := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at hdup
  obtain ⟨k, -, rfl⟩ := hdup
  exact ⟨k, rfl⟩

theorem readout_letter_mem {o : ℕ} {e : CExpr P.R.signature}
    (h : (∃ a, e = .read a) ∨ (∃ a, e = .select [a])) : (o, 1) ∈ leafRunLetters (𝐖) e o := by
  rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [leafRunLetters, runSrc, runTgt, lettersAt]

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ}
  {cD : CExpr P.R.signature} {yT yD : List (Fin d)}

/-- **The letters of the legs of the equality tensor of three legs are not followed**, at its place in `D⁺`. -/
theorem dup_leaf_notU (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false) {i j : ℕ} {s : Bool} {k : Fin P.R.signature.coupons}
    {oT iT vbT : ℕ}
    (ht : PosAt (Record.plusD Cat K r) (.comp (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false])
      (.comp (.occ k) (Cat.readsAt r.program (rleg i j) 1 [Cat.colourLetter s false, Cat.colourLetter s false])))
      oT iT vbT) :
    (∀ e ∈ leavesFrom (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false]) oT,
      ∀ x ∈ leafRunLetters (𝐖) e.2 e.1, ¬ U x) ∧
    (∀ e ∈ leavesFrom (Cat.readsAt r.program (rleg i j) 1 [Cat.colourLetter s false, Cat.colourLetter s false])
        (oT + leafCount (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false]) + 1),
      ∀ x ∈ leafRunLetters (𝐖) e.2 e.1, ¬ U x) := by
  refine ⟨readsAt_colour_notU (s := s) hU (by simp) ht.compL, ?_⟩
  have h2 := ht.compR.compR
  simp only [leafCount] at h2
  exact readsAt_colour_notU (s := s) hU (fun a ha => by simp at ha; exact ha) h2

/-- **The steps of the equality tensor of three legs are matched in any text**: none of its letters is followed. -/
theorem tside_dup (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false) {i j : ℕ} {s : Bool} {dup : CExpr P.R.signature}
    (hdup : Cat.occAt r.program rleg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some dup)
    {oT iT vbT : ℕ} {lT : H} (ht : PosAt (Record.plusD Cat K r) dup oT iT vbT) :
    TSideSim T code act inProgram outP X (𝐖) passes lm U (Record.plusD Cat K r) cD yT yD dup oT vbT lT := by
  obtain ⟨k, rfl⟩ := occAt_eqDup_eq hdup
  obtain ⟨h1, h2⟩ := dup_leaf_notU hU ht
  refine ⟨?_, ?_⟩
  · intro i' A B k' a b hi ha hb hua hub
    simp only [compPairs, compPairs_readsAt, List.nil_append, List.append_nil] at hi
    rcases i' with _ | _ | i'
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, -⟩ := hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? ha)
      obtain ⟨e, he, -, hxe⟩ := mem_runTgt_leaf (𝐖) _ oT hx
      exact (h1 e he x.1 (by simp only [leafRunLetters]; exact List.mem_map.mpr ⟨x, by simp [hxe], rfl⟩) hua).elim
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨-, rfl⟩ := hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hb)
      obtain ⟨e, he, -, hxe⟩ := mem_runSrc_leaf (𝐖) _ _ hx
      simp only [leafCount] at he
      exact (h2 e he x.1 (by simp only [leafRunLetters]; exact List.mem_map.mpr ⟨x, by simp [hxe], rfl⟩) hub).elim
    · simp at hi
  · intro st x z hs hn hlo hhi hx _
    have hleaf : ∀ e ∈ 𝐋𝐯, oT ≤ e.1 → e.1 < oT + leafCount (CExpr.comp
        (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false])
        (.comp (.occ k) (Cat.readsAt r.program (rleg i j) 1 [Cat.colourLetter s false, Cat.colourLetter s false]))) →
        e.2 = .occ k ∨ ∃ e' , (e' ∈ leavesFrom (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false]) oT ∨
          e' ∈ leavesFrom (Cat.readsAt r.program (rleg i j) 1 [Cat.colourLetter s false, Cat.colourLetter s false])
            (oT + leafCount (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false]) + 1)) ∧ e' = e := by
      intro e he hlo' hhi'
      have := ht.leaf_of_range he hlo' hhi'
      simp only [leavesFrom, List.mem_append, List.mem_singleton] at this
      rcases this with h | h | h
      · exact Or.inr ⟨e, Or.inl h, rfl⟩
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨e, Or.inr h, rfl⟩
    have hcls : ∀ e ∈ leavesFrom (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false]) oT ++
        leavesFrom (Cat.readsAt r.program (rleg i j) 1 [Cat.colourLetter s false, Cat.colourLetter s false])
            (oT + leafCount (Cat.readsAt r.program (rleg i j) 0 [Cat.colourLetter s false]) + 1),
        (∃ p, e.2 = rleg i j p (Cat.colourLetter s false)) ∨ e.2 = .identity (Cat.emptyAddr r.program, false) := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact leavesFrom_readsAt_colour _ _ _ (by simp) e he
      · exact leavesFrom_readsAt_colour _ _ _ (by simp) e he
    cases st with
    | band i' k' => exact (hn i' k' rfl).elim
    | cross o' j' =>
        obtain ⟨l', s', t', he, -, -, hxo, -⟩ := hs
        subst hxo
        rcases hleaf _ he hlo hhi with h | ⟨e', he', rfl⟩
        · cases h
        · rcases hcls _ (List.mem_append.mpr he') with ⟨p, hp⟩ | hp
          · simp only [PlusCatalogue.stdLegS, PlusCatalogue.stdLeg] at hp
            split_ifs at hp
          · cases hp
    | read o' =>
        obtain ⟨⟨a, hra⟩, hxo, -⟩ := hs
        subst hxo
        have hra' : (∃ e : CExpr P.R.signature, (o', e) ∈ 𝐋𝐯 ∧ ((∃ a, e = .read a) ∨ (∃ a, e = .select [a]))) := by
          rcases hra with h | h
          · exact ⟨_, h, Or.inl ⟨a, rfl⟩⟩
          · exact ⟨_, freeSelects_sub _ 0 _ h, Or.inr ⟨a, rfl⟩⟩
        obtain ⟨e, he, hkind⟩ := hra'
        rcases hleaf _ he hlo hhi with h | ⟨e', he', he'e⟩
        · simp only at h; subst h; rcases hkind with ⟨a, h⟩ | ⟨a, h⟩ <;> cases h
        · subst he'e
          rcases he' with he' | he'
          · exact (h1 _ he' _ (readout_letter_mem hkind) hx).elim
          · exact (h2 _ he' _ (readout_letter_mem hkind) hx).elim

/-- The source and the target letters of the equality tensor of three legs are not followed. -/
theorem dup_srcTgt_notU (hU : ∀ x, U x → colAt Cat r.program 𝐋𝐯 x = false) {i j : ℕ} {s : Bool}
    {dup : CExpr P.R.signature}
    (hdup : Cat.occAt r.program rleg i j (Cat.eqDup s) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false] = some dup)
    {oT iT vbT : ℕ} (ht : PosAt (Record.plusD Cat K r) dup oT iT vbT) :
    (∀ (j' : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc (𝐖) dup oT)[j']? = some x → ¬ U x.1) ∧
    (∀ (k' : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt (𝐖) dup oT)[k']? = some x → ¬ U x.1) := by
  obtain ⟨k, rfl⟩ := occAt_eqDup_eq hdup
  obtain ⟨h1, h2⟩ := dup_leaf_notU hU ht
  refine ⟨fun j' x hx => ?_, fun k' x hx => ?_⟩
  · simp only [runSrc] at hx
    obtain ⟨e, he, -, hxe⟩ := mem_runSrc_leaf (𝐖) _ oT (List.mem_of_getElem? hx)
    exact h1 e he x.1 (by simp only [leafRunLetters]; exact List.mem_map.mpr ⟨x, by simp [hxe], rfl⟩)
  · simp only [runTgt, leafCount] at hx
    obtain ⟨e, he, -, hxe⟩ := mem_runTgt_leaf (𝐖) _ _ (List.mem_of_getElem? hx)
    exact h2 e he x.1 (by simp only [leafRunLetters]; exact List.mem_map.mpr ⟨x, by simp [hxe], rfl⟩)

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14PlusWrapChooseCode
public import SymPlGH.Paper.Section14PlusWrapFamilyCodes

/-!
# Lemma 14.36 at the table of `D⁺`: the map of a wrap carries the direction of the wrapped disc to that of the wrap

Rule 2 of the proof of Lemma 14.36 (Lemma 14.51): the value of a wrap is a nonzero multiple of a linear map `Ω` at the
value of the wrapped disc. The map `f` of the codes of the directions coded in the choice of the wrap sends the code of
a direction `dir e` to the code of the direction of `Ω (dir e)`, keeping the top part; so it carries the direction and
the top of the wrapped disc to those of the wrap (`plusWrap_hact_of_dirs`, the hypothesis `hact` of
`plusWrapOutOf_step`).

For a wrap by a string, `Ω` is the composite of the maps of the letters, the first outermost (Rule 2 applied once for
each letter), and the map `f` is the run of the recursion along the program (`plusWrapStringMap`): when one step of the
recursion is the step of the direction under the map of the letter and keeps the top part, the run is the direction
of the composite (`threadRun_dirSteps`, `plusWrapStringMap_dir`), and `f` has the hypothesis `hact`
(`plusWrap_hact_of_string`). The premise of `plusWrap_hWC_of_step` at one entry, read off the choice
`(H, f)` of the wrap: `plusWrap_hstep_of_choice`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations

/-! ## The action of the map of a wrap on the directions -/

section Act

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V] {r' nD : ℕ} (hn : nD ≤ r')
  (dir : Fin r' → V) (topPart : Fin r' → P)

/-- **The map of a wrap carries the direction and the top of the wrapped disc to those of the wrap** (Rule 2, Lemma
14.51): when the value `vw` of the wrap is a nonzero multiple of `Ω` at the value `vi` of the wrapped disc and does not
vanish, and at every code `e` of a direction of `vi` with the top part `ki` the direction of `f e` is the direction
of `Ω (dir e)` and its top part is `kw`, the map `f` carries every such code to a code whose direction `vw` is a
nonzero multiple of, with top part `kw` (the hypothesis `hact` of `plusWrapOutOf_step`). -/
theorem plusWrap_hact_of_dirs (Ω : V →ₗ[K] V) (f : Fin nD → Fin nD) (vw vi : V) (kw ki : P)
    (hΩ : ∃ c : K, c ≠ 0 ∧ vw = c • Ω vi) (hvw : vw ≠ 0)
    (hf : ∀ e : Fin nD, (∃ a : K, a ≠ 0 ∧ vi = a • dir (Fin.castLE hn e)) → topPart (Fin.castLE hn e) = ki →
      dir (Fin.castLE hn (f e)) = lineDir K (Ω (dir (Fin.castLE hn e))) ∧ topPart (Fin.castLE hn (f e)) = kw) :
    ∀ e : Fin nD, (∃ a : K, a ≠ 0 ∧ vi = a • dir (Fin.castLE hn e)) → topPart (Fin.castLE hn e) = ki →
      (∃ b : K, b ≠ 0 ∧ vw = b • dir (Fin.castLE hn (f e))) ∧ topPart (Fin.castLE hn (f e)) = kw := by
  intro e he hte
  obtain ⟨hd, ht⟩ := hf e he hte
  refine ⟨?_, ht⟩
  obtain ⟨c, hc, hv⟩ := hΩ
  obtain ⟨a, ha, hvi⟩ := he
  have hw : vw = (c * a) • Ω (dir (Fin.castLE hn e)) := by
    rw [hv, hvi, map_smul, smul_smul]
  have hne : Ω (dir (Fin.castLE hn e)) ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hw
    exact hvw hw
  obtain ⟨b, hb, hΩe⟩ := lineDir_spec (K := K) hne
  refine ⟨c * a * b, mul_ne_zero (mul_ne_zero hc ha) hb, ?_⟩
  rw [hw, hΩe, hd, smul_smul]

end Act

/-! ## The directions along the recursion threaded through the letters -/

section Thread

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {α S Δ : Type*} (next : α → S → S)
  (Ωl : α → S → V →ₗ[K] V)

/-- **The maps of the letters of a list along the threaded state**: the map of each letter at the state at that
letter, the first outermost. -/
def threadMaps : List α → S → List (V →ₗ[K] V)
  | [], _ => []
  | x :: xs, s => Ωl x s :: threadMaps xs (next x s)

variable {next Ωl} {step : α → S → Δ → Δ} {P : Type}

/-- **The run of the recursion threaded through a list is the steps of the directions under the maps of its
letters** (Rule 2 applied once for each letter): when one step at a letter is the step of the direction under the map
of the letter at the state, the direction of the run is the steps of the maps of the letters along the threaded state
at the direction of the datum at the inside. -/
theorem threadRun_dirSteps (dirOf : Δ → V)
    (hstep : ∀ x s d, dirOf (step x s d) = dirStep K (Ωl x s) (dirOf d)) :
    ∀ (l : List α) (s : S) (d : Δ),
      dirOf (threadRun next step l s d) = dirSteps K (threadMaps next Ωl l s) (dirOf d)
  | [], _, _ => rfl
  | x :: xs, s, d => by
      simp only [threadRun, threadMaps, dirSteps, List.foldr_cons]
      rw [hstep, threadRun_dirSteps dirOf hstep xs (next x s) d]
      rfl

/-- **The run of the recursion threaded through a list keeps the top part** when each step does. -/
theorem threadRun_top (topOf : Δ → P) (htop : ∀ x s d, topOf (step x s d) = topOf d) :
    ∀ (l : List α) (s : S) (d : Δ), topOf (threadRun next step l s d) = topOf d
  | [], _, _ => rfl
  | x :: xs, s, d => by
      simp only [threadRun]
      rw [htop, threadRun_top topOf htop xs (next x s) d]

end Thread

/-! ## The map of a string -/

section String

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V] {r' nD : ℕ} (hn : nD ≤ r')
  (dir : Fin r' → V) (topPart : Fin r' → P)
  {Dg : RibbonDiagram} {Z G Nm S Δ : Type*} [Group G] [SMul G Nm] {lv : Z → ℕ → G} {nu : ℕ → Z → Nm}
  {next : ℕ × Nm × Bool → S → S} {step : ℕ × Nm × Bool → S → Δ → Δ} {encD : Δ → Fin nD} {decD : Fin nD → Δ}

/-- **The maps of the letters of a string**: the map of each letter of the node `Y` read with the bijection `a` at
the point `z`, at the threaded state from `s`, the first outermost. -/
def plusWrapStringMaps (Dg : RibbonDiagram) (lv : Z → ℕ → G) (nu : ℕ → Z → Nm) (next : ℕ × Nm × Bool → S → S)
    (Ωl : ℕ × Nm × Bool → S → V →ₗ[K] V) (b : Bool) (Y : ℕ) (a : G) (z : Z) (s : S) : List (V →ₗ[K] V) :=
  threadMaps next Ωl (stringStages Dg lv nu b Y a z) s

/-- **The map of a string sends a code to the code of the direction of the composite of the maps of the letters,
keeping the top part** (Rule 2 applied once for each letter, computed along the program): when the directions of the
codes are lines (`lineDir` fixes them), the code of a datum has the direction `dirOf` and the top part `topOf` of the
datum, `decD e` is coded by `e`, one step at a letter is the step of the direction under the map of the letter and
keeps the top part, then at every code `e` the direction of `f e` is the direction of the composite of the maps of the
letters at `dir e`, and its top part is that of `e`. -/
theorem plusWrapStringMap_dir (Ωl : ℕ × Nm × Bool → S → V →ₗ[K] V) (dirOf : Δ → V) (topOf : Δ → P)
    (hline : ∀ e : Fin nD, lineDir K (dir (Fin.castLE hn e)) = dir (Fin.castLE hn e))
    (hcode : ∀ d : Δ, dir (Fin.castLE hn (encD d)) = dirOf d ∧ topPart (Fin.castLE hn (encD d)) = topOf d)
    (hdec : ∀ e, encD (decD e) = e)
    (hstep : ∀ x s d, dirOf (step x s d) = dirStep K (Ωl x s) (dirOf d))
    (htop : ∀ x s d, topOf (step x s d) = topOf d) (b : Bool) (Y : ℕ) (a : G) (z : Z) (s : S) (e : Fin nD) :
    dir (Fin.castLE hn (plusWrapStringMap Dg lv nu next step encD decD b Y a z s e)) =
        lineDir K (linComp (plusWrapStringMaps Dg lv nu next Ωl b Y a z s) (dir (Fin.castLE hn e))) ∧
      topPart (Fin.castLE hn (plusWrapStringMap Dg lv nu next step encD decD b Y a z s e)) =
        topPart (Fin.castLE hn e) := by
  have hd : dirOf (decD e) = dir (Fin.castLE hn e) := by rw [← (hcode (decD e)).1, hdec]
  have ht : topOf (decD e) = topPart (Fin.castLE hn e) := by rw [← (hcode (decD e)).2, hdec]
  refine ⟨?_, ?_⟩
  · rw [plusWrapStringMap, (hcode _).1, stringRun, threadRun_dirSteps dirOf hstep, lineDir_linComp, hline, hd]
    rfl
  · rw [plusWrapStringMap, (hcode _).2, stringRun, threadRun_top topOf htop, ht]

/-- **The map of a string has the hypothesis `hact`** (Rule 2 for a wrap by a string, Lemma 14.51): when the value
`vw` of the wrap is a nonzero multiple of the composite of the maps of the letters at the value `vi` of the wrapped
disc and does not vanish, and the top `kw` of the wrap is the top `ki` of the wrapped disc (`top_bandNext`), the map of
the string carries every code of a direction of `vi` with top part `ki` to a code whose direction `vw` is a nonzero
multiple of, with top part `kw`. -/
theorem plusWrap_hact_of_string (Ωl : ℕ × Nm × Bool → S → V →ₗ[K] V) (dirOf : Δ → V) (topOf : Δ → P)
    (hline : ∀ e : Fin nD, lineDir K (dir (Fin.castLE hn e)) = dir (Fin.castLE hn e))
    (hcode : ∀ d : Δ, dir (Fin.castLE hn (encD d)) = dirOf d ∧ topPart (Fin.castLE hn (encD d)) = topOf d)
    (hdec : ∀ e, encD (decD e) = e)
    (hstep : ∀ x s d, dirOf (step x s d) = dirStep K (Ωl x s) (dirOf d))
    (htop : ∀ x s d, topOf (step x s d) = topOf d) (b : Bool) (Y : ℕ) (a : G) (z : Z) (s : S)
    (vw vi : V) (kw ki : P)
    (hΩ : ∃ c : K, c ≠ 0 ∧ vw = c • linComp (plusWrapStringMaps Dg lv nu next Ωl b Y a z s) vi) (hvw : vw ≠ 0)
    (hk : kw = ki) :
    ∀ e : Fin nD, (∃ a : K, a ≠ 0 ∧ vi = a • dir (Fin.castLE hn e)) → topPart (Fin.castLE hn e) = ki →
      (∃ b' : K, b' ≠ 0 ∧ vw = b' • dir (Fin.castLE hn (plusWrapStringMap Dg lv nu next step encD decD b Y a z s e))) ∧
        topPart (Fin.castLE hn (plusWrapStringMap Dg lv nu next step encD decD b Y a z s e)) = kw :=
  plusWrap_hact_of_dirs hn dir topPart (linComp (plusWrapStringMaps Dg lv nu next Ωl b Y a z s)) _ vw vi kw ki hΩ hvw
    (fun e _ hte => by
      obtain ⟨h1, h2⟩ := plusWrapStringMap_dir hn dir topPart Ωl dirOf topOf hline hcode hdec hstep htop b Y a z s e
      exact ⟨h1, by rw [h2, hte, hk]⟩)

end String

/-! ## The premise of the codes of the wraps at one entry, from the choice -/

section Step

variable {K V P : Type} [Field K] [AddCommGroup V] [Module K V] {r' nD : ℕ} [NeZero r'] (hn : nD ≤ r')
  (π : Fin r' → Fin nD) (dir : Fin r' → V) (topPart : Fin r' → P) {Cls : Type} [Fintype Cls]

/-- **The premise of `plusWrap_hWC_of_step` at one entry, read off the choice `(H, f)` of the wrap**: when the choice
is `plusWrapChoiceOf hrC ω f`, the table of the shape of the wraps is `plusWrapOutOf` at the map read off the choice,
the row at the choice is the one earlier entry `i` whose value does not vanish, the value `V t` of the wrap is a
nonzero multiple of `Ω` at the value `V i` and does not vanish, and `f` sends each code of a direction of `V i` with
the top `kt i` to the code of the direction of `Ω` at it with the top `kt t`, then there are `i` and `f` with the
facts of the premise `hstep` of `plusWrap_hWC_of_step`. -/
theorem plusWrap_hstep_of_choice (Vf : ℕ → V) (kt : ℕ → P) (t i : ℕ) (row : List ℕ)
    (outc : Fin r' → List (Fin r') → Fin r') (c : Fin r') (hrC : Fintype.card Cls * nD ^ nD ≤ r') (ω : Cls)
    (f : Fin nD → Fin nD) (hc : c = plusWrapChoiceOf hrC ω f)
    (hout : ∀ cs, outc c cs = plusWrapOutOf hn π (plusWrapChoiceMap nD c) cs)
    (hrow : row = [i]) (hit : i < t) (hvi : Vf i ≠ 0) (hvt : Vf t ≠ 0) (Ω : V →ₗ[K] V)
    (hΩ : ∃ a : K, a ≠ 0 ∧ Vf t = a • Ω (Vf i))
    (hf : ∀ e : Fin nD, (∃ a : K, a ≠ 0 ∧ Vf i = a • dir (Fin.castLE hn e)) → topPart (Fin.castLE hn e) = kt i →
      dir (Fin.castLE hn (f e)) = lineDir K (Ω (dir (Fin.castLE hn e))) ∧ topPart (Fin.castLE hn (f e)) = kt t) :
    ∃ (i : ℕ) (f : Fin nD → Fin nD), i < t ∧ row = [i] ∧ (∀ cs, outc c cs = plusWrapOutOf hn π f cs) ∧
      Vf i ≠ 0 ∧
      ∀ e : Fin nD, (∃ a : K, a ≠ 0 ∧ Vf i = a • dir (Fin.castLE hn e)) → topPart (Fin.castLE hn e) = kt i →
        (∃ b : K, b ≠ 0 ∧ Vf t = b • dir (Fin.castLE hn (f e))) ∧ topPart (Fin.castLE hn (f e)) = kt t := by
  refine ⟨i, f, hit, hrow, fun cs => ?_, hvi, plusWrap_hact_of_dirs hn dir topPart Ω f _ _ _ _ hΩ hvt hf⟩
  rw [hout, hc, plusWrapChoiceOf, plusWrapChoiceMap_choice]

end Step

end SymPlGH.Paper.Section14Record

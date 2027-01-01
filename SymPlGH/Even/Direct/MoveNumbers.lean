module

public import SymPlGH.Even.Direct.Tag3.Tag3Numbers
public import SymPlGH.Even.Direct.ShapeRecordLabels

/-!
# The numbers of the state after a move

Theorem 14.10 and Lemma 14.23 (the count). A move that writes its drawing and appends
its events to the record (`MacroState.afterMove`), or appends besides the continuations and the starts of its born
wires (`MacroState.afterBorn`), keeps the numbers of the state below a bound `B ≥ 5` when the state after it is a
shape whose coupon labels and the labels of the record are below `B`, two to its word program, its names and its ports
are at most `B`, its drawing is grown from the program of the state with the empty word, with letters at most `B`, its
events have starts `0` and lengths at most two to its word program, and its born wires carry words of one letter
(`MacroState.NumbersBelow.afterMove_of_grown`, `MacroState.NumbersBelow.afterBorn_of_grown`). The program of a state
with the empty word appended is grown from itself (`MacroState.NumbersBelow.grown_extendWords_empty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState} {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- The program of a state with the empty word appended is grown from itself. -/
theorem grown_extendWords_empty (wf : s.1.WellFormed) : Grown B (s.1.1 ++ [.empty]) (s.1.extendWords [.empty]) := by
  have hpos : 0 < (s.1.extendWords [.empty]).1.length := by
    simp only [Macro.extendWords, List.length_append, List.length_singleton]
    omega
  have haddr : ∀ r ∈ (s.1.extendWords [.empty]).2.1, r.2 < (s.1.extendWords [.empty]).1.length := by
    intro r hr
    have := wf.addresses r hr
    simp only [Macro.extendWords, List.length_append, List.length_singleton]
    omega
  exact Grown.start hpos haddr

/-- **A move written with `MacroState.afterMove` keeps the numbers of the state below `B`** (Lemma 14.23) when the state
after it is a shape, `B` is at least `5`, above its coupon labels and the labels of the record, two to its word program,
its names and its ports, its drawing is grown from the program of the state with the empty word, with letters at most
`B`, and its events have starts `0` and lengths at most two to its word program. -/
theorem afterMove_of_grown (h : s.NumbersBelow B) (h5 : 5 ≤ B) {d' : Macro} {E : List WiringEvent}
    (g : Grown B (s.1.1 ++ [.empty]) d') (hE : EventShape (2 ^ d'.1.length) E) {entrance : MacroState} {M' : LiveMap}
    {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {detached' : List (List ℕ)} {physical' old' : List MacroVertex}
    (shape : Shape T entrance M' (s.afterMove d' E) hostIn' legs' detached' physical' old')
    (hinl : ∀ v ∈ d'.2.2, ∀ l, v.1 = .inl l → l ≤ B) (hrec : ∀ l ∈ T.recordLabels, l ≤ B)
    (hP : 2 ^ d'.1.length ≤ B) (hnames : (s.afterMove d' E).nameBound ≤ B)
    (hports : (d'.2.2.map fun v => v.2.length).sum ≤ B) :
    (s.afterMove d' E).NumbersBelow B := by
  obtain ⟨hw, -, -, he, hs, hp, -⟩ := h
  have hlen : d'.1.length ≤ B := Nat.lt_two_pow_self.le.trans hP
  refine of_shape shape h5 hinl hrec hlen hnames (g.codes (by omega) le_rfl hlen ?_) ?_ ?_ ?_ ?_
  · intro nd hnd
    rcases List.mem_append.mp hnd with hnd | hnd
    · exact hw nd hnd
    · rw [List.mem_singleton] at hnd
      subst hnd
      simp [wordNodeCode]
  · intro ev hev iv hiv
    rcases List.mem_append.mp hev with hev | hev
    · exact ⟨((he ev hev).2 iv hiv).2.1, ((he ev hev).2 iv hiv).2.2⟩
    · have hiv' := (hE ev hev).2 iv hiv
      exact ⟨by rw [hiv'.1]; exact Nat.zero_le _, hiv'.2.trans hP⟩
  · exact fun st hst' => (hs st hst').2
  · exact fun e he' => hp e he'
  · exact Macro.nestingOf_numbers hports

/-- **A move written with `MacroState.afterBorn` keeps the numbers of the state below `B`** (for Lemma 14.13) under
the conditions of `afterMove_of_grown`, when every wire born in it carries a word of one letter: the continuations of
the born wires onto themselves have length `1` and their starts are at `0`. -/
theorem afterBorn_of_grown (h : s.NumbersBelow B) (h5 : 5 ≤ B) {d' : Macro} {E : List WiringEvent}
    {Bn : List (ℕ × Word)} (g : Grown B (s.1.1 ++ [.empty]) d') (hE : EventShape (2 ^ d'.1.length) E)
    (hBn : ∀ p ∈ Bn, p.2.length = 1) {entrance : MacroState} {M' : LiveMap} {hostIn' : ℕ → ℕ}
    {legs' : ℕ → List ℕ} {detached' : List (List ℕ)} {physical' old' : List MacroVertex}
    (shape : Shape T entrance M' (s.afterBorn d' E Bn) hostIn' legs' detached' physical' old')
    (hinl : ∀ v ∈ d'.2.2, ∀ l, v.1 = .inl l → l ≤ B) (hrec : ∀ l ∈ T.recordLabels, l ≤ B)
    (hP : 2 ^ d'.1.length ≤ B) (hnames : (s.afterBorn d' E Bn).nameBound ≤ B)
    (hports : (d'.2.2.map fun v => v.2.length).sum ≤ B) :
    (s.afterBorn d' E Bn).NumbersBelow B := by
  obtain ⟨hw, -, -, he, hs, hp, -⟩ := h
  have hlen : d'.1.length ≤ B := Nat.lt_two_pow_self.le.trans hP
  have hEB := hE.append ((bornEvents_eventShape hBn).mono Nat.one_le_two_pow)
  refine of_shape shape h5 hinl hrec hlen hnames (g.codes (by omega) le_rfl hlen ?_) ?_ ?_ ?_ ?_
  · intro nd hnd
    rcases List.mem_append.mp hnd with hnd | hnd
    · exact hw nd hnd
    · rw [List.mem_singleton] at hnd
      subst hnd
      simp [wordNodeCode]
  · intro ev hev iv hiv
    have hev' : ev ∈ s.wiring ++ (E ++ bornEvents Bn) := by
      have e : (s.afterBorn d' E Bn).wiring = s.wiring ++ (E ++ bornEvents Bn) := by
        unfold MacroState.afterBorn
        exact List.append_assoc _ _ _
      rw [← e]
      exact hev
    rcases List.mem_append.mp hev' with hev' | hev'
    · exact ⟨((he ev hev').2 iv hiv).2.1, ((he ev hev').2 iv hiv).2.2⟩
    · have hiv' := (hEB ev hev').2 iv hiv
      exact ⟨by rw [hiv'.1]; exact Nat.zero_le _, hiv'.2.trans hP⟩
  · intro st hst'
    rcases List.mem_append.mp hst' with hst' | hst'
    · exact (hs st hst').2
    · obtain ⟨p, hp', hst''⟩ := List.mem_flatMap.mp hst'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hst''
      rw [List.mem_range, hBn p hp'] at hj
      show j ≤ B
      omega
  · exact fun e he' => hp e he'
  · exact Macro.nestingOf_numbers hports

end MacroState.NumbersBelow

end SymPlGH.Record.Direct

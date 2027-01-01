module

public import SymPlGH.Evaluation.Ordinary.Palette.Alphabet
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBridge

/-!
# The compiled roles have the parity of their weights

See Section 17.

The compiled expression of a correct plane tree code uses only roles of correct parity
(`roleParity_compiledGroupsOf`): an even weight `evenField r` at an even residue, an odd weight
`oddField r o` and an odd leaf `oddLeaf r o` at an odd residue, when the period `N` is even. The
even weight of a vertex is emitted only when its degree is even (`EvenDue`); its odd weight is
emitted at the centre before its last leg, which happens only at a vertex of odd degree
(`degreeAt_odd_of_centre`, from the invariant of the scan); an odd leaf sits at a vertex with one
edge. The residue modulo an even period keeps the parity of the degree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry
open SymPlGH.Evaluation.Ordinary.Palette (RoleParity)

variable {N : ℕ} {W : Type} (hN : 0 < N)

/-- For even `N`, an even degree has an even residue. -/
theorem residue_even (hNe : Even N) {d : ℕ} (hd : d % 2 = 0) : Even (residue hN d).val := by
  rw [Nat.even_iff]
  show d % N % 2 = 0
  rw [Nat.mod_mod_of_dvd d (even_iff_two_dvd.mp hNe)]; exact hd

/-- For even `N`, an odd degree has an odd residue. -/
theorem residue_odd (hNe : Even N) {d : ℕ} (hd : d % 2 = 1) : Odd (residue hN d).val := by
  rw [Nat.odd_iff]
  show d % N % 2 = 1
  rw [Nat.mod_mod_of_dvd d (even_iff_two_dvd.mp hNe)]; exact hd

namespace ScanState

/-- Bringing a line into focus keeps the roles of correct parity. -/
theorem bringLine_parity (st : ScanState N W) (h : ∀ g ∈ st.groups, RoleParity g.role) :
    ∀ g ∈ st.bringLine.groups, RoleParity g.role := by
  unfold bringLine
  split
  · exact h
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h g hg
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      trivial

/-- Emitting groups of correct parity keeps the roles of correct parity. -/
theorem emit_parity (st : ScanState N W) (gs : List (Group N W)) (h : ∀ g ∈ st.groups, RoleParity g.role)
    (h' : ∀ g ∈ gs, RoleParity g.role) : ∀ g ∈ (st.emit gs).groups, RoleParity g.role := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · exact h' g hg

end ScanState

variable (steps : List WalkStep)

/-- **The centre event keeps the parity of the groups** when an odd weight is emitted only at a
vertex of odd degree. -/
theorem centreEvent_parity (hNe : Even N) (u i : ℕ) (closing : Bool) (st : ScanState N W)
    (h : ∀ g ∈ st.groups, RoleParity g.role)
    (hodd : closing = false → ¬ 2 ≤ legCount steps u - i → degreeAt steps u % 2 = 1) :
    ∀ g ∈ (centreEvent hN steps u i closing st).groups, RoleParity g.role := by
  have h1 : ∀ g ∈ (if EvenDue steps u i closing then
      { st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }
      else st).groups, RoleParity g.role := by
    split_ifs with he
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ScanState.bringLine_parity st h g hg
      · rw [List.mem_singleton] at hg
        subst hg
        exact residue_even hN hNe he.1
    · exact h
  unfold centreEvent
  dsimp only
  generalize (if EvenDue steps u i closing then
      { st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }
      else st) = st1 at h1 ⊢
  split_ifs with hc h2
  · exact ScanState.emit_parity st1 _ h1 (by simp [Group.role, RoleParity])
  · exact ScanState.emit_parity st1 _ h1 (by simp [Group.role, RoleParity])
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ScanState.bringLine_parity st1 h1 g hg
    · rw [List.mem_singleton] at hg
      subst hg
      exact residue_odd hN hNe (hodd (by simpa using hc) h2)

variable {steps} (hv : ValidWalk steps)
include hv

/-- **The centre of a vertex is at the focus before its last leg only at a vertex of odd degree**
(the invariant of the scan). -/
theorem degreeAt_odd_of_centre {k : ℕ} (hk : k < steps.length) (hleg : isLegAt steps k = true)
    (st : ScanState N W) (hI : ScanInv hN steps k st)
    (hhead : st.items.head? = some (Item.centre (vertexAt steps k)))
    (h2 : ¬ 2 ≤ legCount steps (vertexAt steps k) - legIndex steps k) :
    degreeAt steps (vertexAt steps k) % 2 = 1 := by
  set u := vertexAt steps k with hu
  set j := legIndex steps k with hj
  have hjK : j < legCount steps u := legIndex_lt_legCount hk hleg
  have hdeg := degreeAt_eq hv (visited hv (vertexAt_lt hv hk))
  rw [← hu] at hdeg
  have hitems : st.items = headItems steps u j ++
      (stackState steps k).1.tail.flatMap (fun w => frameItems steps w (legsBefore steps w k - 1)) :=
    hI.items.trans (renderItems_at hv hk)
  rw [hitems] at hhead
  by_cases hj0 : j = 0
  · by_cases hu0 : u = 0
    · simp only [hu0, ↓reduceIte, add_zero] at hdeg
      rw [hu0] at hjK h2 ⊢
      omega
    · have : headItems steps u j = [Item.leg (outN steps (legPos steps u 0)), Item.centre u] := by
        simp [headItems, hj0, hu0, show legCount steps u ≠ 0 by omega]
      rw [this] at hhead
      simp at hhead
  · have hf : headItems steps u j = frameItems steps u (j - 1) := by simp [headItems, hj0]
    rw [hf] at hhead
    by_cases hfp : FirstOfPair steps u (j - 1)
    · simp [frameItems, hfp] at hhead
    · unfold FirstOfPair at hfp
      by_cases hu0 : u = 0
      · simp only [hu0, ↓reduceIte, add_zero] at hdeg hfp
        rw [hu0] at hjK h2 ⊢
        omega
      · simp only [hu0, ↓reduceIte] at hdeg hfp
        omega

/-- **One step of the scan keeps the parity of the groups.** -/
theorem scanStep_parity (hNe : Even N) {k : ℕ} (hk : k < steps.length) (st : ScanState N W)
    (hI : ScanInv hN steps k st) (h : ∀ g ∈ st.groups, RoleParity g.role) :
    ∀ g ∈ (scanStep hN steps st k).groups, RoleParity g.role := by
  unfold scanStep
  dsimp only
  by_cases h1 : tagAt steps k = 1
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact centreEvent_parity hN steps hNe _ 0 true st h (by simp)
    · exact h
  · simp only [h1, ↓reduceIte]
    have hleg : isLegAt steps k = true := by simp [isLegAt, h1]
    have hst1 : ∀ g ∈ (if st.items.head? = some (Item.centre (vertexAt steps k)) then
        centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st).groups,
          RoleParity g.role := by
      split_ifs with hh
      · exact centreEvent_parity hN steps hNe _ _ false st h
          (fun _ h2 => degreeAt_odd_of_centre hN hv hk hleg st hI hh h2)
      · exact h
    generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
        centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = st1 at hst1 ⊢
    by_cases h2 : tagAt steps k = 2
    · simp only [h2, ↓reduceIte]
      split_ifs
      · exact ScanState.emit_parity st1 _ hst1 (by simp [Group.role, RoleParity])
      · exact hst1
    simp only [h2, ↓reduceIte]
    split_ifs with hK
    · have h0 : tagAt steps k = 0 := by
        rcases tag_cases hv hk with h | h | h
        · exact h
        · exact absurd h h1
        · exact absurd h h2
      have hc0 : childAt steps k ≠ 0 := childAt_ne_zero k
      have hdegc := degreeAt_eq hv (visited hv (childAt_lt hk h0))
      simp only [hc0, ↓reduceIte, hK, zero_add] at hdegc
      have he := ScanState.emit_parity st1 [Group.guarded st1.focus (.edge (outN steps k))] hst1
        (by simp [Group.role, RoleParity])
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ScanState.bringLine_parity _ he g hg
      · rw [List.mem_singleton] at hg
        subst hg
        exact residue_odd hN hNe (by rw [hdegc])
    · exact ScanState.emit_parity _ _ (ScanState.emit_parity st1 _ hst1 (by simp [Group.role, RoleParity]))
        (by simp [Group.role, RoleParity])

variable (hl : LegsPaired steps)
include hl

omit hv hl in
/-- The cap groups have roles of correct parity. -/
theorem capGroups_parity : ∀ (done : List (ℕ × Bool)) (caps : List ℕ),
    ∀ g ∈ (capGroups done caps : List (Group N W)), RoleParity g.role
  | _, [] => by simp [capGroups]
  | done, e :: rest => by
    intro g hg
    simp only [capGroups, List.mem_cons] at hg
    rcases hg with rfl | hg
    · trivial
    · exact capGroups_parity _ rest g hg

/-- **The compiled groups have roles of correct parity** for a valid walk with paired legs and an
even period. -/
theorem roleParity_compiledGroups (hNe : Even N) (words : W → List (LineLetter N)) (caps : List ℕ)
    (blocks : List W) : ∀ g ∈ compiledGroups hN steps words caps blocks, RoleParity g.role := by
  unfold compiledGroups
  dsimp only
  let st0 : ScanState N W :=
    { lines := (consumedLines hN steps).reverse, done := [], items := [Item.centre 0], groups := [] }
  have hI0 : ScanInv hN steps 0 st0 := by
    refine ⟨(linesFrom_zero hN).symm, rfl, ?_⟩
    simp [st0, renderItems, stackState_zero, headItems, legsBefore]
  have hfold : ∀ n, n ≤ steps.length →
      ∀ g ∈ ((List.range n).foldl (scanStep hN steps) st0).groups, RoleParity g.role := by
    intro n
    induction n with
    | zero => intro _ g hg; simp [st0] at hg
    | succ n ih =>
      intro hn
      have hI := (scan_fold words hN hv hl st0 hI0 n (by omega)).2
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact scanStep_parity hN hv hNe (by omega) _ hI (ih (by omega))
  have hst2 : ∀ g ∈ (if degreeAt steps 0 % 2 = 0 then
      centreEvent hN steps 0 0 true ((List.range steps.length).foldl (scanStep hN steps) st0)
      else (List.range steps.length).foldl (scanStep hN steps) st0).groups, RoleParity g.role := by
    split_ifs
    · exact centreEvent_parity hN steps hNe 0 0 true _ (hfold _ le_rfl) (by simp)
    · exact hfold _ le_rfl
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg; trivial
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg; trivial
  · exact hst2 g hg
  · exact capGroups_parity _ _ g hg

omit hv hl

variable {far : ℕ → VertexCode → Option VertexCode} {verts : List VertexCode} {edgeCount : ℕ}
  {edgeLegsOf : ℕ → List (ℕ × VertexCode)} {code : PlaneTreeCode}

/-- **The compiled expression of a correct plane tree code uses only roles of correct parity**
(for Lemma 17.27) when the period is even. -/
theorem roleParity_compiledGroupsOf (hNe : Even N) (words : W → List (LineLetter N))
    (collect : List (LineLetter N) → Option (List W))
    (hc : PlaneTreeCorrectOn far verts edgeCount edgeLegsOf code)
    (hlegs : ∀ e < edgeCount, (edgeLegsOf e).map Prod.fst = [e, e]) :
    ∀ g ∈ compiledGroupsOf hN words collect code, RoleParity g.role := by
  unfold compiledGroupsOf
  split_ifs
  · simp [Group.role, RoleParity]
  · split
    · simp [Group.role, RoleParity]
    · exact roleParity_compiledGroups hN (validWalk_of_correct hc) (legsPaired_of_correct hc hlegs) hNe
        words _ _

end SymPlGH.Evaluation.Ordinary.TypedRecord

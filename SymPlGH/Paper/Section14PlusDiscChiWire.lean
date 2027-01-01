module

public import SymPlGH.Paper.Section14PlusDiscTSide
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleCross
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeBands
public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Paper.Section14CompositeRotationDisc

/-!
# The letters of a port through the crossings of the colour wires (Section 14.10, Lemma 14.47)

A colour letter crossing a port from its left (`PlusCatalogue.crossRight` of one port, `A Y → Y A`) is written with
the cup and the cap of the port around the crossing table of its dual. The letter `u` of the port enters at the place
`1 + u` of the source and leaves at the place `u` of the target; its chain runs into the cap, back through the crossing
table, into the cup and out, with no move (`wire_crossRightOne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem idx_range_app {α : Type} (f : ℕ → α) (n k : ℕ) (l : List α) :
    ((List.range n).map f ++ l)[n + k]? = l[k]? := by
  rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range, List.length_reverse]; omega)]; simp

theorem idx_range {α : Type} (f : ℕ → α) {n k : ℕ} (h : k < n) : ((List.range n).map f)[k]? = some (f k) := by
  simp [h]

theorem idx_range_app_left {α : Type} (f : ℕ → α) {n k : ℕ} (h : k < n) (l : List α) :
    ((List.range n).map f ++ l)[k]? = some (f k) := by
  rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]; simp [h]

theorem idx_rev_range_app {α : Type} (f : ℕ → α) (n k : ℕ) (l : List α) :
    (((List.range n).map f).reverse ++ l)[n + k]? = l[k]? := by
  rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range, List.length_reverse]; omega)]; simp

theorem idx_rev_range_app_left {α : Type} (f : ℕ → α) {n k : ℕ} (h : k < n) (l : List α) :
    (((List.range n).map f).reverse ++ l)[k]? = some (f (n - 1 - k)) := by
  rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range, List.length_reverse]; omega),
    List.getElem?_reverse (by simp only [List.length_map, List.length_range]; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y
local notation "𝐛" => WireBands T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y

set_option maxHeartbeats 2000000 in
/-- **The letter `u` of a port through the crossing of a colour letter from its left**: from the place `1 + u` of the
source of `crossRight` of the port to the place `u` of its target, with no move. -/
theorem wire_crossRightOne (hact : ∀ t, act t 1 = 1) {s c0 : Bool} {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws₀)
    (hcol : Cat.colourLetter s c0 ∈ Cat.letters) {o i vb : ℕ} {l : H}
    (hpos : PosAtL outP ρ c (Cat.crossRight ws₀ s c0 [q]) o i vb l) {u : ℕ}
    (hu : u < (portWordAt 𝐖 q).length) :
    𝐰 (o + 2, u) (o + 10, u) 1 := by
  obtain ⟨n, hn⟩ : ∃ n, n = (portWordAt 𝐖 q).length := ⟨_, rfl⟩
  rw [← hn] at hu
  have hb : 𝐛 l (Cat.crossRight ws₀ s c0 [q]) o vb := hpos.wireBands
  have hcr : Cat.crossRight ws₀ s c0 [q] = .comp (.tensor (Cat.crossPinv ws₀ s c0 q) (Cat.idPorts ws₀ []))
      (.tensor (.identity q) (.identity (Cat.colourPort ws₀ s c0))) := rfl
  rw [hcr] at hb hpos
  have hbP : 𝐛 (permLift (outP (Cat.idPorts ws₀ [])) l) (Cat.crossPinv ws₀ s c0 q) o vb :=
    hb.comp_left.tensor_left
  have hP : Cat.crossPinv ws₀ s c0 q = .comp (.tensor (.cup q) (.tensor (.identity (Cat.colourPort ws₀ s c0))
      (.identity q))) (.comp (.tensor (.identity q) (.tensor (Cat.crossProgram ws₀ s c0 (q.1, !q.2)) (.identity q)))
      (.tensor (.identity q) (.tensor (.identity (Cat.colourPort ws₀ s c0)) (.cap q)))) := rfl
  rw [hP] at hbP
  have hb23 := hbP.comp_right
  have hcolL : (portWordAt 𝐖 (Cat.colourPort ws₀ s c0)).length = 1 := colourPort_length hcol
  have hsl : (portWordAt 𝐖 (Cat.catAddr ws₀ q.1 (!q.2) s c0 true, false)).length = n + 1 := by
    rw [hn]; exact catAddr_port_length hq s c0 true
  have htl : (portWordAt 𝐖 (Cat.catAddr ws₀ q.1 (!q.2) s c0 false, false)).length = n + 1 := by
    rw [hn]; exact catAddr_port_length hq s c0 false
  -- step 1: (o+2,u) → (o+5,u)
  have s1 : 𝐰 (o + 2, u) (o + 5, u) 1 := by
    refine hbP.free hact rfl (k := 2 * n + 1 + u) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, List.map_reverse,
        List.append_assoc]
      rw [show 2 * n + 1 + u = n + (n + (u + 1)) by omega, idx_range_app, idx_rev_range_app, show u + 1 = 1 + u by omega, idx_range_app,
        idx_range _ hu]
      rfl
    · simp only [runSrc, lettersAt, leafCount, PlusCatalogue.crossProgram, hsl, ← hn, List.map_append, List.map_map]
      rw [show 2 * n + 1 + u = n + ((n + 1) + u) by omega, idx_range_app, idx_range_app, idx_range _ hu]
      rfl
  have hn1 : 1 ≤ n - u := by omega
  -- step 2: (o+5,u) → (o+8,u)
  have s2 : 𝐰 (o + 5, u) (o + 8, u) 1 := by
    refine hb23.free hact rfl (k := 2 * n + 1 + u) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, ← hn, PlusCatalogue.crossProgram, htl, hsl, List.map_append,
        List.map_map]
      rw [show 2 * n + 1 + u = n + ((n + 1) + u) by omega, idx_range_app, idx_range_app, idx_range _ hu]
      rfl
    · simp only [runSrc, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, List.map_reverse]
      rw [show 2 * n + 1 + u = n + (1 + (n + u)) by omega, idx_range_app, idx_range_app, idx_rev_range_app,
        idx_range _ hu]
      rfl
  -- step 3: (o+4, 2n+1-u) → (o+8,u), taken backwards
  have s3 : 𝐰 (o + 3 + 1, (n + 1) + (n - u)) (o + 8, u) 1 := by
    refine hb23.free hact rfl (k := n + (n - u)) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, ← hn, PlusCatalogue.crossProgram, htl, hsl, List.map_append,
        List.map_map]
      rw [idx_range_app, idx_range_app_left _ (by omega)]
      rfl
    · simp only [runSrc, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, List.map_reverse]
      rw [show n + (n - u) = n + (1 + (n - 1 - u)) by omega, idx_range_app, idx_range_app,
        idx_rev_range_app_left _ (by omega)]
      simp only [Function.comp, Option.some.injEq, Prod.mk.injEq]
      simp only [PlusCatalogue.crossProgram, leafCount, true_and]
      omega
  -- step 4: the crossing table, backwards
  have hleaf : (o + 3 + 1, Cat.crossProgram ws₀ s c0 (q.1, !q.2)) ∈ leavesFrom c 0 := by
    apply leavesFrom_posAt hpos.posAt
    simp [leavesFrom, leafCount, PlusCatalogue.crossPinv, PlusCatalogue.idPorts, PlusCatalogue.crossProgram]
  have s4 : 𝐰 (o + 3 + 1, n - u - 1) (o + 3 + 1, (n + 1) + (n - u)) 1 := by
    have htc : tableCont 𝐖 (Cat.catAddr ws₀ q.1 (!q.2) s c0 true, false) n.succ (n - u) = n - u - 1 := by
      have h := catAddr_tableCont (ws := ws₀) hq hcol (n - u)
      rw [← hn] at h
      rw [h, show n - u + n = (n - u - 1) + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hst : StepJoins 𝐖 (plusPasses 𝐖) c (.cross (o + 3 + 1) (n - u)) (o + 3 + 1, n - u - 1)
        (o + 3 + 1, (n + 1) + (n - u)) := by
      refine ⟨Cat.crossLabel, (Cat.catAddr ws₀ q.1 (!q.2) s c0 true, false),
        (Cat.catAddr ws₀ q.1 (!q.2) s c0 false, false), hleaf, by rw [htl]; omega, ⟨by omega, ?_⟩, ?_, by rw [hsl]⟩
      · rw [hsl, show n + 1 = n.succ from rfl, htc]
      · rw [hsl, show n + 1 = n.succ from rfl, htc]
    have := WireMove.step (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
      (ρ := ρ) (y := y) hst
    simpa [stepPerm, stepMoves, movesPerm] using this
  -- step 5: (o, u) → (o+4, n-u-1)
  have s5 : 𝐰 (o, u) (o + 3 + 1, n - u - 1) 1 := by
    refine hbP.free hact rfl (k := n + (n - u - 1)) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, List.map_reverse,
        List.append_assoc]
      rw [idx_range_app, idx_rev_range_app_left _ (by omega)]
      simp only [Function.comp, Option.some.injEq, Prod.mk.injEq]
      simp only [PlusCatalogue.crossProgram, leafCount, true_and]
      omega
    · simp only [runSrc, lettersAt, leafCount, PlusCatalogue.crossProgram, hsl, ← hn, List.map_append, List.map_map]
      rw [idx_range_app, idx_range_app_left _ (by omega)]
      rfl
  -- step 6: (o, u) → (o+3, u)
  have s6 : 𝐰 (o, u) (o + 3, u) 1 := by
    refine hbP.free hact rfl (k := u) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, List.map_reverse,
        List.append_assoc]
      rw [idx_range_app_left _ hu]
      rfl
    · simp only [runSrc, lettersAt, leafCount, PlusCatalogue.crossProgram, hsl, ← hn, List.map_append, List.map_map]
      rw [idx_range_app_left _ hu]
      rfl
  -- step 7: (o+3, u) → (o+6, u)
  have s7 : 𝐰 (o + 3, u) (o + 6, u) 1 := by
    refine hb23.free hact rfl (k := u) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, ← hn, PlusCatalogue.crossProgram, htl, hsl, List.map_append,
        List.map_map]
      rw [idx_range_app_left _ hu]
      rfl
    · simp only [runSrc, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, List.map_reverse]
      rw [idx_range_app_left _ hu]
      rfl
  -- step 8: (o+6, u) → (o+10, u)
  have s8 : 𝐰 (o + 6, u) (o + 10, u) 1 := by
    refine hb.free hact rfl (k := u) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, List.append_assoc,
        PlusCatalogue.idPorts, PlusCatalogue.crossPinv]
      rw [idx_range_app_left _ hu]
      rfl
    · simp only [runSrc, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, PlusCatalogue.idPorts]
      rw [idx_range_app_left _ hu]
      rfl
  exact ((((((s1.trans_one_left s2).trans_one_left s3.symm_one).trans_one_left s4.symm_one).trans_one_left
    s5.symm_one).trans_one_left s6).trans_one_left s7).trans_one_left s8

set_option maxHeartbeats 2000000 in
/-- **The letter `u` of a port through the dual colour passing it from its left** (`crossDualExpr`, `A^∨ Y → Y A^∨`):
from the place `1 + u` of the source to the place `u` of the target, with no move. -/
theorem wire_crossDual (hact : ∀ t, act t 1 = 1) {s : Bool} {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws₀)
    (hcol : Cat.colourLetter s false ∈ Cat.letters) (hcolT : Cat.colourLetter s true ∈ Cat.letters) {o i vb : ℕ}
    {l : H} (hpos : PosAtL outP ρ c (Section14Composite.crossDualExpr Cat ws₀ s [q]) o i vb l) {u : ℕ}
    (hu : u < (portWordAt 𝐖 q).length) :
    𝐰 (o + 1, u) (o + 10, u) 1 := by
  obtain ⟨n, hn⟩ : ∃ n, n = (portWordAt 𝐖 q).length := ⟨_, rfl⟩
  rw [← hn] at hu
  have hb : 𝐛 l (Section14Composite.crossDualExpr Cat ws₀ s [q]) o vb := hpos.wireBands
  have hE : Section14Composite.crossDualExpr Cat ws₀ s [q] = .comp
      (.tensor (.identity (Cat.colourPort ws₀ s true)) (.tensor (.identity q) (.cup (Cat.colourPort ws₀ s false))))
      (.comp (.tensor (.identity (Cat.colourPort ws₀ s true))
        (.tensor (.comp (.tensor (.identity (Cat.emptyAddr ws₀, false)) (Cat.crossProgram ws₀ s false q))
          (.tensor (.identity (Cat.colourPort ws₀ s false)) (.identity q))) (.identity (Cat.colourPort ws₀ s true))))
      (.tensor (.cap (Cat.colourPort ws₀ s false)) (.tensor (.identity q) (.identity (Cat.colourPort ws₀ s true))))) :=
    rfl
  rw [hE] at hb hpos
  have hb23 := hb.comp_right
  have hbL := hb23.comp_left.tensor_right.tensor_left
  have hcolL : (portWordAt 𝐖 (Cat.colourPort ws₀ s false)).length = 1 := colourPort_length hcol
  have hcolLT : (portWordAt 𝐖 (Cat.colourPort ws₀ s true)).length = 1 := colourPort_length hcolT
  have hq' : (q.1, !q.2).1 < Cat.n1 ws₀ := hq
  have hem : (portWordAt 𝐖 (Cat.emptyAddr ws₀, false)).length = 0 := by
    simp [portWordAt, Cat.word_emptyAddr ws₀]
  have hdl : (portWordAt 𝐖 (q.1, !q.2)).length = n := by
    rw [hn]; obtain ⟨q1, b⟩ := q; cases b <;> simp [portWordAt, WordNode.dualWord]
  have hsl : (portWordAt 𝐖 (Cat.catAddr ws₀ q.1 q.2 s false true, false)).length = n + 1 := by
    have h := catAddr_port_length (ws := ws₀) hq' s false true
    simp only [Bool.not_not] at h; rw [h, hdl]
  have htl : (portWordAt 𝐖 (Cat.catAddr ws₀ q.1 q.2 s false false, false)).length = n + 1 := by
    have h := catAddr_port_length (ws := ws₀) hq' s false false
    simp only [Bool.not_not] at h; rw [h, hdl]
  -- step 1: (o+1,u) → (o+5,u)
  have s1 : 𝐰 (o + 1, u) (o + 5, u) 1 := by
    refine hb.free hact rfl (k := 1 + u) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, hcolLT, ← hn, List.map_append, List.map_map, List.append_assoc]
      rw [idx_range_app, idx_range_app_left _ hu]
      rfl
    · simp only [runSrc, lettersAt, leafCount, hcolLT, ← hn, List.map_append, List.map_map, PlusCatalogue.crossProgram,
        hsl, List.append_assoc, PlusCatalogue.idPorts]
      rw [idx_range_app, hem, List.range_zero, List.map_nil, List.nil_append, idx_range_app_left _ (by omega)]
      simp only [Function.comp]
  -- step 2: the crossing table, forwards
  have hleaf : (o + 5, Cat.crossProgram ws₀ s false q) ∈ leavesFrom c 0 := by
    apply leavesFrom_posAt hpos.posAt
    simp [leavesFrom, leafCount, PlusCatalogue.crossProgram]
  have htc : tableCont 𝐖 (Cat.catAddr ws₀ q.1 q.2 s false true, false) n.succ (u + 1) = u := by
    have h := catAddr_tableCont (ws := ws₀) hq' hcol (u + 1)
    simp only [Bool.not_not, hdl] at h
    rw [h, show u + 1 + n = u + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have s2 : 𝐰 (o + 5, u) (o + 5, (n + 1) + (u + 1)) 1 := by
    have hst : StepJoins 𝐖 (plusPasses 𝐖) c (.cross (o + 5) (u + 1)) (o + 5, u) (o + 5, (n + 1) + (u + 1)) := by
      refine ⟨Cat.crossLabel, (Cat.catAddr ws₀ q.1 q.2 s false true, false),
        (Cat.catAddr ws₀ q.1 q.2 s false false, false), hleaf, by rw [htl]; omega, ⟨by omega, ?_⟩, ?_, by rw [hsl]⟩
      · rw [hsl, show n + 1 = n.succ from rfl, htc]; omega
      · rw [hsl, show n + 1 = n.succ from rfl, htc]
    have := WireMove.step (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
      (ρ := ρ) (y := y) hst
    simpa [stepPerm, stepMoves, movesPerm] using this
  -- step 3: (o+5, n+2+u) → (o+7, u)
  have s3 : 𝐰 (o + 5, (n + 1) + (u + 1)) (o + 7, u) 1 := by
    refine hbL.free hact rfl (k := u + 1) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, hem, ← hn, List.map_append, List.map_map, PlusCatalogue.crossProgram,
        htl, hsl, List.range_zero, List.map_nil, List.nil_append]
      rw [idx_range _ (by omega)]
      simp only [Function.comp, Option.some.injEq, Prod.mk.injEq]
    · simp only [runSrc, lettersAt, leafCount, hcolL, ← hn, List.map_append, List.map_map, PlusCatalogue.crossProgram]
      rw [show u + 1 = 1 + u by omega, idx_range_app, idx_range _ hu]
      simp only [Function.comp, Option.some.injEq, Prod.mk.injEq]
  -- step 4: (o+7, u) → (o+10, u)
  have s4 : 𝐰 (o + 7, u) (o + 10, u) 1 := by
    refine hb23.free hact rfl (k := 1 + (1 + u)) ?_ ?_
    · simp only [runTgt, lettersAt, leafCount, hcolL, hcolLT, ← hn, List.map_append, List.map_map,
        PlusCatalogue.crossProgram, List.append_assoc]
      rw [idx_range_app, idx_range_app, idx_range_app_left _ hu]
      simp only [Function.comp, Option.some.injEq, Prod.mk.injEq]
    · simp only [runSrc, lettersAt, leafCount, hcolL, hcolLT, ← hn, List.map_append, List.map_map, List.map_reverse,
        PlusCatalogue.crossProgram, List.append_assoc]
      rw [show 1 + (1 + u) = 1 + (1 + u) from rfl, idx_rev_range_app, idx_range_app, idx_range_app_left _ hu]
      simp only [Function.comp, Option.some.injEq, Prod.mk.injEq]
  exact ((s1.trans_one_left s2).trans_one_left s3).trans_one_left s4

end SymPlGH.Paper.Section14Record

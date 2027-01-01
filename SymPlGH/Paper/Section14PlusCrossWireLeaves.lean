module

public import SymPlGH.Paper.Section14PlusDiscChiWire

/-!
# The letters of a port at the read cup and the read cap of a crossing (Section 14.10, Lemma 14.47)

A colour letter crossing a port from its left (`PlusCatalogue.crossRight` of one port, `A Y → Y A`) is written with
the read cup and the read cap of the port around the crossing table of its dual. The chain of the letter `u` of the
port, entering at the place `1 + u` of the source, runs into the letter `u` of the cap and, back through the crossing
table, into the letter `u` of the cup, with no move (`wire_crossRightOne_capCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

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
/-- **The letter `u` of a port at the read cap and the read cup of the crossing of a colour letter from its left**: from
the place `1 + u` of the source of `crossRight` of the port (the leaf `o + 2`) to the letter `u` of its cap (the leaf
`o + 8`) and to the letter `u` of its cup (the leaf `o`), with no move. -/
theorem wire_crossRightOne_capCup (hact : ∀ t, act t 1 = 1) {s c0 : Bool} {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws₀)
    (hcol : Cat.colourLetter s c0 ∈ Cat.letters) {o i vb : ℕ} {l : H}
    (hpos : PosAtL outP ρ c (Cat.crossRight ws₀ s c0 [q]) o i vb l) {u : ℕ}
    (hu : u < (portWordAt 𝐖 q).length) :
    𝐰 (o + 2, u) (o + 8, u) 1 ∧ 𝐰 (o + 2, u) (o, u) 1 := by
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
  refine ⟨s1.trans_one_left s2, ((s1.trans_one_left s2).trans_one_left s3.symm_one).trans_one_left ?_⟩
  exact (s4.symm_one).trans_one_left s5.symm_one

end SymPlGH.Paper.Section14Record

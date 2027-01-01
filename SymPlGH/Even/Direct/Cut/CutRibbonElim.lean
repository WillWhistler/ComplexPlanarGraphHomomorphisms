module

public import SymPlGH.Even.Direct.Cut.CutRibbonLifts
public import SymPlGH.Even.Direct.Cut.CutGraphCombined

/-!
# The lifts of the ports along the elimination of the three runs

Lemma 14.23 (the two ends of a ribbon may have different rotation factors),
at the typed datum (Lemmas 13.25 and 14.24: in a cap, tensor or composition the end lift computed from the
outgoing word is the lift of the adjoining port).

The lifts of the elimination (`elimLift`) are keyed by the rows and read the rows only. Along the elimination of the
three runs, read at these lifts of the oracle projection, every invariant of the tracked nodes kept by a rotation (read
at the right lift before it), by a tensor product (its first factor at the left lift of the row of the second) and by
a cap of the first two ports of a node is kept (`inv_rotK`, `inv_elimStepC`, `inv_eliminateC`): a fusion rotates its two
nodes at the lifts before the rotations, takes their tensor product, rotates the product and caps it; a loop is
rotated and capped; the other nodes keep their lifts, the rows of the nodes distinct along the way
(`portsNodup_elimStepW`). The leaves of the vertices at their offsets in a node are such an invariant (`OffInv`,
`offInv_rot`, `offInv_tensor`, `offInv_cap`), kept by the tensor product of the nodes at the end (`offInv_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section ElimLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (Dd : ReplayDeco) (p : MacroState) (segs : ℕ → List (ℕ × Bool))
  (ent : ℕ × Bool → List Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The lifts before a step of the elimination when it moves no node. -/
theorem stepLiftBack_none (lam : List (ℕ × Bool) → H) {Z : List (List (ℕ × Bool) × NodeC R₀)}
    (hf : fuseSplit Z = none) (hc : capSplit Z = none) :
    stepLiftBack T X ws segs e0 addr ent lam (Z.map projW) = lam := by
  unfold stepLiftBack
  rw [show Z.map projW = Z.map (mapSnd Prod.fst) from rfl, fuseSplit_mapSnd, hf, Option.map_none, capSplit_mapSnd, hc,
    Option.map_none]

/-- The lifts before a step of the elimination capping a loop. -/
theorem stepLiftBack_cap (lam : List (ℕ × Bool) → H) {Z : List (List (ℕ × Bool) × NodeC R₀)} {e : ℕ} {b : Bool}
    {x : List (ℕ × Bool) × NodeC R₀} {rest : List (List (ℕ × Bool) × NodeC R₀)}
    (hf : fuseSplit Z = none) (hc : capSplit Z = some ((e, b), x, rest)) :
    stepLiftBack T X ws segs e0 addr ent lam (Z.map projW) = fun r =>
      if r = x.1 then rotLiftBack T X ws addr (x.1.idxOf (e, b)) x.1 (lam (capLoopW segs e0 addr ent e b (projW x)).1)
      else lam r := by
  unfold stepLiftBack
  rw [show Z.map projW = Z.map (mapSnd Prod.fst) from rfl, fuseSplit_mapSnd, hf, Option.map_none, capSplit_mapSnd, hc,
    Option.map_some]

/-- The lifts before a step of the elimination fusing two nodes. -/
theorem stepLiftBack_fuse (lam : List (ℕ × Bool) → H) {Z : List (List (ℕ × Bool) × NodeC R₀)} {e : ℕ} {b : Bool}
    {x y : List (ℕ × Bool) × NodeC R₀} {rest : List (List (ℕ × Bool) × NodeC R₀)}
    (hf : fuseSplit Z = some ((e, b), x, y, rest)) :
    stepLiftBack T X ws segs e0 addr ent lam (Z.map projW) = fun r =>
      if r = x.1 then rotLiftBack T X ws addr (x.1.idxOf (e, b) + 1) x.1
          (leftLift T.σ (rowWordLetters X ws addr (rotKW segs e0 addr (y.1.idxOf (e, !b)) (projW y)).1)
            (fuseLiftBack T X ws segs e0 addr ent lam (e, b) (projW x) (projW y)))
      else if r = y.1 then rotLiftBack T X ws addr (y.1.idxOf (e, !b)) y.1
          (fuseLiftBack T X ws segs e0 addr ent lam (e, b) (projW x) (projW y))
      else lam r := by
  unfold stepLiftBack
  rw [show Z.map projW = Z.map (mapSnd Prod.fst) from rfl, fuseSplit_mapSnd, hf, Option.map_some]

variable {T X ws NT Dd p segs ent e0 addr}

section Generic

variable (Inv : H → List (ℕ × Bool) × NodeKt R₀ → Prop)
  (hrot : ∀ (q : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R₀) (ρ : H),
    Inv (leftLift T.σ (portWordLetters X ws addr q) ρ) (q :: row, x) → Inv ρ (row ++ [q], rotNodeKt e0 addr q row x))
  (hten : ∀ (x y : List (ℕ × Bool) × NodeKt R₀) (ρ : H),
    Inv (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) x → Inv ρ y → Inv ρ (x.1 ++ y.1, tensorKt x.2 y.2))
  (hcap : ∀ (p' : ℕ × Bool) (z : List (ℕ × Bool) × NodeKt R₀) (ρ : H), z.1 = (p'.1, !p'.2) :: p' :: z.1.drop 2 →
    Inv ρ z → Inv ρ (z.1.drop 2, capNodeKt NT Dd p e0 addr p' (z.1.drop 2) z.2))

include hrot in
/-- **Rotations keep an invariant kept by one rotation**, read at the right lift before them. -/
theorem inv_rotK : ∀ (k : ℕ) (z : List (ℕ × Bool) × NodeKt R₀) (ρ : H),
    Inv (rotLiftBack T X ws addr k z.1 ρ) z → Inv ρ (rotKKt e0 addr k z)
  | 0, _, _, h => h
  | _ + 1, ([], _), _, h => h
  | k + 1, (q :: row, c), ρ, h => inv_rotK k (row ++ [q], rotNodeKt e0 addr q row c) ρ (hrot q row c _ h)

include hrot hten hcap in
/-- **One step of the elimination keeps an invariant of the tracked nodes kept by the rotations, the tensor products
and the caps**, at the lifts pulled back through the step from the lifts `lam` after it, the ports of the nodes
distinct. -/
theorem inv_elimStepC (lam : List (ℕ × Bool) → H) (Z : List (List (ℕ × Bool) × NodeC R₀))
    (hnd : (Z.flatMap Prod.fst).Nodup)
    (h : ∀ n ∈ Z, Inv (stepLiftBack T X ws segs e0 addr ent lam (Z.map projW) n.1) (projK n)) :
    ∀ n ∈ elimStepC NT Dd p segs ent e0 addr Z, Inv (lam n.1) (projK n) := by
  unfold elimStepC
  rcases hf : fuseSplit Z with _ | ⟨⟨e, b⟩, x, y, rest⟩
  · rcases hc : capSplit Z with _ | ⟨⟨e, b⟩, x, rest⟩
    · simp only
      intro n hn
      have hn' := h n hn
      rwa [stepLiftBack_none T X ws segs ent e0 addr lam hf hc] at hn'
    · simp only
      have hs := stepLiftBack_cap T X ws segs ent e0 addr lam hf hc
      obtain ⟨hperm, hex, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hex hadj
      have hnd' : (x.1 ++ rest.flatMap Prod.fst).Nodup := by
        simpa [List.flatMap_cons] using hnd.perm (hperm.flatMap_right Prod.fst)
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · have hx := h x (hperm.symm.subset List.mem_cons_self)
        rw [hs] at hx
        simp only [↓reduceIte] at hx
        have h1 := inv_rotK Inv hrot (x.1.idxOf (e, b)) (projK x) _ hx
        have hrow : (rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).1 =
            ((e, !b).1, !(e, !b).2) :: (e, !b) :: (rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).1.drop 2 := by
          rw [rotKKt_fst]
          show x.1.rotate (x.1.idxOf (e, b)) = _
          rw [hR']
          simp [mate]
        have h2 := hcap _ _ _ hrow h1
        have hr : (capLoopW segs e0 addr ent e b (projW x)).1 =
            (rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).1.drop 2 := by
          rw [capLoopW_fst, rotKKt_fst]
        show Inv (lam (capLoopW segs e0 addr ent e b (projW x)).1)
          ((capLoopW segs e0 addr ent e b (projW x)).1,
            capNodeKt NT Dd p e0 addr (e, !b) ((rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).1.drop 2)
              (rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).2)
        rw [show ((capLoopW segs e0 addr ent e b (projW x)).1,
            capNodeKt NT Dd p e0 addr (e, !b) ((rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).1.drop 2)
              (rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).2) =
            ((rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).1.drop 2,
            capNodeKt NT Dd p e0 addr (e, !b) ((rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).1.drop 2)
              (rotKKt e0 addr (x.1.idxOf (e, b)) (projK x)).2) by rw [hr]]
        exact h2
      · have hne : n.1 ≠ x.1 := row_ne_of_nodup hnd' hex hn
        have hn' := h n (hperm.symm.subset (List.mem_cons_of_mem _ hn))
        rw [hs] at hn'
        simpa [hne] using hn'
  · simp only
    have hs := stepLiftBack_fuse T X ws segs ent e0 addr lam hf
    obtain ⟨hperm, hex, hey⟩ := fuseSplit_spec hf
    have hey' : (e, !b) ∈ y.1 := hey
    have hnd' : (x.1 ++ (y.1 ++ rest.flatMap Prod.fst)).Nodup := by
      simpa [List.flatMap_cons] using hnd.perm (hperm.flatMap_right Prod.fst)
    have hxy : y.1 ≠ x.1 := fun h' =>
      (List.nodup_append.mp hnd').2.2 _ hex _ (List.mem_append_left _ (h' ▸ hex)) rfl
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · have hx := h x (hperm.symm.subset List.mem_cons_self)
      rw [hs] at hx
      simp only [↓reduceIte] at hx
      have hy := h y (hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hs] at hy
      simp only [hxy, ↓reduceIte] at hy
      have hx1 := inv_rotK Inv hrot (x.1.idxOf (e, b) + 1) (projK x) _ hx
      have hy1 := inv_rotK Inv hrot (y.1.idxOf (e, !b)) (projK y) _ hy
      have hry : (rotKW segs e0 addr (y.1.idxOf (e, !b)) (projW y)).1 =
          (rotKKt e0 addr (y.1.idxOf (e, !b)) (projK y)).1 := by
        rw [rotKW_fst, rotKKt_fst]
      rw [hry] at hx1
      have ht := hten _ _ _ hx1 hy1
      have hF : fuseLiftBack T X ws segs e0 addr ent lam (e, b) (projW x) (projW y) =
          rotLiftBack T X ws addr ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) (projK x)).1.length - 1)
            ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) (projK x)).1 ++
              (rotKKt e0 addr (y.1.idxOf (e, !b)) (projK y)).1)
            (lam (fuseNodesW segs e0 addr ent e b (projW x) (projW y)).1) := by
        simp only [fuseLiftBack, rotKW_fst, rotKKt_fst]
      rw [hF] at ht
      have hz := inv_rotK Inv hrot _
        ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) (projK x)).1 ++ (rotKKt e0 addr (y.1.idxOf (e, !b)) (projK y)).1,
          tensorKt (rotKKt e0 addr (x.1.idxOf (e, b) + 1) (projK x)).2
            (rotKKt e0 addr (y.1.idxOf (e, !b)) (projK y)).2) _ ht
      set t := rotKKt e0 addr ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) (projK x)).1.length - 1)
        ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) (projK x)).1 ++ (rotKKt e0 addr (y.1.idxOf (e, !b)) (projK y)).1,
          tensorKt (rotKKt e0 addr (x.1.idxOf (e, b) + 1) (projK x)).2
            (rotKKt e0 addr (y.1.idxOf (e, !b)) (projK y)).2) with htd
      have hrow : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
        rw [htd, rotKKt_fst, rotKKt_fst, rotKKt_fst]
        show ((x.1.rotate (x.1.idxOf (e, b) + 1)) ++ y.1.rotate (y.1.idxOf (e, !b))).rotate
          ((x.1.rotate (x.1.idxOf (e, b) + 1)).length - 1) = _
        rw [fuse_row hex hey']
        simp
      have hc := hcap _ _ _ hrow hz
      have hr : (fuseNodesW segs e0 addr ent e b (projW x) (projW y)).1 = t.1.drop 2 := by
        rw [fuseNodesW_fst, htd, rotKKt_fst, rotKKt_fst, rotKKt_fst]
      show Inv (lam (fuseNodesW segs e0 addr ent e b (projW x) (projW y)).1)
        ((fuseNodesW segs e0 addr ent e b (projW x) (projW y)).1,
          capNodeKt NT Dd p e0 addr (e, !b) (t.1.drop 2) t.2)
      rw [show ((fuseNodesW segs e0 addr ent e b (projW x) (projW y)).1,
          capNodeKt NT Dd p e0 addr (e, !b) (t.1.drop 2) t.2) =
          (t.1.drop 2, capNodeKt NT Dd p e0 addr (e, !b) (t.1.drop 2) t.2) by rw [hr]]
      exact hc
    · have hne1 : n.1 ≠ x.1 := row_ne_of_nodup hnd' hex (List.mem_cons_of_mem _ hn)
      have hne2 : n.1 ≠ y.1 := row_ne_of_nodup (List.nodup_append.mp hnd').2.1 hey' hn
      have hn' := h n (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))
      rw [hs] at hn'
      simpa [hne1, hne2] using hn'

include hrot hten hcap in
/-- **The elimination keeps an invariant of the tracked nodes kept by the rotations, the tensor products and the
caps**: read at the lifts of the elimination of the oracle projection, every node after `k` steps at the lift one,
the ports of the nodes distinct. -/
theorem inv_eliminateC : ∀ (k : ℕ) (Z : List (List (ℕ × Bool) × NodeC R₀)), (Z.flatMap Prod.fst).Nodup →
    (∀ n ∈ Z, Inv (elimLift T X ws segs e0 addr ent k (Z.map projW) n.1) (projK n)) →
    ∀ n ∈ eliminateC NT Dd p segs ent e0 addr k Z, Inv 1 (projK n)
  | 0, _, _, h => h
  | k + 1, Z, hnd, h => by
      have hstep := inv_elimStepC Inv hrot hten hcap
        (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent (Z.map projW))) Z hnd h
      have e1 : (elimStepC NT Dd p segs ent e0 addr Z).map projW = elimStepW segs e0 addr ent (Z.map projW) :=
        (elimStepC_proj NT Dd p segs ent e0 addr Z).1
      have hnd' : ((elimStepC NT Dd p segs ent e0 addr Z).flatMap Prod.fst).Nodup := by
        rw [← flatMap_fst_mapSnd Prod.fst]
        show (((elimStepC NT Dd p segs ent e0 addr Z).map projW).flatMap Prod.fst).Nodup
        rw [e1]
        refine portsNodup_elimStepW _ ?_
        show ((Z.map (mapSnd Prod.fst)).flatMap Prod.fst).Nodup
        rw [flatMap_fst_mapSnd]
        exact hnd
      exact inv_eliminateC k _ hnd' fun n hn => by rw [e1]; exact hstep n hn

end Generic

end ElimLifts


/-! ## The leaves of the vertices at their offsets -/

section Offsets

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)

/-- **The leaves of a tracked node at its offsets are those of its vertices** at the right lift `ρ`: every vertex `u`
of the node at the offset `o` has its variables among those of the node, and the leaves of the node there at the
twists of the occurrences at `ρ` are the leaves of the expression `vexpr u` of the vertex at the twists at its right
lift `ρv u`. -/
def OffInv (vexpr : ℕ → CExpr R₀.signature) (ρv : ℕ → H) (ρ : H) (z : List (ℕ × Bool) × NodeKt R₀) : Prop :=
  ∀ t ∈ z.2.2.2.2.2, t.2 + (CExpr.varKinds (vexpr t.1)).length ≤ (CExpr.varKinds z.2.1).length ∧
    ∀ j < (CExpr.varKinds (vexpr t.1)).length,
      leafTwAt T X ws z.2.1 ρ (t.2 + j) = leafTwAt T X ws (vexpr t.1) (ρv t.1) j

variable {T X ws addr} {vexpr : ℕ → CExpr R₀.signature} {ρv : ℕ → H}

/-- A rotation keeps the leaves at the offsets, read at the right lift before it. -/
theorem offInv_rot {e0 : ℕ} (q : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R₀) (ρ : H)
    (h : OffInv T X ws vexpr ρv (leftLift T.σ (portWordLetters X ws addr q) ρ) (q :: row, x)) :
    OffInv T X ws vexpr ρv ρ (row ++ [q], rotNodeKt e0 addr q row x) := by
  intro t ht
  obtain ⟨h1, h2⟩ := h t ht
  refine ⟨by rw [show (row ++ [q], rotNodeKt e0 addr q row x).2.1 = rotNode e0 addr q row x.1 from rfl,
    varKinds_rotNode]; exact h1, fun j hj => ?_⟩
  rw [show (row ++ [q], rotNodeKt e0 addr q row x).2.1 = rotNode e0 addr q row x.1 from rfl, leafTwAt_rotNode]
  exact h2 j hj

/-- A tensor product keeps the leaves at the offsets: its first factor read at the left lift of the row of the
second, the second, whose expression outputs its row, at the right lift, its offsets shifted. -/
theorem offInv_tensor {x y : List (ℕ × Bool) × NodeKt R₀} {ρ : H}
    (hout : outLettersC X ws y.2.1 = rowWordLetters X ws addr y.1)
    (hx : OffInv T X ws vexpr ρv (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) x)
    (hy : OffInv T X ws vexpr ρv ρ y) :
    OffInv T X ws vexpr ρv ρ (x.1 ++ y.1, tensorKt x.2 y.2) := by
  set n := (CExpr.varKinds x.2.1).length with hn
  have hL : ∀ j < n, leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ j =
      leafTwAt T X ws x.2.1 (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) j := by
    intro j hj
    simp only [leafTwAt, CExpr.occLifts]
    rw [List.getD_append _ _ _ _ (by rw [CExpr.length_occLifts]; omega), ← hout]
    rfl
  have hR : ∀ j, leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ (j + n) = leafTwAt T X ws y.2.1 ρ j := by
    intro j
    have hlf := CExpr.length_occLifts (outPC T X ws) ((outPC T X ws y.2.1)⁻¹ * ρ) x.2.1
    simp only [leafTwAt, CExpr.occLifts]
    rw [hn, ← hlf, Nat.add_comm, getD_append_length_add]
  have hvk : (CExpr.varKinds (CExpr.tensor x.2.1 y.2.1)).length = n + (CExpr.varKinds y.2.1).length := by
    simp [CExpr.varKinds, hn]
  intro t ht
  simp only [tensorKt, List.mem_append, List.mem_map] at ht
  show t.2 + _ ≤ (CExpr.varKinds (CExpr.tensor x.2.1 y.2.1)).length ∧
    ∀ j < _, leafTwAt T X ws (CExpr.tensor x.2.1 y.2.1) ρ (t.2 + j) = _
  rw [hvk]
  rcases ht with ht | ⟨s, hs, rfl⟩
  · obtain ⟨h1, h2⟩ := hx t ht
    refine ⟨by omega, fun j hj => ?_⟩
    rw [hL _ (by omega)]
    exact h2 j hj
  · obtain ⟨h1, h2⟩ := hy s hs
    refine ⟨by dsimp only; omega, fun j hj => ?_⟩
    dsimp only at hj ⊢
    rw [show s.2 + n + j = (s.2 + j) + n by omega, hR]
    exact h2 j hj

/-- A cap keeps the leaves at the offsets. -/
theorem offInv_cap {e0 : ℕ} (NT : NodeTables R₀.signature) (Dd : ReplayDeco) (p : MacroState) (p' : ℕ × Bool)
    {z : List (ℕ × Bool) × NodeKt R₀} {ρ : H} (h : OffInv T X ws vexpr ρv ρ z) :
    OffInv T X ws vexpr ρv ρ (z.1.drop 2, capNodeKt NT Dd p e0 addr p' (z.1.drop 2) z.2) := by
  intro t ht
  obtain ⟨h1, h2⟩ := h t ht
  refine ⟨by rw [show (z.1.drop 2, capNodeKt NT Dd p e0 addr p' (z.1.drop 2) z.2).2.1 =
    capNode e0 addr p' (z.1.drop 2) z.2.1 from rfl, varKinds_capNode]; exact h1, fun j hj => ?_⟩
  rw [show (z.1.drop 2, capNodeKt NT Dd p e0 addr p' (z.1.drop 2) z.2).2.1 =
    capNode e0 addr p' (z.1.drop 2) z.2.1 from rfl, leafTwAt_capNode]
  exact h2 j hj

/-- **The tensor product of the nodes at the end keeps the leaves at the offsets** at the right lift one, every row
empty, the nodes keeping the lifts of the ports. -/
theorem offInv_close {e0 : ℕ} (empty : ws.word e0 = []) {Λ₀ : ℕ × Bool → H} :
    ∀ nodes : List (List (ℕ × Bool) × NodeKt R₀),
      (∀ s ∈ nodes, s.1 = [] ∧ KtInv T X ws addr Λ₀ 1 s ∧ OffInv T X ws vexpr ρv 1 s) →
      OffInv T X ws vexpr ρv 1 ([], closeNodesKt e0 nodes)
  | [], _ => fun t ht => absurd ht List.not_mem_nil
  | x :: rest, h => by
      obtain ⟨hx1, -, hx⟩ := h x List.mem_cons_self
      have hrest := fun s (hs : s ∈ rest) => h s (List.mem_cons_of_mem _ hs)
      have hk := ktInv_close (T := T) (X := X) (ws := ws) (addr := addr) empty rest
        fun s hs => ⟨(hrest s hs).1, (hrest s hs).2.1⟩
      have hr := offInv_close empty rest hrest
      have hx' : OffInv T X ws vexpr ρv (leftLift T.σ (rowWordLetters X ws addr ([] : List (ℕ × Bool))) 1) x := by
        simpa [rowWordLetters, rowWord] using hx
      have ht := offInv_tensor (x := x) (y := ([], closeNodesKt e0 rest)) hk.ok.2 hx' hr
      rw [hx1] at ht
      exact ht

end Offsets

end CutGraph

end SymPlGH.Record.Direct

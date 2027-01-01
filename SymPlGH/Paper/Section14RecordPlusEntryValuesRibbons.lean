module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesChain
public import SymPlGH.Paper.Section14RecordPlusRunsChainEndsFuel

/-!
# The values along the pieces of a ribbon (Section 14.10, Lemma 14.47; Lemma 14.37)

The values along the pieces of a ribbon (`piecesVals`) carry every relation that composes: if each piece joins its
two ends with its value and each joint joins the last end of a piece to the first end of the next with the value of
its step, then the value at either end of the piece `k` joins the first end of the first piece to that end
(`piecesVals_spec`). The values of the ribbons do not depend on the fuel (`ribbonValF_fuel`), so the value of a ribbon
is the product along its pieces of the values of the ribbons of the parents (`ribbonVal_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

section Generic

variable {M : Type} [Group M] (step : ℕ → OccBlock → OccBlock → M) (X : ℕ) (pv : Piece → M)
  (ends : Piece → OccBlock × OccBlock) (J : OccBlock → OccBlock → M → Prop)
  (htrans : ∀ a b c v w, J a b v → J b c w → J a c (w * v))

theorem length_piecesVals : ∀ (acc : M) (prev : Option OccBlock) (ps : List Piece),
    (piecesVals step X pv ends acc prev ps).length = ps.length
  | _, _, [] => rfl
  | acc, prev, p :: ps => by simp [piecesVals, length_piecesVals _ _ ps]

/-- The value at the first end of a piece: the value before it, after the step from the last end before it. -/
def jointAcc (acc : M) (prev : Option OccBlock) (x : OccBlock) : M :=
  match prev with
  | none => acc
  | some B => step X B x * acc

theorem piecesVals_cons (acc : M) (prev : Option OccBlock) (p : Piece) (ps : List Piece) :
    piecesVals step X pv ends acc prev (p :: ps) =
      (jointAcc step X acc prev (ends p).1, pv p * jointAcc step X acc prev (ends p).1) ::
        piecesVals step X pv ends (pv p * jointAcc step X acc prev (ends p).1) (some (ends p).2) ps := by
  cases prev <;> rfl

include htrans in
/-- **The values along the pieces of a ribbon carry a composing relation** from the first end. -/
theorem piecesVals_spec_aux (s : OccBlock) :
    ∀ (ps : List Piece), (∀ p ∈ ps, J (ends p).1 (ends p).2 (pv p)) →
      List.IsChain (fun p p' => J (ends p).2 (ends p').1 (step X (ends p).2 (ends p').1)) ps →
      ∀ (acc : M) (prev : Option OccBlock),
        (∀ p, ps.head? = some p → J s (ends p).1 (jointAcc step X acc prev (ends p).1)) →
        ∀ k < ps.length, J s (ends (ps.getD k ⟨.root ⟨0, 0, 0, false⟩, false⟩)).1
            ((piecesVals step X pv ends acc prev ps).getD k (1, 1)).1 ∧
          J s (ends (ps.getD k ⟨.root ⟨0, 0, 0, false⟩, false⟩)).2
            ((piecesVals step X pv ends acc prev ps).getD k (1, 1)).2
  | [], _, _, _, _, _, k, hk => by simp at hk
  | p :: ps, hpv, hch, acc, prev, hst, k, hk => by
      have hfirst := hst p rfl
      have hsecond := htrans _ _ _ _ _ hfirst (hpv p List.mem_cons_self)
      rw [piecesVals_cons]
      cases k with
      | zero =>
          simp only [List.getD_cons_zero]
          exact ⟨hfirst, hsecond⟩
      | succ k =>
          simp only [List.getD_cons_succ]
          refine piecesVals_spec_aux s ps (fun q hq => hpv q (List.mem_cons_of_mem _ hq)) hch.tail _ _ ?_ k
            (by simp at hk; omega)
          intro p' hp'
          cases ps with
          | nil => simp at hp'
          | cons q qs =>
              simp only [List.head?_cons, Option.some.injEq] at hp'
              subst hp'
              exact htrans _ _ _ _ _ hsecond (List.isChain_cons_cons.mp hch).1

include htrans in
/-- **The values along the pieces of a ribbon** from the first end of the first piece. -/
theorem piecesVals_spec (ps : List Piece) (hpv : ∀ p ∈ ps, J (ends p).1 (ends p).2 (pv p))
    (hch : List.IsChain (fun p p' => J (ends p).2 (ends p').1 (step X (ends p).2 (ends p').1)) ps)
    (href : ∀ p, ps.head? = some p → J (ends p).1 (ends p).1 1) :
    ∀ k < ps.length,
      J (ends (ps.getD 0 ⟨.root ⟨0, 0, 0, false⟩, false⟩)).1 (ends (ps.getD k ⟨.root ⟨0, 0, 0, false⟩, false⟩)).1
          ((piecesVals step X pv ends 1 none ps).getD k (1, 1)).1 ∧
        J (ends (ps.getD 0 ⟨.root ⟨0, 0, 0, false⟩, false⟩)).1 (ends (ps.getD k ⟨.root ⟨0, 0, 0, false⟩, false⟩)).2
          ((piecesVals step X pv ends 1 none ps).getD k (1, 1)).2 := by
  cases ps with
  | nil => intro k hk; simp at hk
  | cons p ps =>
      exact piecesVals_spec_aux step X pv ends J htrans _ (p :: ps) hpv hch 1 none
        (fun q hq => by
          simp only [List.head?_cons, Option.some.injEq] at hq
          rw [← hq]
          exact href p rfl)

/-- **The values along the pieces depend only on the values of the pieces of the list.** -/
theorem piecesVals_congr {pv pv' : Piece → M} :
    ∀ (ps : List Piece), (∀ p ∈ ps, pv p = pv' p) → ∀ (acc : M) (prev : Option OccBlock),
      piecesVals step X pv ends acc prev ps = piecesVals step X pv' ends acc prev ps
  | [], _, _, _ => rfl
  | p :: ps, h, acc, prev => by
      simp only [piecesVals]
      rw [h p List.mem_cons_self, piecesVals_congr ps (fun q hq => h q (List.mem_cons_of_mem _ hq))]

end Generic

section Fuel

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {M : Type} [Group M]
  (step : ℕ → OccBlock → OccBlock → M) (r : Record)

/-- The parents of the slot pieces of a ribbon are later flattened nodes. -/
theorem slot_of_mem_pieces {X : ℕ} {p : Piece}
    (hp : p ∈ ((Record.chainOfF Cat K r X).map Prod.fst).getD []) {i c : ℕ} (hs : p.src = .slot i c) :
    X < i ∧ i < Cat.n0 r.program ∧ (Record.chainOfF Cat K r i).isSome ∧
      (Record.slotOf Cat K r i c).map Prod.fst = some X := by
  cases hC : Record.chainOfF Cat K r X with
  | none => rw [hC] at hp; simp at hp
  | some C =>
      rw [hC] at hp
      simp only [Option.map_some, Option.getD_some] at hp
      have hm : p.src ∈ C.1.map Piece.src := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [(chainOfF_srcs Cat K r hC).mem_iff, hs] at hm
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hm
      rcases hm with ⟨B, -, hB⟩ | ⟨ic, ⟨hic, hsome⟩, hic'⟩
      · cases hB
      · cases hic'
        obtain ⟨h1, h2, h3⟩ := mem_flatSlots Cat K r hic
        exact ⟨h1, h2, hsome, h3⟩

/-- **The values of the ribbons do not depend on the fuel.** -/
theorem ribbonValF_fuel : ∀ (k X u v : ℕ), Cat.n0 r.program - X ≤ k → Cat.n0 r.program ≤ X + u →
    Cat.n0 r.program ≤ X + v → 0 < u → 0 < v → Record.ribbonValF Cat K step r u X = Record.ribbonValF Cat K step r v X
  | k, X, u + 1, v + 1, hk, hu, hv, _, _ => by
      simp only [Record.ribbonValF, piecesTotal]
      congr 3
      apply piecesVals_congr
      intro p hp
      cases hsrc : p.src with
      | root B => simp only [hsrc]
      | slot i c =>
          obtain ⟨h1, h2, -⟩ := slot_of_mem_pieces Cat K r hp hsrc
          cases k with
          | zero => omega
          | succ k =>
              simp only [hsrc]
              rw [ribbonValF_fuel k i u v (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- **The value of a ribbon is the product along its pieces of the values of the ribbons of the parents.** -/
theorem ribbonVal_eq (X : ℕ) : Record.ribbonVal Cat K step r X =
    piecesTotal step X (Record.pieceVal Cat K step r) (Record.pieceEndsD Cat K r X)
      ((Record.chainOfF Cat K r X).map Prod.fst |>.getD []) := by
  simp only [Record.ribbonVal, Record.ribbonValF, piecesTotal]
  congr 3
  apply piecesVals_congr
  intro p hp
  unfold Record.pieceVal
  cases hsrc : p.src with
  | root B => rfl
  | slot i c =>
      obtain ⟨h1, h2, -⟩ := slot_of_mem_pieces Cat K r hp hsrc
      simp only [Record.ribbonVal]
      rw [ribbonValF_fuel Cat K step r (Cat.n0 r.program) i (Cat.n0 r.program) (Cat.n0 r.program + 1) (by omega)
        (by omega) (by omega) (by omega) (by omega)]

end Fuel

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSplice

@[expose] public section

attribute [local simp] Function.swap

/-!
# The descending pass does not depend on its fuel (Lemma 14.40, (R3))

`chainF` at a flattened node `X` is the same for every fuel that reaches the top of the flattened program
(`chainF_fuel`); so `chainOfF` satisfies the recurrence of one step (`chainOfF_eq`), and the pieces of the chain of
`X` are, up to their direction, the direct roots of `X` and the slots of `X` in parents with a chain
(`chainOfF_srcs`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

theorem mem_flatSlots {X : ℕ} {ic : ℕ × ℕ} (h : ic ∈ Record.flatSlots Cat K r X) :
    X < ic.1 ∧ ic.1 < Cat.n0 r.program ∧ (Record.slotOf Cat K r ic.1 ic.2).map Prod.fst = some X := by
  simp only [Record.flatSlots, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    decide_eq_true_eq] at h
  obtain ⟨i, ⟨hi, hXi⟩, c, ⟨-, hc⟩, rfl⟩ := h
  exact ⟨hXi, hi, hc⟩

/-- The slot pieces of `X` at a fuel. -/
def Record.slotChains (fuel X : ℕ) : List Chain :=
  (Record.flatSlots Cat K r X).filterMap fun ic =>
    (Record.chainF Cat K r fuel ic.1).bind fun Ci => (Record.slotOf Cat K r ic.1 ic.2).map fun s =>
      ([⟨.slot ic.1 ic.2, false⟩],
        subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1,
        subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2)

/-- The root pieces of `X`. -/
def Record.rootChains (X : ℕ) : List Chain :=
  (Record.directRoots Cat K r X).map fun B => ([⟨.root B, false⟩], B, B)

theorem chainF_succ (fuel X : ℕ) : Record.chainF Cat K r (fuel + 1) X =
    match spliceChains (Record.occAdj Cat K r X)
        (Record.rootChains Cat K r X ++ Record.slotChains Cat K r fuel X).length
        (Record.rootChains Cat K r X ++ Record.slotChains Cat K r fuel X) with
    | [C] => some C
    | _ => none := rfl

/-- **The descending pass does not depend on its fuel.** -/
theorem chainF_fuel : ∀ (k X u v : ℕ), Cat.n0 r.program - X ≤ k → Cat.n0 r.program ≤ X + u →
    Cat.n0 r.program ≤ X + v → 0 < u → 0 < v → Record.chainF Cat K r u X = Record.chainF Cat K r v X
  | k, X, u + 1, v + 1, hk, hu, hv, _, _ => by
      rw [chainF_succ, chainF_succ]
      have hs : Record.slotChains Cat K r u X = Record.slotChains Cat K r v X := by
        unfold Record.slotChains
        apply List.filterMap_congr rfl
        intro ic hic
        obtain ⟨h1, h2, -⟩ := mem_flatSlots Cat K r hic
        cases k with
        | zero => omega
        | succ k =>
            rw [chainF_fuel k ic.1 u v (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [hs]

/-- **The recurrence of the chains.** -/
theorem chainOfF_eq (X : ℕ) : Record.chainOfF Cat K r X =
    match spliceChains (Record.occAdj Cat K r X)
        (Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X).length
        (Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X) with
    | [C] => some C
    | _ => none := rfl

theorem slotChains_eq (X : ℕ) :
    Record.slotChains Cat K r (Cat.n0 r.program) X =
      (Record.flatSlots Cat K r X).filterMap fun ic =>
        (Record.chainOfF Cat K r ic.1).bind fun Ci => (Record.slotOf Cat K r ic.1 ic.2).map fun s =>
          ([⟨.slot ic.1 ic.2, false⟩],
            subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1,
            subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2) := by
  unfold Record.slotChains Record.chainOfF
  apply List.filterMap_congr rfl
  intro ic hic
  obtain ⟨h1, h2, -⟩ := mem_flatSlots Cat K r hic
  rw [chainF_fuel Cat K r _ ic.1 (Cat.n0 r.program) (Cat.n0 r.program + 1) le_rfl (by omega) (by omega)
    (by omega) (by omega)]

/-- **The pieces of a chain**: up to their direction, the direct roots of `X` and the slots of `X` in the parents
that have a chain. -/
theorem chainOfF_srcs {X : ℕ} {C : Chain} (h : Record.chainOfF Cat K r X = some C) :
    (C.1.map Piece.src).Perm ((Record.directRoots Cat K r X).map PieceSrc.root ++
      ((Record.flatSlots Cat K r X).filter fun ic => (Record.chainOfF Cat K r ic.1).isSome).map
        fun ic => PieceSrc.slot ic.1 ic.2) := by
  rw [chainOfF_eq] at h
  split at h
  · rename_i C' hC
    cases h
    have hp := spliceChains_srcs (adj := Record.occAdj Cat K r X)
      (Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X).length
      (Record.rootChains Cat K r X ++ Record.slotChains Cat K r (Cat.n0 r.program) X)
    rw [hC] at hp
    simp only [chainSrcs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
    refine hp.trans (List.Perm.of_eq ?_)
    rw [List.flatMap_append, slotChains_eq]
    congr 1
    · simp only [Record.rootChains, List.flatMap_map, List.map_cons, List.map_nil]
      induction Record.directRoots Cat K r X with
      | nil => rfl
      | cons B l ih => simp [ih]
    · have key : ∀ L : List (ℕ × ℕ), (∀ ic ∈ L, (Record.slotOf Cat K r ic.1 ic.2).isSome) →
          (L.filterMap fun ic =>
            (Record.chainOfF Cat K r ic.1).bind fun Ci => (Record.slotOf Cat K r ic.1 ic.2).map fun s =>
              (([⟨.slot ic.1 ic.2, false⟩] : List Piece),
                subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1,
                subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2)).flatMap
            (fun C : Chain => C.1.map Piece.src) =
          (L.filter fun ic => (Record.chainOfF Cat K r ic.1).isSome).map fun ic => PieceSrc.slot ic.1 ic.2 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons ic L ih =>
            have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
            obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hL ic (List.mem_cons_self ..))
            cases hc : Record.chainOfF Cat K r ic.1 with
            | none => simp [List.filterMap_cons, hc, ih']
            | some Ci => simp [List.filterMap_cons, hc, hs, ih']
      apply key
      intro ic hic
      obtain ⟨-, -, h3⟩ := mem_flatSlots Cat K r hic
      cases hs : Record.slotOf Cat K r ic.1 ic.2 with
      | none => rw [hs] at h3; cases h3
      | some _ => rfl
  · cases h

end SymPlGH.Paper.Section14Record

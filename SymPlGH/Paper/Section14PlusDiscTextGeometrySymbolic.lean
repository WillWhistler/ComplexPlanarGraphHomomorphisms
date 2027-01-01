module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryTrace
public import SymPlGH.Paper.Section14PlusDiscFamilyPlace

/-!
# The trace of the insertion of a cup, on symbolic discs (Lemma 14.36)

The trace of the insertion of a cup (`Disc.insTrace`) reads of the disc only its shape and the lengths of the fronts and
strings it meets; on a symbolic disc (strings of nodes of the program, `SDisc`) these lengths are the lengths of the
spelled strings (`sFrontLen`, `sWLen`). So the trace is computed on the symbolic disc (`sInsTrace`, `sCupTraces`), and
it is the trace on the disc it spells (`insTrace_rel`, `cupTraces_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

mutual
/-- **The trace of the insertion of a cup in a symbolic disc**, with the lengths of the spelled strings. -/
def sInsTrace : SDisc P → ℕ → List Step × ℕ
  | .local p lam b, n =>
      if n = 0 then ([], 0)
      else if sFrontLen Cat ws (.local p lam b) ≤ n then ([], 1)
      else match lam with
        | none => sBodyInsTrace b n
        | some _ => (Step.compR :: (sBodyInsTrace b n).1, (sBodyInsTrace b n).2)
  | .wrap p Y chi d, n =>
      if n = 0 then ([], 0)
      else if sFrontLen Cat ws (.wrap p Y chi d) ≤ n then ([], 1)
      else (wrapStepsT ++ (sInsTrace d (n - sWLen Cat ws Y)).1, (sInsTrace d (n - sWLen Cat ws Y)).2)
  | .bend Y, n =>
      if n = 0 then ([], 0)
      else if sFrontLen Cat ws (.bend Y) ≤ n then ([], 1)
      else ([], 2)
  | .pairing d L Y R pp, n =>
      if n = 0 then ([], 0)
      else if sFrontLen Cat ws (.pairing d L Y R pp) ≤ n then ([], 1)
      else if n ≤ sWLen Cat ws L then (Step.compL :: (sInsTrace d n).1, (sInsTrace d n).2)
      else (Step.compL :: (sInsTrace d (n + 2 * sWLen Cat ws Y)).1, (sInsTrace d (n + 2 * sWLen Cat ws Y)).2)
  | .bendFront p d Y, n =>
      if n = 0 then ([], 0)
      else if sFrontLen Cat ws (.bendFront p d Y) ≤ n then ([], 1)
      else (Step.compR :: Step.tens_l :: (sInsTrace d n).1, (sInsTrace d n).2)

/-- The trace of the insertion of a cup in a symbolic construction (C1). -/
def sBodyInsTrace : SBody P → ℕ → List Step × ℕ
  | .nil, _ => ([], 4)
  | .disc d r, n =>
      if n ≤ sFrontLen Cat ws d then (Step.tens_l :: (sInsTrace d n).1, (sInsTrace d n).2)
      else (Step.tens_r :: (sBodyInsTrace r (n - sFrontLen Cat ws d)).1, (sBodyInsTrace r (n - sFrontLen Cat ws d)).2)
  | .leg w r, n =>
      if n < sWLen Cat ws w ∨ (n = sWLen Cat ws w ∧ r.headLeg) then ([], 3)
      else (Step.tens_r :: (sBodyInsTrace r (n - sWLen Cat ws w)).1, (sBodyInsTrace r (n - sWLen Cat ws w)).2)
end

variable {Cat ws}

theorem sdisc_headLeg_rel : ∀ (b : SBody P) (b' : Body Letter (Section14Composite.Piece P)), BRel Cat ws b b' → b.headLeg = b'.headLeg
  | .nil, .nil, _ => rfl
  | .disc _ _, .disc _ _, _ => rfl
  | .leg _ _, .leg _ _, _ => rfl
  | .nil, .disc _ _, h => h.elim
  | .nil, .leg _ _, h => h.elim
  | .disc _ _, .nil, h => h.elim
  | .disc _ _, .leg _ _, h => h.elim
  | .leg _ _, .nil, h => h.elim
  | .leg _ _, .disc _ _, h => h.elim

mutual
/-- **The trace on a symbolic disc is the trace on the disc it spells.** -/
theorem insTrace_rel : ∀ (d : SDisc P) (d' : Disc Letter (Section14Composite.Piece P)), DRel Cat ws d d' → ∀ n,
    Disc.insTrace (plusKinds Cat ws) d' n = sInsTrace Cat ws d n
  | .local p lam b, .local p' lam' b', h, n => by
      have hb : BRel Cat ws b b' := by
        cases lam <;> cases lam' <;> first | exact h.2 | exact h.2.2 | exact h.elim
      show (if n = 0 then _ else if _ then _ else _) = (if n = 0 then _ else if _ then _ else _)
      rw [sFrontLen_rel _ _ h]
      split_ifs
      · rfl
      · rfl
      · cases lam <;> cases lam'
        · exact sBodyInsTrace_rel b b' hb n
        · exact h.elim
        · exact h.elim
        · simp only [sBodyInsTrace_rel b b' hb n]
  | .wrap p Y chi d, .wrap p' Y' chi' d', h, n => by
      show (if n = 0 then _ else if _ then _ else _) = (if n = 0 then _ else if _ then _ else _)
      rw [sFrontLen_rel _ _ h]
      split_ifs
      · rfl
      · rfl
      · rw [sWLen, h.2.1, insTrace_rel d d' h.2.2.2]
  | .bend Y, .bend Y', h, n => by
      show (if n = 0 then _ else if _ then _ else _) = (if n = 0 then _ else if _ then _ else _)
      rw [sFrontLen_rel _ _ h]
  | .pairing d L Y R pp, .pairing d' L' Y' R' pp', h, n => by
      show (if n = 0 then _ else if _ then _ else if _ then _ else _) = (if n = 0 then _ else if _ then _ else if _ then _ else _)
      rw [sFrontLen_rel _ _ h, sWLen, sWLen, h.2.1, h.2.2.1]
      split_ifs
      · rfl
      · rfl
      · rw [insTrace_rel d d' h.1]
      · rw [insTrace_rel d d' h.1]
  | .bendFront p d Y, .bendFront p' d' Y', h, n => by
      show (if n = 0 then _ else if _ then _ else _) = (if n = 0 then _ else if _ then _ else _)
      rw [sFrontLen_rel _ _ h]
      split_ifs
      · rfl
      · rfl
      · rw [insTrace_rel d d' h.2.1]
  | .local _ _ _, .wrap _ _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bend _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .pairing _ _ _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bendFront _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .local _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .bend _, h, _ => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h, _ => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h, _ => h.elim
  | .bend _, .local _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .bend _, .wrap _ _ _ _, h, _ => h.elim
  | .bend _, .pairing _ _ _ _ _, h, _ => h.elim
  | .bend _, .bendFront _ _ _, h, _ => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h, _ => h.elim
  | .pairing _ _ _ _ _, .bend _, h, _ => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h, _ => h.elim
  | .bendFront _ _ _, .local _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .bendFront _ _ _, .wrap _ _ _ _, h, _ => h.elim
  | .bendFront _ _ _, .bend _, h, _ => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h, _ => h.elim

/-- The construction (C1) version of `insTrace_rel`. -/
theorem sBodyInsTrace_rel : ∀ (b : SBody P) (b' : Body Letter (Section14Composite.Piece P)), BRel Cat ws b b' → ∀ n,
    Body.insTrace (plusKinds Cat ws) b' n = sBodyInsTrace Cat ws b n
  | .nil, .nil, _, n => rfl
  | .disc d r, .disc d' r', h, n => by
      show (if _ then _ else _) = (if _ then _ else _)
      rw [sFrontLen_rel _ _ h.1]
      split_ifs
      · rw [insTrace_rel d d' h.1]
      · rw [sBodyInsTrace_rel r r' h.2]
  | .leg w r, .leg w' r', h, n => by
      show (if _ then _ else _) = (if _ then _ else _)
      rw [sWLen, h.1, sdisc_headLeg_rel r r' h.2]
      split_ifs
      · rfl
      · rw [sBodyInsTrace_rel r r' h.2]
  | .nil, .disc _ _, h, _ => h.elim
  | .nil, .leg _ _, h, _ => h.elim
  | .disc _ _, .nil, h, _ => h.elim
  | .disc _ _, .leg _ _, h, _ => h.elim
  | .leg _ _, .nil, h, _ => h.elim
  | .leg _ _, .disc _ _, h, _ => h.elim
end

variable (Cat ws) in
/-- **The traces of the insertions of the cups of the blocks** in a symbolic disc (`sInsertCups`). -/
def sCupTraces : SDisc P → ℕ → List (List SItem) → List (List Step × ℕ)
  | _, _, [] => []
  | d, n, X :: Xs => sInsTrace Cat ws d n :: sCupTraces (sInsertCup Cat ws d n X) (n + sWLen Cat ws X) Xs

/-- **The traces on a symbolic disc are the traces on the disc it spells.** -/
theorem cupTraces_rel : ∀ (Xs : List (List SItem)) (d : SDisc P) (d' : Disc Letter (Section14Composite.Piece P)), DRel Cat ws d d' →
    ∀ n, cupTraces (plusKinds Cat ws) d' n (Xs.map (spellW Cat ws)) = sCupTraces Cat ws d n Xs
  | [], _, _, _, _ => rfl
  | X :: Xs, d, d', h, n => by
      rw [List.map_cons, cupTraces, sCupTraces, insTrace_rel d d' h n, sWLen,
        cupTraces_rel Xs _ _ (sInsertCup_rel d d' h n X) _]

end SymPlGH.Paper.Section14Record

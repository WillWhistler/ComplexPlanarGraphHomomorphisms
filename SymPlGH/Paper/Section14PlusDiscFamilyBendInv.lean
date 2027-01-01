module

public import SymPlGH.Paper.Section14PlusDiscLetterMapApartRoot

/-!
# Disjoint letter entries of a bend

A filter discarding identities keeps at most one cup leaf for each port.
The three new entries and the child therefore cover disjoint leaf intervals.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- A filter discarding identity leaves of the nested cups cannot output more values than ports. -/
theorem filterMap_cupPorts_le (f : ℕ × CExpr P.R.signature → Option ℕ)
    (hid : ∀ o p, f (o, .identity p) = none) :
    ∀ (ps : List (ℕ × Bool)) (o : ℕ),
      ((leavesFrom (Cat.cupPorts ws ps) o).filterMap f).length ≤ ps.length
  | [], o => by simp [PlusCatalogue.cupPorts, leavesFrom, hid]
  | [p], o => by
    have h := filterMap_leaves_le (CExpr.cup (S := P.R.signature) p) o f
    exact h
  | p :: q :: qs, o => by
    have h := filterMap_cupPorts_le f hid (q :: qs) (o + 1 + 1)
    simp only [List.length_cons] at h
    simp only [PlusCatalogue.cupPorts, leavesFrom, leafCount, List.filterMap_append, List.length_append,
      List.filterMap_cons, hid, List.filterMap_nil, List.length_nil, List.length_cons]
    cases hcup : f (o, .cup p) <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem bendInv_cupLength (ps : List (ℕ × Bool))
    (f : ℕ × CExpr P.R.signature → Option ℕ) (hid : ∀ o p, f (o, .identity p) = none) :
    3 * ((leavesFrom (Cat.cupPorts ws ps) 0).filterMap f).length - 2 ≤
      leafCount (Cat.cupPorts ws ps) := by
  have h := filterMap_cupPorts_le Cat ws f hid ps 0
  cases ps with
  | nil => simp only [List.length_nil] at h; omega
  | cons p ps =>
    rw [cupGroup_count]
    simp only [List.length_cons] at h
    omega

private theorem bendInv_entries {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    {o c l r n : ℕ} {cs ls rs : List ℕ} {es : List LetterEntry}
    (hc : 3 * cs.length - 2 ≤ c) (hl : ls.length ≤ l) (hr : rs.length ≤ r)
    (he : InvL extCov es (o + (c + l) + r) n) :
    let E := partL [.compL, .tens_l] o (.cups cs) ::
      partL [.compL, .tens_r] (o + c) (.idents ls 0 none) ::
      partL [.compR, .tens_l] (o + (c + l)) (.idents rs 0 none) ::
      prefL [.compR, .tens_r, .tens_l] es
    Inv3 extCov (E, prefL [.tens_l] E, []) o (c + l + (r + n)) := by
  intro E
  have h : InvL extCov E o (c + l + (r + n)) := by
    have hR := InvL.cons (e := partL [.compR, .tens_l] (o + (c + l)) (.idents rs 0 none))
      (lo₁ := o + (c + l)) (n₁ := r)
      (fun z hz => by have := covers_idents hz; omega)
      (he.prefL [.compR, .tens_r, .tens_l]) (Or.inl le_rfl)
      (lo := o + (c + l)) (len := r + n) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
    have hL := InvL.cons (e := partL [.compL, .tens_r] (o + c) (.idents ls 0 none))
      (lo₁ := o + c) (n₁ := l)
      (fun z hz => by have := covers_idents hz; omega)
      hR (Or.inl (by omega)) (lo := o + c) (len := l + (r+n))
      ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
    refine InvL.cons (lo₁ := o) (n₁ := c) ?_ hL (Or.inl le_rfl) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
    intro z hz
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (show (cupGroupIndex cs o z).isSome from hz)
    have := cupGroupIndex_bounds hj
    omega
  exact ⟨h, h.prefL _, InvL.nil _ _⟩

variable (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- The bend clause in the induction on the root entries. -/
theorem letterEs'_apart_bend (ext : ExtLetterEs) (i o a k : ℕ) (hi : i < r.exprs.length)
    (heq : r.exprs[i] = .bend a k) (hs : (r.plusAt Cat (rleg) K i).isSome)
    (ih : ∀ o', Inv3 extCov (Record.letterEs' Cat K r leg cands ext a o') o' (leafCount (Record.xAt Cat K r a))) :
    Inv3 extCov (Record.letterEs' Cat K r leg cands ext i o) o (leafCount (Record.xAt Cat K r i)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  have hxc := xAt_of_plusAt Cat K r hc
  have hpe := (plusAt_eq Cat (rleg) K r i hi).symm
  rw [hc, heq] at hpe
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hpe
  obtain ⟨x, hx, la, _, cc, _, hxy⟩ := hpe
  have ha : a < i := by by_contra h; rw [ite_eq_right h] at hx; cases hx
  rw [ite_eq_left ha] at hx
  subst hxy
  rw [Record.letterEs', dite_eq_left hi]
  simp only [heq, hxc, Record.childOff, compressedBase, dite_eq_left ha]
  rw [xAt_of_plusAt Cat K r hx] at ih
  refine bendInv_entries ?_ ?_ ?_ (ih _).1
  · exact bendInv_cupLength Cat r.program _ _ (fun _ _ => rfl)
  · exact filterMap_leaves_le _ _ _
  · exact filterMap_leaves_le _ _ _

/-- At the root only disjointness of the external nodes remains to be supplied. -/
theorem letterEs'_root_apart_of_ext (ext : ExtLetterEs) (hext : ExtApart Cat K r extCov ext)
    (hroot : r.rootNode < r.exprs.length) (hs : (r.plusAt Cat (rleg) K r.rootNode).isSome) :
    (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1.Pairwise (CoverApart extCov) :=
  letterEs'_root_apart Cat K r leg cands extCov ext hext
    (letterEs'_apart_bend Cat K r leg cands extCov ext) hroot hs


end SymPlGH.Paper.Section14Composite

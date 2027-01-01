module

public import SymPlGH.Paper.Section14RecordMoveWLPEntries
public import SymPlGH.Paper.Section14RecordMoveWLPItemLegs

/-!
# The face beyond the leg of `P_z` after the move at an unshaded doubled leaf: the entries (Lemma 14.11)

The face of the record beyond the leg of `P_z` keeps its darts, numbered by rank; its entries after the move are the
old ones without the far side of `U`, the entry of `P_z` taking the items of the hanging trees of the leaf and the
readout leaf of (B2) after the items of its stretch. Against the state after the move, entry by entry, these are the
entries of the face (`wlp_beyond_entries`): an entry other than that of `P_z` is unchanged, and the entry of `P_z`
reads the renamed interval and the legs of the decoder where it read the second sides of the stack.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

/-! ## Cycles and darts -/

/-- **The pairs of a listed cycle**, each dart with the dart before it, are steps of the permutation. -/
theorem IsCycleList.zip_pred {D : Type} {p : Equiv.Perm D} {L : List D} (h : IsCycleList p L) :
    ∀ pr ∈ L.zip (L.rotate (L.length - 1)), p pr.2 = pr.1 := by
  intro pr hpr
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hpr
  have hn := h.length_pos
  have hkL : k < L.length := by simpa using hk
  rw [← e, List.getElem_zip, List.getElem_rotate]
  simp only
  rw [h.2.2 _ (Nat.mod_lt _ hn)]
  congr 1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k + (L.length - 1) + 1 = k + L.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hkL]

/-- **The darts of a list of dart numbers in range**, read back through the enumeration, are the numbers. -/
theorem dartsOf_val {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) :
    ∀ l : List ℕ, (∀ i ∈ l, i < m) → (dartsOf e l).map (fun x => (e x).val) = l
  | [], _ => rfl
  | i :: l, h => by
    simp only [dartsOf, List.filterMap_cons, dif_pos (h i List.mem_cons_self), List.map_cons]
    rw [show l.filterMap (fun i => if h : i < m then some (e.symm ⟨i, h⟩) else none) = dartsOf e l from rfl,
      dartsOf_val e l fun j hj => h j (List.mem_cons_of_mem _ hj)]
    simp

/-- The marks are not read in a list of legs. -/
theorem filter_notMark_inl (l : List ℕ) : (l.map Sum.inl).filter notMark = l.map Sum.inl :=
  List.filter_eq_self.mpr fun x hx => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    simp [notMark]

/-! ## The entries -/

section Beyond

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

include inv dat in
/-- **The entries of the face beyond the leg of `P_z` after the move.** Let the face of the record have the darts
`F` (all surviving, `P_z` among them at the position `i`), listed in the state by `DL` along the face walk, with the
entries `X` matching the entries of the stripped state. Let the entries after the move be the old ones mapped by
`f` (the far side of `U` dropped) and the entry of `P_z` changed by `g`, so that every other entry keeps its legs and
the entry of `P_z` reads, after the fringe legs of its edge, the renamed interval and the legs of the decoder where it
read the second sides of the stack. Then the entries after the move match the entries of the stripped state after
the move, on the darts numbered by rank. -/
theorem wlp_beyond_entries {m m' : ℕ} (e : Dt ≃ Fin m) (e' : (move.cut c.C).Dart ≃ Fin m')
    (F : List ℕ) (hF : ∀ i ∈ F, i < m) (rank : ℕ → ℕ)
    (hDL : (dartsOf e' (F.map rank)).map (move.cut c.C).flag = dartsOf e F)
    (hcyc : IsCycleList (facePerm c.S) (dartsOf e F)) (hki : (e (c.lpKi pl)).val ∈ F)
    (X : List (List RItem)) (ws ws' : WordProgram) (nm nm' : Naming)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      c.strip.frame.dc.entry ww.1 ww.2 = (readingLegs ws nm its).map Sum.inl)
      ((dartsOf e F).zip ((dartsOf e F).rotate ((dartsOf e F).length - 1))) X)
    (f g : List RItem → List RItem)
    (hoff : ∀ (k : ℕ) (hk : k < X.length), k ≠ F.idxOf (e (c.lpKi pl)).val →
      readingLegs ws' nm' (f X[k]) = readingLegs ws nm X[k])
    (hon : ∀ (hk : F.idxOf (e (c.lpKi pl)).val < X.length), ∃ Rest,
      readingLegs ws nm X[F.idxOf (e (c.lpKi pl)).val] =
        c.deco.fringeLegs (c.S.right (c.lpKi pl)) ++ stackSecond pl.ps ++ Rest ∧
      readingLegs ws' nm' (g (f X[F.idxOf (e (c.lpKi pl)).val])) =
        c.deco.fringeLegs (c.S.right (c.lpKi pl)) ++ (pl.y' ++ pl.n) ++ Rest) :
    List.Forall₂ (fun (ww : (move.cut c.C).Dart × (move.cut c.C).Dart) (its : List RItem) =>
      (c.lpNext Kt move).strip.frame.dc.entry ww.1 ww.2 = (readingLegs ws' nm' its).map Sum.inl)
      ((dartsOf e' (F.map rank)).zip ((dartsOf e' (F.map rank)).rotate ((dartsOf e' (F.map rank)).length - 1)))
      ((X.map f).modify (F.idxOf (e (c.lpKi pl)).val) g) := by
  set DL := dartsOf e F with hDLdef
  set DL' := dartsOf e' (F.map rank) with hDL'def
  set fl := (move.cut c.C).flag
  set i := F.idxOf (e (c.lpKi pl)).val with hi
  have hP : (DL'.zip (DL'.rotate (DL'.length - 1))).map (Prod.map fl fl) = DL.zip (DL.rotate (DL.length - 1)) := by
    rw [← hDL, ← List.map_rotate, List.length_map, List.zip_map]
  rw [← hP, List.forall₂_map_left_iff] at hold
  have hval := dartsOf_val e F hF
  have hlen : DL.length = F.length := by rw [← hval, List.length_map]
  have hiF : i < F.length := List.idxOf_lt_length_iff.mpr hki
  have hDLi : DL[i]'(by omega) = c.lpKi pl := by
    apply e.injective
    apply Fin.ext
    have h₁ : (DL.map fun x => (e x).val)[i]'(by simp; omega) = F[i] := List.getElem_of_eq hval _
    rw [List.getElem_map] at h₁
    rw [h₁]
    exact List.getElem_idxOf hiF
  refine forall₂_map_modify f g i hold fun k h₁ h₂ hR => ?_
  set ww := (DL'.zip (DL'.rotate (DL'.length - 1)))[k] with hww
  have hmem : (fl ww.1, fl ww.2) ∈ DL.zip (DL.rotate (DL.length - 1)) := by
    rw [← hP]
    exact List.mem_map.mpr ⟨ww, List.getElem_mem h₁, rfl⟩
  have hstep : facePerm c.S (fl ww.2) = fl ww.1 := IsCycleList.zip_pred hcyc _ hmem
  have hlenDL' : DL'.length = DL.length := by rw [← hDL, List.length_map]
  have hkDL' : k < DL'.length := by simp only [List.length_zip, List.length_rotate, Nat.min_self] at h₁; exact h₁
  have hk₁ : fl ww.1 = DL[k]'(by omega) := by
    have e₁ : ww.1 = DL'[k] := by simp only [hww, List.getElem_zip]
    rw [e₁]
    have := List.getElem_of_eq hDL (show k < (DL'.map fl).length by simpa using hkDL')
    rw [List.getElem_map] at this
    exact this
  have hRold : (c.strip.deco.entry (fl ww.1) (fl ww.2)) = (readingLegs ws nm X[k]).map Sum.inl := hR
  rw [show (c.strip.deco.entry (fl ww.1) (fl ww.2)) = c.deco.stripSeg.entry (fl ww.1) (fl ww.2) from rfl,
    Deco.stripSeg_entry] at hRold
  show (c.lpNext Kt move).strip.frame.dc.entry ww.1 ww.2 = _
  rw [lp_strip_entry move, Deco.stripSeg_entry]
  have hDLnd : DL.Nodup := hcyc.nodup
  by_cases hk : k = i
  · rw [if_pos hk]
    subst hk
    have hw : fl ww.1 = c.lpKi pl := by rw [hk₁]; exact hDLi
    rw [hw] at hstep hRold ⊢
    obtain ⟨S, hS₁, hS₂⟩ := lp_entry_ki inv dat hstep
    obtain ⟨Rest, hX₁, hX₂⟩ := hon h₂
    rw [hS₁, hX₁, List.filter_append, List.filter_append, filter_notMark_inl, filter_notMark_inl] at hRold
    rw [hS₂, hX₂, List.filter_append, List.filter_append, filter_notMark_inl, filter_notMark_inl]
    simp only [List.map_append, List.append_assoc] at hRold ⊢
    have hR' := List.append_cancel_left (List.append_cancel_left hRold)
    rw [hR']
  · rw [if_neg hk]
    have hw : fl ww.1 ≠ c.lpKi pl := by
      rw [hk₁, ← hDLi]
      intro h
      exact hk ((List.Nodup.getElem_inj_iff hDLnd).mp h)
    rw [lp_entry_off hstep hw, hRold, hoff k h₂ hk]

end Beyond

end SymPlGH.Paper.Section14Record

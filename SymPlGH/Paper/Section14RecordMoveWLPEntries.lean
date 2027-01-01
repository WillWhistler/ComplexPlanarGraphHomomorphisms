module

public import SymPlGH.Paper.Section14RecordMoveWLPReading
public import SymPlGH.Paper.Section14RecordMoveWLPVerts
public import SymPlGH.Paper.Section14OpenUnmarkedStrip

/-!
# The entries of the faces after the move at an unshaded doubled leaf (Lemma 14.11)

After the move of Lemma 14.11 the entry of a dart of an inner white face (the fringe legs of its edge, then the white
corner where the walk turned before it) is the old entry, except at the corner `P_z` (`P_i` of the state), where the
fringes of its edge end with the renamed interval and the white corner after its stem reads the legs of the decoder
in place of the second sides of the stack (`lp_entry_off`, `lp_entry_ki`). On the stripped state after the move the
entries are read at the original addresses (`lp_strip_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

/-! ## Lists -/

/-- **A list of entries changed at one position**, every entry first mapped, keeps a relation that holds entry by
entry. -/
theorem forall₂_map_modify {α β : Type} {R S : α → β → Prop} (f g : β → β) (i : ℕ) :
    ∀ {l : List α} {X : List β}, List.Forall₂ R l X →
      (∀ (k : ℕ) (h₁ : k < l.length) (h₂ : k < X.length), R l[k] X[k] →
        S l[k] (if k = i then g (f X[k]) else f X[k])) →
      List.Forall₂ S l ((X.map f).modify i g) := by
  intro l X h hk
  rw [List.forall₂_iff_get] at h ⊢
  obtain ⟨hlen, hall⟩ := h
  refine ⟨by simp [hlen], fun k h₁ h₂ => ?_⟩
  have h₂' : k < X.length := by simpa using h₂
  have e := hk k h₁ h₂' (hall k h₁ h₂')
  simp only [List.get_eq_getElem] at e ⊢
  rw [List.getElem_modify]
  by_cases hki : k = i
  · rw [if_pos hki] at e
    rw [if_pos hki.symm, List.getElem_map]
    exact e
  · rw [if_neg hki] at e
    rw [if_neg (Ne.symm hki), List.getElem_map]
    exact e

/-- A dart is read in a list of dart numbers exactly when its number is in the list. -/
theorem dartsOf_mem_iff {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l : List ℕ) (x : Dt) :
    x ∈ dartsOf e l ↔ (e x).val ∈ l := by
  simp only [dartsOf, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · next hlt =>
      simp only [Option.some.injEq] at h
      subst h
      simpa using hi
    · simp at h
  · intro h
    exact ⟨(e x).val, h, by simp⟩

/-! ## The entries of the state -/

section State

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  {pl : LeafPlan Dt}

/-- **The entry of a dart other than `P_i`** does not change. -/
theorem lp_entry_off {w w' : Dt} (hstep : facePerm c.S w' = w) (hw : w ≠ c.lpKi pl) :
    (c.lpDeco pl).entry w w' = c.deco.entry w w' := by
  show ((c.lpDeco pl).fringeLegs (c.S.right w)).map Sum.inl ++ c.lpSeg pl (c.S.right w') =
    (c.deco.fringeLegs (c.S.right w)).map Sum.inl ++ c.seg (c.S.right w')
  rw [c.lpDeco_fringeLegs_off pl fun h => hw (c.S.right.injective h)]
  unfold OState.lpSeg
  rw [Function.update_of_ne]
  intro h
  apply hw
  rw [← hstep, ← c.lp_phi_kb pl, ← h, c.C.pairInvolutive]

/-- **The entry of a dart other than `P_i`, after a dart other than the mate of the corner after the stem of
`P_i`**, does not change. -/
theorem lp_entry_off' {w w' : Dt} (hw : w ≠ c.lpKi pl) (hw' : w' ≠ c.S.right (c.lpKb pl)) :
    (c.lpDeco pl).entry w w' = c.deco.entry w w' := by
  show ((c.lpDeco pl).fringeLegs (c.S.right w)).map Sum.inl ++ c.lpSeg pl (c.S.right w') =
    (c.deco.fringeLegs (c.S.right w)).map Sum.inl ++ c.seg (c.S.right w')
  rw [c.lpDeco_fringeLegs_off pl fun h => hw (c.S.right.injective h)]
  unfold OState.lpSeg
  rw [Function.update_of_ne]
  intro h
  apply hw'
  rw [← h, c.C.pairInvolutive]

/-- **A face without `P_i` holds no mate of the corner after the stem of `P_i`.** -/
theorem lp_kb_not_mem {L : List Dt} (hL : IsCycleList (facePerm c.S) L) (hk : c.lpKi pl ∉ L) :
    c.S.right (c.lpKb pl) ∉ L := fun h => hk (c.lp_phi_kb pl ▸ hL.apply_mem h)

variable (inv : StateInv Kt letters decs PM c) (dat : LeafData Kt decs c pl)

include inv dat in
/-- **The entry of `P_i`**: the fringes of its edge end with the renamed interval, and the white corner after its
stem reads the legs of the decoder in place of the second sides of the stack. -/
theorem lp_entry_ki {w' : Dt} (hstep : facePerm c.S w' = c.lpKi pl) :
    ∃ S, c.deco.entry (c.lpKi pl) w' = (c.deco.fringeLegs (c.S.right (c.lpKi pl))).map Sum.inl ++
        (stackSecond pl.ps).map Sum.inl ++ S ∧
      (c.lpDeco pl).entry (c.lpKi pl) w' = (c.deco.fringeLegs (c.S.right (c.lpKi pl))).map Sum.inl ++
        (pl.y' ++ pl.n).map Sum.inl ++ S := by
  obtain ⟨S, hS⟩ := dat.seg_kb inv
  have hw' : c.S.right w' = c.lpKb pl := by
    have e : facePerm c.S w' = facePerm c.S (c.S.right (c.lpKb pl)) := by rw [hstep, c.lp_phi_kb pl]
    rw [(facePerm c.S).injective e, c.C.pairInvolutive]
  refine ⟨S, ?_, ?_⟩
  · show (c.deco.fringeLegs (c.S.right (c.lpKi pl))).map Sum.inl ++ c.seg (c.S.right w') = _
    rw [hw', hS, List.append_assoc]
  · show ((c.lpDeco pl).fringeLegs (c.S.right (c.lpKi pl))).map Sum.inl ++ c.lpSeg pl (c.S.right w') = _
    rw [c.lpDeco_fringeLegs_ki pl, dat.renamed inv, hw']
    unfold OState.lpSeg
    rw [Function.update_self, hS, List.drop_left' (by simp)]
    simp only [List.map_append, List.append_assoc]

end State

/-! ## The entries after the move -/

section Strip

variable {Kt : OpenKit} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt} {pl : LeafPlan Dt}
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

/-- **The entries of the stripped state after the move**, read at the original addresses. -/
theorem lp_strip_entry (y y' : (move.cut c.C).Dart) :
    (c.lpNext Kt move).strip.frame.dc.entry y y' =
      (c.lpDeco pl).stripSeg.entry ((move.cut c.C).flag y) ((move.cut c.C).flag y') := by
  show (((c.lpNext Kt move).deco).stripSeg).entry y y' = _
  rw [show (c.lpNext Kt move).deco = (c.lpDeco pl).comap (move.cut c.C).flag (move.cut c.C).map.right
    (move.cut c.C).colouring.shore from rfl]
  show ((((c.lpDeco pl).comap (move.cut c.C).flag (move.cut c.C).map.right
    (move.cut c.C).colouring.shore).fringeLegs ((move.cut c.C).map.right y)).map Sum.inl ++
      (((c.lpDeco pl).seg ((move.cut c.C).flag ((move.cut c.C).map.right y')))).filter notMark) = _
  rw [Deco.comap_fringeLegs]
  show _ = ((c.lpDeco pl).fringeLegs (c.S.right ((move.cut c.C).flag y))).map Sum.inl ++
    ((c.lpDeco pl).seg (c.S.right ((move.cut c.C).flag y'))).filter notMark
  rw [(move.cut c.C).mate, (move.cut c.C).mate]

/-- The entries of the stripped state before the move. -/
theorem strip_entry (st : OState Dt) (w w' : Dt) :
    st.strip.frame.dc.entry w w' = st.deco.stripSeg.entry w w' := rfl

/-- The entry of the stripped decorations is the entry with the marks dropped. -/
theorem Deco.stripSeg_entry (dc : Deco Dt) (w w' : Dt) :
    dc.stripSeg.entry w w' = (dc.entry w w').filter notMark := by
  show (dc.fringeLegs (dc.right w)).map Sum.inl ++ (dc.seg (dc.right w')).filter notMark =
    ((dc.fringeLegs (dc.right w)).map Sum.inl ++ dc.seg (dc.right w')).filter notMark
  rw [List.filter_append]
  congr 1
  refine (List.filter_eq_self.mpr fun x hx => ?_).symm
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
  simp [notMark]

end Strip

end SymPlGH.Paper.Section14Record

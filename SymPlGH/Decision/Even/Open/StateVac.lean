module

public import SymPlGH.Decision.Even.Open.VacStep
public import SymPlGH.Decision.Even.Open.VisitTree
public import SymPlGH.Decision.Even.Open.StateLeaves
public import SymPlGH.Decision.Even.Open.OpenLaws

/-!
# The vacuum of a disk leaves it across a stem, in the state

Theorem 14.10 and Section 14, on the open state. The black corner `r` of a vertex, its leaf
`k = cname r`, gets the strip of the word
`[M]` (`OState.vacExit`): its first side `a₁` ends the white corner `left r` before the leaf, read by the disk, the
white face of `right (left r)`; its second side `a₂` starts the white corner `left⁻¹ r` after the leaf, read by the
face of `r` beyond the stem. The map of the disk, a sum `Σ_a Φd(·, a) ω_M(a)`, becomes `Φd` read with the new leg
`a₁`; the map beyond the stem (inner, or the outer content) gains the vacuum `ω_M` on `a₂`. Every other reading is
kept (`VacData.readChange`). The step keeps the invariant (`StateInv.vacExit`) and splits the regions as the
vacuum step of the frames requires (`VacData.region`, `VacData.region_old`), so it is that step (`VacData.step`) and
keeps the value (`OState.value_vacExit`, with the passage of the vacua through the other strand
`OState.value_vacExit_opp`). The vacuum read by the face beyond the stem is a plane state when the vacua
of the banks are plane (`VacPlane`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-- **A state with an extra leg** at position `p`: the map `Φ` of the other legs and of the index of the new leg. -/
def insertLeg (p : ℕ) (Φ : List ℕ → ℕ → ℂ) (l : List ℕ) : ℂ := Φ (l.take p ++ l.drop (p + 1)) (l.getD p 0)

/-- Inserting a leg at position `|A|` reads the inserted entry as the extra argument. -/
theorem insertLeg_apply (Φ : List ℕ → ℕ → ℂ) (A B : List ℕ) (x : ℕ) :
    insertLeg A.length Φ (A ++ x :: B) = Φ (A ++ B) x := by
  unfold insertLeg
  have h₁ : (A ++ x :: B).take A.length = A := List.take_left' rfl
  have h₂ : (A ++ x :: B).drop (A.length + 1) = B := by
    rw [show A.length + 1 = (A ++ [x]).length by simp, show A ++ x :: B = (A ++ [x]) ++ B by simp]
    exact List.drop_left' rfl
  have h₃ : (A ++ x :: B).getD A.length 0 = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
    simp
  rw [h₁, h₂, h₃]

/-- The vacuum `ω_M` as a state on one leg. -/
def vacState (vac : Letter → ℕ → ℂ) (M : Letter) (l : List ℕ) : ℂ := vac M (l.headD 0)

/-- **The vacua are plane** (Section 42, the vacua among the allowed elementary old maps): the
vacuum of a current `M` of
the bank of either shore, as a state on the word `[M]`, is in the plane maps. The face beyond a stem reads it when a
vacuum leaves a disk across that stem (Theorem 14.10). -/
def VacPlane {dim : ℕ → ℕ} (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ) (PM : PlaneMaps dim ℂ) : Prop :=
  ∀ (s : Bool) (M : Letter), bank s M → PM.mem [M] (vacState vac M)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The corner between its two white corners -/

section Split

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **A black corner other than the root lies between two white corners** of its vertex: the darts of the vertex read
`left r, r, left⁻¹ r` consecutively. -/
theorem StateInv.corner_split {v₀ : D} {ds : List D} {T₀ : CTree} (hv : (⟨v₀, ds, T₀⟩ : VRec D) ∈ st.verts)
    {r : D} (hr : r ∈ ds) (hb : st.black r = true) :
    ∃ P Q, ds = P ++ st.S.left r :: r :: st.S.left⁻¹ r :: Q := by
  have cyc : IsCycleList st.S.left⁻¹ (v₀ :: ds) :=
    inv.records.vertCycle (v₀, ds) (List.mem_map.mpr ⟨_, hv, rfl⟩)
  have chain : StepChain (⇑(st.S.left⁻¹)) (v₀ :: ds) := stepChain_of_step _ fun i hi => by
    have h := cyc.2.2 i (by omega)
    have e : (i + 1) % (v₀ :: ds).length = i + 1 := Nat.mod_eq_of_lt hi
    simp only [e] at h
    exact h
  have hv₀ : st.black v₀ = true := inv.root_black hv
  have flipL : st.black (st.S.left r) = false := by
    have h := OState.black_leftInv st (st.S.left r)
    have e : st.S.left⁻¹ (st.S.left r) = r := by simp
    rw [e, hb] at h
    cases hc : st.black (st.S.left r)
    · rfl
    · rw [hc] at h; exact absurd h (by decide)
  have flipR : st.black (st.S.left⁻¹ r) = false := by
    rw [OState.black_leftInv, hb]; rfl
  obtain ⟨P', Q', hds⟩ := List.append_of_mem hr
  obtain ⟨P, hP⟩ : ∃ P, P' = P ++ [st.S.left r] := by
    rcases List.eq_nil_or_concat P' with h | ⟨P, p, h⟩
    · exfalso
      rw [h, List.nil_append] at hds
      rw [hds] at chain
      have e : st.S.left⁻¹ v₀ = r := chain.1
      have : v₀ = st.S.left r := by rw [← e]; simp
      rw [this, flipL] at hv₀
      exact absurd hv₀ (by decide)
    · rw [List.concat_eq_append] at h
      refine ⟨P, ?_⟩
      rw [h]
      rw [hds, h] at chain
      have e : st.S.left⁻¹ p = r :=
        StepChain.step_of_append (P := v₀ :: P) (by
          simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using chain)
      have : p = st.S.left r := by rw [← e]; simp
      rw [this]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q' = st.S.left⁻¹ r :: Q := by
    cases Q' with
    | nil =>
        exfalso
        have hl := cyc.apply_getLast
        rw [hds] at hl
        have e : (v₀ :: (P' ++ [r])).getLast (List.cons_ne_nil _ _) = r := by
          simp
        rw [e] at hl
        rw [hl, hv₀] at flipR
        exact absurd flipR (by decide)
    | cons q Q =>
        refine ⟨Q, ?_⟩
        rw [hds] at chain
        have e : st.S.left⁻¹ r = q :=
          StepChain.step_of_append (P := v₀ :: P') (by simpa only [List.cons_append] using chain)
        rw [e]
  exact ⟨P, Q, by rw [hds, hP, hQ, List.append_assoc]; rfl⟩

end Split

/-! ### The vacuum step -/

namespace OState

variable (st : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (r : D) (M : Letter)
  (a₁ a₂ : ℕ) (Φd : List ℕ → ℕ → ℂ) (vac : Letter → ℕ → ℂ)

/-- The tree of the vertex after the vacuum leaves the disk: the strip of `[M]` at the leaf of `r`. -/
def vacTree : CTree := T₀.substAt (st.cname r) (.strip [M] [a₁] [a₂] (.leaf (st.cname r)))

/-- The white corners after the vacuum leaves the disk: `a₁` ends the corner `left r`, `a₂` starts the corner
`left⁻¹ r`. -/
def vacSeg : D → List Item :=
  Function.update (Function.update st.seg (st.S.left r) (st.seg (st.S.left r) ++ [Sum.inl a₁]))
    (st.S.left⁻¹ r) (Sum.inl a₂ :: st.seg (st.S.left⁻¹ r))

/-- The records, the white corners and the legs after the vacuum leaves the disk. -/
def vacExit₁ : OState D :=
  { st with
    verts := pre ++ ⟨v₀, ds, st.vacTree T₀ r M a₁ a₂⟩ :: post
    seg := st.vacSeg r a₁ a₂
    legs := st.legs ++ [a₁, a₂] }

/-- The map of a region after the vacuum leaves the disk, read on its new legs: the disk (holding `a₁`) reads `Φd`
with the new leg, the region holding `a₂` gains the vacuum, the others are kept. -/
def vacMap (legs : List ℕ) (R : List ℕ → ℂ) : List ℕ → ℂ :=
  if a₁ ∈ legs then insertLeg (legs.idxOf a₁) Φd
  else if a₂ ∈ legs then PlaneMaps.insertF (legs.idxOf a₂) 1 R (vacState vac M) else R

/-- **The vacuum of the disk leaves it across the stem of `r`** (Section 14). -/
def vacExit : OState D :=
  { st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂ with
    whites := st.whites.map fun w => ⟨w.ds, vacMap M a₁ a₂ Φd vac
      (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R⟩
    outerMap := vacMap M a₁ a₂ Φd vac
      (itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading) st.outerMap }

end OState

/-- **The data of a vacuum step** in a state: the record of the vertex, its black corner `r` (not the root), the disk
(the inner white face of `right (left r)`, not holding `r`) whose map is `Σ_a Φd(·, a) ω_M(a)`, the new map of the
disk plane on its new reading, the vacuum plane on `[M]`, and new names `a₁`, `a₂` carrying `M` flipped and `M`. -/
structure VacData (Kt : OpenKit) (letters : List ℕ) (PM : PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
    (st : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (r : D) (M : Letter)
    (a₁ a₂ : ℕ) (Φd : List ℕ → ℕ → ℂ) : Prop where
  verts : st.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post
  mem : r ∈ ds
  black : st.black r = true
  disk : ∃ wd ∈ st.whites, st.S.right (st.S.left r) ∈ wd.ds
  apart : ∀ wd ∈ st.whites, st.S.right (st.S.left r) ∈ wd.ds → r ∉ wd.ds
  disk_old : ∀ wd ∈ st.whites, st.S.right (st.S.left r) ∈ wd.ds →
    ∀ l, wd.R l = ∑ a : Fin (Kt.dim M.1), Φd l a.val * vac M a.val
  disk_plane : ∀ wd ∈ st.whites, st.S.right (st.S.left r) ∈ wd.ds →
    PM.mem ((itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading wd.ds)).map st.ltr)
      (insertLeg ((itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading wd.ds)).idxOf a₁) Φd)
  vac_plane : PM.mem [M] (vacState vac M)
  letter : M.1 ∈ letters
  ltr₁ : st.ltr a₁ = flipLetter M
  ltr₂ : st.ltr a₂ = M
  ne : a₁ ≠ a₂
  fresh₁ : a₁ ∉ st.legs
  fresh₂ : a₂ ∉ st.legs
  fringe₁ : ∀ e, a₁ ∉ intervalLegs (st.fringes e)
  fringe₂ : ∀ e, a₂ ∉ intervalLegs (st.fringes e)

/-! ### The decorations and the readings after the vacuum step -/

section Readings

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {vac : Letter → ℕ → ℂ} {pre post : List (VRec D)}
  {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} {M : Letter} {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ}
  (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd)

include dat in
/-- The vertex record of the vacuum move is a vertex of the state. -/
theorem VacData.mem_rec : (⟨v₀, ds, T₀⟩ : VRec D) ∈ st.verts := by
  rw [dat.verts]; exact List.mem_append_right _ List.mem_cons_self

include dat in
/-- The other vertex records are vertices of the state. -/
theorem VacData.mem_other {u : VRec D} (hu : u ∈ pre ++ post) : u ∈ st.verts := by
  rw [dat.verts]
  rcases List.mem_append.mp hu with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

include inv dat in
/-- The white corners before and after the corner `r` differ. -/
theorem VacData.b_ne_c : st.S.left r ≠ st.S.left⁻¹ r := by
  obtain ⟨P, Q, hds⟩ := inv.corner_split dat.mem_rec dat.mem dat.black
  have nd : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup dat.mem_rec)).2
  rw [hds] at nd
  intro e
  rw [e] at nd
  have h := (List.nodup_append.mp nd).2.1
  exact (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ List.mem_cons_self)

include dat in
/-- The left neighbour of the root is white. -/
theorem VacData.b_white : st.black (st.S.left r) = false := by
  have h := OState.black_leftInv st (st.S.left r)
  have e : st.S.left⁻¹ (st.S.left r) = r := by simp
  rw [e, dat.black] at h
  cases hc : st.black (st.S.left r)
  · rfl
  · rw [hc] at h; exact absurd h (by decide)

include dat in
/-- The inverse left neighbour of the root is white. -/
theorem VacData.c_white : st.black (st.S.left⁻¹ r) = false := by
  rw [OState.black_leftInv, dat.black]; rfl

/-- The white corners after the vacuum step. -/
theorem OState.vacExit₁_seg (x : D) : (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg x =
    if x = st.S.left⁻¹ r then Sum.inl a₂ :: st.seg x else if x = st.S.left r then st.seg x ++ [Sum.inl a₁]
      else st.seg x := by
  show st.vacSeg r a₁ a₂ x = _
  unfold OState.vacSeg
  by_cases h₁ : x = st.S.left⁻¹ r
  · rw [h₁, Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne h₁, ite_eq_right h₁]
    by_cases h₂ : x = st.S.left r
    · rw [h₂, Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne h₂, ite_eq_right h₂]

/-- **The entries after the vacuum step** at darts other than `r` and `left (left r)` are kept. -/
theorem OState.vacExit₁_entry_same {w w' : D} (hw : facePerm st.S w' = w) (h₁ : w ≠ r)
    (h₃ : w ≠ st.S.left (st.S.left r)) :
    (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.entry w w' = st.deco.entry w w' := by
  have hstep : st.S.left (st.S.right w') = w := hw
  show (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg (st.S.right w') =
    (st.deco.fringeLegs (st.S.right w)).map Sum.inl ++ st.seg (st.S.right w')
  have n₃ : st.S.right w' ≠ st.S.left⁻¹ r := fun e => h₁ (by rw [← hstep, e]; simp)
  have n₄ : st.S.right w' ≠ st.S.left r := fun e => h₃ (by rw [← hstep, e])
  rw [OState.vacExit₁_seg, ite_eq_right n₃, ite_eq_right n₄]

/-- **The entry of `r` after the vacuum step**: `a₂` follows the fringes of `right r`. -/
theorem OState.vacExit₁_entry_r {w' : D} (hw : facePerm st.S w' = r) :
    ∃ Y, st.deco.entry r w' = (st.deco.fringeLegs (st.S.right r)).map Sum.inl ++ Y ∧
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.entry r w' =
        (st.deco.fringeLegs (st.S.right r)).map Sum.inl ++ [Sum.inl a₂] ++ Y := by
  have hstep : st.S.left (st.S.right w') = r := hw
  have hw' : st.S.right w' = st.S.left⁻¹ r := by rw [← hstep]; simp
  refine ⟨st.seg (st.S.left⁻¹ r), ?_, ?_⟩
  · show (st.deco.fringeLegs (st.S.right r)).map Sum.inl ++ st.seg (st.S.right w') = _
    rw [hw']
  · show (st.deco.fringeLegs (st.S.right r)).map Sum.inl ++
        (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg (st.S.right w') = _
    rw [OState.vacExit₁_seg, hw', ite_eq_left rfl]
    simp only [List.append_assoc, List.singleton_append]

include inv dat in
/-- **The entry of `left (left r)` after the vacuum step**: `a₁` ends it. -/
theorem VacData.entry_disk {w' : D} (hw : facePerm st.S w' = st.S.left (st.S.left r)) :
    ∃ Y, st.deco.entry (st.S.left (st.S.left r)) w' = st.deco.entry (st.S.left (st.S.left r)) w' ++ Y ∧
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.entry (st.S.left (st.S.left r)) w' =
        st.deco.entry (st.S.left (st.S.left r)) w' ++ [Sum.inl a₁] ++ Y := by
  have hstep : st.S.left (st.S.right w') = st.S.left (st.S.left r) := hw
  have hw' : st.S.right w' = st.S.left r := st.S.left.injective hstep
  refine ⟨[], by simp, ?_⟩
  show (st.deco.fringeLegs (st.S.right (st.S.left (st.S.left r)))).map Sum.inl ++
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg (st.S.right w') =
    (st.deco.fringeLegs (st.S.right (st.S.left (st.S.left r)))).map Sum.inl ++ st.seg (st.S.right w') ++
      [Sum.inl a₁] ++ []
  rw [OState.vacExit₁_seg, hw', ite_eq_right (dat.b_ne_c inv), ite_eq_left rfl]
  simp only [List.append_nil, List.append_assoc]

include inv dat in
/-- **Every white list reads as before the vacuum step, or with `a₁` (the disk) or `a₂` (the face of `r`)
inserted.** -/
theorem VacData.readChange {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    (st.S.left (st.S.left r) ∉ L → r ∉ L →
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L = st.deco.reading L) ∧
    (st.S.left (st.S.left r) ∈ L → ∃ A B, st.deco.reading L = A ++ B ∧
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L = A ++ [Sum.inl a₁] ++ B) ∧
    (r ∈ L → ∃ A B, st.deco.reading L = A ++ B ∧
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L = A ++ [Sum.inl a₂] ++ B) := by
  have cyc : IsCycleList (facePerm st.S) L := by
    rcases List.mem_append.mp hL with h | h
    · exact (inv.records.whiteCycle L h).1
    · exact (inv.records.outerCycle L h).1
  have hL0 := cyc.ne_nil
  have steps : ∀ pr ∈ pairsOf (L.getLast hL0) L, facePerm st.S pr.2 = pr.1 := pairsOf_step cyc
  have read : ∀ dc : Deco D, dc.reading L = dc.chain (L.getLast hL0) L := by
    intro dc
    unfold Deco.reading
    rw [List.getLast?_eq_some_getLast hL0]
  -- the disk and the face of `r` are different faces
  have sep : st.S.left (st.S.left r) ∈ L → r ∉ L := by
    intro hb hr
    have hrb : st.S.right (st.S.left r) ∈ L := by
      have := cyc.inv_apply_mem hb
      rwa [show (facePerm st.S)⁻¹ (st.S.left (st.S.left r)) = st.S.right (st.S.left r) by
        rw [Equiv.Perm.inv_eq_iff_eq]
        show st.S.left (st.S.left r) = st.S.left (st.S.right (st.S.right (st.S.left r)))
        rw [st.C.pairInvolutive]] at this
    obtain ⟨wd, hwd, hbd⟩ := dat.disk
    have same : L = wd.ds := by
      have flat := inv.records.faceNodup
      rw [List.flatten_append] at flat
      have flat' := (List.nodup_append.mp flat).1
      rw [List.flatten_append] at flat'
      rcases List.mem_append.mp hL with h | h
      · exact eq_of_mem_of_flatten_nodup (List.nodup_append.mp flat').2.1 h (List.mem_map.mpr ⟨wd, hwd, rfl⟩)
          hrb hbd
      · exfalso
        have h1 : st.S.right (st.S.left r) ∈ (st.blacks ++ st.whites.map (·.ds)).flatten :=
          List.mem_flatten.mpr ⟨wd.ds, List.mem_append_right _ (List.mem_map.mpr ⟨wd, hwd, rfl⟩), hbd⟩
        exact (List.nodup_append.mp flat).2.2 _ h1 _ (List.mem_flatten.mpr ⟨L, h, hrb⟩) rfl
    rw [same] at hr
    exact dat.apart wd hwd hbd hr
  have same : ∀ pr ∈ pairsOf (L.getLast hL0) L, pr.1 ≠ r → pr.1 ≠ st.S.left (st.S.left r) →
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.entry pr.1 pr.2 = st.deco.entry pr.1 pr.2 :=
    fun pr hpr h₁ h₃ => OState.vacExit₁_entry_same (steps pr hpr) h₁ h₃
  refine ⟨fun hb hr => ?_, fun hb => ?_, fun hr => ?_⟩
  · rw [read, read]
    exact Deco.chain_congr_pairs _ _ _ L fun pr hpr => same pr hpr
      (fun e => hr (by rw [← e]; exact mem_pairsOf_fst hpr)) (fun e => hb (by rw [← e]; exact mem_pairsOf_fst hpr))
  · have hr := sep hb
    rw [read, read]
    obtain ⟨w', hw'⟩ : ∃ w', facePerm st.S w' = st.S.left (st.S.left r) :=
      ⟨(facePerm st.S)⁻¹ (st.S.left (st.S.left r)), by simp⟩
    refine Deco.chain_insert_pairs _ _ (st.S.left (st.S.left r)) (st.deco.entry (st.S.left (st.S.left r)) w') _ _ L
      hb cyc.nodup (fun pr hpr hne => same pr hpr (fun e => hr (by rw [← e]; exact mem_pairsOf_fst hpr)) hne) ?_
    intro pr hpr he
    have hw2 : facePerm st.S pr.2 = st.S.left (st.S.left r) := (steps pr hpr).trans he
    have e2 : pr.2 = w' := (facePerm st.S).injective (hw2.trans hw'.symm)
    obtain ⟨Y, h₁, h₂⟩ := dat.entry_disk inv hw'
    exact ⟨Y, by rw [he, e2]; exact h₁, by rw [he, e2]; exact h₂⟩
  · have hb : st.S.left (st.S.left r) ∉ L := fun h => sep h hr
    rw [read, read]
    refine Deco.chain_insert_pairs _ _ r ((st.deco.fringeLegs (st.S.right r)).map Sum.inl) _ _ L hr cyc.nodup
      (fun pr hpr hne => same pr hpr hne (fun e => hb (by rw [← e]; exact mem_pairsOf_fst hpr))) ?_
    intro pr hpr he
    obtain ⟨Y, h₁, h₂⟩ := OState.vacExit₁_entry_r (pre := pre) (post := post) (v₀ := v₀) (ds := ds) (T₀ := T₀)
      (M := M) (a₁ := a₁) ((steps pr hpr).trans he)
    exact ⟨Y, by rw [he]; exact h₁, by rw [he]; exact h₂⟩

end Readings

/-! ### The tree after the vacuum step -/

section Tree

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {vac : Letter → ℕ → ℂ} {pre post : List (VRec D)}
  {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} {M : Letter} {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ}
  (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd)

include inv dat in
/-- The corner name of the root is a leaf of the tree. -/
theorem VacData.leaf_k : st.cname r ∈ T₀.leaves := by
  have hT : T₀.items = (ds.map st.cornerItems).flatten := inv.items _ dat.mem_rec
  rw [CTree.leaves_eq_items, hT]
  refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname r), List.mem_flatten.mpr ⟨st.cornerItems r,
    List.mem_map.mpr ⟨r, dat.mem, rfl⟩, ?_⟩, rfl⟩
  simp [OState.cornerItems, dat.black]

include inv dat in
/-- The leaves of the tree of the vacuum move are distinct. -/
theorem VacData.leaves_nodup : T₀.leaves.Nodup := by
  have h := inv.leaves_nodup
  rw [List.flatMap_def] at h
  exact h.sublist (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨_, dat.mem_rec, rfl⟩))

/-- The white corners after the vacuum step hold the old ones off the two corners next to the leaf of `r`. -/
theorem OState.vacExit₁_cornerItems {x : D} (h₁ : x ≠ st.S.left r) (h₂ : x ≠ st.S.left⁻¹ r) :
    (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).cornerItems x = st.cornerItems x := by
  show (if st.black x then [Sum.inr (st.cname x)] else (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg x) = _
  rw [OState.vacExit₁_seg, ite_eq_right h₂, ite_eq_right h₁]
  rfl

include inv dat in
/-- **The contour of the tree after the vacuum step** is read by the corners after the step. -/
theorem VacData.tree_items :
    (st.vacTree T₀ r M a₁ a₂).items = (ds.map (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).cornerItems).flatten := by
  obtain ⟨P, Q, hds⟩ := inv.corner_split dat.mem_rec dat.mem dat.black
  have nd : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup dat.mem_rec)).2
  have hT : T₀.items = (ds.map st.cornerItems).flatten := inv.items _ dat.mem_rec
  have other : ∀ x ∈ ds, x ≠ r → ∀ i ∈ st.cornerItems x, i ≠ Sum.inr (st.cname r) := by
    intro x hx hxr i hi e
    rw [e] at hi
    unfold OState.cornerItems at hi
    by_cases hb : st.black x = true
    · rw [ite_eq_left hb, List.mem_singleton] at hi
      exact hxr (inv.cname_inj x r hb dat.black (Sum.inr.inj hi).symm)
    · rw [ite_eq_right hb] at hi
      have hw : st.black x = false := by simpa using hb
      rcases inv.seg_items x hw _ hi with ⟨n, hn⟩ | h | h
      · exact Sum.inr_ne_inl hn
      · exact (inv.cname_mark r dat.black).1 (Sum.inr.inj h)
      · exact (inv.cname_mark r dat.black).2 (Sum.inr.inj h)
  have ndl := nd
  rw [hds] at ndl
  obtain ⟨-, ndR, disj⟩ := List.nodup_append.mp ndl
  have hb : st.S.left r ∉ r :: st.S.left⁻¹ r :: Q := (List.nodup_cons.mp ndR).1
  have hr : r ∉ st.S.left⁻¹ r :: Q := (List.nodup_cons.mp (List.nodup_cons.mp ndR).2).1
  have hc : st.S.left⁻¹ r ∉ Q := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp ndR).2).2).1
  have memP : ∀ x ∈ P, x ∈ ds := fun x hx => by rw [hds]; exact List.mem_append_left _ hx
  have memQ : ∀ x ∈ Q, x ∈ ds := fun x hx => by rw [hds]; simp [hx]
  have flatKeep : ∀ Ms : List D, (∀ x ∈ Ms, x ∈ ds ∧ x ≠ r) →
      ((Ms.map st.cornerItems).flatten).flatMap (fun i => if i = Sum.inr (st.cname r) then
        (CTree.strip [M] [a₁] [a₂] (.leaf (st.cname r))).items else [i]) = (Ms.map st.cornerItems).flatten := by
    intro Ms hM
    refine flatMap_replace_of_not_mem _ _ _ fun i hi => ?_
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact other x (hM x hx).1 (hM x hx).2 i hil
  have cb : st.cornerItems (st.S.left r) = st.seg (st.S.left r) := by
    simp only [OState.cornerItems, dat.b_white, Bool.false_eq_true, ↓reduceIte]
  have cc : st.cornerItems (st.S.left⁻¹ r) = st.seg (st.S.left⁻¹ r) := by
    simp only [OState.cornerItems, dat.c_white, Bool.false_eq_true, ↓reduceIte]
  have cr : st.cornerItems r = [Sum.inr (st.cname r)] := by
    simp only [OState.cornerItems, dat.black, ↓reduceIte]
  have segb : ∀ i ∈ st.seg (st.S.left r), i ≠ Sum.inr (st.cname r) := fun i hi =>
    other (st.S.left r) (by rw [hds]; simp) (fun e => hb (by rw [e]; exact List.mem_cons_self)) i
      (by rw [cb]; exact hi)
  have segc : ∀ i ∈ st.seg (st.S.left⁻¹ r), i ≠ Sum.inr (st.cname r) := fun i hi =>
    other (st.S.left⁻¹ r) (by rw [hds]; simp) (fun e => hr (List.mem_cons.mpr (Or.inl e.symm))) i
      (by rw [cc]; exact hi)
  have key : ∀ f : D → List Item, (∀ x ∈ P ++ Q, f x = st.cornerItems x) →
      f (st.S.left r) = st.seg (st.S.left r) ++ [Sum.inl a₁] →
      f r = [Sum.inr (st.cname r)] → f (st.S.left⁻¹ r) = Sum.inl a₂ :: st.seg (st.S.left⁻¹ r) →
      (st.vacTree T₀ r M a₁ a₂).items = (ds.map f).flatten := by
    intro f hPQ fb fr fc
    rw [OState.vacTree, CTree.items_substAt, hT, hds]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, List.flatMap_append]
    rw [flatKeep P fun x hx => ⟨memP x hx, fun e => disj x hx r (by simp) e⟩,
      flatKeep Q fun x hx => ⟨memQ x hx, fun e => hr (by rw [← e]; exact List.mem_cons_of_mem _ hx)⟩,
      List.map_congr_left (fun x hx => hPQ x (List.mem_append_left _ hx)),
      List.map_congr_left (fun x hx => hPQ x (List.mem_append_right _ hx)), cb, cc, cr, fb, fc, fr,
      flatMap_replace_of_not_mem _ _ _ segb, flatMap_replace_of_not_mem _ _ _ segc]
    simp only [List.flatMap_cons, List.flatMap_nil, ↓reduceIte, List.append_nil, CTree.items, List.map_cons,
      List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  refine key _ (fun x hx => OState.vacExit₁_cornerItems (fun e => ?_) (fun e => ?_)) ?_ ?_ ?_
  · rcases List.mem_append.mp hx with h | h
    · exact disj x h _ List.mem_cons_self e
    · exact hb (by rw [← e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  · rcases List.mem_append.mp hx with h | h
    · exact disj x h _ (by simp) e
    · exact hc (by rw [← e]; exact h)
  · show (if st.black (st.S.left r) then _ else (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg (st.S.left r)) = _
    rw [dat.b_white, OState.vacExit₁_seg, ite_eq_right (dat.b_ne_c inv), ite_eq_left rfl]
    rfl
  · show (if st.black r then [Sum.inr (st.cname r)] else _) = _
    rw [dat.black]
    rfl
  · show (if st.black (st.S.left⁻¹ r) then _ else
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg (st.S.left⁻¹ r)) = _
    rw [dat.c_white, OState.vacExit₁_seg, ite_eq_left rfl]
    rfl

/-- Moving the vacuum keeps the leaves of the tree. -/
theorem OState.vacTree_leaves : (st.vacTree T₀ r M a₁ a₂).leaves = T₀.leaves :=
  CTree.leaves_substAt_self _ _ rfl T₀

/-- Moving the vacuum keeps the marks of the tree. -/
theorem OState.vacTree_marks (m : ℕ) : Sum.inr m ∈ (st.vacTree T₀ r M a₁ a₂).items ↔ Sum.inr m ∈ T₀.items := by
  rw [OState.vacTree, CTree.items_substAt]
  constructor
  · intro h
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
    by_cases e : i = Sum.inr (st.cname r)
    · rw [ite_eq_left e] at hm
      simp only [CTree.items, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, reduceCtorEq,
        List.not_mem_nil, or_false, false_or, Sum.inr.injEq] at hm
      rw [hm, ← e]
      exact hi
    · rw [ite_eq_right e, List.mem_singleton] at hm
      rw [hm]; exact hi
  · intro h
    refine List.mem_flatMap.mpr ⟨Sum.inr m, h, ?_⟩
    by_cases e : (Sum.inr m : Item) = Sum.inr (st.cname r)
    · rw [ite_eq_left e]
      simp only [Sum.inr.injEq] at e
      simp [e, CTree.items]
    · rw [ite_eq_right e]; exact List.mem_singleton_self _

include inv dat in
/-- The legs of the tree after the vacuum step are the old legs and the two new ones. -/
theorem VacData.tree_legs : (st.vacTree T₀ r M a₁ a₂).legs.Perm (T₀.legs ++ [a₁, a₂]) := by
  have hcount : T₀.items.count (Sum.inr (st.cname r)) = 1 := by
    rw [count_inr_eq, ← CTree.leaves_eq_items]
    exact List.count_eq_one_of_mem (dat.leaves_nodup inv) (dat.leaf_k inv)
  rw [CTree.legs_eq_items, CTree.legs_eq_items, OState.vacTree, CTree.items_substAt]
  have h := perm_itemLegs_replace (st.cname r) (CTree.strip [M] [a₁] [a₂] (.leaf (st.cname r))).items
    T₀.items hcount
  have hX : itemLegs (CTree.strip [M] [a₁] [a₂] (.leaf (st.cname r))).items = [a₁, a₂] := rfl
  rw [hX] at h
  exact h

include inv dat in
/-- The vacuum tree is well formed, its word is the leg word of its legs, and its decoders are
    among those of the shore. -/
theorem VacData.tree_ok :
    (st.vacTree T₀ r M a₁ a₂).WF (Kt.strand (st.C.shore v₀)) letters ∧
      (st.vacTree T₀ r M a₁ a₂).word (Kt.strand (st.C.shore v₀)) = st.legWord (st.vacTree T₀ r M a₁ a₂).legs ∧
      (st.vacTree T₀ r M a₁ a₂).DecsIn (decs (st.C.shore v₀)) := by
  obtain ⟨wf, word, dec⟩ := inv.tree_ok _ dat.mem_rec
  have wf' : T₀.WF (Kt.strand (st.C.shore v₀)) letters := wf
  have word' : T₀.word (Kt.strand (st.C.shore v₀)) = T₀.legs.map st.ltr := word
  have dec' : T₀.DecsIn (decs (st.C.shore v₀)) := dec
  have swf : (CTree.strip [M] [a₁] [a₂] (.leaf (st.cname r))).WF (Kt.strand (st.C.shore v₀)) letters :=
    ⟨rfl, rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact dat.letter, trivial⟩
  have sword : (CTree.strip [M] [a₁] [a₂] (.leaf (st.cname r))).word (Kt.strand (st.C.shore v₀)) =
      (CTree.strip [M] [a₁] [a₂] (.leaf (st.cname r))).legs.map st.ltr := by
    show WordNode.dualWord [M] ++ ([] ++ [M]) = [st.ltr a₁, st.ltr a₂]
    rw [dat.ltr₁, dat.ltr₂, dualWord_eq_map_flip]
    rfl
  refine ⟨CTree.WF_substAt _ swf T₀ wf', ?_, CTree.DecsIn_substAt (decs (st.C.shore v₀)) (st.cname r)
    (s := CTree.strip [M] [a₁] [a₂] (.leaf (st.cname r))) trivial T₀ dec'⟩
  exact CTree.wordLegs_substAt st.ltr _ sword T₀ wf' word'

end Tree

/-! ### A plane state inserted into an outer content split at the second mark -/

/-- **A plane state inserted into an outer content split at the second mark**: the content stays split at the second
mark into two plane maps; the state joins the first map when it lies before the mark, the second otherwise. -/
theorem split_insertF {dim : ℕ → ℕ} (PM : PlaneMaps dim ℂ) {ltr : ℕ → Letter} {blk : List ℕ} {Y : Word}
    {s : List ℕ → ℂ} (hY : blk.map ltr = Y) (hs : PM.mem Y s) (A B : List Item) {R g₁ g₂ : List ℕ → ℂ} {k : ℕ}
    (hk : k = (itemLegs ((A ++ B).takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length)
    (h₁ : PM.mem (((itemLegs (A ++ B)).take k).map ltr) g₁) (h₂ : PM.mem (((itemLegs (A ++ B)).drop k).map ltr) g₂)
    (hR : ∀ l, R l = g₁ (l.take k) * g₂ (l.drop k)) :
    ∃ (k' : ℕ) (g₁' g₂' : List ℕ → ℂ),
      k' = (itemLegs ((A ++ blk.map Sum.inl ++ B).takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length ∧
      PM.mem (((itemLegs (A ++ blk.map Sum.inl ++ B)).take k').map ltr) g₁' ∧
      PM.mem (((itemLegs (A ++ blk.map Sum.inl ++ B)).drop k').map ltr) g₂' ∧
      ∀ l, PlaneMaps.insertF (itemLegs A).length blk.length R s l = g₁' (l.take k') * g₂' (l.drop k') := by
  set p : Item → Bool := fun x => decide (x ≠ Sum.inr markTwo) with hp
  have hYlen : Y.length = blk.length := by rw [← hY, List.length_map]
  have hins : ∀ l, PlaneMaps.insertF (itemLegs A).length blk.length R s l =
      PlaneMaps.insertF (itemLegs A).length blk.length (fun l' => g₁ (l'.take k) * g₂ (l'.drop k)) s l := by
    intro l
    rw [show R = fun l' => g₁ (l'.take k) * g₂ (l'.drop k) from funext hR]
  have legsNew : itemLegs (A ++ blk.map Sum.inl ++ B) = itemLegs A ++ blk ++ itemLegs B := by
    rw [itemLegs_append, itemLegs_append, itemLegs_map_inl]
  have legsOld : itemLegs (A ++ B) = itemLegs A ++ itemLegs B := itemLegs_append A B
  have blkProgram : ∀ x ∈ blk.map (Sum.inl : ℕ → Item), p x = true := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    simp [hp]
  by_cases hA2 : Sum.inr markTwo ∈ A
  · have hpm : p (Sum.inr markTwo) = false := by simp [hp]
    set tw := A.takeWhile p with htw
    set dw := A.dropWhile p with hdw
    have hAsplit : A = tw ++ dw := List.takeWhile_append_dropWhile.symm
    have t₁ : (A ++ B).takeWhile p = tw := takeWhile_append_of_not hpm B hA2
    have t₂ : (A ++ blk.map Sum.inl ++ B).takeWhile p = tw := by
      rw [takeWhile_append_of_not hpm B (List.mem_append_left _ hA2), takeWhile_append_of_not hpm _ hA2]
    have hkA : k = (itemLegs tw).length := by rw [hk, t₁]
    have legsA : itemLegs A = itemLegs tw ++ itemLegs dw := by
      conv_lhs => rw [hAsplit]
      exact itemLegs_append _ _
    have hka : k ≤ (itemLegs A).length := by rw [legsA, List.length_append, hkA]; omega
    have hda : (itemLegs dw).length = (itemLegs A).length - k := by
      rw [legsA, List.length_append, hkA]; omega
    refine ⟨k, g₁, PlaneMaps.insertF ((itemLegs A).length - k) blk.length g₂ s, by rw [t₂, hkA], ?_, ?_, ?_⟩
    · rw [legsNew, legsA, List.append_assoc, List.append_assoc, List.take_left' hkA.symm]
      rw [legsOld, legsA, List.append_assoc, List.take_left' hkA.symm] at h₁
      exact h₁
    · rw [legsNew, legsA, List.append_assoc, List.append_assoc, List.drop_left' hkA.symm]
      rw [legsOld, legsA, List.append_assoc, List.drop_left' hkA.symm, List.map_append] at h₂
      have key := PlaneMaps.insert' PM h₂ hs
      rw [List.length_map, hda, hYlen, legsA] at key
      rw [← List.append_assoc, List.map_append, List.map_append, hY]
      exact key
    · intro l
      rw [hins]
      exact insertF_prod_right g₁ g₂ _ hka l
  · have allA : ∀ x ∈ A, p x = true := by
      intro x hx
      simp only [hp, decide_eq_true_eq]
      rintro rfl
      exact hA2 hx
    set tw := B.takeWhile p with htw
    set dw := B.dropWhile p with hdw
    have hBsplit : B = tw ++ dw := List.takeWhile_append_dropWhile.symm
    have t₁ : (A ++ B).takeWhile p = A ++ tw := List.takeWhile_append_of_pos allA
    have t₂ : (A ++ blk.map Sum.inl ++ B).takeWhile p = A ++ blk.map Sum.inl ++ tw := by
      rw [List.takeWhile_append_of_pos]
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact allA x h
      · exact blkProgram x h
    have legsB : itemLegs B = itemLegs tw ++ itemLegs dw := by
      conv_lhs => rw [hBsplit]
      exact itemLegs_append _ _
    have hkB : k = (itemLegs A).length + (itemLegs tw).length := by
      rw [hk, t₁, itemLegs_append, List.length_append]
    have hk' : (itemLegs (A ++ blk.map Sum.inl ++ tw)).length = k + blk.length := by
      rw [itemLegs_append, itemLegs_append, itemLegs_map_inl, List.length_append, List.length_append, hkB]
      ring
    refine ⟨k + blk.length, PlaneMaps.insertF (itemLegs A).length blk.length g₁ s, g₂, by rw [t₂, hk'], ?_, ?_, ?_⟩
    · have e : (itemLegs (A ++ blk.map Sum.inl ++ B)).take (k + blk.length) = itemLegs A ++ blk ++ itemLegs tw := by
        rw [legsNew, legsB, ← List.append_assoc,
          List.take_left' (by rw [List.length_append, List.length_append, hkB]; ring)]
      have e₁ : (itemLegs (A ++ B)).take k = itemLegs A ++ itemLegs tw := by
        rw [legsOld, legsB, ← List.append_assoc, List.take_left' (by rw [List.length_append, hkB])]
      rw [e]
      rw [e₁, List.map_append] at h₁
      have key := PlaneMaps.insert' PM h₁ hs
      rw [List.length_map, hYlen] at key
      rw [List.map_append, List.map_append, hY]
      exact key
    · have e : (itemLegs (A ++ blk.map Sum.inl ++ B)).drop (k + blk.length) = itemLegs dw := by
        rw [legsNew, legsB, ← List.append_assoc,
          List.drop_left' (by rw [List.length_append, List.length_append, hkB]; ring)]
      have e₂ : (itemLegs (A ++ B)).drop k = itemLegs dw := by
        rw [legsOld, legsB, ← List.append_assoc, List.drop_left' (by rw [List.length_append, hkB])]
      rw [e]
      rw [e₂] at h₂
      exact h₂
    · intro l
      rw [hins]
      exact insertF_prod_left g₁ g₂ _ (by rw [hkB]; omega) l

/-! ### The invariant after the vacuum step -/

section Inv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {vac : Letter → ℕ → ℂ} {pre post : List (VRec D)}
  {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} {M : Letter} {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ}
  (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd)

/-- Every vertex after the vacuum exit is an unchanged vertex or the vertex with the new tree. -/
theorem OState.vacExit_mem_verts {u : VRec D} (hu : u ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).verts) :
    u ∈ pre ++ post ∨ u = ⟨v₀, ds, st.vacTree T₀ r M a₁ a₂⟩ := by
  change u ∈ pre ++ ⟨v₀, ds, st.vacTree T₀ r M a₁ a₂⟩ :: post at hu
  rcases List.mem_append.mp hu with h | h
  · exact .inl (List.mem_append_left _ h)
  rcases List.mem_cons.mp h with h | h
  · exact .inr h
  · exact .inl (List.mem_append_right _ h)

include inv dat in
/-- The other records hold none of the darts of the vertex. -/
theorem VacData.disjoint {u : VRec D} (hu : u ∈ pre ++ post) {x : D} (hx : x ∈ u.root :: u.ds) :
    x ∉ v₀ :: ds := by
  intro hxd
  have nd := inv.verts_nodup
  rw [dat.verts] at nd
  have ne : u ≠ ⟨v₀, ds, T₀⟩ := by
    intro e
    rw [e] at hu
    rw [List.nodup_append] at nd
    rcases List.mem_append.mp hu with h | h
    · exact nd.2.2 _ h _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp nd.2.1).1 h
  exact ne (inv.record_unique _ (dat.mem_other hu) _ dat.mem_rec (decide_eq_true hx) (decide_eq_true hxd))

include inv dat in
/-- After the vacuum move, the items of every tree are its corner items. -/
theorem VacData.items : ∀ u ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).verts,
    u.tree.items = (u.ds.map (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).cornerItems).flatten := by
  intro u hu
  show u.tree.items = (u.ds.map (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).cornerItems).flatten
  rcases OState.vacExit_mem_verts hu with h | rfl
  · rw [inv.items u (dat.mem_other h)]
    congr 1
    refine List.map_congr_left fun x hx => (OState.vacExit₁_cornerItems (fun e => ?_) (fun e => ?_)).symm
    · obtain ⟨P, Q, hds⟩ := inv.corner_split dat.mem_rec dat.mem dat.black
      exact dat.disjoint inv h (List.mem_cons_of_mem _ hx) (by rw [e, hds]; simp)
    · obtain ⟨P, Q, hds⟩ := inv.corner_split dat.mem_rec dat.mem dat.black
      exact dat.disjoint inv h (List.mem_cons_of_mem _ hx) (by rw [e, hds]; simp)
  · exact dat.tree_items inv

include inv in
/-- After the vacuum move, every item of a white segment is a leg or a mark. -/
theorem VacData.seg_items : ∀ e, (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).black e = false →
    ∀ x ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).seg e,
      (∃ n, x = Sum.inl n) ∨ x = Sum.inr markOne ∨ x = Sum.inr markTwo := by
  intro e he x hx
  change x ∈ (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg e at hx
  rw [OState.vacExit₁_seg] at hx
  have he' : st.black e = false := he
  by_cases h₁ : e = st.S.left⁻¹ r
  · rw [ite_eq_left h₁] at hx
    rcases List.mem_cons.mp hx with h | h
    · exact .inl ⟨a₂, h⟩
    · exact inv.seg_items e he' x h
  · rw [ite_eq_right h₁] at hx
    by_cases h₂ : e = st.S.left r
    · rw [ite_eq_left h₂] at hx
      rcases List.mem_append.mp hx with h | h
      · exact inv.seg_items e he' x h
      · exact .inl ⟨a₁, List.mem_singleton.mp h⟩
    · rw [ite_eq_right h₂] at hx
      exact inv.seg_items e he' x hx

include inv dat in
/-- After the vacuum move, the tree of every vertex is well formed, its word is the leg word of its
    legs, and its decoders are among those of its shore. -/
theorem VacData.tree_ok' : ∀ v ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).verts,
    v.tree.WF (Kt.strand (st.C.shore v.root)) letters ∧
      v.tree.word (Kt.strand (st.C.shore v.root)) = st.legWord v.tree.legs ∧
      v.tree.DecsIn (decs (st.C.shore v.root)) := by
  intro v hv
  rcases OState.vacExit_mem_verts hv with h | rfl
  · exact inv.tree_ok v (dat.mem_other h)
  · exact dat.tree_ok inv

include inv dat in
/-- After the vacuum move, the leaves of all trees are distinct. -/
theorem VacData.leaves_nodup' :
    ((st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).verts.flatMap fun v => v.tree.leaves).Nodup := by
  have h := inv.leaves_nodup
  rw [dat.verts] at h
  show ((pre ++ ⟨v₀, ds, st.vacTree T₀ r M a₁ a₂⟩ :: post).flatMap fun v => v.tree.leaves).Nodup
  simp only [List.flatMap_append, List.flatMap_cons] at h ⊢
  rw [OState.vacTree_leaves]
  exact h

include inv dat in
/-- After the vacuum move, every tree carrying a mark is rooted on the left shore. -/
theorem VacData.marks_left : ∀ v ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).verts,
    (Sum.inr markOne ∈ v.tree.items ∨ Sum.inr markTwo ∈ v.tree.items) → st.C.shore v.root = false := by
  intro v hv hm
  rcases OState.vacExit_mem_verts hv with h | rfl
  · exact inv.marks_left v (dat.mem_other h) hm
  · have hm' : Sum.inr markOne ∈ (st.vacTree T₀ r M a₁ a₂).items ∨
        Sum.inr markTwo ∈ (st.vacTree T₀ r M a₁ a₂).items := hm
    rw [OState.vacTree_marks, OState.vacTree_marks] at hm'
    exact inv.marks_left ⟨v₀, ds, T₀⟩ dat.mem_rec hm'

include inv dat in
/-- The legs of the state together with the two new legs are distinct. -/
theorem VacData.legs_nodup : (st.legs ++ [a₁, a₂]).Nodup := by
  refine List.nodup_append.mpr ⟨inv.legs_nodup, by simp [dat.ne], fun n hn m hm e => ?_⟩
  subst e
  rcases List.mem_cons.mp hm with h | h
  · exact dat.fresh₁ (h ▸ hn)
  · exact dat.fresh₂ (List.mem_singleton.mp h ▸ hn)

include inv dat in
/-- After the vacuum move, the object legs are a permutation of the legs. -/
theorem VacData.legs_obj : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).objLegs.Perm
    (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).legs := by
  have hT := dat.tree_legs inv
  have old := inv.legs_obj
  rw [List.perm_iff_count] at old hT ⊢
  intro n
  have h₁ := old n
  have h₂ := hT n
  unfold OState.objLegs at h₁ ⊢
  rw [dat.verts] at h₁
  change List.count n ((pre ++ ⟨v₀, ds, st.vacTree T₀ r M a₁ a₂⟩ :: post).flatMap (fun v => v.tree.legs) ++
    st.blacks.flatten.flatMap (fun e => st.deco.fringeLegs e) ++
    (treePieces st.pieces).flatMap CTree.legs) = List.count n (st.legs ++ [a₁, a₂])
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at h₁ h₂ ⊢
  omega

include dat in
/-- The vacuum move keeps the marked piece. -/
theorem VacData.markedP : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).markedP = st.markedP := by
  funext d
  apply propext
  unfold OState.markedP
  constructor
  · rintro ⟨v, hv, hd, hm⟩
    rcases OState.vacExit_mem_verts hv with h | rfl
    · exact ⟨v, dat.mem_other h, hd, hm⟩
    · have hm' : Sum.inr markOne ∈ (st.vacTree T₀ r M a₁ a₂).items ∨
          Sum.inr markTwo ∈ (st.vacTree T₀ r M a₁ a₂).items := hm
      rw [OState.vacTree_marks, OState.vacTree_marks] at hm'
      exact ⟨_, dat.mem_rec, hd, hm'⟩
  · rintro ⟨v, hv, hd, hm⟩
    rw [dat.verts] at hv
    rcases List.mem_append.mp hv with h | h
    · exact ⟨v, List.mem_append_left _ h, hd, hm⟩
    rcases List.mem_cons.mp h with rfl | h
    · have hm' : Sum.inr markOne ∈ T₀.items ∨ Sum.inr markTwo ∈ T₀.items := hm
      rw [← OState.vacTree_marks (st := st) (r := r) (M := M) (a₁ := a₁) (a₂ := a₂) markOne,
        ← OState.vacTree_marks (st := st) (r := r) (M := M) (a₁ := a₁) (a₂ := a₂) markTwo] at hm'
      exact ⟨⟨v₀, ds, st.vacTree T₀ r M a₁ a₂⟩, List.mem_append_right _ List.mem_cons_self, hd, hm'⟩
    · exact ⟨v, List.mem_append_right _ (List.mem_cons_of_mem _ h), hd, hm⟩

end Inv

/-! ### The regions after the vacuum step -/

section Regions

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {vac : Letter → ℕ → ℂ} {pre post : List (VRec D)}
  {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} {M : Letter} {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ}
  (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd)

include inv in
/-- The two darts of the edge after the corner lie on the same face. -/
theorem VacData.left_iff {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) :
    st.S.left (st.S.left r) ∈ L ↔ st.S.right (st.S.left r) ∈ L := by
  have cyc : IsCycleList (facePerm st.S) L := by
    rcases List.mem_append.mp hL with h | h
    · exact (inv.records.whiteCycle L h).1
    · exact (inv.records.outerCycle L h).1
  have hφ : facePerm st.S (st.S.right (st.S.left r)) = st.S.left (st.S.left r) := by
    show st.S.left (st.S.right (st.S.right (st.S.left r))) = _
    rw [st.C.pairInvolutive]
  constructor
  · intro h
    have := cyc.inv_apply_mem h
    rwa [show (facePerm st.S)⁻¹ (st.S.left (st.S.left r)) = st.S.right (st.S.left r) by
      rw [Equiv.Perm.inv_eq_iff_eq, hφ]] at this
  · intro h
    have := cyc.apply_mem h
    rwa [hφ] at this

include inv dat in
/-- The disk is not an outer face. -/
theorem VacData.disk_inner {L : List D} (hL : L ∈ facePieces st.pieces) : st.S.left (st.S.left r) ∉ L := by
  intro h
  have hb := (VacData.left_iff inv (List.mem_append_right _ hL)).mp h
  obtain ⟨wd, hwd, hbd⟩ := dat.disk
  have flat := inv.records.faceNodup
  rw [List.flatten_append] at flat
  have h1 : st.S.right (st.S.left r) ∈ (st.blacks ++ st.whites.map (·.ds)).flatten :=
    List.mem_flatten.mpr ⟨wd.ds, List.mem_append_right _ (List.mem_map.mpr ⟨wd, hwd, rfl⟩), hbd⟩
  exact (List.nodup_append.mp flat).2.2 _ h1 _ (List.mem_flatten.mpr ⟨L, hL, hb⟩) rfl

include inv dat in
/-- **The map of an inner white face after the vacuum step**, read on the new legs: the disk reads `Φd` at the index
of `a₁`, the face of `r` gains the vacuum on `a₂`. -/
theorem VacData.white_value {w : WRec D} (hw : w ∈ st.whites) (ℓ ℓ' : ℕ → ℕ)
    (hℓ : ∀ n, n ≠ a₁ → n ≠ a₂ → ℓ' n = ℓ n) :
    OState.vacMap M a₁ a₂ Φd vac (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R
        ((itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)).map ℓ') =
      (if st.S.right (st.S.left r) ∈ w.ds then Φd ((itemLegs (st.deco.reading w.ds)).map ℓ) (ℓ' a₁)
        else w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)) * (if r ∈ w.ds then vac M (ℓ' a₂) else 1) := by
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have ch := dat.readChange inv hL
  have legs := inv.reading_legs hL
  have oldMap : ∀ X : List ℕ, (∀ n ∈ X, n ∈ st.legs) → X.map ℓ' = X.map ℓ := fun X hX =>
    List.map_congr_left fun n hn => hℓ n (fun e => dat.fresh₁ (e ▸ hX n hn)) (fun e => dat.fresh₂ (e ▸ hX n hn))
  by_cases hb : st.S.right (st.S.left r) ∈ w.ds
  · have hb' := (VacData.left_iff inv hL).mpr hb
    have hr : r ∉ w.ds := dat.apart w hw hb
    obtain ⟨A, B, h₁, h₂⟩ := ch.2.1 hb'
    rw [h₁] at legs
    have hA : a₁ ∉ itemLegs A := fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_left _ h))
    have hlegs : itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds) =
        itemLegs A ++ a₁ :: itemLegs B := by
      rw [h₂, itemLegs_append, itemLegs_append, show itemLegs [Sum.inl a₁] = [a₁] from rfl, List.append_assoc,
        List.singleton_append]
    rw [ite_eq_left hb, ite_eq_right hr, mul_one, hlegs]
    unfold OState.vacMap
    rw [ite_eq_left (List.mem_append_right _ List.mem_cons_self),
      List.idxOf_append_of_notMem hA, List.idxOf_cons_self, Nat.add_zero, List.map_append, List.map_cons,
      ← List.length_map (f := ℓ'), insertLeg_apply, ← List.map_append, h₁, itemLegs_append,
      oldMap _ (fun n hn => legs n (by rw [itemLegs_append]; exact hn))]
  · by_cases hr : r ∈ w.ds
    · obtain ⟨A, B, h₁, h₂⟩ := ch.2.2 hr
      rw [h₁] at legs
      have hA : a₂ ∉ itemLegs A := fun h =>
        dat.fresh₂ (legs a₂ (by rw [itemLegs_append]; exact List.mem_append_left _ h))
      have hlegs : itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds) =
          itemLegs A ++ [a₂] ++ itemLegs B := by
        rw [h₂, itemLegs_append, itemLegs_append]; rfl
      have n₁ : a₁ ∉ itemLegs A ++ [a₂] ++ itemLegs B := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨⟨fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_left _ h)), dat.ne⟩,
          fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_right _ h))⟩
      rw [ite_eq_right hb, ite_eq_left hr, hlegs]
      unfold OState.vacMap
      rw [ite_eq_right n₁, ite_eq_left (by simp), List.append_assoc, List.idxOf_append_of_notMem hA,
        List.singleton_append, List.idxOf_cons_self, Nat.add_zero, List.map_append, List.map_cons,
        ← List.length_map (f := ℓ'), ← List.singleton_append, ← List.append_assoc,
        PlaneMaps.insertF_apply (n := ((itemLegs A).map ℓ').length) (m := 1) _ _ _ [ℓ' a₂] _ rfl rfl,
        ← List.map_append, h₁, itemLegs_append, oldMap _ (fun n hn => legs n (by rw [itemLegs_append]; exact hn))]
      rfl
    · have hb' : st.S.left (st.S.left r) ∉ w.ds := fun h => hb ((VacData.left_iff inv hL).mp h)
      rw [ch.1 hb' hr, ite_eq_right hb, ite_eq_right hr, mul_one]
      unfold OState.vacMap
      rw [ite_eq_right (fun h => dat.fresh₁ (legs a₁ h)), ite_eq_right (fun h => dat.fresh₂ (legs a₂ h)),
        oldMap _ legs]

include inv dat in
/-- **The outer reading after the vacuum step**: kept when `r` lies on no outer face, `a₂` inserted when it does. -/
theorem VacData.outer_change :
    (r ∉ (facePieces st.pieces).flatten →
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading = st.frame.outerReading) ∧
    (r ∈ (facePieces st.pieces).flatten → ∃ A B, st.frame.outerReading = A ++ B ∧
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading = A ++ [Sum.inl a₂] ++ B) := by
  have hnd : (facePieces st.pieces).flatten.Nodup := by
    have h := inv.records.faceNodup
    rw [List.flatten_append] at h
    exact (List.nodup_append.mp h).2.1
  have hshape : (∃ P, st.frame.pieces = [P] ∧ Sum.inr markOne ∈ st.frame.dc.pieceReading P) ∨
      ∃ P₁ P₂, st.frame.pieces = [P₁, P₂] ∧ Sum.inr markOne ∈ st.frame.dc.pieceReading P₁ ∧
        Sum.inr markTwo ∈ st.frame.dc.pieceReading P₂ := by
    rcases inv.pieces_shape with ⟨P, hP, h1, -⟩ | ⟨P₁, P₂, hP, h1, h2⟩
    · exact Or.inl ⟨P, hP, h1⟩
    · exact Or.inr ⟨P₁, P₂, hP, h1, h2⟩
  refine outerReading_m2 (fr := st.frame) (fr' := (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame) (tr := id)
    (fun x hx => ⟨a₂, List.mem_singleton.mp hx⟩) (map_mapFace_id st.pieces).symm (fun L hL => ?_) hnd hshape
  have ch := dat.readChange inv (List.mem_append_right _ hL)
  have hb := dat.disk_inner inv hL
  exact ⟨fun hr => ch.1 hb hr, fun hr => ch.2.2 hr⟩

include inv dat in
/-- **The outer content after the vacuum step**, read on the new legs, gains the vacuum when `r` lies on an outer
face. -/
theorem VacData.outer_value (κ ℓ ℓ' : ℕ → ℕ) (hℓ : ∀ n, n ≠ a₁ → n ≠ a₂ → ℓ' n = ℓ n) :
    (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.outerVal Kt κ ℓ' =
      st.frame.outerVal Kt κ ℓ * (if r ∈ (facePieces st.pieces).flatten then vac M (ℓ' a₂) else 1) := by
  have hread := dat.outer_change inv
  have legs := inv.outer_legs
  have oldMap : ∀ X : List ℕ, (∀ n ∈ X, n ∈ st.legs) → X.map ℓ' = X.map ℓ := fun X hX =>
    List.map_congr_left fun n hn => hℓ n (fun e => dat.fresh₁ (e ▸ hX n hn)) (fun e => dat.fresh₂ (e ▸ hX n hn))
  have hpv : ((st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.pieces.map fun P => pieceVal Kt P κ ℓ').prod =
      (st.frame.pieces.map fun P => pieceVal Kt P κ ℓ).prod := by
    show (st.pieces.map fun P => pieceVal Kt P κ ℓ').prod = (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod
    congr 1
    refine List.map_congr_left fun P hP => ?_
    cases P with
    | face L => rfl
    | tree m t =>
        simp only [pieceVal]
        exact CTree.val_congr_legs t _ κ fun n hn => hℓ n (fun e => dat.fresh₁ (e ▸ inv.piece_legs hP n hn))
          (fun e => dat.fresh₂ (e ▸ inv.piece_legs hP n hn))
  have hnew : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.outerReading =
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading := rfl
  simp only [Frame.outerVal, hpv]
  show _ * OState.vacMap M a₁ a₂ Φd vac (itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading)
    st.outerMap ((itemLegs (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.outerReading).map ℓ') = _
  rw [hnew]
  by_cases hr : r ∈ (facePieces st.pieces).flatten
  · obtain ⟨A, B, e₁, e₂⟩ := hread.2 hr
    rw [e₁] at legs
    have hA : a₂ ∉ itemLegs A := fun h => dat.fresh₂ (legs a₂ (by rw [itemLegs_append]; exact List.mem_append_left _ h))
    have n₁ : a₁ ∉ itemLegs (A ++ [Sum.inl a₂] ++ B) := by
      rw [itemLegs_append, itemLegs_append]
      simp only [List.mem_append, not_or]
      exact ⟨⟨fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_left _ h)),
        by simp [itemLegs, dat.ne]⟩,
        fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_right _ h))⟩
    rw [e₂, ite_eq_left hr]
    unfold OState.vacMap
    have hlegs : itemLegs (A ++ [Sum.inl a₂] ++ B) = itemLegs A ++ [a₂] ++ itemLegs B := by
      rw [itemLegs_append, itemLegs_append]; rfl
    rw [ite_eq_right n₁, hlegs, ite_eq_left (by simp), List.append_assoc, List.idxOf_append_of_notMem hA,
      List.singleton_append, List.idxOf_cons_self, Nat.add_zero, List.map_append, List.map_cons,
      ← List.length_map (f := ℓ'), ← List.singleton_append, ← List.append_assoc,
      PlaneMaps.insertF_apply (n := ((itemLegs A).map ℓ').length) (m := 1) _ _ _ [ℓ' a₂] _ rfl rfl,
      ← List.map_append, oldMap _ (fun n hn => legs n (by rw [itemLegs_append]; exact hn)), e₁, itemLegs_append]
    simp only [vacState, List.headD_cons]
    rw [show st.frame.outerMap = st.outerMap from rfl]
    ring
  · rw [hread.1 hr, ite_eq_right hr, mul_one]
    unfold OState.vacMap
    rw [ite_eq_right (fun h => dat.fresh₁ (legs a₁ h)), ite_eq_right (fun h => dat.fresh₂ (legs a₂ h)),
      oldMap _ legs]
    rfl

end Regions

/-! ### The invariant and the step -/

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {vac : Letter → ℕ → ℂ} {pre post : List (VRec D)}
  {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} {M : Letter} {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ}
  (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd)

include inv dat in
/-- **The region maps after the vacuum step are plane.** -/
theorem VacData.region_mem : ∀ w' ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).whites,
    PM.mem ((st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).legWord
      (itemLegs ((st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco.reading w'.ds))) w'.R := by
  intro w' hw'
  change w' ∈ st.whites.map (fun w => (⟨w.ds, OState.vacMap M a₁ a₂ Φd vac
    (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R⟩ : WRec D)) at hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have ch := dat.readChange inv hL
  have old := inv.region_mem w hw
  have legs := inv.reading_legs hL
  change PM.mem ((itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)).map st.ltr)
    (OState.vacMap M a₁ a₂ Φd vac (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R)
  change PM.mem ((itemLegs (st.deco.reading w.ds)).map st.ltr) w.R at old
  by_cases hb : st.S.right (st.S.left r) ∈ w.ds
  · have hb' := (VacData.left_iff inv hL).mpr hb
    obtain ⟨A, B, h₁, h₂⟩ := ch.2.1 hb'
    have hmem : a₁ ∈ itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds) := by
      rw [h₂, itemLegs_append, itemLegs_append]; simp [itemLegs]
    unfold OState.vacMap
    rw [ite_eq_left hmem]
    exact dat.disk_plane w hw hb
  · by_cases hr : r ∈ w.ds
    · obtain ⟨A, B, h₁, h₂⟩ := ch.2.2 hr
      rw [h₁] at old legs
      have hA : a₂ ∉ itemLegs A := fun h =>
        dat.fresh₂ (legs a₂ (by rw [itemLegs_append]; exact List.mem_append_left _ h))
      have hlegs : itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds) =
          itemLegs A ++ [a₂] ++ itemLegs B := by
        rw [h₂, itemLegs_append, itemLegs_append]; rfl
      have n₁ : a₁ ∉ itemLegs A ++ [a₂] ++ itemLegs B := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨⟨fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_left _ h)), dat.ne⟩,
          fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_right _ h))⟩
      rw [hlegs]
      unfold OState.vacMap
      rw [ite_eq_right n₁, ite_eq_left (by simp), List.append_assoc, List.idxOf_append_of_notMem hA,
        List.singleton_append, List.idxOf_cons_self, Nat.add_zero, ← List.singleton_append, ← List.append_assoc,
        List.map_append, List.map_append, show [a₂].map st.ltr = [M] by simp [dat.ltr₂]]
      rw [itemLegs_append, List.map_append] at old
      have key := PlaneMaps.insert' PM old dat.vac_plane
      rw [List.length_map] at key
      exact key
    · have hb' : st.S.left (st.S.left r) ∉ w.ds := fun h => hb ((VacData.left_iff inv hL).mp h)
      rw [ch.1 hb' hr]
      unfold OState.vacMap
      rw [ite_eq_right (fun h => dat.fresh₁ (legs a₁ h)), ite_eq_right (fun h => dat.fresh₂ (legs a₂ h))]
      exact old

include inv dat in
/-- **The inner white faces after the vacuum step keep no mark.** -/
theorem VacData.inner_marks : ∀ w' ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).whites,
    Sum.inr markOne ∉ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco.reading w'.ds ∧
      Sum.inr markTwo ∉ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco.reading w'.ds := by
  intro w' hw'
  change w' ∈ st.whites.map (fun w => (⟨w.ds, OState.vacMap M a₁ a₂ Φd vac
    (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R⟩ : WRec D)) at hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have ch := dat.readChange inv hL
  obtain ⟨n1, n2⟩ := inv.inner_marks w hw
  change Sum.inr markOne ∉ (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds ∧
    Sum.inr markTwo ∉ (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds
  by_cases hb : st.S.left (st.S.left r) ∈ w.ds
  · obtain ⟨A, B, h₁, h₂⟩ := ch.2.1 hb
    rw [h₂]
    rw [h₁] at n1 n2
    simp only [List.mem_append, List.mem_singleton, not_or, reduceCtorEq, not_false_eq_true, and_true] at n1 n2 ⊢
    exact ⟨n1, n2⟩
  · by_cases hr : r ∈ w.ds
    · obtain ⟨A, B, h₁, h₂⟩ := ch.2.2 hr
      rw [h₂]
      rw [h₁] at n1 n2
      simp only [List.mem_append, List.mem_singleton, not_or, reduceCtorEq, not_false_eq_true, and_true] at n1 n2 ⊢
      exact ⟨n1, n2⟩
    · rw [ch.1 hb hr]
      exact ⟨n1, n2⟩

include inv dat in
/-- The vacuum move keeps every mark of a piece reading. -/
theorem VacData.pieceReading_marks {P : Piece D} (hP : P ∈ st.pieces) {k : ℕ}
    (hk : Sum.inr k ∈ st.deco.pieceReading P) :
    Sum.inr k ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco.pieceReading P := by
  cases P with
  | face L =>
      have hLf : L ∈ facePieces st.pieces := mem_facePieces hP
      have hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_right _ hLf
      have ch := dat.readChange inv hL
      have hb := dat.disk_inner inv hLf
      change Sum.inr k ∈ st.deco.reading L at hk
      change Sum.inr k ∈ (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L
      by_cases hr : r ∈ L
      · obtain ⟨A, B, h₁, h₂⟩ := ch.2.2 hr
        rw [h₂]
        rw [h₁] at hk
        simp only [List.mem_append] at hk ⊢
        (first | (clear * -; tauto) | tauto)
      · rw [ch.1 hb hr]
        exact hk
  | tree m t => exact hk

include inv dat in
/-- After the vacuum move there is either one piece, whose reading contains both marks, or two
    pieces, the first containing the first mark and the second the second mark. -/
theorem VacData.pieces_shape :
    (∃ P, (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).pieces = [P] ∧
      Sum.inr markOne ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco.pieceReading P ∧
      Sum.inr markTwo ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco.pieceReading P) ∨
    ∃ P₁ P₂, (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).pieces = [P₁, P₂] ∧
      Sum.inr markOne ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco.pieceReading P₁ ∧
      Sum.inr markTwo ∈ (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco.pieceReading P₂ := by
  rcases inv.pieces_shape with ⟨P, hP, h1, h2⟩ | ⟨P₁, P₂, hP, h1, h2⟩
  · have mem : P ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    exact .inl ⟨P, hP, dat.pieceReading_marks inv mem h1, dat.pieceReading_marks inv mem h2⟩
  · have mem₁ : P₁ ∈ st.pieces := by rw [hP]; exact List.mem_cons_self
    have mem₂ : P₂ ∈ st.pieces := by rw [hP]; exact List.mem_cons_of_mem _ List.mem_cons_self
    exact .inr ⟨P₁, P₂, hP, dat.pieceReading_marks inv mem₁ h1, dat.pieceReading_marks inv mem₂ h2⟩

include inv dat in
/-- **The outer content after the vacuum step is plane.** -/
theorem VacData.outer_ok : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).OuterPlane Kt PM := by
  have hread := dat.outer_change inv
  have legs := inv.outer_legs
  have hnew : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.outerReading =
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading := rfl
  have hmap : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).outerMap = OState.vacMap M a₁ a₂ Φd vac
      (itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading) st.outerMap := rfl
  have old := inv.outer_ok
  unfold OState.OuterPlane at old ⊢
  have hp : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).pieces = st.pieces := rfl
  rw [hp]
  -- the new outer map
  have form : ∀ (A B : List Item), st.frame.outerReading = A ++ B →
      (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading = A ++ [Sum.inl a₂] ++ B →
      OState.vacMap M a₁ a₂ Φd vac (itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading)
        st.outerMap = PlaneMaps.insertF (itemLegs A).length [a₂].length st.outerMap (vacState vac M) := by
    intro A B e₁ e₂
    rw [e₁] at legs
    have hA : a₂ ∉ itemLegs A := fun h => dat.fresh₂ (legs a₂ (by rw [itemLegs_append]; exact List.mem_append_left _ h))
    have hlegs : itemLegs (A ++ [Sum.inl a₂] ++ B) = itemLegs A ++ [a₂] ++ itemLegs B := by
      rw [itemLegs_append, itemLegs_append]; rfl
    have n₁ : a₁ ∉ itemLegs A ++ [a₂] ++ itemLegs B := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_left _ h)), dat.ne⟩,
        fun h => dat.fresh₁ (legs a₁ (by rw [itemLegs_append]; exact List.mem_append_right _ h))⟩
    rw [e₂, hlegs]
    unfold OState.vacMap
    rw [ite_eq_right n₁, ite_eq_left (by simp), List.append_assoc, List.idxOf_append_of_notMem hA,
      List.singleton_append, List.idxOf_cons_self, Nat.add_zero]
    rfl
  have keep : r ∉ (facePieces st.pieces).flatten →
      OState.vacMap M a₁ a₂ Φd vac (itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading)
        st.outerMap = st.outerMap := by
    intro hr
    rw [hread.1 hr]
    unfold OState.vacMap
    rw [ite_eq_right (fun h => dat.fresh₁ (legs a₁ h)), ite_eq_right (fun h => dat.fresh₂ (legs a₂ h))]
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, -, -⟩
  · simp only [hP] at old ⊢
    obtain ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩ := old
    rw [hnew, hmap]
    change PM.mem (((itemLegs st.frame.outerReading).take k).map st.ltr) g₁ at h₁
    change PM.mem (((itemLegs st.frame.outerReading).drop k).map st.ltr) g₂ at h₂
    change ∃ (k' : ℕ) (g₁' g₂' : List ℕ → ℂ),
      k' = (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading.takeWhile
        fun x => decide (x ≠ Sum.inr markTwo))).length ∧
      PM.mem (((itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading).take k').map st.ltr) g₁' ∧
      PM.mem (((itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading).drop k').map st.ltr) g₂' ∧
      ∀ l, OState.vacMap M a₁ a₂ Φd vac (itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading)
        st.outerMap l = g₁' (l.take k') * g₂' (l.drop k')
    by_cases hr : r ∈ (facePieces st.pieces).flatten
    · obtain ⟨A, B, e₁, e₂⟩ := hread.2 hr
      rw [form A B e₁ e₂, e₂]
      rw [e₁] at hk h₁ h₂
      exact split_insertF PM (blk := [a₂]) (by simp [dat.ltr₂]) dat.vac_plane A B hk h₁ h₂ hR
    · rw [keep hr, hread.1 hr]
      exact ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩
  · simp only [hP] at old ⊢
    rw [hnew, hmap]
    change PM.mem ((itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading).map st.ltr)
      (OState.vacMap M a₁ a₂ Φd vac (itemLegs (st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading)
        st.outerMap)
    change PM.mem ((itemLegs st.frame.outerReading).map st.ltr) st.outerMap at old
    by_cases hr : r ∈ (facePieces st.pieces).flatten
    · obtain ⟨A, B, e₁, e₂⟩ := hread.2 hr
      rw [form A B e₁ e₂, e₂]
      rw [e₁, itemLegs_append, List.map_append] at old
      have key := PlaneMaps.insert' PM old dat.vac_plane
      rw [List.length_map] at key
      rw [itemLegs_append, itemLegs_append, List.map_append, List.map_append,
        show itemLegs [Sum.inl a₂] = [a₂] from rfl, show [a₂].map st.ltr = [M] by simp [dat.ltr₂]]
      exact key
    · rw [keep hr, hread.1 hr]
      exact old

include inv dat in
/-- **The invariant after the vacuum step** (Section 14). -/
theorem StateInv.vacExit : StateInv Kt letters decs PM (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac) where
  records := by
    have h := inv.records
    have hv : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).verts.map (fun v => (v.root, v.ds)) =
        st.verts.map (fun v => (v.root, v.ds)) := by
      show (pre ++ ⟨v₀, ds, st.vacTree T₀ r M a₁ a₂⟩ :: post).map _ = _
      rw [dat.verts]
      simp
    have hw : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).whites.map (·.ds) = st.whites.map (·.ds) := by
      show (st.whites.map fun w => (⟨w.ds, OState.vacMap M a₁ a₂ Φd vac
        (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R⟩ : WRec D)).map (·.ds) = _
      rw [List.map_map]
      rfl
    rw [← hv, ← hw] at h
    exact h
  cname_inj := inv.cname_inj
  cname_mark := inv.cname_mark
  corners := inv.corners
  items := dat.items inv
  seg_items := VacData.seg_items inv
  tree_ok := dat.tree_ok' inv
  leaves_nodup := dat.leaves_nodup' inv
  marks_left := dat.marks_left inv
  fringe_ok := inv.fringe_ok
  piece_ok := inv.piece_ok
  legs_nodup := dat.legs_nodup inv
  legs_obj := dat.legs_obj inv
  region_mem := dat.region_mem inv
  inner_marks := dat.inner_marks inv
  pieces_shape := dat.pieces_shape inv
  outer_ok := dat.outer_ok inv
  sel := by
    show OpenSelectorData st.S st.C st.OuterP (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).markedP
    rw [dat.markedP]
    exact inv.sel

end Step

/-! ### The vacuum step of the frames -/

/-- A product over a list with one marked element, whose factor is a sum, is the sum of the products with a term of
that sum in its place. -/
theorem prod_ite_sum {α : Type} (n : ℕ) (p : α → Prop) [DecidablePred p] (f : α → ℂ) (g : α → ℕ → ℂ)
    (c : ℕ → ℂ) (A B : List α) (x : α) (hx : p x) (hAB : ∀ y ∈ A ++ B, ¬ p y)
    (hf : f x = ∑ a : Fin n, g x a.val * c a.val) :
    ((A ++ x :: B).map f).prod =
      ∑ a : Fin n, ((A ++ x :: B).map fun y => if p y then g y a.val else f y).prod * c a.val := by
  have hA : ∀ a : ℕ, (A.map fun y => if p y then g y a else f y) = A.map f := fun a =>
    List.map_congr_left fun y hy => ite_eq_right (hAB y (List.mem_append_left _ hy))
  have hB : ∀ a : ℕ, (B.map fun y => if p y then g y a else f y) = B.map f := fun a =>
    List.map_congr_left fun y hy => ite_eq_right (hAB y (List.mem_append_right _ hy))
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hA, hB, ite_eq_left hx, hf,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The regions of a vacuum step at the index `a` of the leg of the disk: the disk read by `Φd` at `a`, the other
inner white faces, and the outer content. -/
def OState.vacPhi (Kt : OpenKit) (st : OState D) (r : D) (Φd : List ℕ → ℕ → ℂ) (κ ℓ : ℕ → ℕ) (a : ℕ) : ℂ :=
  (st.whites.map fun w => if st.S.right (st.S.left r) ∈ w.ds then Φd ((itemLegs (st.deco.reading w.ds)).map ℓ) a
    else w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod * st.frame.outerVal Kt κ ℓ

section Frames

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {vac : Letter → ℕ → ℂ} {pre post : List (VRec D)}
  {v₀ : D} {ds : List D} {T₀ : CTree} {r : D} {M : Letter} {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ}
  (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd)

include inv in
/-- The inner white faces hold each dart once. -/
theorem StateInv.whites_nodup : (st.whites.flatMap (·.ds)).Nodup := by
  have h := inv.records.faceNodup
  rw [List.flatten_append, List.flatten_append] at h
  rw [List.flatMap_def]
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

include inv dat in
/-- **The disk is one inner white face**: the inner white faces split around it. -/
theorem VacData.disk_split : ∃ A B wd, st.whites = A ++ wd :: B ∧ st.S.right (st.S.left r) ∈ wd.ds ∧
    ∀ w ∈ A ++ B, st.S.right (st.S.left r) ∉ w.ds := by
  obtain ⟨wd, hwd, hbd⟩ := dat.disk
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hwd
  refine ⟨A, B, wd, hAB, hbd, fun w hw hbw => ?_⟩
  have nd := inv.whites_nodup
  rw [hAB, List.flatMap_append, List.flatMap_cons] at nd
  rcases List.mem_append.mp hw with h | h
  · exact (List.nodup_append.mp nd).2.2 _ (List.mem_flatMap.mpr ⟨w, h, hbw⟩) _ (List.mem_append_left _ hbd) rfl
  · exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 _ hbd _ (List.mem_flatMap.mpr ⟨w, h, hbw⟩) rfl

include inv dat in
/-- **The face of `r` is white**: an inner white face or an outer face, not both. -/
theorem VacData.r_face : ((∃ w ∈ st.whites, r ∈ w.ds) ∨ r ∈ (facePieces st.pieces).flatten) ∧
    ¬ ((∃ w ∈ st.whites, r ∈ w.ds) ∧ r ∈ (facePieces st.pieces).flatten) := by
  have colour : st.C.faceColour r = false := by
    have h := dat.c_white
    change st.C.faceColour (st.S.left (st.S.left⁻¹ r)) = false at h
    simpa using h
  have cov := inv.records.face_cover r
  have nd := inv.records.faceNodup
  rw [List.flatten_append, List.flatten_append] at cov nd
  constructor
  · rcases List.mem_append.mp cov with h | h
    · rcases List.mem_append.mp h with h | h
      · exfalso
        obtain ⟨L, hL, hrL⟩ := List.mem_flatten.mp h
        rw [(inv.records.blackCycle L hL).2 r hrL] at colour
        exact absurd colour (by decide)
      · obtain ⟨L, hL, hrL⟩ := List.mem_flatten.mp h
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
        exact .inl ⟨w, hw, hrL⟩
    · exact .inr h
  · rintro ⟨⟨w, hw, hrw⟩, ho⟩
    exact (List.nodup_append.mp nd).2.2 r (List.mem_append_right _
      (List.mem_flatten.mpr ⟨w.ds, List.mem_map.mpr ⟨w, hw, rfl⟩, hrw⟩)) r ho rfl

include inv dat in
/-- **The regions after the vacuum step**: the disk read with the leg `a₁`, times the vacuum on `a₂`. -/
theorem VacData.region (κ ℓ ℓ' : ℕ → ℕ) (hℓ : ∀ n, n ≠ a₁ → n ≠ a₂ → ℓ' n = ℓ n) :
    (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.regionProd ℓ' *
      (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.outerVal Kt κ ℓ' =
    st.vacPhi Kt r Φd κ ℓ (ℓ' a₁) * vac M (ℓ' a₂) := by
  have hreg : (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame.regionProd ℓ' =
      (st.whites.map fun w => OState.vacMap M a₁ a₂ Φd vac
        (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R
          ((itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)).map ℓ')).prod := by
    show ((st.whites.map fun w => (⟨w.ds, OState.vacMap M a₁ a₂ Φd vac
      (itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R⟩ : WRec D)).map
        fun w => w.R ((itemLegs ((st.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)).map ℓ')).prod = _
    rw [List.map_map]
    rfl
  rw [hreg, List.map_congr_left fun w hw => dat.white_value inv hw ℓ ℓ' hℓ, List.prod_map_mul,
    prod_ite_single (·.ds) r _ st.whites inv.whites_nodup, dat.outer_value inv κ ℓ ℓ' hℓ]
  unfold OState.vacPhi
  obtain ⟨one, two⟩ := dat.r_face inv
  by_cases hW : ∃ w ∈ st.whites, r ∈ w.ds
  · have hO : r ∉ (facePieces st.pieces).flatten := fun h => two ⟨hW, h⟩
    rw [ite_eq_left hW, ite_eq_right hO]
    ring
  · have hO : r ∈ (facePieces st.pieces).flatten := one.resolve_left hW
    rw [ite_eq_right hW, ite_eq_left hO]
    ring

include inv dat in
/-- **The regions before the vacuum step**: the disk is the sum of its terms `Φd(·, a) ω_M(a)`. -/
theorem VacData.region_old (κ ℓ : ℕ → ℕ) :
    st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ =
      ∑ a : Fin (Kt.dim M.1), st.vacPhi Kt r Φd κ ℓ a.val * vac M a.val := by
  obtain ⟨A, B, wd, hAB, hbd, hrest⟩ := dat.disk_split inv
  have hwd : wd ∈ st.whites := by rw [hAB]; exact List.mem_append_right _ List.mem_cons_self
  have hreg : st.frame.regionProd ℓ = (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod :=
    rfl
  have key := prod_ite_sum (Kt.dim M.1) (fun w : WRec D => st.S.right (st.S.left r) ∈ w.ds)
    (fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)) (fun w a => Φd ((itemLegs (st.deco.reading w.ds)).map ℓ) a)
    (vac M) A B wd hbd hrest (dat.disk_old wd hwd hbd _)
  rw [← hAB] at key
  rw [hreg, key, Finset.sum_mul]
  unfold OState.vacPhi
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The vacuum step of the frames** read on the vacuum step of the state. -/
def VacData.step (inv : StateInv Kt letters decs PM st)
    (dat : VacData Kt letters PM vac st pre post v₀ ds T₀ r M a₁ a₂ Φd) :
    VacStep Kt (st.C.shore v₀) vac st.frame (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).frame where
  pre := pre
  post := post
  v₀ := v₀
  ds := ds
  T₀ := T₀
  k := st.cname r
  M := M
  a₁ := a₁
  a₂ := a₂
  Φ := st.vacPhi Kt r Φd
  verts := dat.verts
  verts' := rfl
  blacks' := rfl
  right' := rfl
  shore' := rfl
  cname' := rfl
  fringes' := rfl
  corners' := rfl
  legs' := rfl
  ltr_old := fun _ _ => rfl
  dim₁ := by
    show (st.ltr a₁).1 = M.1
    rw [dat.ltr₁]
  dim₂ := by
    show (st.ltr a₂).1 = M.1
    rw [dat.ltr₂]
  shore_v := rfl
  leaf_k := dat.leaf_k inv
  leaves_nodup := dat.leaves_nodup inv
  root_k := fun e => by
    have hv₀ : v₀ = r := inv.cname_inj v₀ r (inv.root_black dat.mem_rec) dat.black e
    exact (List.nodup_cons.mp (inv.vert_nodup dat.mem_rec)).1 (by rw [hv₀]; exact dat.mem)
  root_corner := inv.cname_mem_corners (inv.root_black dat.mem_rec)
  k_corner := inv.cname_mem_corners dat.black
  a₁_ne_a₂ := dat.ne
  fresh_T := ⟨fun h => dat.fresh₁ (inv.tree_legs dat.mem_rec _ h), fun h => dat.fresh₂ (inv.tree_legs dat.mem_rec _ h)⟩
  fresh_verts := fun _ hv => ⟨fun h => dat.fresh₁ (inv.tree_legs (dat.mem_other hv) _ h),
    fun h => dat.fresh₂ (inv.tree_legs (dat.mem_other hv) _ h)⟩
  fresh_fringes := fun e => ⟨dat.fringe₁ e, dat.fringe₂ e⟩
  region := fun κ ℓ ℓ' h => dat.region inv κ ℓ ℓ' h
  region_old := fun κ ℓ => dat.region_old inv κ ℓ

include inv dat in
/-- **The value is kept when the vacuum of the disk leaves it across the stem of `r`** (for Theorem 14.10), the
vacuum being transparent for the passage of the strand of the stem. -/
theorem OState.value_vacExit
    (htr : IsNaturalState Kt.dim Kt.q (Kt.pass (st.C.shore v₀)) [M] (fun l => vac M (l.headD 0))) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).value Kt m₁ m₂ :=
  (dat.step inv).value_eq htr m₁ m₂

include inv dat in
/-- **The value is kept when the vacuum of a current of the other bank leaves the disk across the stem of `r`**: the
vacua of one bank pass the strand of the other shore (`VacOpposite`, Theorem 42.1, test 4). -/
theorem OState.value_vacExit_opp {bank : Bool → Letter → Prop} (hvo : VacOpposite Kt bank vac)
    (hM : bank (!st.C.shore v₀) M) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (st.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).value Kt m₁ m₂ := by
  have h := hvo _ M hM
  rw [Bool.not_not] at h
  exact OState.value_vacExit inv dat h m₁ m₂

end Frames

end SymPlGH.Decision.Even.Open

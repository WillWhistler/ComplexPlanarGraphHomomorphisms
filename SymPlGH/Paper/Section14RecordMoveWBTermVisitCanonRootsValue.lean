module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsFace
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeNames

/-!
# A face after the visit of every corner, its ghost roots removed (proof of Theorem 14.10, `The diagram`)

For a host visit of every corner of the host but `q`, read by names (`VisitFactsAll`), from `t` to `t'`: the strips of
the visits of the empty roots are ghosts of `t'` with its roots wrapped. A face reads such a ghost exactly when the
ghost has legs and its edge lies across the face (`VisitFactsAll.reads_ghost_iff`). Capping a region map of `t'` at
those ghosts gives the region map of `t` with the sides of the stack renamed to the outer sides of the visits that skip
the empty roots, times the cups between consecutive such visits read in the face (`VisitFactsAll.face_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14Record

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Readings of the unmarked state -/

section Readings

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t : OState D} (hu : UInv Kt letters decs PM t)

include hu in
/-- **The names read by a face are legs of the state.** -/
theorem uinv_reading_mem_legs {L : List D} (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces) :
    ∀ n ∈ itemLegs (t.deco.reading L), n ∈ t.legs := by
  intro n hn
  obtain ⟨w, hw, w', hw', hx⟩ := Deco.mem_reading (mem_itemLegs.mp hn)
  unfold Deco.entry at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
    rw [Sum.inl.inj e] at hm
    refine hu.legs_obj.subset ?_
    unfold OState.objLegs
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, uinv_right_black hu hL hw, hm⟩))
  · have hb : t.black (t.S.right w') = false := by rw [OState.black_right]; exact uinv_face_white hu hL w' hw'
    obtain ⟨v, hv, -, -, hnv⟩ := uinv_seg_leg_tree hu hb h
    exact uinv_tree_legs_mem hu hv hnv

include hu in
/-- **A leg of a white corner read by a face**: the face holds the dart across the corner. -/
theorem uinv_reading_seg {L : List D} (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces) {n : ℕ} {c : D}
    (hn : n ∈ itemLegs (t.deco.reading L)) (hc : t.black c = false) (hnc : Sum.inl n ∈ t.seg c) : t.S.right c ∈ L := by
  obtain ⟨w, hw, w', hw', hx⟩ := Deco.mem_reading (mem_itemLegs.mp hn)
  unfold Deco.entry at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
    rw [Sum.inl.inj e] at hm
    exact (uinv_seg_leg_not_fringe hu hc hnc (uinv_right_black hu hL hw) hm).elim
  · have hb : t.black (t.S.right w') = false := by rw [OState.black_right]; exact uinv_face_white hu hL w' hw'
    have e := uinv_seg_leg_unique hu hc hb hnc h
    show t.S.right c ∈ L
    rw [e, t.C.pairInvolutive]; exact hw'

end Readings

theorem valid_map_names_iff (dim : ℕ → ℕ) (ltr : ℕ → Letter) (N : List ℕ) (ℓ : ℕ → ℕ) :
    Valid dim (N.map ltr) (N.map ℓ) ↔ ∀ n ∈ N, ℓ n < dim (ltr n).1 := by
  unfold Valid
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]

theorem ghostStrip_legs (W : Word) (xy : List ℕ × List ℕ) : (ghostStrip W xy).legs = xy.1 ++ xy.2 := by
  simp [ghostStrip, CTree.legs, CForest.legs]

theorem ghostStrip_cupInd (W : Word) (xy : List ℕ × List ℕ) (ℓ : ℕ → ℕ) :
    (ghostStrip W xy).cupInd ℓ = joinVal xy.2 xy.1.reverse ℓ := by
  unfold ghostStrip
  rw [CTree.cupInd_strip W xy.1 xy.2 (.copy .nil) rfl]
  simp [CTree.cupInd, CTree.ghostFirst, CTree.ghostSecond]

/-! ## The ghosts read by a face -/

section Reads

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : UInv Kt letters decs PM t) (hu' : UInv Kt letters decs PM t')

theorem forall₂_mem_left_exists {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {a : α}, a ∈ l → ∃ b ∈ m, R a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons (a := x) (b := y) hxy r, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨y, List.mem_cons_self, hxy⟩
      · obtain ⟨b, hb, hab⟩ := forall₂_mem_left_exists r h
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

theorem VisitFactsAll.face_mem' (vf : VisitFactsAll Kt.dim t t' pl) {L : List D}
    (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces) : L ∈ t'.whites.map (·.ds) ++ facePieces t'.pieces := by
  rw [vf.pieces]
  rcases List.mem_append.mp hL with h | h
  · refine List.mem_append_left _ ?_
    obtain ⟨ws, p, f⟩ := vf.whites
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨w', hw', hww⟩ := forall₂_mem_left_exists f hw
    rw [hww.1]
    exact List.mem_map_of_mem (p.subset hw')
  · exact List.mem_append_right _ h

include vf hu hu' in
/-- **A face reading a leg of the strip of the visit of an empty root holds the root.** -/
theorem VisitFactsAll.ghost_read_face {L : List D} (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces)
    {f : Bool × (D × (List ℕ × List ℕ))} (hf : f ∈ t.hostEnt pl.L pl.fsd pl.csd) (hft : f.1 = true) {n : ℕ}
    (hn : n ∈ f.2.2.1 ++ f.2.2.2) (hnr : n ∈ itemLegs (t'.deco.reading L)) :
    t.S.right f.2.1 ∈ L := by
  obtain ⟨heL, hcs, hemp⟩ := hostEnt_flag hf hft
  set d := t.S.right f.2.1 with hd
  obtain ⟨v, hv, hr, ht⟩ := (t.emptyRoot_iff d).mp hemp
  have h2 : t.S.left (t.S.left d) = d := by rw [← hr]; exact uinv_emptyRoot_left_left hu hv ht
  have hS : t'.S = t.S := congrArg Sigma.fst vf.base
  have hL' := vf.face_mem' hL
  have hbd : t.black d = true := by
    have := (vf.csd_some d).mp (by rw [hcs]; rfl)
    exact vf.hostBlack _ this.1
  rcases List.mem_append.mp hn with hx | hy
  · -- the entering side lies in the white corner before the root
    have hc : t.black (t.S.left⁻¹ d) = false := by rw [OState.black_leftInv, hbd]; rfl
    have hseg : Sum.inl n ∈ t'.seg (t.S.left⁻¹ d) := by
      rw [vf.seg _ hc]
      unfold OState.visSeg OState.visX
      rw [show t.S.left (t.S.left⁻¹ d) = d by simp, hcs]
      simp [hx]
    have hc' : t'.black (t.S.left⁻¹ d) = false := by rw [OState.black_of_base vf.base]; exact hc
    have := uinv_reading_seg hu' hL' hnr hc' hseg
    rw [hS] at this
    have hm := (vf.hostCycle.apply_mem heL)
    -- the dart across the corner is followed by the root in the face walk
    have hcyc := (uinv_face_white hu hL)
    have hcl : IsCycleList (facePerm t.S) L := by
      rcases List.mem_append.mp hL with h | h
      · exact (hu.records.whiteCycle L h).1
      · exact (hu.records.outerCycle L h).1
    have := hcl.apply_mem this
    have e : facePerm t.S (t.S.right (t.S.left⁻¹ d)) = d := by
      show t.S.left (t.S.right (t.S.right (t.S.left⁻¹ d))) = d
      rw [t.C.pairInvolutive]; simp
    rw [e] at this
    exact this
  · -- the leaving side lies in the white corner after the root
    have hc : t.black (t.S.left d) = false := by
      have := OState.black_leftInv t (t.S.left d)
      rw [show t.S.left⁻¹ (t.S.left d) = d by simp, hbd] at this
      cases h : t.black (t.S.left d)
      · rfl
      · rw [h] at this; exact absurd this (by decide)
    have hseg : Sum.inl n ∈ t'.seg (t.S.left d) := by
      rw [vf.seg _ hc]
      unfold OState.visSeg OState.visY
      rw [show t.S.left⁻¹ (t.S.left d) = d by simp, hcs]
      simp [hy]
    have hc' : t'.black (t.S.left d) = false := by rw [OState.black_of_base vf.base]; exact hc
    have := uinv_reading_seg hu' hL' hnr hc' hseg
    rw [hS] at this
    have hcl : IsCycleList (facePerm t.S) L := by
      rcases List.mem_append.mp hL with h | h
      · exact (hu.records.whiteCycle L h).1
      · exact (hu.records.outerCycle L h).1
    have := hcl.apply_mem this
    have e : facePerm t.S (t.S.right (t.S.left d)) = d := by
      show t.S.left (t.S.right (t.S.right (t.S.left d))) = d
      rw [t.C.pairInvolutive]; exact h2
    rw [e] at this
    exact this

end Reads


/-! ## The ghosts read by a face, conversely -/

section Reads2

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : UInv Kt letters decs PM t)

theorem face_cycle (hu : UInv Kt letters decs PM t) {L : List D}
    (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces) : IsCycleList (facePerm t.S) L := by
  rcases List.mem_append.mp hL with h | h
  · exact (hu.records.whiteCycle L h).1
  · exact (hu.records.outerCycle L h).1

include vf hu in
/-- **A face across the edge of the visit of an empty root reads a leg of its strip**, when the strip has legs and the
host has visits other than those of empty roots. -/
theorem VisitFactsAll.ghost_read_of_face (hne : keptVisits (t.hostEnt pl.L pl.fsd pl.csd) ≠ []) {L : List D}
    (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces)
    {f : Bool × (D × (List ℕ × List ℕ))} (hf : f ∈ t.hostEnt pl.L pl.fsd pl.csd) (hft : f.1 = true)
    (hP : t.S.right f.2.1 ∈ L) (hs : visitSides f.2 ≠ []) :
    ∃ n ∈ f.2.2.1 ++ f.2.2.2, n ∈ itemLegs (t'.deco.reading L) := by
  set ent := t.hostEnt pl.L pl.fsd pl.csd with hent
  set P : D → Bool := fun e => L.any fun w => decide (t.S.right w = e) with hPdef
  have hcl := face_cycle hu hL
  have hPf : P f.2.1 = true := (any_right_iff t L f.2.1).mpr hP
  have hnext := vf.nextSame hu hcl
  -- the two sides have the length of the word
  have hdims := vf.sides_dims (fun n => Kt.dim (t.ltr n).1) (fun _ => rfl) f.2
    (by rw [← hostEnt_snd]; exact List.mem_map_of_mem hf)
  have hxy : f.2.2.1.length = f.2.2.2.length := by
    have h1 := congrArg List.length hdims.1
    have h2 := congrArg List.length hdims.2
    simp only [List.length_map, List.length_reverse] at h1 h2
    omega
  have hx : f.2.2.1 ≠ [] := fun h => hs (by
    have : f.2.2.2 = [] := List.eq_nil_of_length_eq_zero (by rw [← hxy, h]; rfl)
    simp [visitSides, h, this])
  have hy : f.2.2.2 ≠ [] := fun h => hs (by
    have : f.2.2.1 = [] := List.eq_nil_of_length_eq_zero (by rw [hxy, h]; rfl)
    simp [visitSides, h, this])
  -- a cup of the face holding a side of the strip
  have hcup : ∀ p : List ℕ × List ℕ, p ∈ faceCupsOf P (ent.map Prod.snd) → ∀ n ∈ p.1 ++ p.2,
      n ∈ itemLegs (t'.deco.reading L) := by
    intro p hp n hn
    have hnd : L.Nodup := hcl.2.1
    have hp' : p ∈ t.visFaceCups pl.L pl.fsd pl.csd L := by
      rw [hostEnt_snd] at hp
      exact (vf.visFaceCups_perm hnd).mem_iff.mpr hp
    exact (vf.reads L hL n).mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp', hn⟩))
  obtain ⟨E₁, E₂, hE⟩ := List.append_of_mem hf
  rcases List.eq_nil_or_concat E₁ with rfl | ⟨E₁', p, rfl⟩
  · cases E₂ with
    | nil =>
      exfalso; apply hne
      rw [hE]; simp [keptVisits, hft]
    | cons g E₂' =>
      have hPg : P g.2.1 = true := (hnext [] f g E₂' (by simpa using hE) hft).trans hPf
      obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hy
      refine ⟨n, List.mem_append_right _ hn, hcup (f.2.2.2, g.2.2.1.reverse) ?_ n (List.mem_append_left _ hn)⟩
      rw [hE]
      simp only [List.nil_append, List.map_cons]
      rw [faceCupsOf_cons_cons, ite_eq_left hPg]
      exact List.mem_append_left _ (List.mem_singleton_self _)
  · obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hx
    refine ⟨n, List.mem_append_left _ hn, hcup (p.2.2.2, f.2.2.1.reverse) ?_ n
      (List.mem_append_right _ (List.mem_reverse.mpr hn))⟩
    rw [hE, List.concat_eq_append]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    rw [faceCupsOf_append_cons, faceCupsOf_cons_cons, ite_eq_left hPf]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))

end Reads2


/-! ## The value of a face -/

theorem filter_sides_nonempty {α : Type} : ∀ (l : List (Bool × (α × (List ℕ × List ℕ)))),
    ((l.filter fun f => !(visitSides f.2).isEmpty).map Prod.snd).flatMap visitSides = (l.map Prod.snd).flatMap visitSides ∧
    ∀ ℓ : ℕ → ℕ, (((l.filter fun f => !(visitSides f.2).isEmpty).map Prod.snd).map
      fun a => joinVal a.2.2 a.2.1.reverse ℓ).prod = ((l.map Prod.snd).map fun a => joinVal a.2.2 a.2.1.reverse ℓ).prod
  | [] => ⟨rfl, fun _ => rfl⟩
  | f :: l => by
      obtain ⟨ih₁, ih₂⟩ := filter_sides_nonempty l
      cases h : (visitSides f.2).isEmpty
      · rw [List.filter_cons, ite_eq_left (by simp [h])]
        simp only [List.map_cons, List.flatMap_cons, List.prod_cons]
        exact ⟨by rw [ih₁], fun ℓ => by rw [ih₂ ℓ]⟩
      · have he : visitSides f.2 = [] := List.isEmpty_iff.mp h
        have hx : f.2.2.1 = [] := by simp [visitSides] at he; exact he.1
        have hy : f.2.2.2 = [] := by simp [visitSides] at he; exact he.2
        rw [List.filter_cons, ite_eq_right (by simp [h])]
        refine ⟨by rw [ih₁]; simp [List.flatMap_cons, he], fun ℓ => by rw [ih₂ ℓ]; simp [hx, hy, joinVal]⟩

section FaceValue

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {t t' : OState D} {pl : VisitPlan D} (vf : VisitFactsAll Kt.dim t t' pl)
  (hu : UInv Kt letters decs PM t) (hu' : UInv Kt letters decs PM t')
  (hng : ∀ v ∈ t.verts, v.tree.hasGhost = false) (hroot : ∀ v ∈ t.verts, v.tree.isGhost = true → v.tree = .copy .nil)
  (hT₀ : pl.T₀.gclean = pl.T₀ ∧ pl.T₀.ghosts = [] ∧ pl.T₀.isGhost = false)
  (hbl : ∀ e ∈ t'.blacks.flatten, (t'.fringes e).any fringeHasGhost = false)
  (hne : keptVisits (t.hostEnt pl.L pl.fsd pl.csd) ≠ [])

include vf hu hu' hng hroot hT₀ hbl hne in
/-- **The value of a face after the visit of every corner, its ghost roots removed** (proof of Theorem 14.10): the map
of the face capped at the strips of the visits of the empty roots, on the cleaned reading, is the map before the visit
with the sides of the stack renamed to the outer sides of the visits that skip the empty roots, times the cups between
consecutive such visits read in the face. -/
theorem VisitFactsAll.face_value_lists {L : List D} (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces)
    {N₁ N' Nt : List ℕ} (h₁ : ∀ n, n ∈ N₁ ↔ n ∈ itemLegs (t'.deco.reading L))
    (h' : ∀ n, n ∈ N' ↔ n ∈ itemLegs (t'.wrapRoot.canonBase.deco.reading L))
    (ht : ∀ n, n ∈ Nt ↔ n ∈ itemLegs (t.deco.reading L)) {R₁ R : List ℕ → ℂ}
    (hR : ∀ ℓ : ℕ → ℕ, Valid Kt.dim (N₁.map t.ltr) (N₁.map ℓ) →
      R₁ (N₁.map ℓ) = R (Nt.map ℓ) * joinsVal (t.visFaceCups pl.L pl.fsd pl.csd L) ℓ)
    (ℓ : ℕ → ℕ) (hv : Valid Kt.dim (N'.map t.ltr) (N'.map ℓ)) :
    ghostCapMap (fun n => Kt.dim (t'.wrapRoot.ltr n).1) t'.wrapRoot.ghostList N₁ N' R₁ (N'.map ℓ) =
      R (Nt.map (ℓ ∘ visitRen pl.ps (hostTagged t.S pl.L pl.fsd (pl.dropRoots t).csd))) *
        joinsVal (faceGapCups t.S (hostTagged t.S pl.L pl.fsd (pl.dropRoots t).csd) L) ℓ := by
  set ent := t.hostEnt pl.L pl.fsd pl.csd with hent
  set W := stackWord pl.ps with hW
  set P : D → Bool := fun e => L.any fun w => decide (t.S.right w = e) with hPdef
  set rng : ℕ → ℕ := fun n => Kt.dim (t.ltr n).1 with hrng
  set GS := (ghostsIn P ent).flatMap visitSides with hGS
  have hcl := face_cycle hu hL
  have hld : (fun n => Kt.dim (t'.wrapRoot.ltr n).1) = rng := by
    funext n; show Kt.dim (t'.ltr n).1 = _; rw [vf.ltr]
  have hv' := (valid_map_names_iff Kt.dim t.ltr N' ℓ).mp hv
  have hsnd := hostEnt_snd t pl.L pl.fsd pl.csd
  -- the names read after the visit: cleaned names or legs of the ghosts read in the face
  have hRL : ∀ n ∈ N₁, n ∈ N' ∨ n ∈ GS := by
    intro n hn
    have hn₀ : n ∈ itemLegs (t'.deco.reading L) := (h₁ n).mp hn
    rcases canonBase_names_sub t'.wrapRoot L n hn₀ with h | h
    · exact Or.inl ((h' n).mpr h)
    · right
      obtain ⟨g, hg, hng'⟩ := List.mem_flatMap.mp h
      have hgG := (List.mem_filter.mp hg).1
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp
        ((vf.ghostList_perm hu hng hroot hT₀ hbl).mem_iff.mp hgG)
      obtain ⟨hfe, hft⟩ := List.mem_filter.mp hf
      have hft' : f.1 = true := by simpa using hft
      rw [ghostStrip_legs] at hng'
      have hface := vf.ghost_read_face hu hu' hL hfe hft' hng' hn₀
      refine List.mem_flatMap.mpr ⟨f.2, List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfe, ?_⟩, rfl⟩, ?_⟩
      · simp only [Bool.and_eq_true]; exact ⟨hft', (any_right_iff t L f.2.1).mpr hface⟩
      · exact hng'
  -- the ghosts read in the face
  have hrd : readers (((ent.filter (·.1)).map fun f => ghostStrip W f.2.2)) N₁ =
      (ent.filter fun f => (f.1 && P f.2.1) && !(visitSides f.2).isEmpty).map fun f => ghostStrip W f.2.2 := by
    unfold readers
    rw [List.filter_map, List.filter_filter]
    congr 1
    refine List.filter_congr fun f hf => ?_
    cases hft : f.1
    · simp
    · simp only [Function.comp, Bool.and_true, Bool.true_and]
      rw [Bool.eq_iff_iff, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        ghostStrip_legs]
      constructor
      · rintro ⟨n, hn, hnr⟩
        have hnr' : n ∈ N₁ := by simpa using hnr
        refine ⟨(any_right_iff t L f.2.1).mpr (vf.ghost_read_face hu hu' hL hf hft hn ((h₁ n).mp hnr')), ?_⟩
        intro he
        have hx : f.2.2.1 = [] := by simp [visitSides] at he; exact he.1
        have hy : f.2.2.2 = [] := by simp [visitSides] at he; exact he.2
        rw [hx, hy] at hn; simp at hn
      · rintro ⟨hP, hs⟩
        obtain ⟨n, hn, hnr⟩ := vf.ghost_read_of_face hu hne hL hf hft ((any_right_iff t L f.2.1).mp hP) hs
        exact ⟨n, hn, by simpa using (h₁ n).mpr hnr⟩
  unfold ghostCapMap
  rw [hld, ghostCapV_perm rng (vf.ghostList_perm hu hng hroot hT₀ hbl) (uinv_ghostLegs_nodup (uinv_wrapRoot hu'))]
  unfold ghostCapV
  rw [hrd]
  obtain ⟨hs₁, hs₂⟩ := filter_sides_nonempty (ent.filter fun f => f.1 && P f.2.1)
  have hff : (ent.filter fun f => (f.1 && P f.2.1) && !(visitSides f.2).isEmpty) =
      ((ent.filter fun f => f.1 && P f.2.1).filter fun f => !(visitSides f.2).isEmpty) := by
    rw [List.filter_filter]; exact List.filter_congr fun f _ => Bool.and_comm _ _
  have e₁ : ((ent.filter fun f => (f.1 && P f.2.1) && !(visitSides f.2).isEmpty).map
      fun f => ghostStrip W f.2.2).flatMap CTree.legs = GS := by
    rw [hGS, ← hs₁, hff]
    simp only [List.flatMap_map, ghostStrip_legs]
    rfl
  rw [e₁]
  have e₂ : ∀ ℓ' : ℕ → ℕ, (((ent.filter fun f => (f.1 && P f.2.1) && !(visitSides f.2).isEmpty).map
      fun f => ghostStrip W f.2.2).map fun g => g.cupInd ℓ').prod =
      ((ghostsIn P ent).map fun a => joinVal a.2.2 a.2.1.reverse ℓ').prod := by
    intro ℓ'
    rw [← hs₂ ℓ', hff, List.map_map, List.map_map]
    simp only [Function.comp_def, ghostStrip_cupInd]
  simp only [e₂]
  -- the base off the summed names
  rw [sumVars_base_congr_on rng (N₁ ++ GS) (fun ℓ₁ ℓ₂ h => by
      rw [List.map_congr_left fun n hn => h n (List.mem_append_left _ hn)]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun a ha => joinVal_congr_names fun n hn => ?_)
      refine h n (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, ?_⟩))
      simp only [List.mem_append, List.mem_reverse, visitSides] at hn ⊢; tauto)
    GS _ ℓ (fun n hn hnG => by
      rcases List.mem_append.mp hn with hn | hn
      · rcases hRL n hn with h | h
        · exact assign_map_of_mem _ ℓ N' h
        · exact absurd h hnG
      · exact absurd hn hnG)]
  -- the map after the visit
  have hperm := vf.visFaceCups_perm hcl.2.1
  have e₃ : ∀ ℓ', Visits rng GS ℓ ℓ' →
      ((ghostsIn P ent).map fun a => joinVal a.2.2 a.2.1.reverse ℓ').prod * R₁ (N₁.map ℓ') =
      ((ghostsIn P ent).map fun a => joinVal a.2.2 a.2.1.reverse ℓ').prod *
        joinsVal (faceCupsOf P (ent.map Prod.snd)) ℓ' * R (Nt.map ℓ') := by
    intro ℓ' hvis
    rw [hR ℓ' ((valid_map_names_iff Kt.dim t.ltr N₁ ℓ').mpr fun n hn => by
      by_cases hnG : n ∈ GS
      · exact hvis.1 n hnG
      · rw [hvis.2 n hnG]
        exact hv' n ((hRL n hn).resolve_right hnG))]
    have hj : joinsVal (t.visFaceCups pl.L pl.fsd pl.csd L) ℓ' = joinsVal (faceCupsOf P (ent.map Prod.snd)) ℓ' := by
      unfold joinsVal; rw [hsnd]; exact (hperm.map _).prod_eq
    rw [hj]; ring
  rw [sumVars_congr_on rng GS _ _ ℓ e₃]
  -- the ghost visits dropped from the chain
  have hfg := sumVars_face_ghosts rng P ((stackWord pl.ps).map fun x => Kt.dim x.1) ent (fun ℓ' => R (Nt.map ℓ')) ℓ
    (vf.nextSame hu hcl) hne (by rw [hsnd]; exact vf.sides_nodup) (by rw [hsnd]; exact vf.sides_dims rng fun _ => rfl)
    (fun m hm hmG => by
      have hm' : m ∈ cupNames (t.visFaceCups pl.L pl.fsd pl.csd L) := by
        obtain ⟨p, hp, hmp⟩ := List.mem_flatMap.mp hm
        rw [hsnd] at hp
        exact List.mem_flatMap.mpr ⟨p, hperm.mem_iff.mpr hp, hmp⟩
      have hm₁ : m ∈ N₁ := (h₁ m).mpr ((vf.reads L hL m).mpr (Or.inr hm'))
      exact hv' m ((hRL m hm₁).resolve_right hmG))
    (fun ℓ₁ ℓ₂ h => by
      show R (Nt.map ℓ₁) = R (Nt.map ℓ₂)
      congr 1
      refine List.map_congr_left fun m hm => h m ?_ ?_ ?_
      · intro hi
        rw [hsnd] at hi
        exact vf.inner_fresh m hi (uinv_reading_mem_legs hu hL m ((ht m).mp hm))
      · rintro hX ⟨f, hf, hft, hfP⟩
        have hfe : f ∈ ent := List.mem_of_mem_head? hf
        have hX' : m ∈ f.2.2.1 := by
          cases hc : ent with
          | nil => rw [hc] at hf; simp at hf
          | cons g gs =>
            rw [hc] at hf hX
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf
            rw [← hf]; exact hX
        have hm₁ := (vf.reads L hL m).mpr (Or.inl ((ht m).mp hm))
        have := vf.ghost_read_face hu hu' hL hfe hft (List.mem_append_left _ hX') hm₁
        have h2 : (L.any fun w => decide (t.S.right w = f.2.1)) = true := (any_right_iff t L f.2.1).mpr this
        have h3 : (L.any fun w => decide (t.S.right w = f.2.1)) = false := hfP
        rw [h2] at h3
        exact absurd h3 (by decide)
      · rintro hY ⟨f, hf, hft, hfP⟩
        have hfe : f ∈ ent := List.mem_of_getLast? hf
        have hY' : m ∈ f.2.2.2 := by
          rcases List.eq_nil_or_concat ent with hc | ⟨es, g, hc⟩
          · rw [hc] at hf; simp at hf
          · rw [List.concat_eq_append] at hc
            rw [hc] at hf hY
            rw [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hf
            rw [List.map_append, List.map_singleton, lastSide_concat] at hY
            rw [← hf]; exact hY
        have hm₁ := (vf.reads L hL m).mpr (Or.inl ((ht m).mp hm))
        have := vf.ghost_read_face hu hu' hL hfe hft (List.mem_append_right _ hY') hm₁
        have h2 : (L.any fun w => decide (t.S.right w = f.2.1)) = true := (any_right_iff t L f.2.1).mpr this
        have h3 : (L.any fun w => decide (t.S.right w = f.2.1)) = false := hfP
        rw [h2] at h3
        exact absurd h3 (by decide))
  rw [hfg, hostEnt_keep, hsnd, vf.outer_eq, mul_comm]
  rfl

end FaceValue

end SymPlGH.Decision.Even.Open

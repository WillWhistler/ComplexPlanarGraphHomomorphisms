module

public import SymPlGH.Paper.Section14RecordMoveCleanLegless
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# A record describes a state with legless ghosts exactly when it describes its cleaning (Lemma 14.23)

Two states are *alike up to cleaning* (`OState.CleanAlike`) when they have the same map, colouring, corner names,
fringes, pieces, letters, legs, corners, contents of the white corners, inner white faces and outer reading, the outer
maps agree on the lists of the length of the outer reading, and the vertex records agree in order with the same roots,
darts and cleaned trees. A record describes a state exactly when it describes a state alike to it
(`DenotesE.of_cleanAlike`): the description reads the trees only through their cleaned forms
(`CTree.Matches`), and the faces only through these data.

A state whose ghosts are legless (`OState.LeglessGhosts`), whose vertex trees run no strip over a ghost and whose
fringe trees hold no ghost, with distinct legs in its outer reading, is alike to its cleaning `OState.clean₃`
(`cleanAlike_clean₃`). So a record describes such a state exactly when it describes its cleaning
(`denotesE_clean₃_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Lists -/

/-- A permutation of the left list of a relation lifts to a permutation of its right list. -/
theorem perm_forall₂_left {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} (p : l₁.Perm l₂) :
    ∀ {m₂ : List β}, List.Forall₂ R l₂ m₂ → ∃ m₁, m₁.Perm m₂ ∧ List.Forall₂ R l₁ m₁ := by
  induction p with
  | nil => intro m₂ h; cases h; exact ⟨[], .nil, .nil⟩
  | cons x _ ih =>
    intro m₂ h
    cases h with
    | cons hxy h =>
      obtain ⟨m₁, hp, hf⟩ := ih h
      exact ⟨_, hp.cons _, .cons hxy hf⟩
  | swap x y l =>
    intro m₂ h
    cases h with
    | cons hy h =>
      cases h with
      | cons hx h => exact ⟨_, .swap _ _ _, .cons hx (.cons hy h)⟩
  | trans _ _ ih₁ ih₂ =>
    intro m₂ h
    obtain ⟨m, hp, hf⟩ := ih₂ h
    obtain ⟨m₁, hp₁, hf₁⟩ := ih₁ hf
    exact ⟨m₁, hp₁.trans hp, hf₁⟩

/-- Two relations on one list combine along it. -/
theorem forall₂_combine {α β γ : Type} {R : α → β → Prop} {Q : α → γ → Prop} :
    ∀ {a : List α} {b : List β} {c : List γ}, List.Forall₂ R a b → List.Forall₂ Q a c →
      List.Forall₂ (fun y z => ∃ x, R x y ∧ Q x z) b c
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons ⟨_, h₁, h₂⟩ (forall₂_combine t₁ t₂)

/-- A list read through the indices of a list without repetitions. -/
theorem map_getD_idxOf_legs {L : List ℕ} (hnd : L.Nodup) {l : List ℕ} (hl : l.length = L.length) :
    L.map (fun n => l.getD (L.idxOf n) 0) = l := by
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.Nodup.idxOf_getElem hnd]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- Records related with the same roots have the same names of their roots. -/
theorem map_root_of_forall₂ {R : VRec D → VRec D → Prop} {f : D → ℕ} :
    ∀ {a b : List (VRec D)}, List.Forall₂ (fun v w => w.root = v.root ∧ R v w) a b →
      b.map (fun v => f v.root) = a.map (fun v => f v.root)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp only [List.map_cons, h.1, map_root_of_forall₂ t]

/-! ## States alike up to cleaning -/

/-- **Two states alike up to cleaning**: the data that a record description reads agree, the vertex trees after
cleaning. -/
structure CleanAlike (s t : OState D) : Prop where
  S : t.S = s.S
  shore : ∀ y, t.C.shore y = s.C.shore y
  colour : ∀ y, t.C.faceColour y = s.C.faceColour y
  cname : t.cname = s.cname
  verts : List.Forall₂ (fun v w : VRec D => w.root = v.root ∧ w.ds = v.ds ∧ w.tree.clean = v.tree.clean)
    s.verts t.verts
  fringes : t.fringes = s.fringes
  pieces : t.pieces = s.pieces
  ltr : t.ltr = s.ltr
  legs : t.legs = s.legs
  corners : t.corners = s.corners
  seg : t.seg = s.seg
  whites : t.whites = s.whites
  outerReading : t.frame.outerReading = s.frame.outerReading
  outerMap : ∀ l : List ℕ, l.length = (itemLegs s.frame.outerReading).length → t.outerMap l = s.outerMap l

namespace CleanAlike

variable {s t : OState D}

theorem deco_eq (h : CleanAlike s t) : t.deco = s.deco := by
  have e₁ : (⇑t.S.right : D → D) = ⇑s.S.right := by rw [h.S]
  have e₂ : (t.C.shore : D → Bool) = s.C.shore := funext h.shore
  simp only [OState.deco, Deco.mk.injEq]
  exact ⟨e₁, e₂, h.cname, h.seg, h.fringes⟩

theorem symm (h : CleanAlike s t) : CleanAlike t s where
  S := h.S.symm
  shore y := (h.shore y).symm
  colour y := (h.colour y).symm
  cname := h.cname.symm
  verts := List.Forall₂.flip (h.verts.imp fun (a b : VRec D) hab => ⟨hab.1.symm, hab.2.1.symm, hab.2.2.symm⟩)
  fringes := h.fringes.symm
  pieces := h.pieces.symm
  ltr := h.ltr.symm
  legs := h.legs.symm
  corners := h.corners.symm
  seg := h.seg.symm
  whites := h.whites.symm
  outerReading := h.outerReading.symm
  outerMap l hl := (h.outerMap l (by rw [← h.outerReading]; exact hl)).symm

end CleanAlike

/-! ## The description of alike states -/

/-- A tree matches a record tree when a tree with the same cleaned form does. -/
theorem CTree.Matches.of_clean {Kt : OpenKit} {s : Bool} {T T' t : CTree} (h : CTree.Matches Kt s T t)
    (he : T'.clean = T.clean) : CTree.Matches Kt s T' t := by
  obtain ⟨⟨hi, hw, hv⟩, hm⟩ := h
  refine ⟨⟨?_, ?_, fun p hp κ ℓ => ?_⟩, by rw [he]; exact hm⟩
  · rw [← CTree.items_clean T', he, CTree.items_clean]; exact hi
  · rw [← CTree.word_clean (Kt.strand s) T', he, CTree.word_clean]; exact hw
  · rw [← CTree.val_clean (Kt.strand s) T' p hp κ ℓ, he, CTree.val_clean (Kt.strand s) T p hp κ ℓ]; exact hv p hp κ ℓ

/-- A face matches with an outer map agreeing on the lists of the length of its reading. -/
theorem FaceMatch.of_map {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R R' : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item} (h : FaceMatch K r nm e entry ltr f ds R rd)
    (hR : ∀ l : List ℕ, l.length = (itemLegs rd).length → R' l = R l) : FaceMatch K r nm e entry ltr f ds R' rd := by
  obtain ⟨hent, j, t, hds, hrd, hval⟩ := h
  refine ⟨hent, j, t, hds, hrd, fun l hl => ?_⟩
  rw [hR (l.rotate t) ?_]
  · exact hval l hl
  · rw [List.length_rotate, ← hl.length_eq, List.length_map, hrd, ← List.map_rotate, itemLegs_map_inl,
      List.length_rotate]

/-- **A record describes a state alike to the state it describes.** -/
theorem DenotesE.of_cleanAlike {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming}
    {e : D ≃ Fin r.graph.count} {s t : OState D} (h : DenotesE Kt K r nm e s) (hc : CleanAlike s t) :
    DenotesE Kt K r nm e t := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlegs, hcor⟩ := h
  have hdeco := hc.deco_eq
  have hb : ∀ y, t.black y = s.black y := fun y => by
    unfold OState.black; rw [hc.colour, hc.S]
  obtain ⟨vs', hvp', hvf'⟩ := perm_forall₂_left hvp hc.verts
  have hcomb := forall₂_combine hvf' hvf
  refine ⟨hdim, ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_, ⟨vs', hvp', ?_⟩, fun y => ?_,
    ⟨outer, inner, hfaces, ⟨ds₀, by rw [hc.pieces]; exact hp, ?_⟩, ws, by rw [hc.whites]; exact hwp, ?_⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hc.S]; exact hL y
  · rw [hc.S]; exact hR y
  · rw [hc.shore]; exact hSh y
  · rw [hc.colour]; exact hC y
  · rw [hc.cname]; exact hN y (by rw [← hb]; exact hy)
  · refine hcomb.imp fun v' w ⟨v, hvv, hvw⟩ => ⟨by rw [hvv.1]; exact hvw.1, ?_⟩
    rw [hvv.1, hc.shore]
    exact hvw.2.of_clean hvv.2.2
  · rw [hc.fringes]; exact hfr y
  · show FaceMatch K r nm e t.deco.entry t.ltr outer ds₀ t.outerMap t.frame.outerReading
    rw [hdeco, hc.ltr, hc.outerReading]
    exact hfo.of_map fun l hl => hc.outerMap l hl
  · show List.Forall₂ (fun f (w : WRec D) => FaceMatch K r nm e t.deco.entry t.ltr f w.ds w.R (t.deco.reading w.ds))
      inner ws
    rw [hdeco, hc.ltr]
    exact hwf
  · rw [hc.ltr]; exact hlet
  · rw [hc.ltr]; exact hro
  · rw [hc.legs]; exact hlegs
  · have hroots : t.verts.map (fun v => t.cname v.root) = s.verts.map (fun v => s.cname v.root) := by
      rw [hc.cname]
      exact map_root_of_forall₂ hc.verts
    rw [hc.corners, hroots]
    exact hcor

/-! ## The cleaning of a state with legless ghosts -/

section Legs

variable (Kt : OpenKit)

theorem legs_dropGhost_legless {st : OState D} (h : st.LeglessGhosts) : (st.dropGhost Kt).legs = st.legs := by
  by_cases hc : st.verts.any (fun v => v.tree.hasGhost) = true
  · have e : st.dropGhost Kt = st.dropGhost₁ Kt := by unfold OState.dropGhost; simp [hc]
    rw [e]
    show st.legs.filter (fun n => !decide (n ∈ st.ghostLegs)) = st.legs
    rw [OState.ghostLegs_legless h]
    simp
  · cases hge : st.ghostEdge with
    | none =>
      have e : st.dropGhost Kt = st := by unfold OState.dropGhost; simp [hc, hge]
      rw [e]
    | some e' =>
      have e : st.dropGhost Kt = st.dropFringe₁ Kt e' := by unfold OState.dropGhost; simp [hc, hge]
      rw [e]
      have hg : (fringeGhost (st.fringes e')).legs = [] := fringeGhost_legs_legless (h.2 e' (ghostEdge_some hge).1)
      show st.legs.filter (fun n => !decide (n ∈ (fringeGhost (st.fringes e')).legs)) = st.legs
      rw [hg]
      simp

theorem legs_dropGhosts_iter_legless : ∀ (n : ℕ) {st : OState D}, st.LeglessGhosts →
    ((OState.dropGhost Kt)^[n] st).legs = st.legs
  | 0, _, _ => rfl
  | n + 1, st, h => by
    rw [Function.iterate_succ_apply, legs_dropGhosts_iter_legless n (OState.dropGhost_legless Kt h).2,
      legs_dropGhost_legless Kt h]

theorem legs_clean₃_legless {st : OState D} (h : st.LeglessGhosts) : (st.clean₃ Kt).legs = st.legs := by
  unfold OState.clean₃
  rw [show ((st.dropGhosts Kt).wrapRoot.dropGhosts Kt).legs = (st.dropGhosts Kt).wrapRoot.legs from
    legs_dropGhosts_iter_legless Kt _ (OState.leglessGhosts_wrapRoot (OState.dropGhosts_legless Kt h).2)]
  exact legs_dropGhosts_iter_legless Kt _ h

end Legs

/-- **A state with legless ghosts is alike to its cleaning**, when its vertex trees run no strip over a ghost, its
fringe trees hold no ghost, and its outer reading has distinct legs. -/
theorem cleanAlike_clean₃ (Kt : OpenKit) {X : OState D} (hleg : X.LeglessGhosts)
    (hng : ∀ v ∈ X.verts, v.tree.NoGhostStrip)
    (hfr : ∀ y, ∀ f ∈ X.fringes y, f.2.hasGhost = false ∧ f.2.isGhost = false)
    (hnd : (itemLegs X.frame.outerReading).Nodup) : CleanAlike X (X.clean₃ Kt) := by
  obtain ⟨kS, -, kP, kN, kC, kL, kSh, kF⟩ := clean₃_kept Kt X
  have FK := (OState.clean₃_legless Kt hleg).1
  refine ⟨kS, kSh, kF, kN, ?_, ?_, kP, kL, legs_clean₃_legless Kt hleg, kC, FK.seg, FK.whites,
    FK.outerReading, fun l hl => ?_⟩
  · exact forall₂_imp_mem (clean₃_verts_clean Kt X) fun v hv w hvw => ⟨hvw.1, hvw.2.1, (hvw.2.2 (hng v hv)).1⟩
  · funext y
    rw [clean₃_fringes Kt X y fun f hf => (hfr y f hf).1]
    split
    · exact List.filter_eq_self.mpr fun f hf => by simp [notGhostF, (hfr y f hf).2]
    · rfl
  · have h₁ := FK.outerMap fun n => l.getD ((itemLegs X.frame.outerReading).idxOf n) 0
    rw [map_getD_idxOf_legs hnd hl] at h₁
    exact h₁

/-- **A record describes a state with legless ghosts exactly when it describes its cleaning**, when the vertex
trees of the state run no strip over a ghost, its fringe trees hold no ghost, and its outer reading has distinct
legs. -/
theorem denotesE_clean₃_iff (Kt : OpenKit) {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    {X : OState D} (hleg : X.LeglessGhosts) (hng : ∀ v ∈ X.verts, v.tree.NoGhostStrip)
    (hfr : ∀ y, ∀ f ∈ X.fringes y, f.2.hasGhost = false ∧ f.2.isGhost = false)
    (hnd : (itemLegs X.frame.outerReading).Nodup) :
    DenotesE Kt K r nm e X ↔ DenotesE Kt K r nm e (X.clean₃ Kt) :=
  ⟨fun h => h.of_cleanAlike (cleanAlike_clean₃ Kt hleg hng hfr hnd),
    fun h => h.of_cleanAlike (cleanAlike_clean₃ Kt hleg hng hfr hnd).symm⟩

end SymPlGH.Paper.Section14Record

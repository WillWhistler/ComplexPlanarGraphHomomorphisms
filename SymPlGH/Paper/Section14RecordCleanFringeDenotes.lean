module

public import SymPlGH.Paper.Section14RecordCleanLeglessDenotes

/-!
# The description of the cleaning when a record drops an empty hanging tree (Lemma 14.23)

Two states are *alike up to cleaning, fringes aside* (`OState.CleanAlikeF`) when they are alike up to cleaning
(`OState.CleanAlike`) except that their fringes need only have the same legs. A state with legless ghosts, whose
vertex trees run no strip over a ghost and whose outer reading has distinct legs, is so alike to its cleaning
(`cleanAlikeF_clean₃`): the cleaning removes ghost fringes, which have no legs.

A record that describes a state then describes its cleaning once its stretches are replaced by stretches that agree
with the fringes of the cleaning, provided the trees of the new stretches are trees of the old ones, the legs and
leaves of all its trees stay the same (`DenotesE.dropNil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **Two states alike up to cleaning, fringes aside**: as `CleanAlike`, the fringes having the same legs. -/
structure CleanAlikeF (s t : OState D) : Prop where
  S : t.S = s.S
  shore : ∀ y, t.C.shore y = s.C.shore y
  colour : ∀ y, t.C.faceColour y = s.C.faceColour y
  cname : t.cname = s.cname
  verts : List.Forall₂ (fun v w : VRec D => w.root = v.root ∧ w.ds = v.ds ∧ w.tree.clean = v.tree.clean)
    s.verts t.verts
  fringeLegs : ∀ e, t.deco.fringeLegs e = s.deco.fringeLegs e
  pieces : t.pieces = s.pieces
  ltr : t.ltr = s.ltr
  legs : t.legs = s.legs
  corners : t.corners = s.corners
  seg : t.seg = s.seg
  whites : t.whites = s.whites
  outerReading : t.frame.outerReading = s.frame.outerReading
  outerMap : ∀ l : List ℕ, l.length = (itemLegs s.frame.outerReading).length → t.outerMap l = s.outerMap l

/-- **A state with legless ghosts is alike to its cleaning, fringes aside**, when its vertex trees run no strip over
a ghost and its outer reading has distinct legs. -/
theorem cleanAlikeF_clean₃ (Kt : OpenKit) {X : OState D} (hleg : X.LeglessGhosts)
    (hng : ∀ v ∈ X.verts, v.tree.NoGhostStrip) (hnd : (itemLegs X.frame.outerReading).Nodup) :
    CleanAlikeF X (X.clean₃ Kt) := by
  obtain ⟨kS, -, kP, kN, kC, kL, kSh, kF⟩ := clean₃_kept Kt X
  have FK := (OState.clean₃_legless Kt hleg).1
  refine ⟨kS, kSh, kF, kN, ?_, FK.fringeLegs, kP, kL, legs_clean₃_legless Kt hleg, kC, FK.seg, FK.whites,
    FK.outerReading, fun l hl => ?_⟩
  · exact forall₂_imp_mem (clean₃_verts_clean Kt X) fun v hv w hvw => ⟨hvw.1, hvw.2.1, (hvw.2.2 (hng v hv)).1⟩
  · have h₁ := FK.outerMap fun n => l.getD ((itemLegs X.frame.outerReading).idxOf n) 0
    rw [map_getD_idxOf_legs hnd hl] at h₁
    exact h₁

theorem Record.ctrees_eq_rtrees (r : Record) (nm : Naming) :
    r.ctrees nm = r.rtrees.map fun t => t.toCTree r.program nm := by
  simp [Record.ctrees, Record.rtrees, List.map_append, List.map_flatMap, Function.comp_def]

/-- **A record with other stretches describes the cleaning of a state it describes**: the new stretches agree with
the fringes of the second state, their trees are trees of the record, and the legs and leaves of the trees stay. -/
theorem DenotesE.dropNil {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming}
    {e : D ≃ Fin r.graph.count} {s t : OState D} (h : DenotesE Kt K r nm e s) (hc : CleanAlikeF s t)
    (S : List (ℕ × List (Bool × RTree)))
    (hfr : ∀ y, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (t.fringes y) ((S.lookup (e y).val).getD []))
    (hst : ∀ p ∈ S.flatMap (fun s => s.2), p ∈ r.stretches.flatMap (fun s => s.2))
    (hlg : (({ r with stretches := S } : Record).rtrees.flatMap fun u => (u.toCTree r.program nm).legs) =
      r.rtrees.flatMap fun u => (u.toCTree r.program nm).legs)
    (hlv : (({ r with stretches := S } : Record).rtrees.flatMap fun u => (u.toCTree r.program nm).leaves) =
      r.rtrees.flatMap fun u => (u.toCTree r.program nm).leaves) :
    DenotesE Kt K ({ r with stretches := S } : Record) nm e t := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, -, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlegs, hcor⟩ := h
  have hr : t.deco.right = s.deco.right := by show (⇑t.S.right : D → D) = ⇑s.S.right; rw [hc.S]
  have hent : t.deco.entry = s.deco.entry := by
    funext w w'
    simp only [Deco.entry, hr, hc.fringeLegs, show t.deco.seg = s.deco.seg from hc.seg]
  have hrd : ∀ L : List D, t.deco.reading L = s.deco.reading L := by
    intro L
    unfold Deco.reading
    cases L.getLast? with
    | none => rfl
    | some g => exact Deco.chain_congr_fringeLegs s.deco t.deco hr hc.seg hc.fringeLegs g L
  have hb : ∀ y, t.black y = s.black y := fun y => by
    unfold OState.black; rw [hc.colour, hc.S]
  obtain ⟨vs', hvp', hvf'⟩ := perm_forall₂_left hvp hc.verts
  have hcomb := forall₂_combine hvf' hvf
  have hsub : ∀ p ∈ ({ r with stretches := S } : Record).strandTrees nm, p ∈ r.strandTrees nm := by
    intro p hp
    simp only [Record.strandTrees, List.mem_append, List.mem_flatMap, List.mem_map] at hp ⊢
    rcases hp with hp | ⟨u, hu, q, hq, rfl⟩
    · exact .inl hp
    · obtain ⟨u', hu', hq'⟩ := List.mem_flatMap.mp (hst q (List.mem_flatMap.mpr ⟨u, hu, hq⟩))
      exact .inr ⟨u', hu', q, hq', rfl⟩
  have hrt : ∀ u ∈ ({ r with stretches := S } : Record).rtrees, u ∈ r.rtrees := by
    intro u hu
    simp only [Record.rtrees, List.mem_append, List.mem_flatMap, List.mem_map] at hu ⊢
    rcases hu with hu | ⟨v, hv, q, hq, rfl⟩
    · exact .inl hu
    · obtain ⟨v', hv', hq'⟩ := List.mem_flatMap.mp (hst q (List.mem_flatMap.mpr ⟨v, hv, hq⟩))
      exact .inr ⟨v', hv', q, hq', rfl⟩
  refine ⟨hdim, ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_, ⟨vs', hvp', ?_⟩, hfr,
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
  · show FaceMatch K r nm e t.deco.entry t.ltr outer ds₀ t.outerMap t.frame.outerReading
    rw [hent, hc.ltr, hc.outerReading]
    exact hfo.of_map fun l hl => hc.outerMap l hl
  · show List.Forall₂ (fun f (w : WRec D) => FaceMatch K r nm e t.deco.entry t.ltr f w.ds w.R (t.deco.reading w.ds))
      inner ws
    rw [hent, hc.ltr]
    simp only [hrd]
    exact hwf
  · rw [hc.ltr]; exact fun p hp => hlet p (hsub p hp)
  · rw [hc.ltr]; exact fun u hu => hro u (hrt u hu)
  · rw [hc.legs, Record.ctrees_eq_rtrees]
    show s.legs.Perm ((({ r with stretches := S } : Record).rtrees.map fun u => u.toCTree r.program nm).flatMap
      CTree.legs)
    rw [List.flatMap_map, hlg, ← List.flatMap_map, ← Record.ctrees_eq_rtrees]
    exact hlegs
  · have hroots : t.verts.map (fun v => t.cname v.root) = s.verts.map (fun v => s.cname v.root) := by
      rw [hc.cname]
      exact map_root_of_forall₂ hc.verts
    rw [hc.corners, hroots, Record.ctrees_eq_rtrees]
    show s.corners.Perm ((({ r with stretches := S } : Record).rtrees.map fun u => u.toCTree r.program nm).flatMap
      CTree.leaves ++ _)
    rw [List.flatMap_map, hlv, ← List.flatMap_map, ← Record.ctrees_eq_rtrees]
    exact hcor

end SymPlGH.Paper.Section14Record

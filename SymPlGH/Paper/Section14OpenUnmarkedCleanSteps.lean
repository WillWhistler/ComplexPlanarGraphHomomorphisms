module

public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# Similar states, and cleaning across a step (proof of Theorem 14.10)

Two open states are **similar** (`OState.Similar`) when they have the same map, colouring, black faces up to order,
pieces, corner names, white corner contents, fringes and letters, the same records, inner white faces, legs and
corners up to order, and maps that agree on the valid index lists of their readings. A record that describes a state
describes every similar state (`DenotesE.of_similar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A list related member by member to a permutation of another is related to a permutation of the image. -/
theorem perm_forall₂ {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} (p : l₁.Perm l₂) :
    ∀ {m₂ : List β}, List.Forall₂ R l₂ m₂ → ∃ m₁, List.Forall₂ R l₁ m₁ ∧ m₁.Perm m₂ := by
  induction p with
  | nil => intro m₂ h; exact ⟨m₂, h, List.Perm.refl _⟩
  | cons x _ ih =>
      intro m₂ h
      cases h with
      | cons hxy hr =>
          obtain ⟨m₁, f, q⟩ := ih hr
          exact ⟨_, .cons hxy f, q.cons _⟩
  | swap x y l =>
      intro m₂ h
      cases h with
      | cons hy h' =>
          cases h' with
          | cons hx hr => exact ⟨_, .cons hx (.cons hy hr), List.Perm.swap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
      intro m₂ h
      obtain ⟨m', f', q'⟩ := ih₂ h
      obtain ⟨m₁, f₁, q₁⟩ := ih₁ f'
      exact ⟨m₁, f₁, q₁.trans q'⟩

/-- Two member-by-member relations compose. -/
theorem forall₂_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (h : ∀ a b c, R a b → S b c → T a c) : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ},
    List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ → List.Forall₂ T l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ r₁, .cons h₂ r₂ => .cons (h _ _ _ h₁ h₂) (forall₂_comp h r₁ r₂)

/-- A member of the second list of a `Forall₂` has a partner in the first. -/
theorem forall₂_exists_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {b : β}, b ∈ m → ∃ a ∈ l, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab r, b, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨a, ha, p⟩ := forall₂_exists_mem_right r h
        exact ⟨a, List.mem_cons_of_mem _ ha, p⟩

/-- A member-by-member relation read the other way. -/
theorem forall₂_flip {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → List.Forall₂ (fun b a => R a b) m l
  | _, _, .nil => .nil
  | _, _, .cons h r => .cons h (forall₂_flip r)

/-- A member-by-member relation that implies another at the members of the first list. -/
theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ x ∈ l, ∀ y, R x y → S x y) → List.Forall₂ S l m
  | _, _, .nil, _ => .nil
  | _, _, .cons h r, H => .cons (H _ List.mem_cons_self _ h)
      (forall₂_imp_mem r fun x hx y hxy => H x (List.mem_cons_of_mem _ hx) y hxy)

/-- **Two similar states**: the same map and colouring, black faces up to order, the same pieces, corner names,
contents of the white corners, fringes and letters; the records, legs and corners up to order; the outer maps
agreeing on the valid index lists of the outer reading; and the inner white faces, up to order, with the same darts
and maps agreeing on the valid index lists of their readings. The darts of the faces of the regions are white. -/
structure OState.Similar (dim : ℕ → ℕ) (s t : OState D) : Prop where
  base : s.base = t.base
  verts : s.verts.Perm t.verts
  blacks : s.blacks.Perm t.blacks
  pieces : s.pieces = t.pieces
  cname : s.cname = t.cname
  seg : ∀ d, s.black d = false → s.seg d = t.seg d
  fringes : s.fringes = t.fringes
  ltr : s.ltr = t.ltr
  legs : s.legs.Perm t.legs
  corners : s.corners.Perm t.corners
  white : ∀ L ∈ s.whites.map (·.ds) ++ facePieces s.pieces, ∀ w ∈ L, s.C.faceColour w = false
  outer : ∀ l, Valid dim ((itemLegs s.frame.outerReading).map s.ltr) l → s.outerMap l = t.outerMap l
  whites : ∃ ws : List (WRec D), ws.Perm t.whites ∧ List.Forall₂ (fun w w' : WRec D => w.ds = w'.ds ∧
    ∀ l, Valid dim ((itemLegs (s.deco.reading w.ds)).map s.ltr) l → w.R l = w'.R l) s.whites ws

namespace OState.Similar

variable {dim : ℕ → ℕ}

theorem refl (s : OState D) (hw : ∀ L ∈ s.whites.map (·.ds) ++ facePieces s.pieces, ∀ w ∈ L,
    s.C.faceColour w = false) : s.Similar dim s :=
  ⟨rfl, List.Perm.refl _, List.Perm.refl _, rfl, rfl, fun _ _ => rfl, rfl, rfl, List.Perm.refl _,
    List.Perm.refl _, hw, fun _ _ => rfl,
    ⟨s.whites, List.Perm.refl _, List.forall₂_same.mpr fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩

variable {s t : OState D}

theorem S_eq (h : s.Similar dim t) : s.S = t.S := congrArg Sigma.fst h.base

theorem right_eq (h : s.Similar dim t) : (⇑s.S.right : D → D) = ⇑t.S.right := by rw [h.S_eq]

theorem faceColour_eq (h : s.Similar dim t) : s.C.faceColour = t.C.faceColour := faceColour_of_base h.base

/-- **The entries at a white dart agree.** -/
theorem entry_eq (h : s.Similar dim t) (w : D) {w' : D} (hw' : s.C.faceColour w' = false) :
    s.deco.entry w w' = t.deco.entry w w' := by
  have hb : s.black (s.S.right w') = false := by rw [OState.black_right]; exact hw'
  show (s.deco.fringeLegs (s.S.right w)).map Sum.inl ++ s.seg (s.S.right w') =
    (t.deco.fringeLegs (t.S.right w)).map Sum.inl ++ t.seg (t.S.right w')
  rw [h.seg _ hb, h.right_eq]
  unfold Deco.fringeLegs
  rw [show s.deco.fringes = t.deco.fringes from h.fringes]

theorem chain_eq (h : s.Similar dim t) : ∀ (prev : D) (ws : List D), s.C.faceColour prev = false →
    (∀ w ∈ ws, s.C.faceColour w = false) → s.deco.chain prev ws = t.deco.chain prev ws
  | _, [], _, _ => rfl
  | prev, w :: ws, hp, hws => by
      simp only [Deco.chain]
      rw [chain_eq h w ws (hws w List.mem_cons_self) (fun x hx => hws x (List.mem_cons_of_mem _ hx)),
        h.entry_eq w hp]

/-- **The readings of a white face agree.** -/
theorem reading_eq (h : s.Similar dim t) {L : List D} (hL : ∀ w ∈ L, s.C.faceColour w = false) :
    s.deco.reading L = t.deco.reading L := by
  unfold Deco.reading
  cases hg : L.getLast? with
  | none => rfl
  | some g => exact h.chain_eq g L (hL g (List.mem_of_getLast? hg)) hL

theorem outerReading_eq (h : s.Similar dim t) : s.frame.outerReading = t.frame.outerReading := by
  have hw := h.white
  show Frame.outerReading ⟨s.deco, s.verts, s.blacks, s.whites, s.pieces, s.outerMap, s.ltr, s.legs, s.corners⟩ =
    Frame.outerReading ⟨t.deco, t.verts, t.blacks, t.whites, t.pieces, t.outerMap, t.ltr, t.legs, t.corners⟩
  have hP : ∀ P ∈ s.pieces, s.deco.pieceReading P = t.deco.pieceReading P := by
    intro P hP
    cases P with
    | face ds =>
        exact h.reading_eq fun w hw' => hw ds (List.mem_append_right _ (mem_facePieces hP)) w hw'
    | tree m t => rfl
  unfold Frame.outerReading
  simp only
  rw [← h.pieces]
  match hps : s.pieces, hP with
  | [], _ => rfl
  | [P], hP => simp only; rw [hP P List.mem_cons_self]
  | [P₁, P₂], hP => simp only; rw [hP P₁ List.mem_cons_self, hP P₂ (by simp)]
  | _ :: _ :: _ :: _, _ => rfl

theorem white_t (h : s.Similar dim t) : ∀ L ∈ t.whites.map (·.ds) ++ facePieces t.pieces, ∀ w ∈ L,
    t.C.faceColour w = false := by
  intro L hL w hw
  rw [← h.faceColour_eq]
  refine h.white L ?_ w hw
  rcases List.mem_append.mp hL with hL | hL
  · refine List.mem_append_left _ ?_
    obtain ⟨ws, p, f⟩ := h.whites
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hL
    obtain ⟨x, hx, hxw⟩ := forall₂_exists_mem_right f (p.mem_iff.mpr hw')
    rw [← hxw.1]
    exact List.mem_map_of_mem hx
  · exact List.mem_append_right _ (h.pieces ▸ hL)

theorem symm (h : s.Similar dim t) : t.Similar dim s := by
  refine ⟨h.base.symm, h.verts.symm, h.blacks.symm, h.pieces.symm, h.cname.symm, fun d hd => ?_,
    h.fringes.symm, h.ltr.symm, h.legs.symm, h.corners.symm, h.white_t, fun l hl => ?_, ?_⟩
  · exact (h.seg d (by rw [OState.black_of_base h.base]; exact hd)).symm
  · rw [← h.outerReading_eq, ← h.ltr] at hl
    exact (h.outer l hl).symm
  · obtain ⟨ws, p, f⟩ := h.whites
    have fs : List.Forall₂ (fun (w' w : WRec D) => w ∈ s.whites ∧ w.ds = w'.ds ∧
        ∀ l, Valid dim ((itemLegs (s.deco.reading w.ds)).map s.ltr) l → w.R l = w'.R l) ws s.whites := by
      have f' := forall₂_imp_mem f (S := fun (w w' : WRec D) => w ∈ s.whites ∧ w.ds = w'.ds ∧
        ∀ l, Valid dim ((itemLegs (s.deco.reading w.ds)).map s.ltr) l → w.R l = w'.R l)
        fun x hx y hxy => ⟨hx, hxy⟩
      exact forall₂_flip f'
    obtain ⟨m, fm, pm⟩ := perm_forall₂ p.symm fs
    refine ⟨m, pm, forall₂_imp_mem fm fun x _ y hxy => ⟨hxy.2.1.symm, fun l hl => ?_⟩⟩
    have hwh : ∀ z ∈ y.ds, s.C.faceColour z = false := fun z hz =>
      h.white y.ds (List.mem_append_left _ (List.mem_map_of_mem hxy.1)) z hz
    rw [← hxy.2.1, ← h.reading_eq hwh, ← h.ltr] at hl
    exact (hxy.2.2 l hl).symm

theorem trans {u : OState D} (h₁ : s.Similar dim t) (h₂ : t.Similar dim u) : s.Similar dim u := by
  refine ⟨h₁.base.trans h₂.base, h₁.verts.trans h₂.verts, h₁.blacks.trans h₂.blacks, h₁.pieces.trans h₂.pieces,
    h₁.cname.trans h₂.cname, fun d hd => ?_, h₁.fringes.trans h₂.fringes, h₁.ltr.trans h₂.ltr,
    h₁.legs.trans h₂.legs, h₁.corners.trans h₂.corners, h₁.white, fun l hl => ?_, ?_⟩
  · rw [h₁.seg d hd]
    exact h₂.seg d (by rw [← OState.black_of_base h₁.base]; exact hd)
  · rw [h₁.outer l hl]
    exact h₂.outer l (by rw [← h₁.outerReading_eq, ← h₁.ltr]; exact hl)
  · obtain ⟨ws₁, p₁, f₁⟩ := h₁.whites
    obtain ⟨ws₂, p₂, f₂⟩ := h₂.whites
    obtain ⟨ws₃, f₃, p₃⟩ := perm_forall₂ p₁ f₂
    refine ⟨ws₃, p₃.trans p₂, ?_⟩
    have hrd : ∀ w ∈ s.whites, s.deco.reading w.ds = t.deco.reading w.ds := fun w hw =>
      h₁.reading_eq fun x hx => h₁.white w.ds (List.mem_append_left _ (List.mem_map_of_mem hw)) x hx
    have f₁' := forall₂_imp_mem f₁ (S := fun w w' : WRec D => w.ds = w'.ds ∧
      s.deco.reading w.ds = t.deco.reading w'.ds ∧
      ∀ l, Valid dim ((itemLegs (s.deco.reading w.ds)).map s.ltr) l → w.R l = w'.R l)
      fun x hx y hxy => ⟨hxy.1, by rw [← hxy.1]; exact hrd x hx, hxy.2⟩
    refine forall₂_comp (fun a b c hab hbc => ⟨hab.1.trans hbc.1, fun l hl => ?_⟩) f₁' f₃
    rw [hab.2.2 l hl]
    exact hbc.2 l (by rw [← hab.2.1, ← h₁.ltr]; exact hl)

end OState.Similar

theorem valid_rotate {dim : ℕ → ℕ} {w : Word} {l : List ℕ} (h : Valid dim w l) (n : ℕ) :
    Valid dim (w.rotate n) (l.rotate n) := by
  have hlen : w.length = l.length := List.Forall₂.length_eq h
  unfold Valid at h ⊢
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, hlen]
  exact List.rel_append (List.forall₂_drop _ h) (List.forall₂_take _ h)

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- **A face of a state matches a face of a record with any map agreeing on the valid index lists of its
reading.** -/
theorem FaceMatch.of_agree {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt}
    {R R' : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item} {dim : ℕ → ℕ} (hdim : K.A.dim = dim)
    (h : FaceMatch K r nm e entry ltr f ds R rd) (hR : ∀ l, Valid dim ((itemLegs rd).map ltr) l → R l = R' l) :
    FaceMatch K r nm e entry ltr f ds R' rd := by
  obtain ⟨hent, j, t, hds, hrd, hval⟩ := h
  refine ⟨hent, j, t, hds, hrd, fun l hl => ?_⟩
  rw [← hR _ ?_]
  · exact hval l hl
  · rw [hrd, ← List.map_rotate, itemLegs_map_inl, List.map_rotate, ← hdim]
    exact valid_rotate hl t

/-- **A face of a state matches a face of a record with any entries agreeing at its darts.** -/
theorem FaceMatch.of_entry {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {en en' : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ}
    {ds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (h : FaceMatch K r nm e en ltr f ds R rd) (he : ∀ w ∈ ds, ∀ w' ∈ ds, en w w' = en' w w') :
    FaceMatch K r nm e en' ltr f ds R rd := by
  obtain ⟨hent, j, t, hds, hrd, hval⟩ := h
  refine ⟨forall₂_imp_mem hent fun x hx y hxy => ?_, j, t, hds, hrd, hval⟩
  have h₁ : x.1 ∈ ds := by rw [hds, List.mem_rotate]; exact (List.of_mem_zip hx).1
  have h₂ : x.2 ∈ ds := by rw [hds, List.mem_rotate]; exact List.mem_rotate.mp (List.of_mem_zip hx).2
  rw [← he x.1 h₁ x.2 h₂]
  exact hxy

/-- **A record that describes a state describes every similar state**, with the same enumeration. -/
theorem DenotesE.of_similar {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {s t : OState Dt} (h : DenotesE Kt K r nm e s)
    (hs : s.Similar Kt.dim t) : DenotesE Kt K r nm e t := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlegs, hcor⟩ := h
  have hS := OState.S_of_base hs.base
  have hsh := OState.shore_of_base hs.base
  have hfc := OState.faceColour_of_base hs.base
  have hbl := OState.black_of_base hs.base
  refine ⟨hdim, ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d hd => ?_, ⟨vs, hvp.trans hs.verts, ?_⟩,
    fun d => ?_, ⟨outer, inner, hfaces, ⟨ds₀, hs.pieces ▸ hp, ?_⟩, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hS]; exact hL d
  · rw [← hS]; exact hR d
  · rw [← hsh]; exact hSh d
  · rw [← hfc]; exact hC d
  · rw [← hbl] at hd; rw [← hs.cname]; exact hN d hd
  · rw [← hsh]; exact hvf
  · rw [← hs.fringes]; exact hfr d
  · have hw₀ : ∀ w ∈ ds₀, s.C.faceColour w = false := fun w hw =>
      hs.white ds₀ (List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)) w hw
    rw [← hs.ltr, ← hs.outerReading_eq]
    refine (hfo.of_agree hdim hs.outer).of_entry fun w _ w' hw' => hs.entry_eq w (hw₀ w' hw')
  · obtain ⟨wsT, pT, fT⟩ := hs.whites
    obtain ⟨m₁, f₁, p₁⟩ := perm_forall₂ hwp fT
    have f₁' := forall₂_imp_mem f₁ (S := fun (w w' : WRec Dt) => w ∈ ws ∧ w.ds = w'.ds ∧
      ∀ l, Valid Kt.dim ((itemLegs (s.deco.reading w.ds)).map s.ltr) l → w.R l = w'.R l)
      fun x hx y hxy => ⟨hx, hxy⟩
    refine ⟨m₁, p₁.trans pT, forall₂_comp (fun f w w' hfw hww => ?_) hwf f₁'⟩
    have hwm : w ∈ s.whites := hwp.subset hww.1
    have hwh : ∀ x ∈ w.ds, s.C.faceColour x = false := fun x hx =>
      hs.white w.ds (List.mem_append_left _ (List.mem_map_of_mem hwm)) x hx
    rw [← hs.ltr, ← hww.2.1]
    show FaceMatch K r nm e t.deco.entry s.ltr f w.ds w'.R (t.deco.reading w.ds)
    rw [← hs.reading_eq hwh]
    exact (hfw.of_agree hdim hww.2.2).of_entry fun x _ x' hx' => hs.entry_eq x (hwh x' hx')
  · rw [← hs.ltr]; exact hlet
  · rw [← hs.ltr]; exact hro
  · exact hs.legs.symm.trans hlegs
  · rw [← hs.cname]
    exact hs.corners.symm.trans (hcor.trans (List.Perm.append_left _ (hs.verts.map _)))

end SymPlGH.Paper.Section14Record

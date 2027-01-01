module

public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# The cleaning of a state whose ghosts have no legs (Lemma 14.23)

Removing ghosts can make new ghosts: a strip over a subtree without leaves or decoders becomes a ghost once the ghosts
below it are gone. A tree has *legless ghosts* (`CTree.LeglessGhosts`) when every strip over a subtree without leaves
or decoders has empty sides; then every ghost of the tree has no legs (`CTree.legs_nil_of_isGhost`), and so has every
ghost of the trees left by removing ghosts or wrapping ghost roots. A state has legless ghosts
(`OState.LeglessGhosts`) when its vertex trees and the fringe trees along its black faces have.

The removal of a ghost without legs caps nothing: the cleaning of such a state keeps the contents of the white corners,
the legs of the fringes, the inner white faces, the outer reading and the outer map on the legs of the outer reading
(`clean₃_seg_legless`, `clean₃_fringeLegs_legless`, `clean₃_whites_legless`, `clean₃_outerReading_legless`,
`clean₃_outerMap_legless`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked

/-! ## Trees whose ghosts have no legs -/

mutual
/-- **A tree that fades**: it has no leaves and no decoders, so removing its ghosts turns it into a ghost. -/
def CTree.Fades : CTree → Prop
  | .copy cs => CForest.FadesF cs
  | .strip _ _ _ c => CTree.Fades c
  | .decoder _ _ => False
  | .leaf _ => False

/-- Every member of the forest fades. -/
def CForest.FadesF : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.Fades t ∧ CForest.FadesF rest
end

mutual
/-- **The ghosts of a tree have no legs**: every strip over a subtree that fades has empty sides. Every ghost the tree
has, or comes to have when ghosts are removed, then has no legs. -/
def CTree.LeglessGhosts : CTree → Prop
  | .copy cs => CForest.LeglessGhostsF cs
  | .strip _ a b c => (CTree.Fades c → a = [] ∧ b = []) ∧ CTree.LeglessGhosts c
  | .decoder _ _ => True
  | .leaf _ => True

/-- The ghosts of every member of the forest have no legs. -/
def CForest.LeglessGhostsF : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.LeglessGhosts t ∧ CForest.LeglessGhostsF rest
end

/-- A ghost fades. -/
theorem CTree.fades_of_isGhost : ∀ {t : CTree}, t.isGhost = true → t.Fades
  | .copy .nil, _ => trivial
  | .copy (.cons _ _), h => by simp [CTree.isGhost] at h
  | .strip _ _ _ c, h => CTree.fades_of_isGhost (t := c) h
  | .decoder _ _, h => by simp [CTree.isGhost] at h
  | .leaf _, h => by simp [CTree.isGhost] at h

mutual
/-- A tree with legless ghosts that fades has no legs. -/
theorem CTree.legs_nil_of_fades : ∀ {t : CTree}, t.LeglessGhosts → t.Fades → t.legs = []
  | .copy cs, h, hf => CForest.legs_nil_of_fades (cs := cs) h hf
  | .strip _ a b c, h, hf => by
    obtain ⟨rfl, rfl⟩ := h.1 hf
    have hc : c.legs = [] := CTree.legs_nil_of_fades h.2 hf
    simp only [CTree.legs, hc, List.append_nil]
  | .decoder _ _, _, hf => by simp [CTree.Fades] at hf
  | .leaf _, _, hf => by simp [CTree.Fades] at hf

theorem CForest.legs_nil_of_fades : ∀ {cs : CForest}, cs.LeglessGhostsF → cs.FadesF → cs.legs = []
  | .nil, _, _ => rfl
  | .cons t rest, h, hf => by
    have h₁ : t.legs = [] := CTree.legs_nil_of_fades h.1 hf.1
    have h₂ : rest.legs = [] := CForest.legs_nil_of_fades h.2 hf.2
    simp only [CForest.legs, h₁, h₂, List.append_nil]
end

/-- **A ghost of a tree with legless ghosts has no legs.** -/
theorem CTree.legs_nil_of_isGhost {t : CTree} (h : t.LeglessGhosts) (hg : t.isGhost = true) : t.legs = [] :=
  CTree.legs_nil_of_fades h (CTree.fades_of_isGhost hg)

mutual
/-- The first ghost child of a tree (an empty equality tensor when there is none) is a ghost. -/
theorem CTree.isGhost_theGhost : ∀ t : CTree, t.theGhost.isGhost = true
  | .copy cs => CForest.isGhost_theGhost cs
  | .strip _ _ _ c => CTree.isGhost_theGhost c
  | .decoder _ _ => rfl
  | .leaf _ => rfl

/-- The first ghost of a forest (an empty equality tensor when there is none) is a ghost. -/
theorem CForest.isGhost_theGhost : ∀ cs : CForest, cs.theGhost.isGhost = true
  | .nil => rfl
  | .cons t rest => by
    unfold CForest.theGhost
    split
    · assumption
    · split
      · exact CTree.isGhost_theGhost t
      · exact CForest.isGhost_theGhost rest
end

mutual
/-- The first ghost child of a tree with legless ghosts has legless ghosts. -/
theorem CTree.leglessGhosts_theGhost : ∀ {t : CTree}, t.LeglessGhosts → t.theGhost.LeglessGhosts
  | .copy cs, h => CForest.leglessGhosts_theGhost (cs := cs) h
  | .strip _ _ _ c, h => CTree.leglessGhosts_theGhost (t := c) h.2
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

theorem CForest.leglessGhosts_theGhost : ∀ {cs : CForest}, cs.LeglessGhostsF → cs.theGhost.LeglessGhosts
  | .nil, _ => trivial
  | .cons t rest, h => by
    unfold CForest.theGhost
    split
    · exact h.1
    · split
      · exact CTree.leglessGhosts_theGhost h.1
      · exact CForest.leglessGhosts_theGhost h.2
end

/-- **The first ghost child of a tree with legless ghosts has no legs.** -/
theorem CTree.legs_theGhost_legless {t : CTree} (h : t.LeglessGhosts) : t.theGhost.legs = [] :=
  CTree.legs_nil_of_isGhost (CTree.leglessGhosts_theGhost h) (CTree.isGhost_theGhost t)

/-- Removing the first ghost child of a tree with legless ghosts keeps its legs. -/
theorem CTree.legs_dropGhost_legless {t : CTree} (h : t.LeglessGhosts) (hg : t.hasGhost = true) :
    t.dropGhost.legs = t.legs := by
  obtain ⟨X, Z, e₁, e₂⟩ := CTree.legs_dropGhost hg
  rw [e₂, e₁, CTree.legs_theGhost_legless h, List.append_nil]

mutual
/-- A tree fades when it fades after its first ghost child is removed. -/
theorem CTree.fades_of_dropGhost : ∀ {t : CTree}, t.dropGhost.Fades → t.Fades
  | .copy cs, h => CForest.fades_of_dropGhost (cs := cs) h
  | .strip _ _ _ c, h => CTree.fades_of_dropGhost (t := c) h
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.fades_of_dropGhost : ∀ {cs : CForest}, cs.dropGhost.FadesF → cs.FadesF
  | .nil, h => h
  | .cons t rest, h => by
    by_cases h₁ : t.isGhost = true
    · rw [show (CForest.cons t rest).dropGhost = rest by simp [CForest.dropGhost, h₁]] at h
      exact ⟨CTree.fades_of_isGhost h₁, h⟩
    · by_cases h₂ : t.hasGhost = true
      · rw [show (CForest.cons t rest).dropGhost = .cons t.dropGhost rest by
          simp [CForest.dropGhost, h₁, h₂]] at h
        exact ⟨CTree.fades_of_dropGhost h.1, h.2⟩
      · rw [show (CForest.cons t rest).dropGhost = .cons t rest.dropGhost by
          simp [CForest.dropGhost, h₁, h₂]] at h
        exact ⟨h.1, CForest.fades_of_dropGhost h.2⟩
end

mutual
/-- **Removing the first ghost child keeps the ghosts legless.** -/
theorem CTree.leglessGhosts_dropGhost : ∀ {t : CTree}, t.LeglessGhosts → t.dropGhost.LeglessGhosts
  | .copy cs, h => CForest.leglessGhosts_dropGhost (cs := cs) h
  | .strip _ _ _ c, h => ⟨fun hf => h.1 (CTree.fades_of_dropGhost hf), CTree.leglessGhosts_dropGhost (t := c) h.2⟩
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.leglessGhosts_dropGhost : ∀ {cs : CForest}, cs.LeglessGhostsF → cs.dropGhost.LeglessGhostsF
  | .nil, h => h
  | .cons t rest, h => by
    by_cases h₁ : t.isGhost = true
    · rw [show (CForest.cons t rest).dropGhost = rest by simp [CForest.dropGhost, h₁]]
      exact h.2
    · by_cases h₂ : t.hasGhost = true
      · rw [show (CForest.cons t rest).dropGhost = .cons t.dropGhost rest by
          simp [CForest.dropGhost, h₁, h₂]]
        exact ⟨CTree.leglessGhosts_dropGhost h.1, h.2⟩
      · rw [show (CForest.cons t rest).dropGhost = .cons t rest.dropGhost by
          simp [CForest.dropGhost, h₁, h₂]]
        exact ⟨h.1, CForest.leglessGhosts_dropGhost h.2⟩
end

/-- **Wrapping a ghost root keeps the ghosts legless.** -/
theorem CTree.leglessGhosts_wrapGhost {t : CTree} (h : t.LeglessGhosts) : t.wrapGhost.LeglessGhosts := by
  rcases t.wrapGhost_cases with e | e <;> rw [e]
  · exact h
  · exact ⟨h, trivial⟩

/-! ## The first ghost of the records and of the fringes -/

section Lists

variable {D : Type}

theorem ghostVerts_legless : ∀ {vs : List (VRec D)}, (∀ v ∈ vs, v.tree.LeglessGhosts) →
    ∀ v ∈ ghostVerts vs, v.tree.LeglessGhosts
  | [], _ => by intro v hv; simp [ghostVerts] at hv
  | v :: vs, h => by
    intro u hu
    unfold ghostVerts at hu
    split at hu
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact CTree.leglessGhosts_dropGhost (h v List.mem_cons_self)
      · exact h u (List.mem_cons_of_mem _ hu)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact h _ List.mem_cons_self
      · exact ghostVerts_legless (fun w hw => h w (List.mem_cons_of_mem _ hw)) u hu

/-- The first ghost of records with legless ghosts has no legs. -/
theorem ghostOf_legs_legless : ∀ {vs : List (VRec D)}, (∀ v ∈ vs, v.tree.LeglessGhosts) → (ghostOf vs).legs = []
  | [], _ => rfl
  | v :: vs, h => by
    unfold ghostOf
    split
    · exact CTree.legs_theGhost_legless (h v List.mem_cons_self)
    · exact ghostOf_legs_legless fun w hw => h w (List.mem_cons_of_mem _ hw)

end Lists

theorem fringeDrop_legless : ∀ {L : List (Bool × CTree)}, (∀ f ∈ L, f.2.LeglessGhosts) →
    ∀ f ∈ fringeDrop L, f.2.LeglessGhosts
  | [], _ => by intro f hf; simp [fringeDrop] at hf
  | f :: fs, h => by
    intro g hg
    unfold fringeDrop at hg
    split at hg
    · exact h g (List.mem_cons_of_mem _ hg)
    · split at hg
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact CTree.leglessGhosts_dropGhost (h f List.mem_cons_self)
        · exact h g (List.mem_cons_of_mem _ hg)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact h _ List.mem_cons_self
        · exact fringeDrop_legless (fun g hg => h g (List.mem_cons_of_mem _ hg)) g hg

/-- Removing the first ghost of fringes with legless ghosts keeps their legs. -/
theorem fringeDrop_legs_legless : ∀ {L : List (Bool × CTree)}, (∀ f ∈ L, f.2.LeglessGhosts) →
    (fringeDrop L).flatMap (fun f => f.2.legs) = L.flatMap fun f => f.2.legs
  | [], _ => rfl
  | f :: fs, h => by
    have hf := h f List.mem_cons_self
    unfold fringeDrop
    split
    · rename_i hg
      rw [List.flatMap_cons, CTree.legs_nil_of_isGhost hf hg, List.nil_append]
    · split
      · rename_i _ hg
        rw [List.flatMap_cons, List.flatMap_cons, CTree.legs_dropGhost_legless hf hg]
      · rw [List.flatMap_cons, List.flatMap_cons,
          fringeDrop_legs_legless fun g hg => h g (List.mem_cons_of_mem _ hg)]

/-- The first ghost of fringes with legless ghosts has no legs. -/
theorem fringeGhost_legs_legless : ∀ {L : List (Bool × CTree)}, (∀ f ∈ L, f.2.LeglessGhosts) →
    (fringeGhost L).legs = []
  | [], _ => rfl
  | f :: fs, h => by
    have hf := h f List.mem_cons_self
    unfold fringeGhost
    split
    · rename_i hg
      exact CTree.legs_nil_of_isGhost hf hg
    · split
      · exact CTree.legs_theGhost_legless hf
      · exact fringeGhost_legs_legless fun g hg => h g (List.mem_cons_of_mem _ hg)

/-! ## Capping at no legs -/

theorem filter_ghostKeep_nil (l : List Item) : l.filter (ghostKeep []) = l :=
  List.filter_eq_self.mpr fun x _ => by cases x <;> simp [ghostKeep]

theorem ghostCap_nil (dim : ℕ → ℕ) (Y : Word) (L : List ℕ) (R : List ℕ → ℂ) : ghostCap dim Y [] L R = R := by
  simp [ghostCap]

/-- A map rotated forth and back, on the rotated legs. -/
theorem rotMap_rotMap_back (G : List ℕ → ℂ) {s : ℕ} {N : List ℕ} (hs : s ≤ N.length) (ℓ : ℕ → ℕ) :
    rotMap (rotMap G 0 s) s 0 ((N.rotate s).map ℓ) = G ((N.rotate s).map ℓ) := by
  rw [rotMap_apply _ 0 hs ℓ, List.rotate_zero]
  have h₂ := rotMap_apply G s (Nat.zero_le N.length) ℓ
  rw [List.rotate_zero] at h₂
  exact h₂

section State

variable {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit)

omit [Fintype D] [DecidableEq D] in
theorem Deco.chain_congr_fringeLegs (dc dc' : Deco D) (hr : dc'.right = dc.right) (hs : dc'.seg = dc.seg)
    (hf : ∀ e, dc'.fringeLegs e = dc.fringeLegs e) (p : D) : ∀ ds : List D, dc'.chain p ds = dc.chain p ds
  | [] => rfl
  | w :: ws => by
    show dc'.chain w ws ++ dc'.entry w p = dc.chain w ws ++ dc.entry w p
    rw [Deco.chain_congr_fringeLegs dc dc' hr hs hf w ws]
    simp only [Deco.entry, hr, hs, hf]

omit [Fintype D] [DecidableEq D] in
theorem Deco.pieceReading_congr_fringeLegs (dc dc' : Deco D) (hr : dc'.right = dc.right) (hs : dc'.seg = dc.seg)
    (hf : ∀ e, dc'.fringeLegs e = dc.fringeLegs e) (P : Piece D) : dc'.pieceReading P = dc.pieceReading P := by
  cases P with
  | face ds =>
    show dc'.reading ds = dc.reading ds
    unfold Deco.reading
    cases ds.getLast? with
    | none => rfl
    | some g => exact Deco.chain_congr_fringeLegs dc dc' hr hs hf g ds
  | tree m t => rfl

namespace OState

/-- A state with legless ghosts: the vertex trees and the fringe trees along the black faces have legless ghosts. -/
def LeglessGhosts (st : OState D) : Prop :=
  (∀ v ∈ st.verts, v.tree.LeglessGhosts) ∧ ∀ e ∈ st.blacks.flatten, ∀ f ∈ st.fringes e, f.2.LeglessGhosts

/-- **The face data kept from `s` to `t`**: the contents of the white corners, the legs of the fringes, the inner white
faces, the outer reading, and the outer map on the legs of the outer reading. -/
structure FacesKept (s t : OState D) : Prop where
  seg : t.seg = s.seg
  fringeLegs : ∀ e, t.deco.fringeLegs e = s.deco.fringeLegs e
  whites : t.whites = s.whites
  outerReading : t.frame.outerReading = s.frame.outerReading
  outerMap : ∀ ℓ : ℕ → ℕ, t.outerMap ((itemLegs s.frame.outerReading).map ℓ) =
    s.outerMap ((itemLegs s.frame.outerReading).map ℓ)

theorem FacesKept.refl (s : OState D) : FacesKept s s := ⟨rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

theorem FacesKept.trans {s t u : OState D} (h₁ : FacesKept s t) (h₂ : FacesKept t u) : FacesKept s u where
  seg := h₂.seg.trans h₁.seg
  fringeLegs e := (h₂.fringeLegs e).trans (h₁.fringeLegs e)
  whites := h₂.whites.trans h₁.whites
  outerReading := h₂.outerReading.trans h₁.outerReading
  outerMap ℓ := by
    rw [← h₁.outerReading, h₂.outerMap ℓ, h₁.outerReading, h₁.outerMap ℓ]

/-- The outer map capped at no legs, on the legs of the outer reading. -/
theorem ghostOuterAt_nil (st : OState D) (Y : Word) (ℓ : ℕ → ℕ) :
    st.ghostOuterAt Kt [] Y ((itemLegs st.frame.outerReading).map ℓ) =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) := by
  unfold OState.ghostOuterAt
  rcases hps : st.pieces with _ | ⟨P, _ | ⟨Q, rest⟩⟩
  · rfl
  · cases P with
    | face ds =>
      dsimp only
      rw [OState.outerReading_face hps, filter_ghostKeep_nil, ghostCap_nil]
      unfold afterMark
      rw [itemLegs_rotate]
      exact rotMap_rotMap_back _ (legShift_le _ _) ℓ
    | tree m t => rfl
  · cases P <;> rfl

theorem ghostLegs_legless {st : OState D} (h : st.LeglessGhosts) : st.ghostLegs = [] :=
  ghostOf_legs_legless h.1

theorem leglessGhosts_dropGhost₁ {st : OState D} (h : st.LeglessGhosts) : (st.dropGhost₁ Kt).LeglessGhosts :=
  ⟨ghostVerts_legless h.1, h.2⟩

/-- **Removing the first ghost of the vertex trees, when the ghosts are legless**, keeps the face data. -/
theorem facesKept_dropGhost₁ {st : OState D} (h : st.LeglessGhosts) : FacesKept st (st.dropGhost₁ Kt) := by
  have hgl := ghostLegs_legless h
  have hseg : (st.dropGhost₁ Kt).seg = st.seg := by
    show (fun d => (st.seg d).filter (ghostKeep st.ghostLegs)) = st.seg
    rw [hgl]
    funext d
    exact filter_ghostKeep_nil _
  refine ⟨hseg, fun _ => rfl, ?_, ?_, fun ℓ => ?_⟩
  · show (st.whites.map fun w => (⟨w.ds, ghostCap Kt.dim st.ghostY st.ghostLegs
      (itemLegs (st.deco.reading w.ds)) w.R⟩ : WRec D)) = st.whites
    rw [hgl]
    simp only [ghostCap_nil]
    exact List.map_id' _
  · exact Frame.outerReading_congr_pieces rfl
      fun P _ => Deco.pieceReading_congr_fringeLegs st.deco (st.dropGhost₁ Kt).deco rfl hseg (fun _ => rfl) P
  · show st.ghostOuterAt Kt st.ghostLegs st.ghostY _ = _
    rw [hgl]
    exact ghostOuterAt_nil Kt st _ ℓ

theorem leglessGhosts_dropFringe₁ {st : OState D} {e : D} (he : e ∈ st.blacks.flatten) (h : st.LeglessGhosts) :
    (st.dropFringe₁ Kt e).LeglessGhosts := by
  refine ⟨h.1, fun e' he' f hf => ?_⟩
  change f ∈ Function.update st.fringes e (fringeDrop (st.fringes e)) e' at hf
  by_cases hee : e' = e
  · subst hee
    rw [Function.update_self] at hf
    exact fringeDrop_legless (h.2 e' he) f hf
  · rw [Function.update_of_ne hee] at hf
    exact h.2 e' he' f hf

/-- **Removing the first ghost of the fringes of a dart of a black face, when the ghosts are legless**, keeps the face
data. -/
theorem facesKept_dropFringe₁ {st : OState D} {e : D} (he : e ∈ st.blacks.flatten) (h : st.LeglessGhosts) :
    FacesKept st (st.dropFringe₁ Kt e) := by
  have hg : (fringeGhost (st.fringes e)).legs = [] := fringeGhost_legs_legless (h.2 e he)
  have hfl : ∀ e', (st.dropFringe₁ Kt e).deco.fringeLegs e' = st.deco.fringeLegs e' := by
    intro e'
    show (Function.update st.fringes e (fringeDrop (st.fringes e)) e').flatMap (fun f => f.2.legs) =
      (st.fringes e').flatMap fun f => f.2.legs
    by_cases hee : e' = e
    · subst hee
      rw [Function.update_self]
      exact fringeDrop_legs_legless (h.2 e' he)
    · rw [Function.update_of_ne hee]
  refine ⟨rfl, hfl, ?_, ?_, fun ℓ => ?_⟩
  · show (st.whites.map fun w => (⟨w.ds, ghostCap Kt.dim (fringeGhost (st.fringes e)).ghostWord
      (fringeGhost (st.fringes e)).legs (itemLegs (st.deco.reading w.ds)) w.R⟩ : WRec D)) = st.whites
    rw [hg]
    simp only [ghostCap_nil]
    exact List.map_id' _
  · exact Frame.outerReading_congr_pieces rfl
      fun P _ => Deco.pieceReading_congr_fringeLegs st.deco (st.dropFringe₁ Kt e).deco rfl rfl hfl P
  · show st.ghostOuterAt Kt (fringeGhost (st.fringes e)).legs (fringeGhost (st.fringes e)).ghostWord _ = _
    rw [hg]
    exact ghostOuterAt_nil Kt st _ ℓ

/-- **Removing the first ghost keeps the ghosts legless**, and keeps the face data. -/
theorem dropGhost_legless {st : OState D} (h : st.LeglessGhosts) :
    FacesKept st (st.dropGhost Kt) ∧ (st.dropGhost Kt).LeglessGhosts := by
  by_cases hc : st.verts.any (fun v => v.tree.hasGhost) = true
  · have e : st.dropGhost Kt = st.dropGhost₁ Kt := by unfold OState.dropGhost; simp [hc]
    rw [e]
    exact ⟨facesKept_dropGhost₁ Kt h, leglessGhosts_dropGhost₁ Kt h⟩
  · cases hge : st.ghostEdge with
    | none =>
      have e : st.dropGhost Kt = st := by unfold OState.dropGhost; simp [hc, hge]
      rw [e]
      exact ⟨FacesKept.refl st, h⟩
    | some e' =>
      have e : st.dropGhost Kt = st.dropFringe₁ Kt e' := by unfold OState.dropGhost; simp [hc, hge]
      rw [e]
      have he' := (ghostEdge_some hge).1
      exact ⟨facesKept_dropFringe₁ Kt he' h, leglessGhosts_dropFringe₁ Kt he' h⟩

theorem dropGhosts_iter_legless : ∀ (n : ℕ) {st : OState D}, st.LeglessGhosts →
    FacesKept st ((OState.dropGhost Kt)^[n] st) ∧ ((OState.dropGhost Kt)^[n] st).LeglessGhosts
  | 0, _, h => ⟨FacesKept.refl _, h⟩
  | n + 1, st, h => by
    rw [Function.iterate_succ_apply]
    obtain ⟨a, b⟩ := dropGhost_legless Kt h
    obtain ⟨c, d⟩ := dropGhosts_iter_legless n b
    exact ⟨a.trans c, d⟩

/-- **Removing every ghost keeps the ghosts legless**, and keeps the face data. -/
theorem dropGhosts_legless {st : OState D} (h : st.LeglessGhosts) :
    FacesKept st (st.dropGhosts Kt) ∧ (st.dropGhosts Kt).LeglessGhosts :=
  dropGhosts_iter_legless Kt _ h

/-- **Wrapping the ghost roots keeps the ghosts legless.** -/
theorem leglessGhosts_wrapRoot {st : OState D} (h : st.LeglessGhosts) : st.wrapRoot.LeglessGhosts := by
  refine ⟨fun v hv => ?_, h.2⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  exact CTree.leglessGhosts_wrapGhost (h.1 u hu)

/-- Wrapping the ghost roots keeps the face data. -/
theorem facesKept_wrapRoot (st : OState D) : FacesKept st st.wrapRoot :=
  ⟨rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

/-- **The cleaning of a state with legless ghosts keeps its face data**, and keeps the ghosts legless. -/
theorem clean₃_legless {st : OState D} (h : st.LeglessGhosts) :
    FacesKept st (st.clean₃ Kt) ∧ (st.clean₃ Kt).LeglessGhosts := by
  obtain ⟨a, b⟩ := dropGhosts_legless Kt h
  obtain ⟨c, d⟩ := dropGhosts_legless Kt (leglessGhosts_wrapRoot b)
  exact ⟨(a.trans (facesKept_wrapRoot _)).trans c, d⟩

end OState

open OState

/-- **The cleaning keeps the contents of the white corners** of a state with legless ghosts. -/
theorem clean₃_seg_legless {st : OState D} (h : st.LeglessGhosts) : (st.clean₃ Kt).seg = st.seg :=
  (clean₃_legless Kt h).1.seg

/-- **The cleaning keeps the legs of the fringes** of a state with legless ghosts. -/
theorem clean₃_fringeLegs_legless {st : OState D} (h : st.LeglessGhosts) (e : D) :
    (st.clean₃ Kt).deco.fringeLegs e = st.deco.fringeLegs e :=
  (clean₃_legless Kt h).1.fringeLegs e

/-- **The cleaning keeps the inner white faces** of a state with legless ghosts. -/
theorem clean₃_whites_legless {st : OState D} (h : st.LeglessGhosts) : (st.clean₃ Kt).whites = st.whites :=
  (clean₃_legless Kt h).1.whites

/-- **The cleaning keeps the outer reading** of a state with legless ghosts. -/
theorem clean₃_outerReading_legless {st : OState D} (h : st.LeglessGhosts) :
    (st.clean₃ Kt).frame.outerReading = st.frame.outerReading :=
  (clean₃_legless Kt h).1.outerReading

/-- **The cleaning keeps the outer map on the legs of the outer reading** of a state with legless ghosts. -/
theorem clean₃_outerMap_legless {st : OState D} (h : st.LeglessGhosts) (ℓ : ℕ → ℕ) :
    (st.clean₃ Kt).outerMap ((itemLegs st.frame.outerReading).map ℓ) =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) :=
  (clean₃_legless Kt h).1.outerMap ℓ

end State

end SymPlGH.Decision.Even.Open

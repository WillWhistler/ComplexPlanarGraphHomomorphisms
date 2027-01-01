module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassStep
public import SymPlGH.Paper.Section14RecordMoveWBClearStatePasses
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCodes

/-!
# The two passes of the clearing of a white bigon (proof of Theorem 14.10, `Clearing`)

After the two vertices of the white bigon `[d, φ d]` are cleared, a record describing the canonical cleaned state
(`OState.wbStage₅`) with the enumeration `e` lists the face of `i = e d` as `[i, F i]` or `[F i, i]`
(`disk_face`). The pass of the deleted corner at `L⁻¹ (R i)`, left out for an empty stretch, and then the pass of the
deleted corner at `L⁻¹ (L⁻¹ i)` give a record describing the canonical cleaned cleared state (`OState.wbClear`) with
the same enumeration of the darts, the invariants between the stages, the sound forms, the pieces of the hanging
trees, the dart code and the faces at their places kept, and the disk listed `[F i, i]` (`wbPasses_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem dartsOf_map_val_wb {m : ℕ} (e : Dt ≃ Fin m) : ∀ (l : List ℕ), (∀ i ∈ l, i < m) →
    (dartsOf e l).map (fun w => (e w).val) = l
  | [], _ => rfl
  | i :: l, h => by
    have hi := h i List.mem_cons_self
    have ih := dartsOf_map_val_wb e l fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [dartsOf, List.filterMap_cons, hi, ↓reduceDIte, List.map_cons] at ih ⊢
    rw [ih]
    simp

theorem forall₂_exists_left_wb {α β : Type} {R : α → β → Prop} {b : β} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → b ∈ l' → ∃ a ∈ l, R a b
  | _, _, .nil, h => absurd h List.not_mem_nil
  | _, _, .cons hab hr, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := forall₂_exists_left_wb hr h
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

/-- **The face of the record matched with a white face of two darts** `[a, b]` or `[b, a]` is the first face holding
`e a`, listed `[e a, e b]` or `[e b, e a]`. -/
theorem disk_face {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hD : DenotesE Kt K r nm e st) (hS : StageInv K letters r) {w : WRec Dt} (hw : w ∈ st.whites) {a b : Dt}
    (hab : a ≠ b) (hds : w.ds = [a, b] ∨ w.ds = [b, a]) :
    r.diskIdx (e a).val < r.faces.length ∧
      ((r.faceGet (r.diskIdx (e a).val)).1 = [(e a).val, (e b).val] ∨
        (r.faceGet (r.diskIdx (e a).val)).1 = [(e b).val, (e a).val]) := by
  obtain ⟨outer, inner, hfaces, -, ws, hperm, hF⟩ := hD.2.1.2.2.2.2.2.2.2
  obtain ⟨f, hf, hfw⟩ := forall₂_exists_left_wb hF (hperm.symm.subset hw)
  have hf' : f ∈ r.faces := by rw [hfaces]; exact List.mem_cons_of_mem _ hf
  obtain ⟨j, t, hj, -⟩ := hfw.2
  have hmap := dartsOf_map_val_wb e f.1 (hS.facesNodup.2.1 f hf')
  have hmw : ∀ y, y ∈ w.ds ↔ y = a ∨ y = b := by
    intro y
    rcases hds with h | h <;> rw [h] <;> simp [or_comm]
  have hmem : ∀ x, x ∈ f.1 ↔ x = (e a).val ∨ x = (e b).val := by
    intro x
    rw [← hmap, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ w.ds := by rw [hj]; exact List.mem_rotate.mpr hy
      rcases (hmw y).mp hy' with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨a, by have := (hmw a).mpr (.inl rfl); rw [hj] at this; exact List.mem_rotate.mp this, rfl⟩
      · exact ⟨b, by have := (hmw b).mpr (.inr rfl); rw [hj] at this; exact List.mem_rotate.mp this, rfl⟩
  have hne : (e a).val ≠ (e b).val := fun h => hab (e.injective (Fin.ext h))
  have hpair := eq_pair_of_mem_iff hne (face_nodup hS hf') hmem
  have hex : ∃ x ∈ r.faces, decide ((e a).val ∈ x.1) = true := ⟨f, hf', by simp [hmem]⟩
  have hlt : r.diskIdx (e a).val < r.faces.length := List.findIdx_lt_length_of_exists hex
  have hget : decide ((e a).val ∈ (r.faces[r.diskIdx (e a).val]'hlt).1) = true := List.findIdx_getElem (w := hlt)
  have heq : r.faces[r.diskIdx (e a).val]'hlt = f :=
    face_unique hS (List.getElem_mem hlt) hf' (by simpa using hget) ((hmem _).mpr (.inl rfl))
  refine ⟨hlt, ?_⟩
  rw [faceGet_eq hlt, heq]
  exact hpair

theorem canon_S_wb (s : OState Dt) : (s.canon Kt).S = s.S := rfl

theorem passNext_S_wb (s : OState Dt) (pre post : List (VRec Dt)) (r₀ : Dt) (ds : List Dt) (T : CTree) (k : Dt)
    (yf ys : List ℕ) : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).S = s.S := rfl

theorem passNext_pieces_wb (s : OState Dt) (pre post : List (VRec Dt)) (r₀ : Dt) (ds : List Dt) (T : CTree)
    (k : Dt) (yf ys : List ℕ) : ((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).pieces =
      s.pieces.map (Piece.rotateBy (turnTo (s.S.right (s.S.left k)))) := rfl

theorem canon_whites_ds_wb (s : OState Dt) : (s.canon Kt).whites.map (·.ds) = s.whites.map (·.ds) := by
  simp [OState.canon, OState.canonU, List.map_map]; rfl

/-- Two powers of the rotation: a dart on the cycle of the rotation two steps on. -/
theorem sameCycle_left_left (S : PermutationSystem Dt) (x : Dt) : S.left.SameCycle x (S.left (S.left x)) :=
  ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]⟩

section Passes

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The two passes of the clearing of a white bigon on records.** -/
theorem wbPasses_next (hrot : ops.rotInv = true) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hK : K.DetachedLocal)
    (laws : KitLaws Kt letters decs) {X : OState Dt} {d : Dt} (hX : OpenInv Kt letters decs PM X) (h : WBAt X d)
    {ds₀ : List Dt} (hp : X.pieces = [.face ds₀])
    (G₅ : ∀ x ∈ (X.wbStage₅ d).blacks.flatten, ((X.wbStage₅ d).fringes x).any fringeHasGhost = false)
    (G₆ : ∀ x ∈ (X.wbStage₆ Kt d).blacks.flatten, ((X.wbStage₆ Kt d).fringes x).any fringeHasGhost = false)
    {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e ((X.wbStage₅ d).canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hP : r.StretchPieces) :
    ∃ (nm' : Naming) (e' : Dt ≃ Fin ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
        ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val).graph.count),
      (∀ x, (e' x).val = (e x).val) ∧
      DenotesE Kt K ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
        ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val) nm' e' ((X.wbClear Kt d).canon Kt) ∧
      StageInv K letters ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
        ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val) ∧
      ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
        ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val).FormsSound K Kt ∧
      ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
        ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val).StretchPieces ∧
      ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
        ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val).graph = r.graph ∧
      (∀ x, ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
        ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val).dartsAt x = r.dartsAt x) ∧
      (((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
        ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val).faceGet (r.diskIdx (e d).val)).1 =
          [r.graph.F (e d).val, (e d).val] ∧
      StageInv K letters (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val) ∧
      r.PassCost (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val) ∧
      (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).PassCost
        ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).wbPassLast
          ops (r.graph.Linv (r.graph.Linv (e d).val)) (e d).val) ∧
      (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).FormsSound K Kt ∧
      r.diskIdx (e d).val < r.faces.length ∧
      (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).diskIdx (e d).val <
        (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).faces.length := by
  obtain ⟨hst₅, -, dat₁, hst₆, -, dat₂⟩ := WBAt.wbClear_passData laws hX h
  have hdim : K.A.dim = Kt.dim := hD.1
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hφd : φd = X.S.left (X.S.right d) := rfl
  set k₁ := X.S.left⁻¹ (X.S.right d) with hk₁
  set k₂ := X.S.left⁻¹ (X.S.left⁻¹ d) with hk₂
  have ek₁ : r.graph.Linv (r.graph.R (e d).val) = (e k₁).val := by rw [← hR, vac_Linv_e hL]
  have ek₂ : r.graph.Linv (r.graph.Linv (e d).val) = (e k₂).val := by rw [vac_Linv_e hL, vac_Linv_e hL]
  have Lk₁ : X.S.left k₁ = X.S.right d := WBAt.left_left_inv X _
  have LLk₁ : X.S.left (X.S.left k₁) = φd := by rw [Lk₁, hφd]
  have Lk₂ : X.S.left k₂ = X.S.left⁻¹ d := WBAt.left_left_inv X _
  have LLk₂ : X.S.left (X.S.left k₂) = d := by rw [Lk₂, WBAt.left_left_inv]
  have hRR : ∀ x, X.S.right (X.S.right x) = x := fun x => X.C.pairInvolutive x
  have hne : φd ≠ d := h.phi_ne
  have hns : ¬ X.S.left.SameCycle d φd := h.not_sameVertex
  -- the darts of the two passes
  have hA₁ : r.passA (e k₁).val = (e d).val := by
    unfold Record.passA; rw [← hL, ← hR, Lk₁, hRR]
  have hB₁ : r.passB (e k₁).val = (e φd).val := by
    unfold Record.passB; rw [← hL, ← hL, LLk₁]
  have hk₁d : k₁ ≠ d := by
    intro hk; apply hns
    have := sameCycle_left_left X.S d
    rwa [← hk, LLk₁, hk] at this
  have hk₁φ : k₁ ≠ φd := by
    intro hk; apply h.left_left_phi_ne
    rw [← hφ, ← hk]; exact LLk₁.trans hk.symm
  have hk₂d : k₂ ≠ d := by
    intro hk; apply h.left_left_ne
    rw [← hk]; exact LLk₂.trans hk.symm
  have hk₂φ : k₂ ≠ φd := by
    intro hk; apply hns
    have := sameCycle_left_left X.S φd
    rw [← hk, LLk₂] at this
    rw [hk] at this
    exact this.symm
  have hev : ∀ {x y : Dt}, x ≠ y → (e x).val ≠ (e y).val := fun hxy h => hxy (e.injective (Fin.ext h))
  -- the disk of the record after the clearings
  obtain ⟨w₅, hw₅, hdw₅⟩ := WBAt.disk_mem hst₅.inv (st := X.wbStage₅ d) ⟨h.move, h.white, h.shoreL⟩
  have hds₅ := WBAt.disk_ds hst₅.inv (st := X.wbStage₅ d) ⟨h.move, h.white, h.shoreL⟩ hw₅ hdw₅
  obtain ⟨w, hw, hwd⟩ : ∃ w ∈ ((X.wbStage₅ d).canon Kt).whites, w.ds = w₅.ds := by
    have := List.mem_map_of_mem (f := (·.ds)) hw₅
    rw [← canon_whites_ds_wb] at this
    obtain ⟨w, hw, hwd⟩ := List.mem_map.mp this
    exact ⟨w, hw, hwd⟩
  obtain ⟨hfi, hdisk⟩ := disk_face hD hS hw hne.symm (by rw [hwd]; exact hds₅)
  -- the first pass
  have hp₅ : (X.wbStage₅ d).pieces = [.face ds₀] := hp
  have hbk₁ : (X.wbStage₅ d).S.left ((X.wbStage₅ d).S.left k₁) ≠ k₁ := by
    show X.S.left (X.S.left k₁) ≠ k₁
    rw [LLk₁]; exact hk₁φ.symm
  have hdisk₁ : (r.faceGet (r.diskIdx (e d).val)).1 = [r.passA (e k₁).val, r.passB (e k₁).val] ∨
      (r.faceGet (r.diskIdx (e d).val)).1 = [r.passB (e k₁).val, r.passA (e k₁).val] := by
    rw [hA₁, hB₁]; exact hdisk
  have hkf₁ : (e k₁).val ∉ (r.faceGet (r.diskIdx (e d).val)).1 := by
    rcases hdisk with h' | h' <;> rw [h'] <;> simp [hev hk₁d, hev hk₁φ]
  obtain ⟨nm₃, e₃, he₃, hD₃, hS₃, hF₃, hP₃, hg₃, hd₃, hl₃, hz₃, hc₃⟩ := wbPassFirst_next ops hrot hdim PL M hbank hD hS
    hF hP hK laws hst₅.inv hst₅.supply hp₅ dat₁ G₅ hbk₁ (e d).val hfi hdisk₁ hkf₁
  rw [ek₁, ek₂]
  -- the second pass
  have hD₃' : DenotesE Kt K (r.wbPassFirst ops (e k₁).val (e d).val) nm₃ e₃ ((X.wbStage₆ Kt d).canon Kt) := hD₃
  have hp₆ : (X.wbStage₆ Kt d).pieces = [.face (ds₀.drop (turnTo (X.S.right (X.S.left k₁)) ds₀) ++
      ds₀.take (turnTo (X.S.right (X.S.left k₁)) ds₀))] := by
    show (X.wbStage₅ d).pieces.map (Piece.rotateBy (turnTo (X.S.right (X.S.left k₁)))) = _
    rw [hp₅]; rfl
  have hbk₂ : (X.wbStage₆ Kt d).S.left ((X.wbStage₆ Kt d).S.left k₂) ≠ k₂ := by
    rw [show (X.wbStage₆ Kt d).S = X.S from passNext_S_wb ..]
    rw [LLk₂]; exact hk₂d.symm
  have hidx : (r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val = r.diskIdx (e d).val := diskIdx_eq_of_dartsAt (hd₃ _)
  have hfi₃ : (r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val < (r.wbPassFirst ops (e k₁).val (e d).val).faces.length := by
    rw [hidx, length_eq_of_dartsAt (hd₃ (e d).val)]; exact hfi
  have hgL : ∀ n, (r.wbPassFirst ops (e k₁).val (e d).val).graph.L n = r.graph.L n := fun n => by rw [hg₃]
  have hgR : ∀ n, (r.wbPassFirst ops (e k₁).val (e d).val).graph.R n = r.graph.R n := fun n => by rw [hg₃]
  have hA₂ : (r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val = (e φd).val := by
    unfold Record.passA; rw [hgL, hgR, he₃, ← hL, Lk₂, ← hR, ← h.right_phi, hRR]
  have hB₂ : (r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val = (e d).val := by
    unfold Record.passB; rw [hgL, hgL, he₃, ← hL, ← hL, LLk₂]
  have hlist₃ : ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet (r.diskIdx (e d).val)).1 = [(e d).val, (e φd).val] ∨
      ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet (r.diskIdx (e d).val)).1 = [(e φd).val, (e d).val] := by
    by_cases hz : r.passFz (e k₁).val = []
    · rw [hz₃ hz]; exact hdisk
    · left; rw [hl₃ hz, hA₁, hB₁]
  have hdisk₂ : ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 = [(r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val, (r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val] ∨
      ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 = [(r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val, (r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val] := by
    rw [hA₂, hB₂, hidx]
    rcases hlist₃ with h' | h'
    · exact .inr h'
    · exact .inl h'
  have hkf₂ : (e₃ k₂).val ∉ ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 := by
    rw [hidx, he₃]
    rcases hlist₃ with h' | h' <;> rw [h'] <;> simp [hev hk₂d, hev hk₂φ]
  rw [← he₃ k₂]
  obtain ⟨nm₄, e₄, he₄, hD₄, hS₄, hF₄, hP₄, hg₄, hd₄, hl₄, hc₄⟩ := wbPassLast_next ops hrot (hD₃'.1) PL M hbank hD₃' hS₃
    hF₃ hP₃ hK laws hst₆.inv hst₆.supply hp₆ dat₂ G₆ hbk₂ (e d).val hfi₃ hdisk₂ hkf₂
  refine ⟨nm₄, e₄, fun x => (he₄ x).trans (he₃ x), hD₄, hS₄, hF₄, hP₄, hg₄.trans hg₃,
    fun x => (hd₄ x).trans (hd₃ x), ?_, hS₃, hc₃, hc₄, hF₃, hfi, hfi₃⟩
  rw [← hidx, hl₄, hA₂, hB₂]
  congr 1
  show (e φd).val = r.graph.L (r.graph.R (e d).val)
  rw [← hR, ← hL, hφd]

end Passes

end SymPlGH.Paper.Section14Record

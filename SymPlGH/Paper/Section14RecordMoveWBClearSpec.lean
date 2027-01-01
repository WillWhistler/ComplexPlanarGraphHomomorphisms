module

public import SymPlGH.Paper.Section14RecordMoveWBClearCore
public import SymPlGH.Paper.Section14RecordMoveWBClearShapes

/-!
# The clearing of a white bigon on records (proof of Theorem 14.10, `Clearing`; Lemma 14.23)

The record cleared at a white bigon (`Record.wbClearRec`) has on the stems of its two vertices the corner leaves of
the deleted `P` and `Q`: the tree of each vertex cleared has a corner leaf on its stem below at most one crossing by
the passage, the passes keep it, and the crossing on the stem of `φ d` is read by the passage at the end
(`wbClearRec_stems`). With the facts of the clearing (`wbClearRec_core`) this is the clearing on records
(`wbClearSpec_rec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The stems of the two vertices of the cleared record.** -/
theorem wbClearRec_stems {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {r : Record} {i : ℕ} (hs₁ : ClearSpot r i) (hL₁ : r.graph.Linv (r.graph.Linv i) ≠ i)
    (hs₂ : ClearSpot (r.clearVertex i) (r.graph.F i))
    (hL₂ : (r.clearVertex i).graph.Linv ((r.clearVertex i).graph.Linv (r.graph.F i)) ≠ r.graph.F i)
    (hne : i ≠ r.graph.F i)
    (hroot : ((r.clearVertex i).vertexTrees[(r.clearVertex i).hubIndex (r.graph.F i)]'hs₂.hub_lt).1 ≠ i) :
    (∃ cx Wx, (Record.wbClearRec ops r i).vertexTrees.lookup i = some Wx ∧ StemAt Wx cx none) ∧
      ∃ cy Wy, (Record.wbClearRec ops r i).vertexTrees.lookup (r.graph.F i) = some Wy ∧ StemAt Wy cy (some false) := by
  obtain ⟨cx, W₁, h₁, s₁⟩ := Record.clearVertex_stem hs₁ hL₁
  have h₁' : ((r.clearVertex i).clearVertex (r.graph.F i)).vertexTrees.lookup i = some W₁ := by
    rw [Record.clearVertex_lookup_other hs₂ hne hroot]; exact h₁
  obtain ⟨cy, W₂, h₂, s₂⟩ := Record.clearVertex_stem hs₂ hL₂
  set r₂ := (r.clearVertex i).clearVertex (r.graph.F i) with hr₂
  have P₁ := Record.wbPassFirst_stemStep ops r₂ (r.graph.Linv (r.graph.R i)) i
  set r₃ := r₂.wbPassFirst ops (r.graph.Linv (r.graph.R i)) i with hr₃
  have P₂ := Record.wbPassLast_stemStep ops r₃ (r.graph.Linv (r.graph.Linv i)) i
  obtain ⟨W₃, h₃, s₃⟩ := P₁ i W₁ cx (some false) h₁' s₁
  obtain ⟨W₄, h₄, s₄⟩ := P₂ i W₃ cx _ h₃ s₃
  obtain ⟨V₃, g₃, t₃⟩ := P₁ (r.graph.F i) W₂ cy (some false) h₂ s₂
  obtain ⟨V₄, g₄, t₄⟩ := P₂ (r.graph.F i) V₃ cy _ g₃ t₃
  exact ⟨⟨cx, _, (Record.flipStem_stem _ (r.graph.F i) h₄ s₄).choose_spec⟩,
    ⟨cy, _, (Record.flipStem_stem_self _ g₄ t₄).choose_spec⟩⟩

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The clearing on records** (proof of Theorem 14.10, `Clearing`; Lemma 14.23): `Record.wbClearRec` satisfies
`WBClearSpec` for the cleaning `strip` then `clean₃`, when the kit keeps detached trees local and the bank wires have
listed letters. -/
theorem wbClearSpec_rec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) :
    WBClearSpec Kt K letters decs PM (fun s => s.strip.clean₃ Kt) ops (Record.wbClearRec ops) := by
  intro Dt _ _ st r nm e ds c d laws _ hrot PL M _ hD hu hcl hS hN hF hp spot hoi h
  obtain ⟨nm', e', hDc, hDcan, hev, hDU, hhang, hS', hF', hg, hq, hk, hρ, hvl, hx, hPB, hE, -⟩ :=
    wbClearRec_core ops hK hbank laws hrot PL M hD hu hcl hS hN hF hp spot hoi h
  set X := st.liftAt c with hX
  have hpX : X.pieces = [.face ds] := hp
  have hdim : K.A.dim = Kt.dim := hD.1
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hD
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD₀.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD₀.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hFd : r.graph.F (e d).val = (e φd).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    rw [← hR, ← hL, hφ]; rfl
  -- the places of the two clearings
  have hu₀ := uinv_canon_of_stateInv hoi.inv hoi.supply hpX
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu₀ d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu₀ hD₀ hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  obtain ⟨hS₁, -⟩ := Record.clearVertex_stageInv hK hdim PL M hS hF hs₁
  obtain ⟨nm₁, hD₁⟩ : ∃ nm₁, DenotesE Kt K (r.clearVertex (e d).val) nm₁ (clearEnum r (e d).val e)
      ((wbClearX X d).canon Kt) :=
    clearVertex_canon (wbClearAt_x laws hu hcl spot hoi h) hoi.inv hpX hoi.supply hD₀ hS hK hS.itemsOfTrees
  have hX₁ := WBAt.openInv_wbClearX laws hoi h
  have hu₁ := uinv_canon_of_stateInv hX₁.inv hX₁.supply (ds := ds) hpX
  obtain ⟨v₁, hv₁, hyv₁⟩ := uinv_vert_of_dart hu₁ φd
  have hs₂ : ClearSpot (r.clearVertex (e d).val) (e φd).val :=
    clearSpot_clearVertex hD₀ hN h.not_sameVertex (fun _ => rfl) hu₁ hD₁ hS₁ hv₁ hyv₁ h.black_phi
  have hL₁ : ∀ x, (clearEnum r (e d).val e (X.S.left x)).val =
      (r.clearVertex (e d).val).graph.L (clearEnum r (e d).val e x).val := fun x => hD₁.2.1.1 x
  have hL2₁ : r.graph.Linv (r.graph.Linv (e d).val) ≠ (e d).val := linv_linv_ne hL h.left_left_ne
  have hL2₂ : (r.clearVertex (e d).val).graph.Linv ((r.clearVertex (e d).val).graph.Linv (r.graph.F (e d).val)) ≠
      r.graph.F (e d).val := by
    rw [hFd]; exact linv_linv_ne hL₁ h.left_left_phi_ne
  have hs₂F : ClearSpot (r.clearVertex (e d).val) (r.graph.F (e d).val) := by rw [hFd]; exact hs₂
  have hne : (e d).val ≠ r.graph.F (e d).val := by
    rw [hFd]; intro h'; exact h.phi_ne (e.injective (Fin.ext h'.symm))
  have hroot : ((r.clearVertex (e d).val).vertexTrees[(r.clearVertex (e d).val).hubIndex (r.graph.F (e d).val)]'
      hs₂F.hub_lt).1 ≠ (e d).val := by
    have hidx := hubIndex_clearVertex hD₀ d φd
    have hy₀ : r.hubIndex (e φd).val < r.vertexTrees.length := by
      have := hs₂.hub_lt
      rwa [hidx, (Record.clearVertex_counts_hub r (e d).val fun hi => hN.1 _ (List.getElem_mem hi)).2.2.1] at this
    obtain ⟨hne', -⟩ := hubTree_clearVertex_other hD₀ h.not_sameVertex hs₁ hy₀
    obtain ⟨hvt, -⟩ := Record.clearVertex_some (Record.clearData_eq hs₁.hub_lt)
    have key : ∀ (L : List (ℕ × RTree)) (k : ℕ) (hk : k < L.length),
        L = r.vertexTrees.set (r.hubIndex (e d).val) ((e d).val,
          RTree.collapse ((((r.cvTree (e d).val).bare none r.cvState).1).dropWhile fun t => t.cornerNames.isEmpty)) →
        k = r.hubIndex (e φd).val → (L[k]'hk).1 ≠ (e d).val := by
      intro L k hk hL' hk'
      subst hL' hk'
      rw [List.getElem_set_ne (Ne.symm hne')]
      intro heq
      obtain ⟨u, hu₁', hu₂⟩ := hub_sameCycle hD₀ hy₀
      have huy : X.S.left.SameCycle u φd := (hu₂ φd).mp (List.findIdx_getElem (w := hy₀))
      rw [heq] at hu₁'
      have hud : u = d := e.injective (Fin.ext hu₁'.symm)
      subst hud
      exact h.not_sameVertex huy
    have := key _ _ hs₂F.hub_lt hvt (by rw [← hFd] at hidx; rw [hidx, hFd])
    exact this
  obtain ⟨⟨cx, Wx, hlx, hsx⟩, ⟨cy, Wy, hly, hsy⟩⟩ := wbClearRec_stems ops hs₁ hL2₁ hs₂F hL2₂ hne hroot
  -- the cleared state
  obtain ⟨hoiC, -, hbase, -, hcn, -, hvx, hvy, -, -⟩ := h.wbClear_spec laws hoi
  obtain ⟨dsc, hpc⟩ := wbClear_pieces Kt (st := X) d hpX
  have huc := uinv_canon_of_stateInv hoiC.inv hoiC.supply hpc
  have hvx' : (⟨d, X.S.left⁻¹ d :: X.S.left⁻¹ (X.S.left⁻¹ d) :: (X.wbRecX d).1, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn (X.wbPsX Kt d) (.leaf ((X.wbClear Kt d).cname (X.S.left⁻¹ (X.S.left⁻¹ d))))
        :: (X.wbPartsX d).2.2))⟩ : VRec Dt) ∈ (X.wbClear Kt d).verts := by rw [hcn]; exact hvx
  have hvy' : (⟨φd, X.S.right d :: X.S.left⁻¹ (X.S.right d) :: (X.wbRecY d).1, .copy (CForest.ofList
      (SymPlGH.Decision.Even.Open.stackOn (X.wbPsY Kt d) (.leaf ((X.wbClear Kt d).cname (X.S.left⁻¹ (X.S.right d))))
        :: (X.wbPartsY d).2.2))⟩ : VRec Dt) ∈ (X.wbClear Kt d).verts := by rw [hcn]; exact hvy
  have hbx : (X.wbClear Kt d).black (X.S.left⁻¹ (X.S.left⁻¹ d)) = true := by
    rw [OState.black_of_base hbase]; exact h.black_kz
  have hby : (X.wbClear Kt d).black (X.S.left⁻¹ (X.S.right d)) = true := by
    rw [OState.black_of_base hbase]; exact h.black_kb
  have hlx' : (Record.wbClearRec ops r (e d).val).vertexTrees.lookup (e' d).val = some Wx := by rw [hev]; exact hlx
  have hly' : (Record.wbClearRec ops r (e d).val).vertexTrees.lookup (e' φd).val = some Wy := by
    rw [hev, ← hFd]; exact hly
  obtain ⟨shX, rootX, formX, -, -⟩ :=
    stack_stem_of_denotes huc hDcan hS' (hoiC.inv.cname_mark _ hbx) hvx' hlx' hsx
  obtain ⟨shY, rootY, -, nonY, emY⟩ :=
    stack_stem_of_denotes huc hDcan hS' (hoiC.inv.cname_mark _ hby) hvy' hly' hsy
  rw [hev] at shX rootX
  rw [hev] at shY rootY
  refine ⟨nm', e', hDc, hev, hDU, shX, shY, ⟨⟨_, rootY, emY, fun hne₀ => ?_⟩, ⟨_, rootX, formX⟩⟩, hhang, hS', hF',
    hg, hq, hk, hρ, hvl, hx, hPB, hE⟩
  obtain ⟨κ, p, inv, hT, hb, hw⟩ := nonY hne₀
  have hinv : inv = false := hb false rfl
  subst hinv
  exact ⟨κ, p, hT, by simpa [crossWord] using hw⟩

end SymPlGH.Paper.Section14Record

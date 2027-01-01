module
public import SymPlGH.Paper.Section14PlusKeyRotDSeam
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
attribute [local instance] Classical.propDecidable
variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {X : CompressedExpansion P.R.signature} {H : Type} [Group H] {σ : Fin P.R.letters → H}
set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" d:max => flatten Cat r.program (Disc.term (𝐊) d)
local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐂" => rotDCtx X (𝐖) σ
local notation "ΔP" => Disc Letter (Section14Composite.Piece P)


theorem rotDIncl_aux {i tR tL j k ji ja : ℕ} {Yf uS uT : Word} {sp : RotSide P}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hji : ji < 2) (hja : 2 ≤ ja) (s : Bool) (np : ℕ)
    (hs : SideSpec Cat r.program 𝐥 K i ji ja Yf uS uT (some sp)) :
    𝐂 sp.incl.expr = List.replicate (rotSideInclKeys 𝐥 i ji s np (some sp)).length 1 ∧
    (∀ s' t, PlusVarKey.trans i s' t ∈ rotSideInclKeys 𝐥 i ji s np (some sp) → t = 0) ∧
    ∀ s' t, PlusVarKey.trans i s' t ∉ rotSideAdjKeys 𝐥 i ja (some sp) := by
  obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, hb, hx, hy, rfl⟩ := hs
  obtain ⟨kx, -, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨ky, -, rfl⟩ := Option.map_eq_some_iff.mp hy
  simp only [rotSideInclKeys, rotSideAdjKeys, ha, rotDCtx_wrapOcc_incl hi hji, rotOccKeys_incl hi hji,
    rotOccKeys_adj hi hja]
  by_cases hn : 0 < np <;> simp [rotInclKey, hn, hji]

theorem rotDIncl {i tR tL j k ji ja : ℕ} {Yf uS uT : Word} {o : Option (RotSide P)}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hji : ji < 2) (hja : 2 ≤ ja) (s : Bool) (np : ℕ)
    (hs : SideSpec Cat r.program 𝐥 K i ji ja Yf uS uT o) :
    (∀ s' t, PlusVarKey.trans i s' t ∈ rotSideInclKeys 𝐥 i ji s np o → t = 0) ∧
    ∀ s' t, PlusVarKey.trans i s' t ∉ rotSideAdjKeys 𝐥 i ja o := by
  cases o with
  | none => simp [rotSideInclKeys, rotSideAdjKeys]
  | some sp => exact (rotDIncl_aux (X := P.X) (σ := fun _ => (1 : Unit)) hi hji hja s np hs).2

theorem rotDCtx_incl {i tR tL j k : ℕ} {Yf uS uT Yf' uS' uT' : Word} {oR oL : Option (RotSide P)}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hR : SideSpec Cat r.program 𝐥 K i 0 3 Yf uS uT oR)
    (hL : SideSpec Cat r.program 𝐥 K i 1 2 Yf' uS' uT' oL)
    (hls : Cat.Listed (sideSrc oL)) (hs : wordPerm σ ((sideSrc oL).map X.letterOf) = 1)
    (np : ℕ) (Δ : ΔP) :
    𝐂 (𝐅 (inclR oR oL (inclL Cat oR oL Δ))) =
      List.replicate (rotSideInclKeys 𝐥 i 0 true np oR ++ rotSideInclKeys 𝐥 i 1 false np oL).length 1 ++
      𝐂 (𝐅 Δ) := by
  have el : 𝐂 (𝐅 (inclL Cat oR oL Δ)) =
      List.replicate (rotSideInclKeys 𝐥 i 1 false np oL).length 1 ++ 𝐂 (𝐅 Δ) := by
    cases oL with
    | none => rfl
    | some sp =>
      have hin := (rotDIncl_aux (X := X) (σ := σ) hi (by decide) (by decide) false np hL).1
      simp only [inclL, rotDCtx_L, hin]
  rw [List.length_append, List.replicate_add, List.append_assoc, ← el]
  cases oR with
  | none => rfl
  | some sp =>
    have hin := (rotDIncl_aux (X := X) (σ := σ) hi (by decide) (by decide) true np hR).1
    simp only [inclR, rotDCtx_R _ _ _ _ hls hs, hin]

theorem rotDCtx_pairing (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (dJ : ΔP) :
    𝐂 (𝐅 (rotDisc' Cat r.program oR oL ss c₁ c₂ dJ)) =
      𝐂 (𝐅 (inclR oR oL (inclL Cat oR oL (rotWraps' Cat r.program oR oL ss (rotPorts Cat r.program c₁)
        (adjL Cat oR oL (adjR Cat oR oL dJ)))))) := by
  simp only [rotDisc', Disc.term, flatten, rotDCtx_comp, rotDCtx_tensor, rotDCtx_idPorts,
    rotDCtx_empty (pvc_capPorts _), List.map_nil, List.append_nil]

theorem rotDColourPerm (Cat : PlusCatalogue P) (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) =
    (σ (X.letterOf a))⁻¹) (o : Option (RotSide P)) :
    wordPerm σ ((rotSideColours Cat o).map X.letterOf) = 1 := by
  cases o with
  | none => rfl
  | some sp =>
    have e : Cat.colourLetter sp.side true =
        ((Cat.colourLetter sp.side false).1, !(Cat.colourLetter sp.side false).2) := by
      simp [PlusCatalogue.colourLetter]
    simp [rotSideColours, colourPair, e, hσ (Cat.colourLetter sp.side false)]

theorem rotDSrcPerm {i ji ja : ℕ} {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat r.program 𝐥 K i ji ja Yf uS uT o)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hσb : ∀ M, Cat.bank M → σ (X.letterOf (M,true)) = 1) :
    Cat.Listed (sideSrc o) ∧ wordPerm σ ((sideSrc o).map X.letterOf) = 1 := by
  cases o with
  | none => simp [sideSrc]
  | some sp =>
    obtain ⟨a, b, N, x, y, -, -, -, -, ha, hB, hN, -, -, -, rfl⟩ := h
    have hb := hbank Yf _ hB
    rw [hN] at hb
    exact ⟨Cat.wl_listed a, by simp [sideSrc, ha, hσb N hb]⟩


local notation "𝐃" c₁:max => rotPorts Cat r.program c₁

/-- A key at the node of a rotated disc, including an outer source reader at index zero,
has the right context of the dual string of the preceding ports. -/
theorem wordPerm_rot_trans_disc {i tR tL j k : ℕ} {Yf uS uT Yf' uS' uT' : Word}
    {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
    {cands : Bool → List Letter} {c₁ : List Item}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hpws : ∀ ps, Cat.Listed (Cat.pws r.program ps))
    (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hσb : ∀ M, Cat.bank M → σ (X.letterOf (M,true)) = 1)
    (hR : SideSpec Cat r.program 𝐥 K i 0 3 Yf uS uT oR)
    (hL : SideSpec Cat r.program 𝐥 K i 1 2 Yf' uS' uT' oL)
    (hs : seamsOf Cat r.program 𝐥 cands i oR oL (𝐃 c₁) 1 ((𝐃 c₁).length - 1) = some ss)
    (c₂ : List Item) (dJ : ΔP) {m t : ℕ} {s : Bool}
    (hk : (rotSideInclKeys 𝐥 i 0 true (Cat.ports r.program c₁).length oR ++
        rotSideInclKeys 𝐥 i 1 false (Cat.ports r.program c₁).length oL ++
        (seamOrder (𝐃 c₁).length oR.isSome oL.isSome).flatMap
          (fun sm => seamKeys i sm.1 sm.2 (seamCtrA sm.1 sm.2) (seamCtrI sm.1 sm.2)) ++
        rotSideAdjKeys 𝐥 i 2 oL ++ rotSideAdjKeys 𝐥 i 3 oR)[m]? = some (.trans i s t)) :
    wordPerm σ ((CExpr.cctx X 𝐖 (𝐅 (rotDisc' Cat r.program oR oL ss c₁ c₂ dJ))).getD m []) =
      wordPerm σ ((WordNode.dualWord (Cat.pws r.program ((𝐃 c₁).take t))).map X.letterOf) := by
  have hR' := rotDIncl hi (by decide) (by decide) true (Cat.ports r.program c₁).length hR
  have hL' := rotDIncl hi (by decide) (by decide) false (Cat.ports r.program c₁).length hL
  obtain ⟨hls, hw⟩ := rotDSrcPerm hL hbank hσb
  let heads := rotSideInclKeys 𝐥 i 0 true (Cat.ports r.program c₁).length oR ++
        rotSideInclKeys 𝐥 i 1 false (Cat.ports r.program c₁).length oL
  let body := rotDSeamKeys i oR.isSome oL.isSome 1 ((𝐃 c₁).length - 1)
  rw [seamOrder_keysS] at hk
  change (heads ++ body ++ rotSideAdjKeys 𝐥 i 2 oL ++ rotSideAdjKeys 𝐥 i 3 oR)[m]? = _ at hk
  rw [List.append_assoc (heads ++ body)] at hk
  have hb : m < (heads ++ body).length := by
    by_contra! hm
    rw [List.getElem?_append_right hm] at hk
    exact (List.mem_append.mp (List.mem_of_getElem? hk)).elim (hL'.2 s t) (hR'.2 s t)
  rw [List.getElem?_append_left hb] at hk
  apply rotDCtx_get
  rw [rotDCtx_pairing, rotDCtx_incl hi hR hL hls hw (Cat.ports r.program c₁).length]
  by_cases hm : m < heads.length
  · rw [List.getElem?_append_left hm] at hk
    have ht : t = 0 := (List.mem_append.mp (List.mem_of_getElem? hk)).elim (hR'.1 s t) (hL'.1 s t)
    have hn : m < (List.replicate heads.length (1 : H)).length := by simpa using hm
    rw [List.getElem?_append_left (show m < (List.replicate
      (rotSideInclKeys 𝐥 i 0 true (Cat.ports r.program c₁).length oR ++
       rotSideInclKeys 𝐥 i 1 false (Cat.ports r.program c₁).length oL).length (1 : H)).length from hn), ht]
    rw [List.take_zero]
    change (List.replicate heads.length (1 : H))[m]? = some 1
    simp [hm]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hm)] at hk
    have hp : 0 < (𝐃 c₁).length := by
      apply List.length_pos_of_ne_nil
      unfold rotPorts
      split
      · exact List.cons_ne_nil _ _
      · assumption
    have he : (𝐃 c₁).length = ((𝐃 c₁).length - 1) + 1 := by omega
    have hc := rotDColourPerm Cat hσ oL
    obtain ⟨-, -, hh⟩ := rotDSeam_hit hi hpws hc (adjL Cat oR oL (adjR Cat oR oL dJ)) _
      1 (𝐃 c₁) he hs hk
    rw [Nat.add_sub_cancel] at hh
    rw [List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_of_not_gt hm),
      List.length_replicate]
    exact hh




/-- Disc lift formula before expanding the successful rotation into parts. -/
theorem wordPerm_rot_trans_D {i tR tL j k : ℕ}
    {cands : Bool → List Letter} {legs : ℕ → Option (List Item × List Item)}
    {dJ : Option (ΔP)} {Δ : ΔP} {dk : List PlusVarKey}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hpws : ∀ ps, Cat.Listed (Cat.pws r.program ps))
    (hσ : ∀ a : Letter, σ (X.letterOf (a.1, !a.2)) = (σ (X.letterOf a))⁻¹)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hσb : ∀ M, Cat.bank M → σ (X.letterOf (M,true)) = 1)
    (hdk : ∀ key ∈ dk, key.node ≠ i)
    (hΔ : rotMapDisc' Cat r.program 𝐥 cands K legs dJ i tR tL j k = some Δ)
    {m t : ℕ} {s : Bool}
    (hk : (rotDiscKeysS Cat r.program 𝐥 K legs seamCtrA seamCtrI i tR tL j k dk)[m]? = some (.trans i s t)) :
    ∃ lJ cJ, legs j = some lJ ∧ splitItems r.program k lJ.2 = some cJ ∧
      wordPerm σ ((CExpr.cctx X 𝐖 (𝐅 Δ)).getD m []) =
        wordPerm σ ((WordNode.dualWord (Cat.pws r.program ((𝐃 cJ.1).take t))).map X.letterOf) := by
  unfold rotMapDisc' at hΔ
  unfold rotDiscKeysS at hk
  split at hΔ
  · rename_i d lR lL lJ e2 e3 e4
    rw [e2, e3, e4] at hk
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      simp only [f1, f2, f3, f4, f5] at hk
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp hΔ
        simp only [hn, ↓reduceIte, g1, g2] at hk
        refine ⟨_, cJ, e4, f1, wordPerm_rot_trans_disc (s := s) hi hpws hσ hbank hσb
          (rotSidePieces_spec Cat r.program 𝐥 g1) (rotSidePieces_spec Cat r.program 𝐥 g2)
          hss _ _ ?_⟩
        have hd : ∀ l : List PlusVarKey, (l ++ dk)[m]? = some (.trans i s t) → l[m]? = some (.trans i s t) := by
          intro l hl
          by_cases hm : m < l.length
          · rwa [List.getElem?_append_left hm] at hl
          · rw [List.getElem?_append_right (Nat.le_of_not_gt hm)] at hl
            exact False.elim (hdk _ (List.mem_of_getElem? hl) rfl)
        exact hd _ hk
      · cases hΔ
    · cases hΔ
  · cases hΔ

end SymPlGH.Paper.Section14Record

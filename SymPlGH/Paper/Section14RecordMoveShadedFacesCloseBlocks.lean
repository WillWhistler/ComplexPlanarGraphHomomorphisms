module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesCloseOK
public import SymPlGH.Paper.Section14RecordMoveShadedFacesGraftRun
public import SymPlGH.Paper.Section14RecordMoveShadedFacesDeadBlocks
public import SymPlGH.Paper.Section14RecordMoveShadedStubWords
public import SymPlGH.Paper.Section14RecordMoveShadedReadingKeys
public import SymPlGH.Paper.Section14RecordMoveShadedCoarseEntries
public import SymPlGH.Paper.Section14RecordMoveShadedBounds

/-!
# The removed crossings of the shaded bigon stand in blocks of the merged reading (proof of Lemma 14.23)

In the reading of the merged face before the normal forms, the near and the far side of each crossing that the normal
forms remove stand with only sides of earlier removed crossings between them, and no other item has its key
(`Record.sb_closeBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- The re-rooted old trees of `x` and `y` have a leaf below every crossing. -/
theorem sb_vx_stubFree {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) :
    (r.sbParts d).vx.1.2.StubFree ∧ (r.sbParts d).vy.1.2.StubFree := by
  have hv : ∀ i, (r.vertexTrees.getD i (0, .equality .nil)).2.StubFree := fun i => by
    by_cases h : i < r.vertexTrees.length
    · rw [List.getD_eq_getElem _ _ h]
      exact RTree.stubFree_of_vertexNormal (hI.normal.1 _ (List.getElem_mem h))
    · rw [List.getD_eq_default _ _ (by omega)]
      trivial
  have hr : ∀ (v : ℕ × RTree) (r' : ℕ), v.2.StubFree → (sbRerootAt r.graph r.sbKeyBound v r').1.2.StubFree := by
    intro v r' h
    unfold sbRerootAt
    split
    · exact h
    · exact RTree.stubFree_rerootIn _ _ _ _ h trivial (by simp [RTree.leaves])
  exact ⟨hr _ _ (hv _), hr _ _ (hv _)⟩

theorem take_of_keys_nodup {l : List (ℕ × ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup)
    {A C Z : List (ℕ × ℕ × Bool)} {x : ℕ × ℕ × Bool} (he : l = A ++ C ++ x :: Z) {i : ℕ} (hi : i < l.length)
    (hx : l[i] = x) : l.take i = A ++ C := by
  have hj : (A ++ C).length < l.length := by rw [he]; simp
  have hlj : l[(A ++ C).length] = x := by simp [he]
  have hij : i = (A ++ C).length := by
    have h1 : (l.map Prod.fst)[i]'(by simpa using hi) = (l.map Prod.fst)[(A ++ C).length]'(by simpa using hj) := by
      rw [List.getElem_map, List.getElem_map, hx, hlj]
    exact (hnd.getElem_inj_iff).mp h1
  subst hij
  rw [he]
  exact List.take_left

theorem no_other_key {its A B C : List RItem} {x : ℕ × ℕ × Bool}
    (he : its = A ++ nearI x :: (B ++ farI x :: C)) (hnd : (its.map RItem.keySide).Nodup)
    (hs : ∀ it ∈ its, it.key = x.1 → it.side.isSome = true) : ∀ it ∈ A ++ B ++ C, it.key ≠ x.1 := by
  intro it hit hk
  have hit' : it ∈ its := by rw [he]; simp only [List.mem_append, List.mem_cons] at hit ⊢; tauto
  have hsome := hs it hit' hk
  have hc := List.nodup_iff_count_le_one.mp hnd it.keySide
  rw [he] at hc
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons] at hc
  have hpos : 0 < ((A ++ B ++ C).map RItem.keySide).count it.keySide :=
    List.count_pos_iff.mpr (List.mem_map_of_mem hit)
  simp only [List.map_append, List.count_append] at hpos
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hsome
  cases σ
  · have : (nearI x).keySide = it.keySide := by simp [RItem.keySide, nearI, hk, hσ]
    simp only [this, beq_self_eq_true, ite_true] at hc
    omega
  · have : (farI x).keySide = it.keySide := by simp [RItem.keySide, farI, hk, hσ]
    simp only [this, beq_self_eq_true, ite_true] at hc
    omega

/-- **The removed crossings stand in blocks of the merged reading before the normal forms**, given that the items of
the reading have distinct keys and sides and that no item without a side has the key of a removed crossing. -/
theorem Record.sb_closeBlocks_of (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} {pl : BBPlan D} (dat : BBData ((st.liftAt c).bbNorm e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d)
    (hK₁ : ((r.sbReading₀ d).map RItem.keySide).Nodup)
    (hK₂ : ∀ x ∈ NormStep.stubs (r.sbParts d).steps, ∀ it ∈ r.sbReading₀ d, it.key = x.1 → it.side.isSome = true) :
    ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d) := by
  intro i hi
  set l := NormStep.stubs (r.sbParts d).steps with hldef
  have hl : l = (r.sbTx₀ d).deadCross ++ (r.sbTy₀ d).deadCross := Record.sb_stubs r d
  have hnd := Record.sb_stub_keys_nodup hI d hS
  obtain ⟨hsfx, hsfy⟩ := sb_vx_stubFree hI d
  obtain ⟨S₁, Lx, Rx, CAx, c₁x, hE₁, -, hvx, -, hLEx⟩ := sb_x_graft_parts hd hu hp spot hI hs dat inv₁ he he₀ hS
  obtain ⟨S₂, Ly, Ry, CAy, c₁y, hE₂, -, hvy, -, hLEy⟩ := sb_y_graft_parts hd hu hp spot hI hs dat inv₁ he he₀ hS
  have hread := sbReading₀_eq r d
  rw [hE₁, hE₂] at hread
  set M₂ := (((r.sbG₂ d).2.1.drop 1).dropLast.reverse.map fun e => e.map (r.sbRR d)).flatten
  set M₁ := (((r.sbG₁ d).2.1.drop 1).dropLast.reverse.map fun e => e.map (r.sbRR d)).flatten
  have hxg : (r.sbParts d).xg.citems = (r.sbParts d).xg.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (xgR_cornerNames _ _ _ hS.hangFree)
  have hyg : (r.sbParts d).yg.citems = (r.sbParts d).yg.ritems.map Sum.inl :=
    RTree.citems_of_cornerless (ygR_cornerNames _ _ _ hS.hangFree)
  have hcx : ((r.sbParts d).vx.1.2.citems.filterMap fun x => x.getRight?).count
      (r.graph.sbCname (r.graph.sbP d)) = 1 := by
    rw [RTree.citems_corners]; exact hS.cornerP
  have hcy : ((r.sbParts d).vy.1.2.citems.filterMap fun x => x.getRight?).count
      (r.graph.sbCname (r.graph.sbQ d)) = 1 := by
    rw [RTree.citems_corners]; exact hS.cornerQ
  have hmem : l[i] ∈ (r.sbTx₀ d).deadCross ++ (r.sbTy₀ d).deadCross := hl ▸ List.getElem_mem hi
  have hfin : ∀ (W₁ B W₂ : List RItem) (Cs : List (ℕ × ℕ × Bool)),
      r.sbReading₀ d = W₁ ++ nearI l[i] :: (B ++ farI l[i] :: W₂) →
      (∀ it ∈ B, it.key ∈ Cs.map Prod.fst) → (∀ κ ∈ Cs.map Prod.fst, κ ∈ (l.take i).map Prod.fst) →
      CloseBlock l[i] ((l.take i).map Prod.fst) (r.sbReading₀ d) := by
    intro W₁ B W₂ Cs hR hB hC
    exact ⟨W₁, B, W₂, hR, no_other_key hR hK₁ (hK₂ _ (List.getElem_mem hi)), fun it hit => hC _ (hB it hit)⟩
  rcases List.mem_append.mp hmem with hx | hx
  · obtain ⟨A, Z, Cs, e, hD⟩ := RTree.dead_subst _ _ _ hsfx (by rw [hS.cornerP]) hx
    obtain ⟨W₁, B, W₂, hb, hBk⟩ := block_of_case hD hxg hvx hLEx hcx
    have hl' : l = A ++ Cs ++ l[i] :: (Z ++ (r.sbTy₀ d).deadCross) :=
      hl.trans (by rw [show (r.sbTx₀ d).deadCross = _ from e]; simp)
    have ht := take_of_keys_nodup hnd hl' hi rfl
    refine hfin (M₂ ++ (S₂ ++ (Ly ++ (r.sbParts d).yg.ritems ++ Ry)) ++ M₁ ++ S₁ ++ W₁) B W₂ Cs ?_ hBk ?_
    · rw [hread, hb]; simp
    · intro κ hκ; rw [ht]; simp only [List.map_append, List.mem_append]; exact .inr hκ
  · obtain ⟨A, Z, Cs, e, hD⟩ := RTree.dead_subst _ _ _ hsfy (by rw [hS.cornerQ]) hx
    obtain ⟨W₁, B, W₂, hb, hBk⟩ := block_of_case hD hyg hvy hLEy hcy
    have hl' : l = ((r.sbTx₀ d).deadCross ++ A) ++ Cs ++ l[i] :: Z :=
      hl.trans (by rw [show (r.sbTy₀ d).deadCross = _ from e]; simp)
    have ht := take_of_keys_nodup hnd hl' hi rfl
    refine hfin (M₂ ++ S₂ ++ W₁) B (W₂ ++ (M₁ ++ (S₁ ++ (Lx ++ (r.sbParts d).xg.ritems ++ Rx)))) Cs ?_ hBk ?_
    · rw [hread, hb]; simp
    · intro κ hκ; rw [ht]; simp only [List.map_append, List.mem_append]; exact .inr hκ

/-- **The removed crossings stand in blocks of the merged reading before the normal forms** (both opposite faces
inner). -/
theorem Record.sb_closeBlocks (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} {pl : BBPlan D} (dat : BBData ((st.liftAt c).bbNorm e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (_move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁)
    (_fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl) (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (_H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (((st.liftAt c).bbNorm e₀).bbJ pl)
      (((st.liftAt c).bbNorm e₀).bbI pl))
    (_hf₁ : r.sbF₁ d ∈ r.faces) (_hf₂ : r.sbF₂ d ∈ r.faces) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d) :=
  Record.sb_closeBlocks_of hd hu hp spot hI hs dat inv₁ he he₀ hS
    (Record.sb_reading₀_keySide_nodup hI hS hFS hdc hFd hRR)
    (Record.sb_reading₀_stub_sides hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd hRR)

end SymPlGH.Paper.Section14Record

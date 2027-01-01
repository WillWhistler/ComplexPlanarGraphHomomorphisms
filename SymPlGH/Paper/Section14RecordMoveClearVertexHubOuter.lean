module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubDrop

/-!
# The outer face across the clearing with the marks (proof of Theorem 14.10, `Clearing`)

The capped outer map of the cleared state: summing first over the sides of the chains over the marks
(`ghostCapV_split`) gives, by the values across dropping the marks (`DropV`), the cups `M'` and the old map reading the
renamed legs; the other ghosts cap it as before (`ghostCapV_visit`, `ghostCapV_rename`): the capped outer map of the
state before the clearing, read at the renamed legs, times the cups of the new normal form read in the outer face
(`HubClear.outer_rel_hub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem ghostCapV_congr_names' (ldim : ℕ → ℕ) (G : List CTree) {N N' : List ℕ}
    (h : ∀ n ∈ G.flatMap CTree.legs, n ∈ N ↔ n ∈ N') (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) :
    ghostCapV ldim G N F ℓ = ghostCapV ldim G N' F ℓ := by
  have : readers G N = readers G N' := by
    unfold readers
    refine List.filter_congr fun g hg => ?_
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨n, hn, hnN⟩; exact ⟨n, hn, (h n (List.mem_flatMap.mpr ⟨g, hg, hn⟩)).mp hnN⟩
    · rintro ⟨n, hn, hnN⟩; exact ⟨n, hn, (h n (List.mem_flatMap.mpr ⟨g, hg, hn⟩)).mpr hnN⟩
  unfold ghostCapV
  rw [this]

theorem joinsVal_append (A B : List (List ℕ × List ℕ)) (ℓ : ℕ → ℕ) :
    joinsVal (A ++ B) ℓ = joinsVal A ℓ * joinsVal B ℓ := by simp [joinsVal]

theorem joinsVal_congr' (A : List (List ℕ × List ℕ)) {ℓ₁ ℓ₂ : ℕ → ℕ}
    (h : ∀ p ∈ A, ∀ n ∈ p.1 ++ p.2, ℓ₁ n = ℓ₂ n) : joinsVal A ℓ₁ = joinsVal A ℓ₂ := by
  unfold joinsVal
  congr 1
  refine List.map_congr_left fun p hp => ?_
  unfold joinVal
  rw [List.map_congr_left fun n hn => h p hp n (List.mem_append_left _ hn),
    List.map_congr_left fun n hn => h p hp n (List.mem_append_right _ hn)]

theorem cupsVal_joins (M : List (Word × List ℕ × List ℕ)) (ℓ : ℕ → ℕ) : cupsVal M ℓ = joinsVal (cupPairs M) ℓ := by
  simp [cupsVal, joinsVal, cupPairs, List.map_map, Function.comp_def]

theorem joinsVal_filter_ne (A : List (List ℕ × List ℕ)) (h : ∀ p ∈ A, p.1 = [] → p.2 = []) (ℓ : ℕ → ℕ) :
    joinsVal (A.filter fun p => !p.1.isEmpty) ℓ = joinsVal A ℓ := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    have ih' := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    by_cases hp : p.1 = []
    · have hp2 := h p List.mem_cons_self hp
      simp only [List.filter_cons, hp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih']
      simp [joinsVal, joinVal, hp, hp2]
    · have : (!p.1.isEmpty) = true := by cases e : p.1 with
        | nil => exact absurd e hp
        | cons _ _ => rfl
      simp only [List.filter_cons, this, ↓reduceIte]
      simp only [joinsVal, List.map_cons, List.prod_cons] at ih' ⊢
      rw [ih']

namespace HubClear

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {X : OState Dt} {x : Dt} {ds : List Dt} {T : CTree} {blk : StripStack → List ℕ → List (List ℕ × List ℕ)}
  {gs rest : List CTree} (P : HubClear Kt letters decs PM X x ds T blk gs rest)
include P

/-- **The outer face across the clearing with the marks.** -/
theorem outer_rel_hub {ds₀ : List Dt} (hp : X.pieces = [.face ds₀]) (hsup : Supply X.ltr)
    {cu₁ M M' cu₂ : List (Word × List ℕ × List ℕ)} {Ax Bx Bn : List ℕ} (hH : HubDropAt P cu₁ M M' cu₂ Ax Bx Bn)
    (ℓ : ℕ → ℕ)
    (hℓ : ∀ n ∈ itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).frame.outerReading,
      ℓ n < Kt.dim (X.ltr n).1) :
    (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).outerMap
        ((itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).frame.outerReading).map ℓ) =
      (X.canon Kt).outerMap ((itemLegs (X.canon Kt).frame.outerReading).map (ℓ ∘ renameLegs Ax Bx)) *
        ((cupsIn (cu₁ ++ M' ++ cu₂)
          (itemLegs (((X.bigonRootNext x ds T blk).graftOutNext x ds gs rest).canon Kt).frame.outerReading)).map
          fun y => joinVal y.2.1 y.2.2 ℓ).prod := by
  have dat := P.data.2.2.1
  set cups := cupPairs (T.pushNF blk [] []).2 with hcups
  set Z := (X.bigonRootNext x ds T blk).graftOutNext x ds gs rest with hZ
  set Y := X.vertCups P.pre P.post x ds (.copy (CForest.ofList (T.pushNF blk [] []).1)) P.ci cups with hY
  have eYB : X.bigonRootNext x ds T blk = Y := bigonRootNext_eq _ _ _ _ _
  have hpY : Y.pieces = [.face ds₀] := hp
  have hpZ : Z.pieces = [.face ds₀] := by rw [hZ, P.graftEq, eYB]; exact hpY
  have hds : ds₀ ∈ X.whites.map (·.ds) ++ facePieces X.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hdsZ : ds₀ ∈ Z.whites.map (·.ds) ++ facePieces Z.pieces :=
    List.mem_append_right _ (by rw [hpZ]; exact List.mem_singleton_self _)
  have hcyc : IsCycleList (facePerm X.S) ds₀ := (P.inv.records.outerCycle ds₀ (by rw [hp]; simp [facePieces])).1
  obtain ⟨c, hc, hperm⟩ := dat.outer_cupsIn_perm P.inv
  have sub : ∀ p ∈ c, p ∈ cups := fun p hp' => by
    obtain ⟨L, hL, hpL⟩ := List.mem_flatMap.mp (hperm.mem_iff.mp hp')
    obtain ⟨w, w', hp''⟩ := mem_readingCups hpL
    by_cases hb : X.black (X.S.right w') = true
    · simp [VertCupsData.cupsAt, hb] at hp''
    · simp only [VertCupsData.cupsAt, hb, Bool.false_eq_true, ↓reduceIte] at hp''
      by_cases hd : X.S.right w' ∈ ds
      · rw [dat.cupsEq]
        exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, hd, rfl⟩, hp''⟩
      · rw [(dat.corners_off _ (Or.inl hd)).2] at hp''
        exact absurd hp'' List.not_mem_nil
  have freshO : ∀ m ∈ cupNames cups, m ∉ itemLegs X.frame.outerReading := fun m hm hm' =>
    dat.fresh m (P.inv.outer_legs m hm') hm
  have hOY : Z.frame.outerReading = Y.frame.outerReading := by
    have h := P.graftData.outerReading P.invY
    rw [hZ, P.graftEq, h, eYB]
  have hOZm : Z.outerMap = Y.outerMap := by rw [hZ, P.graftEq, eYB]; rfl
  have eZY : Z.deco.reading ds₀ = Y.deco.reading ds₀ := by rw [hZ, P.readingZ hcyc, eYB]
  have mZs : ∀ n, n ∈ itemLegs Z.strip.frame.outerReading ↔ n ∈ itemLegs (Z.deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs hpZ, List.mem_rotate]
  have mXs : ∀ n, n ∈ itemLegs X.strip.frame.outerReading ↔ n ∈ itemLegs (X.deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs hp, List.mem_rotate]
  have mY : ∀ n, n ∈ itemLegs Y.frame.outerReading ↔ n ∈ itemLegs (Y.deco.reading ds₀) := fun n => by
    rw [OState.outerReading_face hpY, mem_itemLegs_afterMark]
  have mX : ∀ n, n ∈ itemLegs X.frame.outerReading ↔ n ∈ itemLegs (X.deco.reading ds₀) := fun n => by
    rw [OState.outerReading_face hp, mem_itemLegs_afterMark]
  have mZc : ∀ n, n ∈ itemLegs Z.strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs (Z.deco.reading ds₀) ∧ n ∉ Z.strip.ghostLegsAll := fun n => by
    rw [OState.outerReading_face (st := Z.strip.canonBase) hpZ, mem_itemLegs_afterMark]
    show n ∈ itemLegs ((Z.canon Kt).deco.reading ds₀) ↔ _
    rw [canon_reading_legs P.invZ P.hfrZ hdsZ, List.mem_filter]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact Iff.rfl
  have mXc : ∀ n, n ∈ itemLegs X.strip.canonBase.frame.outerReading ↔
      n ∈ itemLegs (X.deco.reading ds₀) ∧ n ∉ X.strip.ghostLegsAll := fun n => by
    rw [OState.outerReading_face (st := X.strip.canonBase) hp, mem_itemLegs_afterMark]
    show n ∈ itemLegs ((X.canon Kt).deco.reading ds₀) ↔ _
    rw [canon_reading_legs P.inv P.hfr hds, List.mem_filter]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  have hF : ∀ ℓ' : ℕ → ℕ, Z.stripMap ((itemLegs Z.strip.frame.outerReading).map ℓ') =
      X.stripMap ((itemLegs X.strip.frame.outerReading).map ℓ') * joinsVal (c.filter fun p => !p.1.isEmpty) ℓ' := by
    intro ℓ'
    rw [stripMap_names Z hpZ, stripMap_names X hp, hOZm, hOY]
    show insertCupsAt (orderCups (itemLegs Y.frame.outerReading) cups) (itemLegs Y.frame.outerReading) X.outerMap _ = _
    rw [orderCups_eq dat.nodup hc sub freshO,
      insertCupsAt_apply _ (hc.filter_ne_nil fun p hp' => dat.empty_cups p (sub p hp'))
        (fun p hp' => dat.lengths p (sub p (List.mem_of_mem_filter hp')))
        (fun p hp' => dat.first_fresh P.inv.outer_legs p (sub p (List.mem_of_mem_filter hp'))) ℓ']
    rfl
  set σ := renameLegs Ax Bx with hσ
  set gl := ghostLegs (gs ++ rest) with hgl
  set NZ := itemLegs Z.strip.frame.outerReading with hNZ
  set NZ' := itemLegs Z.strip.canonBase.frame.outerReading with hNZ'
  set NX := itemLegs X.strip.frame.outerReading with hNX
  set NX' := itemLegs X.strip.canonBase.frame.outerReading with hNX'
  set c' := c.filter fun p => !p.1.isEmpty with hc'
  set Mp := cupPairs M with hMp
  set Rc := c'.filter fun p => !decide (p ∈ Mp) with hRc
  set cs := cupPairs M' ++ Rc with hcs
  set G := P.gA ++ P.gB with hG
  set Cσ := NX'.map σ with hCσ
  set rng : ℕ → ℕ := fun n => Kt.dim (X.ltr n).1 with hrng
  set cu' := cu₁ ++ M' ++ cu₂ with hcu'
  -- the names of the outer readings
  have hNZi : ∀ n, n ∈ NZ ↔ n ∈ NX ∨ n ∈ cupNames c := fun n => by
    rw [hNZ, mZs, eZY, ← mY, hc.mem_itemLegs, mX, ← mXs]
  have hNZ'i : ∀ n, n ∈ NZ' ↔ n ∈ NZ ∧ n ∉ Z.strip.ghostLegsAll := fun n => by
    rw [hNZ', mZc, hNZ, mZs]
  have hNX'i : ∀ n, n ∈ NX' ↔ n ∈ NX ∧ n ∉ X.strip.ghostLegsAll := fun n => by
    rw [hNX', mXc, hNX, mXs]
  have hYr : ∀ n, n ∈ itemLegs ((X.bigonRootNext x ds T blk).deco.reading ds₀) → n ∈ NZ := fun n hn => by
    rw [hNZ, mZs, eZY]; rw [eYB] at hn; exact hn
  have hgZ : Z.strip.ghostLegsAll = P.gA.flatMap CTree.legs ++ (gl ++ P.gB.flatMap CTree.legs) := P.ghostLegsAll_Z
  have hgX : X.strip.ghostLegsAll = G.flatMap CTree.legs := by rw [P.ghostLegsAll_X, hG, List.flatMap_append]
  -- the legs of the cups
  have hcupLegs : ∀ cu₀ : List (Word × List ℕ × List ℕ), cupLegs cu₀ = cupNames (cupPairs cu₀) := fun cu₀ => by
    simp [cupLegs, cupNames, cupPairs, List.flatMap_map]
  have hcuEq : (T.pushNF blk [] []).2 = cu₁ ++ M ++ cu₂ := hH.cups
  -- the old ghost legs
  have hXg : ∀ n ∈ G.flatMap CTree.legs, n ∈ X.strip.ghostLegsAll := fun n hn => by rw [hgX]; exact hn
  have hGT : ∀ n ∈ G.flatMap CTree.legs, n ∉ T.legs := fun n hn => P.ghost_not_T (hXg n hn)
  have hGc : ∀ n ∈ G.flatMap CTree.legs, n ∉ cupNames cups := fun n hn => P.ghost_not_cups (hXg n hn)
  have hGl : ∀ n ∈ G.flatMap CTree.legs, n ∈ X.legs := fun n hn => ghostLegs_legs P.inv P.hfr (hXg n hn)
  have hNXl : ∀ n ∈ NX, n ∈ X.legs := fun n hn => P.inv.outer_legs n (by rw [mX, ← mXs]; exact hn)
  have hcF : ∀ n ∈ cupNames cups, n ∉ X.legs := fun n hn hn' => dat.fresh n hn' hn
  -- the chains not over the marks and their legs
  have hpl := pushes_legs hH.push
  have hchnd : ((gs ++ rest).flatMap CTree.legs).Nodup := P.chainLegs_nodup
  have hsplit : ((gs ++ rest).flatMap CTree.legs).Perm
      (((gs ++ rest).filter fun c => !c.isMarkChain).flatMap CTree.legs ++ gl) := by
    rw [hgl, ghostLegs]
    exact (flatMap_filter_perm _ _ _).trans List.perm_append_comm
  have hSgl : ∀ n ∈ ((gs ++ rest).filter fun c => !c.isMarkChain).flatMap CTree.legs, n ∉ gl := by
    intro n hn hng
    have hnd := hsplit.nodup_iff.mp hchnd
    exact (List.nodup_append.mp hnd).2.2 n hn n hng rfl
  have hcu'S : ∀ n ∈ cupLegs cu', n ∈ ((gs ++ rest).filter fun c => !c.isMarkChain).flatMap CTree.legs :=
    fun n hn => hpl.mem_iff.mpr (by
      simp only [nearFlat, farFlat, List.map_nil, List.reverse_nil, List.flatten_nil, List.nil_append,
        List.append_nil]
      exact List.mem_append_right _ hn)
  have hcu'g : ∀ n ∈ cupLegs cu', n ∉ gl := fun n hn => hSgl n (hcu'S n hn)
  have hcu'nd : (cupLegs cu').Nodup := by
    have h := hpl.nodup_iff.mp ((List.filter_sublist.flatMap _).nodup hchnd)
    simp only [nearFlat, farFlat, List.map_nil, List.reverse_nil, List.flatten_nil, List.nil_append,
      List.append_nil] at h
    exact (List.nodup_append.mp h).2.1
  -- the renaming
  have hσfix : ∀ n, n ∉ Ax → σ n = n := fun n h => renameLegs_of_not_mem Bx h
  have hσB : ∀ n ∈ Ax, σ n ∈ Bx := fun n h => renameLegs_mem (le_of_eq hH.len) h
  have hBxeq : Ax.map σ = Bx := map_renameLegs_self hH.axnd hH.len
  set chS := (gs ++ rest).filter fun c => !c.isMarkChain with hchS
  have hX'S : ∀ n ∈ T.legs.map σ, n ∈ chS.flatMap CTree.legs := fun n hn => hpl.mem_iff.mpr (by
    simp only [nearFlat, farFlat, List.map_nil, List.reverse_nil, List.flatten_nil, List.nil_append,
      List.append_nil, CTree.legs_mapLegs_cv, CTree.legs_dropMarks]
    exact List.mem_append_left _ hn)
  have hBxS : ∀ n ∈ Bx, n ∈ chS.flatMap CTree.legs := fun n hn => by
    rw [← hBxeq] at hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact hX'S _ (List.mem_map_of_mem (hH.ax m hm))
  have hMcups : ∀ n ∈ cupLegs M, n ∈ cupNames cups := fun n hn => by
    rw [hcups, ← hcupLegs, hcuEq, cupLegs_append', cupLegs_append']
    exact List.mem_append_left _ (List.mem_append_right _ hn)
  have hM'cu' : ∀ n ∈ cupLegs M', n ∈ cupLegs cu' := fun n hn => by
    rw [hcu', cupLegs_append', cupLegs_append']
    exact List.mem_append_left _ (List.mem_append_right _ hn)
  -- the outer face reads the cups around the marks
  have hMout : ∀ n ∈ cupLegs M, n ∈ NZ := fun n hn => by
    obtain ⟨y, hy, hny⟩ := List.mem_flatMap.mp hn
    obtain ⟨z, -, hzw, hzo, hz⟩ := P.cupM_corner hp hH y hy n hny
    exact hYr n (P.corner_reading hzw hzo n (hz n hny))
  have hNZ'of : ∀ n, n ∈ NZ → n ∉ G.flatMap CTree.legs → n ∉ gl → n ∈ NZ' := fun n h₁ h₂ h₃ => by
    refine (hNZ'i n).mpr ⟨h₁, fun h => ?_⟩
    rw [hgZ] at h
    simp only [List.mem_append] at h
    rcases h with h | h | h
    · exact h₂ (by rw [hG, List.flatMap_append]; exact List.mem_append_left _ h)
    · exact h₃ h
    · exact h₂ (by rw [hG, List.flatMap_append]; exact List.mem_append_right _ h)
  have hcG : ∀ n ∈ cupNames cups, n ∉ G.flatMap CTree.legs := fun n hn hg => hGc n hg hn
  have hBxZ : ∀ n ∈ Bx, n ∈ NZ' := fun n hn => by
    have hc₁ := hMcups n (hH.bM n (List.mem_append_left _ hn))
    exact hNZ'of n (hMout n (hH.bM n (List.mem_append_left _ hn))) (hcG n hc₁) (hSgl n (hBxS n hn))
  have hBnZ : ∀ n ∈ Bn, n ∈ NZ' := fun n hn => by
    have hc₁ := hMcups n (hH.bM n (List.mem_append_right _ hn))
    exact hNZ'of n (hMout n (hH.bM n (List.mem_append_right _ hn))) (hcG n hc₁) (hcu'g n (hM'cu' n (hH.bn n hn)))
  have hM'Z : ∀ n ∈ cupLegs M', n ∈ NZ' := fun n hn =>
    hNZ'of n (hMout n (hH.mM n hn)) (hcG n (hMcups n (hH.mM n hn))) (hcu'g n (hM'cu' n hn))
  -- the cups of the outer face around the marks
  have hcn : (cupNames c).Nodup := by
    have h := P.invY.outer_legs_nodup
    rw [eYB] at h
    exact (List.nodup_append.mp ((hc.legs_perm).nodup_iff.mp h)).2.1
  have hpairEq : ∀ p ∈ cups, ∀ q ∈ cups, ∀ n, n ∈ p.1 ++ p.2 → n ∈ q.1 ++ q.2 → p = q :=
    fun p hp q hq n h₁ h₂ => Decision.Even.Open.eq_of_mem_flatMap_nodup (fun p : List ℕ × List ℕ => p.1 ++ p.2)
      dat.nodup hp hq h₁ h₂
  have hcupsEq : cups = cupPairs cu₁ ++ Mp ++ cupPairs cu₂ := by
    rw [hcups, hcuEq]; simp [cupPairs, hMp]
  have hMpc : ∀ p ∈ Mp, p ∈ cups := fun p hp => by rw [hcupsEq]; simp [hp]
  have hMc : ∀ p ∈ Mp, p.1 ≠ [] → p ∈ c := by
    intro p hp hne
    obtain ⟨h, t, hh⟩ := List.exists_cons_of_ne_nil hne
    have hn : h ∈ cupLegs M := by
      rw [hcupLegs]
      exact List.mem_flatMap.mpr ⟨p, hp, by rw [hh]; simp⟩
    rcases (hNZi h).mp (hMout h hn) with hx | hcn'
    · exact absurd (hNXl h hx) (hcF h (hMcups h hn))
    · obtain ⟨q, hq, hhq⟩ := List.mem_flatMap.mp hcn'
      have e := hpairEq q (sub q hq) p (hMpc p hp) h hhq (by rw [hh]; simp)
      rw [← e]; exact hq
  have hcupLen : ∀ y ∈ (T.pushNF blk [] []).2, y.2.1.length = y.2.2.length := fun y hy => by
    have := pushes_cups_lengths P.data.1 y hy; omega
  have hjM : ∀ ℓ₀ : ℕ → ℕ, joinsVal (c'.filter fun p => decide (p ∈ Mp)) ℓ₀ = cupsVal M ℓ₀ := by
    intro ℓ₀
    have hnd₁ : (c'.filter fun p => decide (p ∈ Mp)).Nodup :=
      nodup_of_cupNames ((cupNames_sublist (List.filter_sublist.trans List.filter_sublist)).nodup hcn)
        fun p hp => by
          have := (List.mem_filter.mp (List.mem_filter.mp hp).1).2
          intro h; simp [h] at this
    have hnd₂ : (Mp.filter fun p => !p.1.isEmpty).Nodup := by
      refine nodup_of_cupNames ?_ fun p hp => by
        have := (List.mem_filter.mp hp).2
        intro h; simp [h] at this
      refine (cupNames_sublist List.filter_sublist).nodup ?_
      have : (cupNames Mp).Sublist (cupNames cups) := by
        rw [hcupsEq]
        exact cupNames_sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
      exact this.nodup dat.nodup
    have hp : (c'.filter fun p => decide (p ∈ Mp)).Perm (Mp.filter fun p => !p.1.isEmpty) := by
      refine (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun p => ?_
      simp only [List.mem_filter, hc', decide_eq_true_eq]
      constructor
      · rintro ⟨⟨-, h₁⟩, h₂⟩; exact ⟨h₂, h₁⟩
      · rintro ⟨h₂, h₁⟩
        exact ⟨⟨hMc p h₂ (by intro h; simp [h] at h₁), h₁⟩, h₂⟩
    unfold joinsVal
    rw [(hp.map _).prod_eq]
    have he : ((Mp.filter fun p => !p.1.isEmpty).map fun p => joinVal p.1 p.2 ℓ₀).prod =
        (Mp.map fun p => joinVal p.1 p.2 ℓ₀).prod := by
      have hf : (Mp.filter fun p => !p.1.isEmpty) = Mp.filter fun p => decide (p.1 ≠ []) :=
        List.filter_congr fun p _ => by cases p.1 <;> simp
      rw [hf, ← List.prod_map_filter_mul_prod_map_filter_not (fun p : List ℕ × List ℕ => p.1 ≠ []) _ Mp]
      have h1 : ((Mp.filter fun x => decide ¬(x.1 ≠ [])).map fun p => joinVal p.1 p.2 ℓ₀).prod = 1 := by
        refine List.prod_eq_one fun a ha => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hpM, hp0⟩ := List.mem_filter.mp hp
        have hp0' : p.1 = [] := by simpa using hp0
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hpM
        have hl := hcupLen y (by rw [hcuEq]; simp [hy])
        simp only at hp0' ⊢
        rw [hp0'] at hl ⊢
        have h2 : y.2.2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
        rw [h2]
        simp [joinVal]
      rw [h1, mul_one]
    rw [he, hMp]
    simp [cupPairs, cupsVal, List.map_map, Function.comp_def]
  have hjc : ∀ ℓ₀ : ℕ → ℕ, joinsVal c' ℓ₀ = cupsVal M ℓ₀ * joinsVal Rc ℓ₀ := by
    intro ℓ₀
    rw [← hjM ℓ₀]
    unfold joinsVal
    rw [← ((List.filter_append_perm (fun p => decide (p ∈ Mp)) c').map _).prod_eq, List.map_append, List.prod_append]
  have hRcsub : ∀ p ∈ Rc, p ∈ cupPairs cu₁ ∨ p ∈ cupPairs cu₂ := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := List.mem_filter.mp hp
    have hpc : p ∈ c := (List.mem_filter.mp hp₁).1
    have h₁ := sub p hpc
    rw [hcupsEq] at h₁
    simp only [List.mem_append] at h₁
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hp₂
    rcases h₁ with (h₁ | h₁) | h₁
    · exact .inl h₁
    · exact absurd h₁ hp₂
    · exact .inr h₁
  have hRcl : ∀ p ∈ Rc, ∀ n ∈ p.1 ++ p.2, n ∈ cupLegs cu' := by
    intro p hp n hn
    rw [hcu', cupLegs_append', cupLegs_append', hcupLegs cu₁, hcupLegs cu₂]
    rcases hRcsub p hp with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, h, hn⟩))
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, h, hn⟩)
  have hRcZ : ∀ p ∈ Rc, ∀ n ∈ p.1 ++ p.2, n ∈ NZ' := by
    intro p hp n hn
    have hpc : p ∈ c := (List.mem_filter.mp (List.mem_filter.mp hp).1).1
    refine hNZ'of n ((hNZi n).mpr (.inr (List.mem_flatMap.mpr ⟨p, hpc, hn⟩))) ?_ (hcu'g n (hRcl p hp n hn))
    exact hcG n (List.mem_flatMap.mpr ⟨p, sub p hpc, hn⟩)
  -- the renamed names
  have hAxNX' : ∀ n ∈ Ax, n ∈ NX' := by
    intro n hn
    have hT := hH.ax n hn
    obtain ⟨z, -, hzw, hnz, hzo⟩ := P.ghost_outer hp n (hH.val.1 n hn)
    have hZ := hYr n (P.corner_reading hzw hzo n hnz)
    rcases (hNZi n).mp hZ with h | h
    · refine (hNX'i n).mpr ⟨h, fun hg => ?_⟩
      rw [hgX] at hg
      exact hGT n hg hT
    · exact absurd (List.mem_flatMap.mpr ⟨_, sub _ (List.mem_flatMap.mp h).choose_spec.1,
        (List.mem_flatMap.mp h).choose_spec.2⟩) (dat.fresh n (by
          have := P.inv.tree_legs P.mem n hT; exact this))
  have hσpre : ∀ n, n ∉ Bx → ∀ m, σ m = n → m ∉ Ax ∧ m = n := by
    intro n hn m hm
    by_cases hmA : m ∈ Ax
    · exact absurd (hm ▸ hσB m hmA) hn
    · exact ⟨hmA, by rw [hσfix m hmA] at hm; exact hm⟩
  have hGBx : ∀ n ∈ G.flatMap CTree.legs, n ∉ Bx := fun n hn hB =>
    hGc n hn (hMcups n (hH.bM n (List.mem_append_left _ hB)))
  have hGAx : ∀ n ∈ G.flatMap CTree.legs, n ∉ Ax := fun n hn hA => hGT n hn (hH.ax n hA)
  have hσG : ∀ n ∈ G.flatMap CTree.legs, ∀ m, σ m = n ↔ m = n := fun n hn m =>
    ⟨fun h => (hσpre n (hGBx n hn) m h).2, fun h => by subst h; exact hσfix _ (hGAx _ hn)⟩
  -- the supply and the ghost legs of the cleared state
  have hsupZ : Supply Z.ltr := by rw [hZ, P.graftEq, eYB]; exact hsup
  have hndZ : ((P.gA ++ (P.gM ++ P.gB)).flatMap CTree.legs).Nodup := by
    have h := uinv_ghostLegs_nodup (OState.uinv_strip P.invZ hsupZ hpZ)
    unfold OState.ghostLegsAll at h
    rw [P.ghostList_Z] at h
    exact h
  have hMread : ∀ g ∈ P.gM, g.legs ≠ [] → ∃ n ∈ g.legs, n ∈ NZ := by
    intro g hg hne
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hg
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨n, hn, ?_⟩
    rw [CTree.legs_stripMarks] at hn
    have hng : n ∈ gl := by
      rw [hgl, ← P.gM_legs]
      exact List.mem_flatMap.mpr ⟨_, hg, by rw [CTree.legs_stripMarks]; exact hn⟩
    obtain ⟨z, -, hzw, hnz, hzo⟩ := P.ghost_outer hp n hng
    exact hYr n (P.corner_reading hzw hzo n hnz)
  set N₁ := NX.map σ ++ cupNames cs with hN₁
  -- the goal in capping form
  show ghostCapV rng Z.strip.ghostList NZ (fun ℓ' => Z.stripMap (NZ.map ℓ')) (assign (fun _ => 0) NZ' (NZ'.map ℓ)) =
    ghostCapV rng X.strip.ghostList NX (fun ℓ' => X.stripMap (NX.map ℓ')) (assign (fun _ => 0) NX' (NX'.map (ℓ ∘ σ))) *
      ((cupsIn cu' NZ').map fun y => joinVal y.2.1 y.2.2 ℓ).prod
  rw [P.ghostList_Z, P.ghostList_X, ghostCapV_legless rng P.gA _ P.gB P.T_ghosts,
    ghostCapV_split rng P.gA P.gM P.gB NZ _ _ hMread hndZ, P.gM_legs]
  -- the names read by the old ghosts
  have hcsN : ∀ n ∈ cupNames cs, n ∈ cupNames cups ∧ n ∈ NZ' := by
    intro n hn
    unfold cupNames at hn
    rw [hcs, List.flatMap_append] at hn
    rcases List.mem_append.mp hn with hn | hn
    · have hn' : n ∈ cupLegs M' := by rw [hcupLegs]; exact hn
      exact ⟨hMcups n (hH.mM n hn'), hM'Z n hn'⟩
    · obtain ⟨p, hp, hnp⟩ := List.mem_flatMap.mp hn
      have hpc : p ∈ c := (List.mem_filter.mp (List.mem_filter.mp hp).1).1
      exact ⟨List.mem_flatMap.mpr ⟨p, sub p hpc, hnp⟩, hRcZ p hp n hnp⟩
  have hnames : ∀ n ∈ G.flatMap CTree.legs, n ∈ NZ ↔ n ∈ N₁ := by
    intro n hn
    rw [hNZi, hN₁, List.mem_append]
    constructor
    · rintro (h | h)
      · exact .inl (List.mem_map.mpr ⟨n, h, hσfix n (hGAx n hn)⟩)
      · exact absurd (List.mem_flatMap.mpr ⟨_, sub _ (List.mem_flatMap.mp h).choose_spec.1,
          (List.mem_flatMap.mp h).choose_spec.2⟩) (hGc n hn)
    · rintro (h | h)
      · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
        obtain ⟨-, rfl⟩ := hσpre n (hGBx n hn) m e
        exact .inl hm
      · exact absurd (hcsN n h).1 (hGc n hn)
  rw [ghostCapV_congr_names' rng G hnames]
  -- the sum over the sides of the chains over the marks
  have hNXg : ∀ n ∈ NX, n ∈ gl → n ∈ Ax := by
    intro n hn hng
    rcases List.mem_append.mp (hH.ghostIn n hng) with h | h
    · exact hH.ghostT n hng h
    · exact absurd (hNXl n hn) (hcF n (by rw [hcups, ← hcupLegs]; exact h))
  have hRcA : ∀ p ∈ Rc, ∀ n ∈ p.1 ++ p.2, n ∉ Ax := fun p hp n hn hA =>
    hcu'g n (hRcl p hp n hn) (hH.val.1 n hA)
  have hvis : ∀ ℓ₁ : ℕ → ℕ, (∀ n, n ∉ (readers G N₁).flatMap CTree.legs →
      ℓ₁ n = assign (fun _ => 0) NZ' (NZ'.map ℓ) n) →
      sumVars rng gl (fun ℓ₂ => (P.gM.map fun g => g.cupInd ℓ₂).prod * Z.stripMap (NZ.map ℓ₂)) ℓ₁ =
        X.stripMap ((NX.map σ).map ℓ₁) * joinsVal cs ℓ₁ := by
    intro ℓ₁ hv
    have hran : ∀ n ∈ Bx ++ Bn, ℓ₁ n < rng n := by
      intro n hn
      have hc₀ := hMcups n (hH.bM n hn)
      have hnG : n ∉ (readers G N₁).flatMap CTree.legs := fun h =>
        hcG n hc₀ ((List.filter_sublist.flatMap _).subset h)
      have hnZ : n ∈ NZ' := by
        rcases List.mem_append.mp hn with h | h
        · exact hBxZ n h
        · exact hBnZ n h
      rw [hv n hnG, assign_map_of_mem _ _ NZ' hnZ]
      exact hℓ n hnZ
    have hGinv : ∀ ℓ₂ ℓ₃ : ℕ → ℕ, (∀ n, (n ∉ gl ∨ n ∈ Ax) → ℓ₂ n = ℓ₃ n) →
        X.stripMap (NX.map ℓ₂) * joinsVal Rc ℓ₂ = X.stripMap (NX.map ℓ₃) * joinsVal Rc ℓ₃ := by
      intro ℓ₂ ℓ₃ h
      congr 1
      · congr 1
        refine List.map_congr_left fun n hn => h n ?_
        by_cases hg : n ∈ gl
        · exact .inr (hNXg n hn hg)
        · exact .inl hg
      · exact joinsVal_congr' Rc fun p hp n hn => h n (.inl (hcu'g n (hRcl p hp n hn)))
    rw [sumVars_congr rng gl _ (fun ℓ₂ => ghostProd (gs ++ rest) ℓ₂ * cupsVal M ℓ₂ *
      (X.stripMap (NX.map ℓ₂) * joinsVal Rc ℓ₂)) ℓ₁ (fun ℓ₂ => by rw [P.gM_cupInd, hF, hjc]; ring)]
    rw [hH.val.2.2.2 ℓ₁ (fun ℓ₂ => X.stripMap (NX.map ℓ₂) * joinsVal Rc ℓ₂) hran hGinv]
    rw [List.map_map, hcs, joinsVal_append, ← cupsVal_joins,
      joinsVal_congr' Rc (ℓ₁ := ℓ₁ ∘ σ) (ℓ₂ := ℓ₁) fun p hp n hn => by
        simp only [Function.comp]; rw [hσfix n (hRcA p hp n hn)]]
    ring
  rw [ghostCapV_congr_visits rng G N₁ _ hvis]
  -- the old ghosts cap the renamed old map with the new cups
  have hNN : ∀ n, n ∈ N₁ ↔ n ∈ NX.map σ ∨ n ∈ cupNames cs := fun n => by rw [hN₁, List.mem_append]
  have hcsG : ∀ n ∈ cupNames cs, n ∉ G.flatMap CTree.legs := fun n hn => hcG n (hcsN n hn).1
  have hC : ∀ n ∈ NX.map σ, n ∉ G.flatMap CTree.legs → n ∈ Cσ := by
    intro n hn hnG
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    have hmG : m ∉ G.flatMap CTree.legs := fun h => hnG (by rw [hσfix m (hGAx m h)]; exact h)
    exact List.mem_map.mpr ⟨m, (hNX'i m).mpr ⟨hm, by rw [hgX]; exact hmG⟩, rfl⟩
  have hC' : ∀ n ∈ N₁, n ∉ G.flatMap CTree.legs → n ∈ NZ' := by
    intro n hn hnG
    rcases (hNN n).mp hn with h | h
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      by_cases hmA : m ∈ Ax
      · exact hBxZ _ (hσB m hmA)
      · rw [hσfix m hmA] at hnG ⊢
        exact hNZ'of m ((hNZi m).mpr (.inl hm)) hnG fun hg => hmA (hNXg m hm hg)
    · exact (hcsN n h).2
  rw [ghostCapV_visit rng G cs X.stripMap (N := NX.map σ) (N' := N₁) (C := Cσ) (C' := NZ') hNN hcsG hC hC'
    (fun _ => rfl) ℓ]
  -- the old map read at the renamed legs
  have hW : ∀ n ∈ Bx, n ∉ NX ∧ n ∉ G.flatMap CTree.legs := fun n hn => by
    have hc₀ := hMcups n (hH.bM n (List.mem_append_left _ hn))
    exact ⟨fun h => hcF n hc₀ (hNXl n h), hcG n hc₀⟩
  have hb : ∀ n, n ∉ Bx → (assign (fun _ => 0) Cσ (Cσ.map ℓ) ∘ σ) n =
      assign (fun _ => 0) NX' (NX'.map (ℓ ∘ σ)) n := by
    intro n hn
    simp only [Function.comp]
    by_cases h₁ : n ∈ NX'
    · rw [assign_map_of_mem _ _ NX' h₁, assign_map_of_mem _ _ Cσ (List.mem_map_of_mem h₁)]
      rfl
    · rw [assign_of_not_mem _ _ _ h₁]
      by_cases h₂ : σ n ∈ Cσ
      · exfalso
        obtain ⟨m, hm, e⟩ := List.mem_map.mp h₂
        by_cases hnA : n ∈ Ax
        · exact h₁ (hAxNX' n hnA)
        · rw [hσfix n hnA] at e
          obtain ⟨-, hmn⟩ := hσpre n hn m e
          exact h₁ (hmn ▸ hm)
      · rw [assign_of_not_mem _ _ _ h₂]
  rw [ghostCapV_rename rng G NX X.stripMap σ hσG, ghostCapV_congr_base rng G NX X.stripMap Bx hW hb]
  congr 1
  -- the new cups read in the outer face
  have hlen' : ∀ y ∈ cu', y.2.1.length = y.2.2.length := fun y hy => by
    have := pushes_cups_lengths hH.push y hy; omega
  have hcsub : ∀ p ∈ cs, p ∈ cupPairs cu' := by
    intro p hp
    rw [hcs, List.mem_append] at hp
    rw [hcu']
    simp only [cupPairs, List.map_append, List.mem_append] at hp ⊢
    rcases hp with hp | hp
    · exact .inl (.inr hp)
    · rcases hRcsub p hp with h | h
      · exact .inl (.inl h)
      · exact .inr h
  have hempty : ∀ p ∈ cs, p.1 = [] → p.2 = [] := by
    intro p hp h₁
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hcsub p hp)
    have := hlen' y hy
    simp only at h₁ ⊢
    rw [h₁] at this
    exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
  have hcu'n : (cupNames (cupPairs cu')).Nodup := by rw [← hcupLegs]; exact hcu'nd
  have hcsn : (cupNames cs).Nodup := by
    unfold cupNames
    rw [hcs, List.flatMap_append]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · have : (cupNames (cupPairs M')).Sublist (cupNames (cupPairs cu')) := by
        rw [hcu']
        exact cupNames_sublist (by simp only [cupPairs, List.map_append]
                                   exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
      exact this.nodup hcu'n
    · exact (cupNames_sublist (List.filter_sublist.trans List.filter_sublist)).nodup hcn
    · intro a ha b hb e
      subst e
      obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp hb
      have h₁ : a ∈ cupLegs M' := by rw [hcupLegs]; exact ha
      have hcu'nd' := hcu'nd
      rw [hcu', cupLegs_append', cupLegs_append'] at hcu'nd'
      rcases hRcsub p hp with h | h
      · have h₂ : a ∈ cupLegs cu₁ := by rw [hcupLegs]; exact List.mem_flatMap.mpr ⟨p, h, hap⟩
        exact (List.nodup_append.mp (List.nodup_append.mp hcu'nd').1).2.2 a h₂ a h₁ rfl
      · have h₂ : a ∈ cupLegs cu₂ := by rw [hcupLegs]; exact List.mem_flatMap.mpr ⟨p, h, hap⟩
        exact (List.nodup_append.mp hcu'nd').2.2 a (List.mem_append_right _ h₁) a h₂ rfl
  have hside : ∀ p, (p ∈ cupPairs cu₁ ∨ p ∈ cupPairs cu₂) → ∀ h ∈ p.1, h ∈ NZ' → h ∈ cupNames cs := by
    intro p hp h hh hZ
    have hpc : p ∈ cups := by
      rw [hcupsEq]
      rcases hp with hp | hp
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hp
    have hhc : h ∈ cupNames cups := List.mem_flatMap.mpr ⟨p, hpc, List.mem_append_left _ hh⟩
    rcases (hNZi h).mp ((hNZ'i h).mp hZ).1 with hx | hcn'
    · exact absurd (hNXl h hx) (hcF h hhc)
    · obtain ⟨q, hq, hhq⟩ := List.mem_flatMap.mp hcn'
      have e := hpairEq q (sub q hq) p hpc h hhq (List.mem_append_left _ hh)
      subst e
      have hne : !q.1.isEmpty = true := by
        cases e' : q.1 with
        | nil => rw [e'] at hh; exact absurd hh List.not_mem_nil
        | cons _ _ => rfl
      have hnM : q ∉ Mp := by
        intro hqM
        have hnd := dat.nodup
        rw [hcupsEq] at hnd
        unfold cupNames at hnd
        rw [List.flatMap_append, List.flatMap_append] at hnd
        have hhM : h ∈ Mp.flatMap fun p => p.1 ++ p.2 := List.mem_flatMap.mpr ⟨q, hqM, List.mem_append_left _ hh⟩
        rcases hp with hp | hp
        · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 h
            (List.mem_flatMap.mpr ⟨q, hp, List.mem_append_left _ hh⟩) h hhM rfl
        · exact (List.nodup_append.mp hnd).2.2 h (List.mem_append_right _ hhM) h
            (List.mem_flatMap.mpr ⟨q, hp, List.mem_append_left _ hh⟩) rfl
      have hqR : q ∈ Rc := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hq, hne⟩, by simpa using hnM⟩
      unfold cupNames
      rw [hcs, List.flatMap_append]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hqR, List.mem_append_left _ hh⟩)
  have hN : ∀ y ∈ cu', ∀ h ∈ y.2.1.head?, (h ∈ NZ' ↔ h ∈ cupNames cs) := by
    intro y hy h hh
    have hhy : h ∈ y.2.1 := List.mem_of_mem_head? hh
    constructor
    · intro hZ
      rw [hcu', List.mem_append, List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact hside (y.2.1, y.2.2) (.inl (List.mem_map.mpr ⟨y, hy, rfl⟩)) h hhy hZ
      · unfold cupNames
        rw [hcs, List.flatMap_append]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(y.2.1, y.2.2), List.mem_map.mpr ⟨y, hy, rfl⟩,
          List.mem_append_left _ hhy⟩)
      · exact hside (y.2.1, y.2.2) (.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)) h hhy hZ
    · intro hc
      exact (hcsN h hc).2
  rw [← joinsVal_filter_ne cs hempty ℓ, prod_cups_face hcu'n hcsub hcsn hN ℓ]

end HubClear

end SymPlGH.Paper.Section14Record

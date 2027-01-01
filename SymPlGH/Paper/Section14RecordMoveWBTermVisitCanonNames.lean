module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonTrees
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanon
public import SymPlGH.Paper.Section14OpenUnmarkedVisitFacts

/-!
# The capping by names across a host visit (proof of Theorem 14.10)

A host visit inserts cups into the readings of the faces (`CupsIn`): the new reading has the old names and the names
of the cups (`CupsIn.mem_itemLegs`). When the names of the cups are no ghost legs, the capping of a region map at the
ghosts, by names, commutes with the visit: the capped map after the visit is the capped map before it times the cups
(`ghostCapV_visit`).

The facts of a host visit of every corner of the host but `q`, read by names (`VisitFactsAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

/-! ## Insertions of cups -/

/-- **The names of a reading with cups inserted** are the old names and the names of the cups. -/
theorem CupsIn.mem_itemLegs : ∀ {o n : List Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c →
    ∀ m, m ∈ itemLegs n ↔ m ∈ itemLegs o ∨ m ∈ cupNames c
  | _, _, _, .nil, m => by simp [itemLegs, cupNames]
  | _, _, _, .item x h, m => by
      have ih := CupsIn.mem_itemLegs h m
      rw [mem_itemLegs', mem_itemLegs'] at ih ⊢
      simp only [List.mem_cons]
      constructor
      · rintro (e | e)
        · exact Or.inl (Or.inl e)
        · rcases ih.mp e with e' | e'
          · exact Or.inl (Or.inr e')
          · exact Or.inr e'
      · rintro ((e | e) | e)
        · exact Or.inl e
        · exact Or.inr (ih.mpr (Or.inl e))
        · exact Or.inr (ih.mpr (Or.inr e))
  | _, _, _, .cup yf ys h, m => by
      have ih := CupsIn.mem_itemLegs h m
      rw [itemLegs_append, itemLegs_map_inl, List.mem_append, ih]
      simp only [cupNames, List.flatMap_cons, List.mem_append, List.mem_reverse]
      tauto

/-! ## Sums that do not read their base on the summed names -/

/-- **A sum over names with integrands reading only `S`** depends on its base only on `S` off the summed names. -/
theorem sumVars_base_congr_on (rng : ℕ → ℕ) (S : List ℕ) {F : (ℕ → ℕ) → ℂ}
    (hF : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n ∈ S, ℓ₁ n = ℓ₂ n) → F ℓ₁ = F ℓ₂) :
    ∀ (ns : List ℕ) (b₁ b₂ : ℕ → ℕ), (∀ n ∈ S, n ∉ ns → b₁ n = b₂ n) → sumVars rng ns F b₁ = sumVars rng ns F b₂
  | [], b₁, b₂, h => hF b₁ b₂ fun n hn => h n hn List.not_mem_nil
  | m :: ns, b₁, b₂, h => by
      simp only [sumVars]
      refine Finset.sum_congr rfl fun a _ => sumVars_base_congr_on rng S hF ns _ _ fun n hn hns => ?_
      by_cases e : n = m
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact h n hn (by simp [e, hns])

/-- The cups read only their names. -/
theorem joinsVal_congr (cs : List (List ℕ × List ℕ)) {ℓ₁ ℓ₂ : ℕ → ℕ} (h : ∀ n ∈ cupNames cs, ℓ₁ n = ℓ₂ n) :
    joinsVal cs ℓ₁ = joinsVal cs ℓ₂ := by
  unfold joinsVal
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hp' : ∀ n ∈ p.1 ++ p.2, ℓ₁ n = ℓ₂ n := fun n hn => h n (List.mem_flatMap.mpr ⟨p, hp, hn⟩)
  unfold joinVal
  rw [List.map_congr_left fun n hn => hp' n (List.mem_append_left _ hn),
    List.map_congr_left fun n hn => hp' n (List.mem_append_right _ hn)]

/-- **The ghosts reading two lists of names agree** when the lists have the same ghost legs. -/
theorem readers_congr_mem (G : List CTree) {N N' : List ℕ}
    (h : ∀ g ∈ G, ∀ n ∈ g.legs, (n ∈ N' ↔ n ∈ N)) : readers G N' = readers G N := by
  unfold readers
  refine List.filter_congr fun g hg => ?_
  simp only [List.any_eq, decide_eq_decide]
  exact exists_congr fun n => and_congr_right fun hn => by simp only [decide_eq_true_eq]; exact h g hg n hn

/-- **The capping by names across a host visit**: when the new names are the old names and the names of the cups,
the names of the cups are no ghost legs, and the readings `C`, `C'` keep the names that are no ghost legs, the capped
new map read on `C'` is the capped old map read on `C` times the cups. -/
theorem ghostCapV_visit (ldim : ℕ → ℕ) (G : List CTree) {N N' C C' : List ℕ} (cs : List (List ℕ × List ℕ))
    (R : List ℕ → ℂ) {F : (ℕ → ℕ) → ℂ} (hNN : ∀ n, n ∈ N' ↔ n ∈ N ∨ n ∈ cupNames cs)
    (hcs : ∀ n ∈ cupNames cs, n ∉ G.flatMap CTree.legs) (hC : ∀ n ∈ N, n ∉ G.flatMap CTree.legs → n ∈ C)
    (hC' : ∀ n ∈ N', n ∉ G.flatMap CTree.legs → n ∈ C') (hF : ∀ ℓ, F ℓ = R (N.map ℓ) * joinsVal cs ℓ)
    (ℓ : ℕ → ℕ) :
    ghostCapV ldim G N' F (assign (fun _ => 0) C' (C'.map ℓ)) =
      ghostCapV ldim G N (fun ℓ' => R (N.map ℓ')) (assign (fun _ => 0) C (C.map ℓ)) * joinsVal cs ℓ := by
  have hGl : ∀ g ∈ G, ∀ n ∈ g.legs, n ∈ G.flatMap CTree.legs := fun g hg n hn =>
    List.mem_flatMap.mpr ⟨g, hg, hn⟩
  have hrd : readers G N' = readers G N := readers_congr_mem G fun g hg n hn => by
    rw [hNN n]
    exact ⟨fun h => h.resolve_right fun hc => hcs n hc (hGl g hg n hn), Or.inl⟩
  set RL := (readers G N).flatMap CTree.legs with hRL
  have hRLG : ∀ n ∈ RL, n ∈ G.flatMap CTree.legs := readers_legs_sub G N
  have b' : ∀ n ∈ C', assign (fun _ => 0) C' (C'.map ℓ) n = ℓ n := fun n hn => assign_map_of_mem _ _ C' hn
  have b : ∀ n ∈ C, assign (fun _ => 0) C (C.map ℓ) n = ℓ n := fun n hn => assign_map_of_mem _ _ C hn
  unfold ghostCapV
  rw [hrd, ← hRL]
  -- the cups leave the sum
  have e₁ : sumVars ldim RL (fun ℓ' => ((readers G N).map fun g => g.cupInd ℓ').prod * F ℓ')
      (assign (fun _ => 0) C' (C'.map ℓ)) = sumVars ldim RL (fun ℓ' => ((readers G N).map fun g => g.cupInd ℓ').prod *
        R (N.map ℓ') * joinsVal cs ℓ) (assign (fun _ => 0) C' (C'.map ℓ)) := by
    refine sumVars_congr_on _ _ _ _ _ fun ℓ' hv => ?_
    rw [hF, joinsVal_congr cs (ℓ₂ := ℓ) fun n hn => ?_]
    · ring
    · have hnG := hcs n hn
      rw [hv.2 n fun h => hnG (hRLG n h)]
      exact b' n (hC' n ((hNN n).mpr (Or.inr hn)) hnG)
  rw [e₁, sumVars_mul_right]
  congr 1
  -- the bases agree on the names read off the summed names
  refine sumVars_base_congr_on ldim (N ++ RL) (fun ℓ₁ ℓ₂ h => ?_) RL _ _ fun n hn hnr => ?_
  · rw [cupProd_congr (readers G N) (ℓ := ℓ₁) (ℓ' := ℓ₂) fun m hm => h m (List.mem_append_right _ hm),
      List.map_congr_left fun m hm => h m (List.mem_append_left _ hm)]
  · rcases List.mem_append.mp hn with hn | hn
    · have hnG : n ∉ G.flatMap CTree.legs := by
        intro h
        obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp h
        apply hnr
        refine List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, ?_⟩, hng⟩
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨n, hng, hn⟩
      rw [b' n (hC' n ((hNN n).mpr (Or.inl hn)) hnG), b n (hC n hn hnG)]
    · exact absurd hn hnr

/-! ## Lists -/

theorem WRec.rotate_zero {D : Type} (dc : Deco D) (w : WRec D) : w.rotate dc 0 = w := by
  obtain ⟨ds, R⟩ := w
  have h : dc.tailBlock [] ds = [] := by
    unfold Deco.tailBlock
    split <;> rfl
  simp only [WRec.rotate, h, List.drop_zero, List.take_zero, List.append_nil]
  congr 1
  funext l
  simp [itemLegs]

/-- A map of a list and a three-step map of the same list are related member by member. -/
theorem forall₂_map_map₃ {α β γ δ ε : Type} {X : List α} {g : α → ε} {f₁ : α → β} {f₂ : β → γ} {f₃ : γ → δ}
    {R : ε → δ → Prop} (h : ∀ x ∈ X, R (g x) (f₃ (f₂ (f₁ x)))) :
    List.Forall₂ R (X.map g) (((X.map f₁).map f₂).map f₃) := by
  rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr h

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The state `t'` is the host visit of `t` visiting every corner of the host but `q`, read by names**: the first
visit enters at the first sides of the stack, the last leaves at its second sides, and every region map is the old map
times the cups of the junctions of its edges (`OState.visFaceCups`). -/
structure VisitFactsAll (dim : ℕ → ℕ) (t t' : OState D) (pl : VisitPlan D) : Prop where
  memQ : pl.q ∈ pl.dsQ
  blackQ : t.black pl.q = true
  shoreQ : t.C.shore pl.q = true
  hostCycle : IsCycleList (facePerm t.S) pl.L
  hostBlack : ∀ e ∈ pl.L, t.C.faceColour e = true
  last : pl.L.getLast? = some (t.S.right pl.q)
  fsd_len : ∀ e ∈ pl.L, (pl.fsd e).length = (t.fringes e).length
  fsd_off : ∀ e, e ∉ pl.L → pl.fsd e = []
  csd_some : ∀ d, (pl.csd d).isSome = true ↔ t.S.left d ∈ pl.L ∧ d ≠ pl.q
  ne : t.visitList pl.L pl.fsd pl.csd ≠ []
  first : (t.visitList pl.L pl.fsd pl.csd).head?.map (fun h => h.2.1) = some (stackFirst pl.ps)
  final : (t.visitList pl.L pl.fsd pl.csd).getLast?.map (fun h => h.2.2) = some (stackSecond pl.ps)
  nodup : (visitLegs (visitNames (t.visitList pl.L pl.fsd pl.csd))).Nodup
  fresh : ∀ n ∈ visitLegs (visitNames (t.visitList pl.L pl.fsd pl.csd)), n ∉ t.legs
  sides : ∀ h ∈ t.visitList pl.L pl.fsd pl.csd,
    h.2.1.map t.ltr = WordNode.dualWord (stackWord pl.ps) ∧ h.2.2.map t.ltr = stackWord pl.ps
  segOld : ∀ u, t.black u = false →
    t.seg u = t.visX (stackVisit pl.q pl.ps) u ++ t.visCore pl.q pl.ps u ++ t.visY (stackVisit pl.q pl.ps) u
  base : t'.base = t.base
  cname : t'.cname = t.cname
  ltr : t'.ltr = t.ltr
  pieces : t'.pieces = t.pieces
  verts_old : t.verts = pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀.substAt (t.cname pl.q) (stackOn pl.ps (.leaf (t.cname pl.q)))⟩ ::
    pl.post
  verts : t'.verts.Perm ((pl.pre ++ ⟨pl.vQ, pl.dsQ, pl.T₀⟩ :: pl.post).map fun v =>
    (⟨v.root, v.ds, t.visTree (stackWord pl.ps) pl.csd v⟩ : VRec D))
  fringes : ∀ e, t'.fringes e = replayFringes (stackWord pl.ps) (t.fringes e) (pl.fsd e)
  seg : ∀ u, t.black u = false → t'.seg u = t.visSeg pl.q pl.ps pl.csd u
  legs : t'.legs.Perm (t.legs ++ visitLegs (visitNames (t.visitList pl.L pl.fsd pl.csd)))
  corners : t'.corners.Perm t.corners
  white : ∀ L ∈ t'.whites.map (·.ds) ++ facePieces t'.pieces, ∀ w ∈ L, t'.C.faceColour w = false
  whites : ∃ ws : List (WRec D), ws.Perm t'.whites ∧ List.Forall₂ (fun w w' : WRec D => w.ds = w'.ds ∧
    ∀ ℓ : ℕ → ℕ, Valid dim ((itemLegs (t'.deco.reading w.ds)).map (fun n => t.ltr n)) ((itemLegs (t'.deco.reading w.ds)).map ℓ) →
      w'.R ((itemLegs (t'.deco.reading w.ds)).map ℓ) =
        w.R ((itemLegs (t.deco.reading w.ds)).map ℓ) * joinsVal (t.visFaceCups pl.L pl.fsd pl.csd w.ds) ℓ) t.whites ws
  outer : ∀ ℓ : ℕ → ℕ, Valid dim ((itemLegs t'.frame.outerReading).map t.ltr) ((itemLegs t'.frame.outerReading).map ℓ) →
    t'.outerMap ((itemLegs t'.frame.outerReading).map ℓ) =
      t.outerMap ((itemLegs t.frame.outerReading).map ℓ) *
        joinsVal ((facePieces t.pieces).flatMap (t.visFaceCups pl.L pl.fsd pl.csd)) ℓ
  stack : (stackFirst pl.ps ++ stackSecond pl.ps).Nodup ∧ ∀ n ∈ stackFirst pl.ps ++ stackSecond pl.ps, n ∈ t.legs
  reads : ∀ L ∈ t.whites.map (·.ds) ++ facePieces t.pieces, ∀ n, n ∈ itemLegs (t'.deco.reading L) ↔
    n ∈ itemLegs (t.deco.reading L) ∨ n ∈ cupNames (t.visFaceCups pl.L pl.fsd pl.csd L)

end SymPlGH.Decision.Even.Open

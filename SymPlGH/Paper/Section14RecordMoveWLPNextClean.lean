module

public import SymPlGH.Paper.Section14RecordMoveWLPNextGhosts
public import SymPlGH.Paper.Section14RecordCleanFringeDenotes
public import SymPlGH.Paper.Section14OpenUnmarkedLiftOpen
public import SymPlGH.Paper.Section14OpenUnmarkedCleanDrop
public import SymPlGH.Paper.Section14OpenUnmarkedValue
public import SymPlGH.Paper.Section14OpenUnmarkedStep
public import SymPlGH.Paper.Section14RecordMoveWBOneTerm

/-!
# The cleaned state after the unshaded doubled leaf on the re-lifted state (Lemma 14.11, Lemma 14.23)

After the move for a term on the re-lifted state `c₀` of a clean unmarked state `Y`, the state `next` stripped of its
marks has legless ghosts, vertex trees without a strip over a ghost, and fringes along its black faces without ghost
children, each a ghost only when it is an empty COPY vertex (the tree of an empty leaf, `wlpNext_fringes`). Its
cleaning removes exactly those ghost fringes; the record after the move with the empty leaf tree left out
(`wlpDead`) has exactly the stretches of the move without their empty equality tensors, since the stretches of the
cleared record have none (`stretches_noNilEq`). So the record describes the cleaning (`wlp_next_denotesE_clean₃`),
and the cleaning keeps the invariant and the value of `Y` (`wlp_next_uinv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-! ## Lists -/

theorem forall₂_mem_right_wlp {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | [], [], .nil, _, hb => by simp at hb
  | a :: l₁, b' :: l₂, .cons h t, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_right_wlp t b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem mem_of_lookup_eq_some_wlp {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], k, v, h => by simp at h
  | a :: l, k, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk
      injection h with h
      subst h
      have : k = a.1 := (beq_iff_eq.mp hk)
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_wlp h)

theorem lookup_eq_none_wlp {β : Type} {k : ℕ} : ∀ {l : List (ℕ × β)}, (∀ s ∈ l, s.1 ≠ k) → l.lookup k = none
  | [], _ => rfl
  | a :: l, h => by
    rw [List.lookup_cons]
    have : (k == a.1) = false := beq_eq_false_iff_ne.mpr (h a List.mem_cons_self).symm
    rw [this]
    exact lookup_eq_none_wlp fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem lookup_map_filter_wlp (q : Bool × RTree → Bool) (g : ℕ → ℕ) (A B : ℕ → List (Bool × RTree)) :
    ∀ l : List ℕ, (∀ j ∈ l, B j = (A j).filter q) → ∀ k,
      (((l.map fun j => (g j, B j)).lookup k).getD []) = (((l.map fun j => (g j, A j)).lookup k).getD []).filter q
  | [], _, k => rfl
  | j :: l, h, k => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · exact h j List.mem_cons_self
    · exact lookup_map_filter_wlp q g A B l (fun j' hj' => h j' (List.mem_cons_of_mem _ hj')) k

/-! ## The stretches of a record describing a state with ghost-free fringes -/

/-- **The stretches of a record have no empty equality tensor** when it describes a state whose fringes along the
black faces have no ghost. -/
theorem stretches_noNilEq {K : RecordKit} {r : Record} {nm : Naming} {T : OState D} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e T) (hI : StageInv K letters r)
    (hT : ∀ y, T.C.faceColour y = true → ∀ f ∈ T.fringes y, f.2.hasGhost = false ∧ f.2.isGhost = false) :
    ∀ k, ∀ g ∈ (r.stretches.lookup k).getD [], g.2.isEmptyEq = false := by
  obtain ⟨-, ⟨-, -, -, hC, -, -, hfr, -⟩, -⟩ := hD
  intro k g hg
  cases hl : r.stretches.lookup k with
  | none => rw [hl] at hg; simp at hg
  | some v =>
    rw [hl] at hg
    have hmem := mem_of_lookup_eq_some_wlp hl
    have hk : k < r.graph.count := hI.stretchesKeyed.2 _ hmem
    have hsh : r.graph.shaded.getD k false = true := hI.stretchesShaded _ hmem
    set y := e.symm ⟨k, hk⟩
    have hey : (e y).val = k := by simp [y]
    have h₁ := hfr y
    rw [hey, hl] at h₁
    obtain ⟨f, hf, hfg, hm⟩ := forall₂_mem_right_wlp h₁ g hg
    have hcol : T.C.faceColour y = true := by
      rw [hC y]
      show r.graph.shaded.getD (e y) false = true
      have : e y = ⟨k, hk⟩ := by simp [y]
      rw [this]; exact hsh
    obtain ⟨hg₁, hg₂⟩ := hT y hcol f hf
    rw [← matches_isGhost_iff hg₁ (.inl hg₂) hm]
    exact hg₂

/-! ## The stretches after the move -/

section Move

variable {K : RecordKit} {Kt' : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt' letters bank Gen} {lk : LeafEmission} {r r' : Record} {i : ℕ}

/-- **The stretches after the move with the empty leaf tree left out are those of the move without their empty
equality tensors**, when the cleared record has none in its stretches. -/
theorem wlpDead_lookup (h : wlpStep ops lk r i = some r')
    (hN : ∀ k, ∀ g ∈ (r.stretches.lookup k).getD [], g.2.isEmptyEq = false) (k : ℕ) :
    (((wlpDead r i r').stretches.lookup k).getD []) =
      ((r'.stretches.lookup k).getD []).filter fun g => !g.2.isEmptyEq := by
  obtain ⟨U, cz, th, -, -, -, hst, -⟩ := wlpStep_parts h
  have hid : ∀ k, ((r.stretchAt k).filter fun g => !g.2.isEmptyEq) = r.stretchAt k := fun k =>
    List.filter_eq_self.mpr fun g hg => by simp [hN k g hg]
  by_cases hnil : r.vertexTreeAt i = .equality .nil
  · rw [wlpDead_dead hnil, hst]
    show (((r.leafStretchesDead i).lookup k).getD []) = _
    refine lookup_map_filter_wlp _ _ _ _ _ (fun j _ => ?_) k
    split
    · simp only [Record.leafInterval, List.filter_append, List.filter_cons, hnil, hid]
      rfl
    · exact (hid j).symm
  · rw [wlpDead_live hnil, hst]
    have hne : (r.vertexTreeAt i).isEmptyEq = false := by
      cases e : (r.vertexTreeAt i).isEmptyEq
      · rfl
      · exact absurd ((RTree.isEmptyEq_iff _).mp e) hnil
    have := lookup_map_filter_wlp (fun g : Bool × RTree => !g.2.isEmptyEq) (r.graph.leafRank i)
      (fun j => if j = r.graph.R (r.graph.leafKi i) then r.stretchAt j ++ r.leafInterval i else r.stretchAt j)
      (fun j => if j = r.graph.R (r.graph.leafKi i) then r.stretchAt j ++ r.leafInterval i else r.stretchAt j)
      (r.graph.leafKept i) (fun j _ => ?_) k
    · exact this
    · split
      · simp only [Record.leafInterval, List.filter_append, List.filter_cons, hne, hid, Bool.not_false, ite_true]
      · exact (hid j).symm

/-- The hanging trees after the move with the empty leaf tree left out are hanging trees after the move. -/
theorem wlpDead_sub (h : wlpStep ops lk r i = some r') :
    ∀ p ∈ (wlpDead r i r').stretches.flatMap (fun s => s.2), p ∈ r'.stretches.flatMap (fun s => s.2) := by
  obtain ⟨U, cz, th, -, -, -, hst, -⟩ := wlpStep_parts h
  intro p hp
  by_cases hnil : r.vertexTreeAt i = .equality .nil
  · rw [wlpDead_dead hnil] at hp
    rw [hst]
    obtain ⟨s, hs, hps⟩ := List.mem_flatMap.mp hp
    simp only [Record.leafStretchesDead, List.mem_map] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
    simp only at hps ⊢
    split at hps
    · rename_i hj'
      simp only [hj', ite_true, Record.leafInterval, List.mem_append, List.mem_cons] at hps ⊢
      tauto
    · rename_i hj'
      simp only [hj', ite_false]; exact hps
  · rw [wlpDead_live hnil] at hp; exact hp

/-- The legs and the leaves of the trees after the move with the empty leaf tree left out. -/
theorem wlpDead_legs_leaves (h : wlpStep ops lk r i = some r') (hS : LeafShape r i) (ws : WordProgram) (nm : Naming) :
    (wlpDead r i r').rtrees.flatMap (fun u => (u.toCTree ws nm).legs) = r'.rtrees.flatMap (fun u => (u.toCTree ws nm).legs) ∧
      (wlpDead r i r').rtrees.flatMap (fun u => (u.toCTree ws nm).leaves) =
        r'.rtrees.flatMap (fun u => (u.toCTree ws nm).leaves) := by
  by_cases hnil : r.vertexTreeAt i = .equality .nil
  · obtain ⟨l₁, l₂, e₁, e₂⟩ := wlpStep_rtrees_split h hS hnil
    rw [e₁, e₂]
    exact ⟨(flatMap_nilEq _ rfl).symm, (flatMap_nilEq _ rfl).symm⟩
  · rw [wlpDead_live hnil]
    exact ⟨rfl, rfl⟩

theorem wlpDead_eta : wlpDead r i r' = { r' with stretches := (wlpDead r i r').stretches } := rfl

end Move

/-! ## The cleaned state -/

section Clean

variable {vac : Letter → ℕ → ℂ} {Y : OState D} (hu : UInv Kt letters decs PM Y) (hc : Y.Clean) {ds : List D}
  (hp : Y.pieces = [.face ds]) {c' : D} (spot : LiftSpot Y ds c') {vs : List (VRec D)} {bs : List (List D)}
  {ws : List (WRec D)} (hvp : vs.Perm (Y.liftAt c').verts) {pl : LeafPlan D}
  (dat : LeafData Kt decs ((Y.liftAt c').withRecords vs bs ws) pl)
  (move : LeafAt ((Y.liftAt c').withRecords vs bs ws).S ((Y.liftAt c').withRecords vs bs ws).OuterP
    ((Y.liftAt c').withRecords vs bs ws).markedP pl.d) (τ : NFTerm)
  (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)

include hp in
theorem wlpNext_pieces :
    (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.pieces =
      [.face (pullList (move.cut ((Y.liftAt c').withRecords vs bs ws).C).flag ds)] := by
  show ((Y.liftAt c').withRecords vs bs ws).pieces.map (Piece.pullTo _) = _
  rw [show ((Y.liftAt c').withRecords vs bs ws).pieces = [.face ds] from hp]
  rfl

include hu hc hp spot hvp dat in
/-- **The record after the move, with the empty leaf tree left out, describes the cleaned state after the move**
(Lemma 14.11, Lemma 14.23). -/
theorem wlp_next_denotesE_clean₃ (hc₀ : OpenInv Kt letters decs PM ((Y.liftAt c').withRecords vs bs ws))
    (hcd : ¬ Y.S.left.SameCycle c' pl.d) (hdec : x.2.2.2.2.2.1 = [] ∨ ∃ k n, x.2.2.2.2.2.1 = [.decoder k n])
    {K : RecordKit} {Kt' : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt' letters bank Gen} {lk : LeafEmission}
    {r₁ : Record} {nm : Naming} {e : D ≃ Fin r₁.graph.count}
    (hD₁ : DenotesE Kt K r₁ nm e ((Y.liftAt c').withRecords vs bs ws).strip) (hI₁ : StageInv K letters r₁)
    {i : ℕ} (hS₁ : LeafShape r₁ i) {r'' : Record} (h : wlpStep ops lk r₁ i = some r'') {nm' : Naming}
    {e' : (move.cut ((Y.liftAt c').withRecords vs bs ws).C).Dart ≃ Fin r''.graph.count}
    (hD : DenotesE Kt K r'' nm' e'
      (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip)
    (hUX : UInv Kt letters decs PM
      (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip) :
    DenotesE Kt K (wlpDead r₁ i r'') nm' e'
      ((((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.clean₃ Kt) := by
  set X := (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip with hX
  have hng := wlpNext_verts_noGhostStrip (vac := vac) hu hc spot hvp dat move τ x hdec
  have hfr := wlpNext_fringes (vac := vac) hu hc hvp dat move τ x hc₀ hcd
  have hleg : X.LeglessGhosts := by
    refine ⟨fun v hv => CTree.leglessGhosts_of_noGhostStrip (hng v hv), fun y hy f hf => ?_⟩
    obtain ⟨hg, hi | hn⟩ := hfr y hy f hf
    · exact CTree.leglessGhosts_of_noGhost hg hi
    · rw [hn]; trivial
  have hpX := wlpNext_pieces (Kt := Kt) (vac := vac) hp (vs := vs) (bs := bs) (ws := ws) (pl := pl) move τ x
  have hnd : (itemLegs X.frame.outerReading).Nodup := by
    rw [OState.outerReading_face hpX]
    unfold afterMark
    rw [itemLegs_rotate]
    exact List.nodup_rotate.mpr (uinv_reading_legs_nodup hUX
      (List.mem_append_right _ (by rw [hpX]; exact List.mem_singleton_self _)))
  -- the stretches of the cleared record
  have hYf : ∀ y, ((Y.liftAt c').withRecords vs bs ws).strip.C.faceColour y = true →
      ∀ f ∈ ((Y.liftAt c').withRecords vs bs ws).strip.fringes y, f.2.hasGhost = false ∧ f.2.isGhost = false := by
    intro y hy f hf
    have hyb : y ∈ Y.blacks.flatten := (uinv_mem_blacks_iff hu y).mpr hy
    have := hc.1.2 y hyb
    have hfg : fringeHasGhost f = false := by
      rw [List.any_eq_false] at this
      simpa using this f hf
    simp only [fringeHasGhost, Bool.or_eq_false_iff] at hfg
    exact ⟨hfg.2, hfg.1⟩
  have hN := stretches_noNilEq hD₁ hI₁ hYf
  have hlk := wlpDead_lookup h hN
  -- the fringes of the cleaning against the new stretches
  obtain ⟨-, ⟨-, -, -, hC, -, -, hfrD, -⟩, -⟩ := id hD
  have hsh := wlpStep_stretchesShaded h
  have hfrZ : ∀ y, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r''.program nm')) ((X.clean₃ Kt).fringes y)
        (((wlpDead r₁ i r'').stretches.lookup (e' y).val).getD []) := by
    intro y
    rw [hlk]
    by_cases hy : y ∈ X.blacks.flatten
    · rw [clean₃_fringes Kt X y (fun f hf => (hfr y hy f hf).1)]
      simp only [hy, ite_true]
      exact forall₂_filter_ghost (hfr y hy) (hfrD y)
    · rw [clean₃_fringes_of_not Kt X hy]
      have hcol : X.C.faceColour y = false := by
        cases hcy : X.C.faceColour y
        · rfl
        · exact absurd ((uinv_mem_blacks_iff hUX y).mpr hcy) hy
      have hnone : r''.stretches.lookup (e' y).val = none := by
        refine lookup_eq_none_wlp fun s hs he => ?_
        have h₁ := hsh s hs
        have h₂ := hC y
        rw [hcol] at h₂
        rw [he] at h₁
        rw [← h₂] at h₁
        cases h₁
      have h₀ := hfrD y
      rw [hnone] at h₀ ⊢
      simp only [Option.getD_none, List.filter_nil] at h₀ ⊢
      exact h₀
  have hcA := cleanAlikeF_clean₃ Kt hleg hng hnd
  obtain ⟨hlg, hlv⟩ := wlpDead_legs_leaves h hS₁ r''.program nm'
  exact DenotesE.dropNil hD hcA (wlpDead r₁ i r'').stretches hfrZ (wlpDead_sub h) hlg hlv

include hu hp spot in
/-- **The cleaned state after the move keeps the invariant and the value of `Y`** (Lemma 14.11): with the value of
the lift kept by the move, the state after the move stripped of its marks has the unmarked invariant, and its
cleaning is clean, has the unmarked invariant and the value of `Y`. -/
theorem wlp_next_uinv (laws : KitLaws Kt letters decs)
    (hnext : OpenInv Kt letters decs PM (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move))
    (hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (Y.liftAt c').value Kt m₁ m₂ =
      (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).value Kt m₁ m₂) :
    UInv Kt letters decs PM (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip ∧
      UInv Kt letters decs PM ((((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.clean₃ Kt) ∧
      ((((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.clean₃ Kt).Clean ∧
      ∀ m₁ m₂, Y.value Kt m₁ m₂ =
        ((((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.clean₃ Kt).value Kt m₁ m₂ := by
  have hpS := wlpNext_pieces (Kt := Kt) (vac := vac) hp (vs := vs) (bs := bs) (ws := ws) (pl := pl) move τ x
  obtain ⟨huS, hvS⟩ := OState.step_strip hu hp spot hnext hpS 0 fun m₁ m₂ h₁ h₂ => by
    rw [hval m₁ m₂ h₁ h₂, pow_zero, one_mul]
  obtain ⟨huD, hvD⟩ := uinv_dropGhosts laws huS hpS
  obtain ⟨huZ, hvZ⟩ := uinv_clean₃_of_dropGhosts laws huD
  refine ⟨huS, huZ, clean_clean₃ Kt _, fun m₁ m₂ => ?_⟩
  rw [hvS m₁ m₂, pow_zero, one_mul, ← hvD m₁ m₂, hvZ m₁ m₂]

end Clean

end SymPlGH.Paper.Section14Record

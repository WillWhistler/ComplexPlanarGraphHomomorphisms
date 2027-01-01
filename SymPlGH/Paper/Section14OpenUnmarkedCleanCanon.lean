module

public import SymPlGH.Paper.Section14OpenUnmarkedCleanSteps
public import SymPlGH.Paper.Section14OpenUnmarkedCleanTrees

/-!
# The cleaned state at once (proof of Theorem 14.10)

The cleaning of a state (`dropGhosts` after `strip`) removes the ghosts one at a time, capping a region map at each.
Up to similarity the result is the state with every ghost removed at once (`OState.canonU`): every tree and every
fringe cleaned (`CTree.gclean`, `fringeClean`), the ghost legs dropped from the white corners and the summed legs, and
every region map capped at once at the ghosts it reads, by names (`ghostCapV`, `ghostCapMap`): the sum over the legs of those
ghosts of their cups times the map read through the names. A map read by names does not see the order of its legs,
so a step that moves legs about commutes with the capping.

* `OState.ghostList`, `OState.ghostLegsAll`: the ghosts removed from the trees and the fringes, and their legs.
* `ghostCapV`, `ghostCapMap`: the capping by names.
* `OState.canonU`: every ghost removed at once; `OState.canon s = (s.strip).canonU`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Capping by names -/

/-- The ghosts of `G` reading some of the names `N`. -/
def readers (G : List CTree) (N : List ℕ) : List CTree := G.filter fun g => g.legs.any fun n => decide (n ∈ N)

/-- **The capping by names** of a map `F` read through the names: the sum, over the legs of the ghosts of `G` reading
`N`, of their cups times `F`. -/
def ghostCapV (ldim : ℕ → ℕ) (G : List CTree) (N : List ℕ) (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) : ℂ :=
  sumVars ldim ((readers G N).flatMap CTree.legs)
    (fun ℓ' => ((readers G N).map fun g => g.cupInd ℓ').prod * F ℓ') ℓ

/-- **A map on the legs `N` capped at the ghosts `G`**, read on the legs `N'`. -/
def ghostCapMap (ldim : ℕ → ℕ) (G : List CTree) (N N' : List ℕ) (R : List ℕ → ℂ) : List ℕ → ℂ :=
  fun l => ghostCapV ldim G N (fun ℓ' => R (N.map ℓ')) (assign (fun _ => 0) N' l)

/-! ## The algebra of the capping -/

theorem CTree.ghostFirst_sub : ∀ (t : CTree), ∀ n ∈ t.ghostFirst, n ∈ t.legs
  | .strip _ a _ c, n, hn => by
      simp only [CTree.ghostFirst, List.mem_append] at hn
      simp only [CTree.legs, List.mem_append]
      rcases hn with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (CTree.ghostFirst_sub c n h))
  | .copy _, n, hn => by simp [CTree.ghostFirst] at hn
  | .decoder _ _, n, hn => by simp [CTree.ghostFirst] at hn
  | .leaf _, n, hn => by simp [CTree.ghostFirst] at hn

theorem CTree.ghostSecond_sub : ∀ (t : CTree), ∀ n ∈ t.ghostSecond, n ∈ t.legs
  | .strip _ _ b c, n, hn => by
      simp only [CTree.ghostSecond, List.mem_append] at hn
      simp only [CTree.legs, List.mem_append]
      rcases hn with h | h
      · exact Or.inr (Or.inl (CTree.ghostSecond_sub c n h))
      · exact Or.inr (Or.inr h)
  | .copy _, n, hn => by simp [CTree.ghostSecond] at hn
  | .decoder _ _, n, hn => by simp [CTree.ghostSecond] at hn
  | .leaf _, n, hn => by simp [CTree.ghostSecond] at hn

/-- The cups of a tree read only its legs. -/
theorem CTree.cupInd_congr (t : CTree) {ℓ ℓ' : ℕ → ℕ} (h : ∀ n ∈ t.legs, ℓ n = ℓ' n) :
    t.cupInd ℓ = t.cupInd ℓ' := by
  unfold CTree.cupInd
  rw [List.map_congr_left fun n hn => h n (t.ghostSecond_sub n hn),
    List.map_congr_left fun n hn => h n (t.ghostFirst_sub n hn)]

/-- The cups of a list of trees read only their legs. -/
theorem cupProd_congr (G : List CTree) {ℓ ℓ' : ℕ → ℕ} (h : ∀ n ∈ G.flatMap CTree.legs, ℓ n = ℓ' n) :
    (G.map fun g => g.cupInd ℓ).prod = (G.map fun g => g.cupInd ℓ').prod := by
  congr 1
  exact List.map_congr_left fun g hg => g.cupInd_congr fun n hn => h n (List.mem_flatMap.mpr ⟨g, hg, hn⟩)

theorem readers_nil (N : List ℕ) : readers [] N = [] := rfl

/-- **Capping at no ghost** keeps the map. -/
theorem ghostCapV_nil (ldim : ℕ → ℕ) (N : List ℕ) (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) :
    ghostCapV ldim [] N F ℓ = F ℓ := by
  simp [ghostCapV, readers_nil, sumVars]

/-- Capping depends on the names `N` only through their members. -/
theorem ghostCapV_congr_names (ldim : ℕ → ℕ) (G : List CTree) {N N' : List ℕ} (h : ∀ n, n ∈ N ↔ n ∈ N')
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) : ghostCapV ldim G N F ℓ = ghostCapV ldim G N' F ℓ := by
  have : readers G N = readers G N' := by
    unfold readers
    congr 1
    funext g
    congr 1
    funext n
    simp [h n]
  unfold ghostCapV
  rw [this]

/-- Capping at one ghost that reads the names. -/
theorem ghostCapV_one_reads (ldim : ℕ → ℕ) {g : CTree} {N : List ℕ} (hr : g.legs.any (fun n => decide (n ∈ N)) = true)
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) :
    ghostCapV ldim [g] N F ℓ = sumVars ldim g.legs (fun ℓ' => g.cupInd ℓ' * F ℓ') ℓ := by
  have : readers [g] N = [g] := by simp [readers, List.filter, hr]
  simp [ghostCapV, this]

/-- Capping at one ghost that reads none of the names. -/
theorem ghostCapV_one_free (ldim : ℕ → ℕ) {g : CTree} {N : List ℕ} (hr : g.legs.any (fun n => decide (n ∈ N)) = false)
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) : ghostCapV ldim [g] N F ℓ = F ℓ := by
  have : readers [g] N = [] := by simp [readers, List.filter, hr]
  simp [ghostCapV, this, sumVars]

/-- The readers among ghosts whose legs miss those of `g` are the same for `N` and `N` without the legs of `g`. -/
theorem readers_of_disjoint {g : CTree} {G' : List CTree} (hd : ∀ g' ∈ G', ∀ n ∈ g'.legs, n ∉ g.legs) {N N₁ : List ℕ}
    (hN : ∀ n, n ∈ N₁ ↔ n ∈ N ∧ n ∉ g.legs) : readers G' N₁ = readers G' N := by
  unfold readers
  refine List.filter_congr fun g' hg' => ?_
  simp only [List.any_eq, decide_eq_decide]
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, by simpa using ((hN n).mp (by simpa using h)).1⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, by simpa using (hN n).mpr ⟨by simpa using h, hd g' hg' n hn⟩⟩

/-- **Capping one ghost, then the others, is capping all of them**: when `G` is `g` and `G'` up to order, with
distinct legs, and the map `F'` on the names `N₁` (those of `N` without the legs of `g`) is `F` capped at `g`. -/
theorem ghostCapV_step (ldim : ℕ → ℕ) {g : CTree} {G G' : List CTree} (hp : G.Perm (g :: G'))
    (hnd : (G.flatMap CTree.legs).Nodup) {N N₁ : List ℕ} (hN : ∀ n, n ∈ N₁ ↔ n ∈ N ∧ n ∉ g.legs)
    {F F' : (ℕ → ℕ) → ℂ} (hF : ∀ ℓ, F' ℓ = ghostCapV ldim [g] N F ℓ) (ℓ : ℕ → ℕ) :
    ghostCapV ldim G' N₁ F' ℓ = ghostCapV ldim G N F ℓ := by
  have hnd' : ((g :: G').flatMap CTree.legs).Nodup := (hp.flatMap_right CTree.legs).nodup_iff.mp hnd
  rw [List.flatMap_cons] at hnd'
  have hd : ∀ g' ∈ G', ∀ n ∈ g'.legs, n ∉ g.legs := fun g' hg' n hn hng =>
    (List.nodup_append.mp hnd').2.2 n hng n (List.mem_flatMap.mpr ⟨g', hg', hn⟩) rfl
  have hr₁ : readers G' N₁ = readers G' N := readers_of_disjoint hd hN
  have hrG : (readers G N).Perm (readers (g :: G') N) := hp.filter _
  set Gr := readers G' N with hGr
  have hsub : (Gr.flatMap CTree.legs).Sublist (G'.flatMap CTree.legs) :=
    (List.filter_sublist).flatMap _
  unfold ghostCapV
  rw [hr₁]
  -- the integrand of the left side, the ghost `g` summed inside
  have key : ∀ ℓ' : ℕ → ℕ, (Gr.map fun g' => g'.cupInd ℓ').prod * F' ℓ' =
      sumVars ldim ((readers [g] N).flatMap CTree.legs) (fun ℓ'' =>
        ((readers [g] N ++ Gr).map fun g' => g'.cupInd ℓ'').prod * F ℓ'') ℓ' := by
    intro ℓ'
    rw [hF ℓ']
    unfold ghostCapV
    rw [← sumVars_mul_left]
    refine sumVars_congr_on _ _ _ _ _ fun ℓ'' hv => ?_
    rw [List.map_append, List.prod_append, cupProd_congr Gr (ℓ := ℓ') (ℓ' := ℓ'') fun n hn => ?_]
    · ring
    · refine (hv.2 n fun hn' => ?_).symm
      obtain ⟨g₁, hg₁, hn₁⟩ := List.mem_flatMap.mp hn'
      have hg₁g : g₁ = g := by simpa [readers] using (List.mem_filter.mp hg₁).1
      subst hg₁g
      obtain ⟨g₂, hg₂, hn₂⟩ := List.mem_flatMap.mp hn
      exact hd g₂ (List.mem_filter.mp hg₂).1 n hn₂ hn₁
  rw [sumVars_congr _ _ _ _ _ key, ← sumVars_append]
  -- both sides sum over the legs of the readers of `G`
  have hperm : (Gr.flatMap CTree.legs ++ (readers [g] N).flatMap CTree.legs).Perm
      ((readers G N).flatMap CTree.legs) := by
    refine List.Perm.trans ?_ (hrG.flatMap_right CTree.legs).symm
    have : readers (g :: G') N = readers [g] N ++ Gr := by
      simp only [readers, hGr, List.filter_cons, List.filter_nil]
      split <;> rfl
    rw [this, List.flatMap_append]
    exact List.perm_append_comm
  have hndl : (Gr.flatMap CTree.legs ++ (readers [g] N).flatMap CTree.legs).Nodup :=
    hperm.nodup_iff.mpr ((List.filter_sublist.flatMap CTree.legs).nodup hnd)
  rw [sumVars_perm ldim hperm hndl]
  refine sumVars_congr _ _ _ _ _ fun ℓ' => ?_
  congr 1
  refine List.Perm.prod_eq (List.Perm.map _ ?_)
  refine List.Perm.trans ?_ hrG.symm
  show (readers [g] N ++ Gr).Perm (readers (g :: G') N)
  simp only [readers, hGr, List.filter_cons, List.filter_nil]
  split <;> exact List.Perm.refl _

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

/-- **The ghosts of a state**: those removed from its trees, then those removed from the fringes along its black
faces. -/
def ghostList (t : OState D) : List CTree :=
  t.verts.flatMap (fun v => v.tree.ghosts) ++ t.blacks.flatten.flatMap fun e => fringeGhosts (t.fringes e)

/-- The legs of the ghosts of a state. -/
def ghostLegsAll (t : OState D) : List ℕ := t.ghostList.flatMap CTree.legs

/-- The state with its trees and fringes cleaned and the ghost legs dropped from its white corners and summed legs
(maps kept). -/
def canonBase (t : OState D) : OState D :=
  { t with
    verts := t.verts.map fun v => ⟨v.root, v.ds, v.tree.gclean⟩
    fringes := fun e => if e ∈ t.blacks.flatten then fringeClean (t.fringes e) else t.fringes e
    seg := fun d => (t.seg d).filter (ghostKeep t.ghostLegsAll)
    legs := t.legs.filter fun n => !decide (n ∈ t.ghostLegsAll) }

/-- **The state with every ghost removed at once**: `canonBase`, every inner white map and the outer map capped by
names at the ghosts they read, read on the readings of `canonBase`. -/
def canonU (Kt : OpenKit) (t : OState D) : OState D :=
  { t.canonBase with
    whites := t.whites.map fun w => ⟨w.ds, ghostCapMap (fun n => Kt.dim (t.ltr n).1) t.ghostList
      (itemLegs (t.deco.reading w.ds)) (itemLegs (t.canonBase.deco.reading w.ds)) w.R⟩
    outerMap := ghostCapMap (fun n => Kt.dim (t.ltr n).1) t.ghostList (itemLegs t.frame.outerReading)
      (itemLegs t.canonBase.frame.outerReading) t.outerMap }

/-- **The canonical cleaned state** of a marked state: the marks stripped, then every ghost removed at once. -/
def canon (Kt : OpenKit) (s : OState D) : OState D := s.strip.canonU Kt

end OState

end SymPlGH.Decision.Even.Open

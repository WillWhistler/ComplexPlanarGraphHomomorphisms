module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanonTrees
public import SymPlGH.Decision.Even.Open.StateVac

/-!
# The vacuum step read by names (proof of Theorem 14.10)

The vacuum of the disk leaving it across a stem (`OState.vacExit`) reads the region maps by positions in the new
readings. A state without marks reads its outer face from a rotated reading, so on such a state the step is read by
the names of the legs (`vacMapN`, `OState.vacExitN`): at an assignment `ℓ` of the new reading, the disk reads `Φ` on
the old legs and the new leg `a₁`, the region holding `a₂` reads its map on the old legs times the vacuum `ω_M` at
`a₂`, and every other region reads its map on the old legs.

The capping of a map by names at the ghosts (`ghostCapV`) commutes with this step (`ghostCapV_vac_disk`,
`ghostCapV_vac_beyond`, `ghostCapV_vac_same`) when the new legs are no ghost legs and the readings gain only them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even (PlaneMaps)

/-! ## The step by names -/

/-- **A region map after the vacuum step, read by names**: at the assignment `ℓ` of the new legs `new` by `l`, the
disk (holding `a₁`) reads `Φ` on the old legs `old` and the index of `a₁`; the region holding `a₂` reads `R` on the
old legs times `ω_M` at `a₂`; every other region reads `R` on the old legs. -/
def vacMapN (M : Letter) (a₁ a₂ : ℕ) (Φ : List ℕ → ℕ → ℂ) (vac : Letter → ℕ → ℂ) (old new : List ℕ)
    (R : List ℕ → ℂ) : List ℕ → ℂ := fun l =>
  if a₁ ∈ new then Φ (old.map (assign (fun _ => 0) new l)) (assign (fun _ => 0) new l a₁)
  else if a₂ ∈ new then R (old.map (assign (fun _ => 0) new l)) * vac M (assign (fun _ => 0) new l a₂)
  else R (old.map (assign (fun _ => 0) new l))

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (t : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (r : D) (M : Letter)
  (a₁ a₂ : ℕ) (Φ : List ℕ → ℕ → ℂ) (vac : Letter → ℕ → ℂ)

/-- **The vacuum of the disk leaves it across the stem of `r`, read by names**: the records, white corners and legs
of `vacExit`, every region map read by the names of its legs (`vacMapN`). -/
def vacExitN : OState D :=
  { t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂ with
    whites := t.whites.map fun w => ⟨w.ds, vacMapN M a₁ a₂ Φ vac (itemLegs (t.deco.reading w.ds))
      (itemLegs ((t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading w.ds)) w.R⟩
    outerMap := vacMapN M a₁ a₂ Φ vac (itemLegs t.frame.outerReading)
      (itemLegs (t.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading) t.outerMap }

end OState

/-! ## Assignments -/

/-- The names read back their indices, at every name of the list. -/
theorem assign_map_of_mem (base : ℕ → ℕ) (f : ℕ → ℕ) :
    ∀ (C : List ℕ) {n : ℕ}, n ∈ C → assign base C (C.map f) n = f n
  | [], _, h => absurd h List.not_mem_nil
  | c :: C, n, h => by
      simp only [List.map_cons, assign]
      by_cases hn : n ∈ C
      · exact assign_map_of_mem _ f C hn
      · rw [assign_of_not_mem _ C _ hn]
        have : n = c := (List.mem_cons.mp h).resolve_right hn
        subst this
        exact Function.update_self _ _ _

/-- **Reading back an assignment on a list with the same names off `x`** agrees with it off `x`. -/
theorem assign_map_assign_off {C C' : List ℕ} {x : ℕ} (hC : ∀ n, n ≠ x → (n ∈ C' ↔ n ∈ C)) (l : List ℕ) :
    ∀ n, n ≠ x → assign (fun _ => 0) C (C.map (assign (fun _ => 0) C' l)) n = assign (fun _ => 0) C' l n := by
  intro n hn
  by_cases h : n ∈ C
  · exact assign_map_of_mem _ _ C h
  · rw [assign_of_not_mem _ C _ h, assign_of_not_mem _ C' _ fun h' => h ((hC n hn).mp h')]

/-- Reading back an assignment on a list with the same names agrees with it. -/
theorem assign_map_assign_same {C C' : List ℕ} (hC : ∀ n, n ∈ C' ↔ n ∈ C) (l : List ℕ) :
    assign (fun _ => 0) C (C.map (assign (fun _ => 0) C' l)) = assign (fun _ => 0) C' l := by
  funext n
  by_cases h : n ∈ C
  · exact assign_map_of_mem _ _ C h
  · rw [assign_of_not_mem _ C _ h, assign_of_not_mem _ C' _ fun h' => h ((hC n).mp h')]

/-! ## The capping by names across the step -/

theorem readers_legs_sub (G : List CTree) (N : List ℕ) :
    ∀ n ∈ (readers G N).flatMap CTree.legs, n ∈ G.flatMap CTree.legs := fun n hn => by
  obtain ⟨g, hg, hn⟩ := List.mem_flatMap.mp hn
  exact List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hn⟩

/-- **The ghosts reading two lists of names agree** when the lists have the same names off a name `x` that is no
ghost leg. -/
theorem readers_congr_off (G : List CTree) {N N' : List ℕ} {x : ℕ} (hx : x ∉ G.flatMap CTree.legs)
    (hN : ∀ n, n ≠ x → (n ∈ N' ↔ n ∈ N)) : readers G N' = readers G N := by
  unfold readers
  refine List.filter_congr fun g hg => ?_
  simp only [List.any_eq, decide_eq_decide]
  refine exists_congr fun n => and_congr_right fun hn => ?_
  have hnx : n ≠ x := fun e => hx (e ▸ List.mem_flatMap.mpr ⟨g, hg, hn⟩)
  simp only [decide_eq_true_eq]
  exact hN n hnx

theorem ghostCapV_congr_readers (ldim : ℕ → ℕ) (G : List CTree) {N N' : List ℕ} (h : readers G N' = readers G N)
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) : ghostCapV ldim G N' F ℓ = ghostCapV ldim G N F ℓ := by
  unfold ghostCapV
  rw [h]

/-- The capping sums over the legs of the readers only: integrands agreeing at every assignment equal to `ℓ` off
those legs have the same capping. -/
theorem ghostCapV_congr_visit (ldim : ℕ → ℕ) (G : List CTree) (N : List ℕ) {F F' : (ℕ → ℕ) → ℂ} (ℓ : ℕ → ℕ)
    (h : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ (readers G N).flatMap CTree.legs → ℓ' n = ℓ n) → F ℓ' = F' ℓ') :
    ghostCapV ldim G N F ℓ = ghostCapV ldim G N F' ℓ := by
  unfold ghostCapV
  exact sumVars_congr_on _ _ _ _ _ fun ℓ' hv => by rw [h ℓ' hv.2]

/-- **The capping does not read a name that is no ghost leg and not read by the map.** -/
theorem ghostCapV_off (ldim : ℕ → ℕ) (G : List CTree) (N : List ℕ) {F : (ℕ → ℕ) → ℂ} {x : ℕ}
    (hx : x ∉ G.flatMap CTree.legs) (hF : ∀ (ℓ : ℕ → ℕ) (v : ℕ), F (Function.update ℓ x v) = F ℓ)
    {ℓ ℓ' : ℕ → ℕ} (h : ∀ n, n ≠ x → ℓ' n = ℓ n) : ghostCapV ldim G N F ℓ' = ghostCapV ldim G N F ℓ := by
  have e : ℓ' = Function.update ℓ x (ℓ' x) := by
    funext n
    by_cases hn : n = x
    · subst hn; rw [Function.update_self]
    · rw [Function.update_of_ne hn, h n hn]
  have hxr : x ∉ (readers G N).flatMap CTree.legs := fun hm => hx (readers_legs_sub G N x hm)
  rw [e]
  unfold ghostCapV
  rw [sumVars_update_comm _ _ _ _ hxr]
  refine sumVars_congr _ _ _ _ _ fun ℓ₁ => ?_
  rw [hF, cupProd_congr _ fun n hn => ?_]
  refine Function.update_of_ne ?_ _ _
  rintro rfl
  exact hxr hn

/-- A map read on names other than `x` does not read `x`. -/
theorem map_update_off (R : List ℕ → ℂ) {N : List ℕ} {x : ℕ} (hx : x ∉ N) (ℓ : ℕ → ℕ) (v : ℕ) :
    R (N.map (Function.update ℓ x v)) = R (N.map ℓ) := by
  congr 1
  refine List.map_congr_left fun n hn => Function.update_of_ne ?_ _ _
  rintro rfl
  exact hx hn

section Faces

variable (ldim : ℕ → ℕ) (G : List CTree) (M : Letter) (a₁ a₂ : ℕ) (vac : Letter → ℕ → ℂ)

/-- **The disk across the step**: capping the disk after the step at the ghosts is the step by names on the capped
disk, the new leg `a₁` no ghost leg. -/
theorem ghostCapV_vac_disk {N N' C C' : List ℕ} (Φd : List ℕ → ℕ → ℂ) (R : List ℕ → ℂ) {F : (ℕ → ℕ) → ℂ}
    (hG : a₁ ∉ G.flatMap CTree.legs) (hN : ∀ n, n ≠ a₁ → (n ∈ N' ↔ n ∈ N)) (hNa : a₁ ∉ N)
    (hF : ∀ ℓ, F ℓ = Φd (N.map ℓ) (ℓ a₁)) (hC : ∀ n, n ≠ a₁ → (n ∈ C' ↔ n ∈ C)) (hCa : a₁ ∈ C') (l : List ℕ) :
    ghostCapV ldim G N' F (assign (fun _ => 0) C' l) =
      vacMapN M a₁ a₂ (fun L a => ghostCapMap ldim G N C (fun L' => Φd L' a) L) vac C C' R l := by
  set ℓ := assign (fun _ => 0) C' l
  unfold vacMapN
  rw [if_pos hCa]
  show _ = ghostCapV ldim G N (fun ℓ' => Φd (N.map ℓ') (ℓ a₁)) (assign (fun _ => 0) C (C.map ℓ))
  rw [ghostCapV_off ldim G N hG (fun ℓ' v => map_update_off (fun L => Φd L (ℓ a₁)) hNa ℓ' v)
      (assign_map_assign_off hC l), ghostCapV_congr_readers ldim G (readers_congr_off G hG hN)]
  refine ghostCapV_congr_visit ldim G N ℓ fun ℓ' hv => ?_
  rw [hF, hv a₁ fun hm => hG (readers_legs_sub G N a₁ hm)]

/-- **The region beyond the stem across the step**: capping it after the step at the ghosts is the step by names on
the capped map, the new leg `a₂` no ghost leg. -/
theorem ghostCapV_vac_beyond {N N' C C' : List ℕ} (Φ : List ℕ → ℕ → ℂ) (Rold : List ℕ → ℂ) {F : (ℕ → ℕ) → ℂ}
    (hG : a₂ ∉ G.flatMap CTree.legs) (hN : ∀ n, n ≠ a₂ → (n ∈ N' ↔ n ∈ N)) (hNa : a₂ ∉ N)
    (hF : ∀ ℓ, F ℓ = Rold (N.map ℓ) * vac M (ℓ a₂)) (hC : ∀ n, n ≠ a₂ → (n ∈ C' ↔ n ∈ C)) (hC₁ : a₁ ∉ C')
    (hCa : a₂ ∈ C') (l : List ℕ) :
    ghostCapV ldim G N' F (assign (fun _ => 0) C' l) =
      vacMapN M a₁ a₂ Φ vac C C' (ghostCapMap ldim G N C Rold) l := by
  set ℓ := assign (fun _ => 0) C' l
  unfold vacMapN
  rw [if_neg hC₁, if_pos hCa]
  show _ = ghostCapV ldim G N (fun ℓ' => Rold (N.map ℓ')) (assign (fun _ => 0) C (C.map ℓ)) * vac M (ℓ a₂)
  rw [ghostCapV_off ldim G N hG (fun ℓ' v => map_update_off Rold hNa ℓ' v) (assign_map_assign_off hC l),
    ghostCapV_congr_readers ldim G (readers_congr_off G hG hN),
    ghostCapV_congr_visit ldim G N (F' := fun ℓ' => Rold (N.map ℓ') * vac M (ℓ a₂)) ℓ fun ℓ' hv => by
      rw [hF, hv a₂ fun hm => hG (readers_legs_sub G N a₂ hm)]]
  unfold ghostCapV
  rw [← sumVars_mul_right]
  exact sumVars_congr _ _ _ _ _ fun ℓ' => by ring

/-- **A region away from the step**: capping it after the step at the ghosts is the step by names on the capped
map. -/
theorem ghostCapV_vac_same {N N' C C' : List ℕ} (Φ : List ℕ → ℕ → ℂ) (Rold : List ℕ → ℂ) {F : (ℕ → ℕ) → ℂ}
    (hN : ∀ n, n ∈ N' ↔ n ∈ N) (hF : ∀ ℓ, F ℓ = Rold (N.map ℓ)) (hC : ∀ n, n ∈ C' ↔ n ∈ C) (hC₁ : a₁ ∉ C')
    (hC₂ : a₂ ∉ C') (l : List ℕ) :
    ghostCapV ldim G N' F (assign (fun _ => 0) C' l) =
      vacMapN M a₁ a₂ Φ vac C C' (ghostCapMap ldim G N C Rold) l := by
  unfold vacMapN
  rw [if_neg hC₁, if_neg hC₂]
  show _ = ghostCapV ldim G N (fun ℓ' => Rold (N.map ℓ'))
    (assign (fun _ => 0) C (C.map (assign (fun _ => 0) C' l)))
  rw [assign_map_assign_same hC l, ghostCapV_congr_names ldim G hN, ghostCapV_congr_F ldim G N hF]

end Faces

/-! ## The step by positions, read by names -/

theorem idxOf_append_cons {a : ℕ} (B : List ℕ) : ∀ (A : List ℕ), a ∉ A → (A ++ a :: B).idxOf a = A.length
  | [], _ => by simp
  | b :: A, h => by
      have hb : b ≠ a := by
        rintro rfl
        exact h List.mem_cons_self
      rw [List.cons_append, List.idxOf_cons_ne _ hb, idxOf_append_cons B A (fun hm => h (List.mem_cons_of_mem _ hm)),
        List.length_cons]

section Positions

variable (M : Letter) (a₁ a₂ : ℕ) (Φd : List ℕ → ℕ → ℂ) (vac : Letter → ℕ → ℂ) (R : List ℕ → ℂ)

/-- **The disk after the step, read by names.** -/
theorem vacMap_disk_names {A B : List ℕ} (hA : a₁ ∉ A) (ℓ : ℕ → ℕ) :
    OState.vacMap M a₁ a₂ Φd vac (A ++ a₁ :: B) R ((A ++ a₁ :: B).map ℓ) = Φd ((A ++ B).map ℓ) (ℓ a₁) := by
  unfold OState.vacMap
  rw [if_pos (by simp), idxOf_append_cons B A hA, List.map_append, List.map_cons,
    show A.length = (A.map ℓ).length by simp, insertLeg_apply, List.map_append]

/-- **The region beyond the stem after the step, read by names.** -/
theorem vacMap_beyond_names {A B : List ℕ} (h₁ : a₁ ∉ A ++ a₂ :: B) (hA : a₂ ∉ A) (ℓ : ℕ → ℕ) :
    OState.vacMap M a₁ a₂ Φd vac (A ++ a₂ :: B) R ((A ++ a₂ :: B).map ℓ) =
      R ((A ++ B).map ℓ) * vac M (ℓ a₂) := by
  unfold OState.vacMap
  rw [if_neg h₁, if_pos (by simp), idxOf_append_cons B A hA]
  have e : (A ++ a₂ :: B).map ℓ = A.map ℓ ++ [ℓ a₂] ++ B.map ℓ := by simp
  rw [e, show A.length = (A.map ℓ).length by simp,
    PlaneMaps.insertF_apply (n := (A.map ℓ).length) (m := 1) R (vacState vac M) (A.map ℓ) [ℓ a₂] (B.map ℓ)
      rfl rfl, List.map_append]
  rfl

/-- **A region away from the step keeps its map.** -/
theorem vacMap_same {N : List ℕ} (h₁ : a₁ ∉ N) (h₂ : a₂ ∉ N) : OState.vacMap M a₁ a₂ Φd vac N R = R := by
  unfold OState.vacMap
  rw [if_neg h₁, if_neg h₂]

end Positions

end SymPlGH.Decision.Even.Open

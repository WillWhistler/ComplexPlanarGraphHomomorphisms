module

public import SymPlGH.Paper.Section14RecordMoveClearVertexHubFacts

/-!
# Capping by names with some ghosts first and with renamed names (proof of Theorem 14.10, `Clearing`)

Capping at ghosts some of which read every name they have (`ghostCapV_split`): first the sum over the sides of those
ghosts, then the capping at the others. A capping under a renaming that fixes the legs of the ghosts and is onto them
only from themselves is the capping of the renamed names (`ghostCapV_rename`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem CTree.cupInd_of_legless {g : CTree} (h : g.legs = []) (ℓ : ℕ → ℕ) : g.cupInd ℓ = 1 := by
  have h₁ : g.ghostFirst = [] := List.eq_nil_iff_forall_not_mem.mpr fun n hn => by
    have := g.ghostFirst_sub n hn; rw [h] at this; exact List.not_mem_nil this
  have h₂ : g.ghostSecond = [] := List.eq_nil_iff_forall_not_mem.mpr fun n hn => by
    have := g.ghostSecond_sub n hn; rw [h] at this; exact List.not_mem_nil this
  simp [CTree.cupInd, h₁, h₂]

theorem readers_all {G : List CTree} {N : List ℕ} (h : ∀ g ∈ G, g.legs ≠ [] → ∃ n ∈ g.legs, n ∈ N) :
    (readers G N).flatMap CTree.legs = G.flatMap CTree.legs ∧
      ∀ ℓ, ((readers G N).map fun g => g.cupInd ℓ).prod = (G.map fun g => g.cupInd ℓ).prod := by
  induction G with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons g G ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    by_cases hl : g.legs = []
    · have hr : readers (g :: G) N = readers G N := by
        simp [readers, hl]
      refine ⟨by rw [hr, ih₁]; simp [hl], fun ℓ => by rw [hr, ih₂ ℓ]; simp [CTree.cupInd_of_legless hl ℓ]⟩
    · obtain ⟨n, hn, hnN⟩ := h g List.mem_cons_self hl
      have hr : readers (g :: G) N = g :: readers G N := by
        simp only [readers, List.filter_cons]
        rw [if_pos (by simp only [List.any_eq_true, decide_eq_true_eq]; exact ⟨n, hn, hnN⟩)]
      refine ⟨by rw [hr, List.flatMap_cons, ih₁, List.flatMap_cons], fun ℓ => ?_⟩
      rw [hr, List.map_cons, List.prod_cons, ih₂ ℓ, List.map_cons, List.prod_cons]

theorem readers_append (A B : List CTree) (N : List ℕ) : readers (A ++ B) N = readers A N ++ readers B N := by
  simp [readers, List.filter_append]

/-- **Capping with some ghosts first**: ghosts `Mg` that read every name they have are summed first. -/
theorem ghostCapV_split (ldim : ℕ → ℕ) (A Mg B : List CTree) (N : List ℕ) (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hM : ∀ g ∈ Mg, g.legs ≠ [] → ∃ n ∈ g.legs, n ∈ N) (hnd : ((A ++ (Mg ++ B)).flatMap CTree.legs).Nodup) :
    ghostCapV ldim (A ++ (Mg ++ B)) N F ℓ = ghostCapV ldim (A ++ B) N (fun ℓ₁ =>
      sumVars ldim (Mg.flatMap CTree.legs) (fun ℓ₂ => (Mg.map fun g => g.cupInd ℓ₂).prod * F ℓ₂) ℓ₁) ℓ := by
  obtain ⟨hM₁, hM₂⟩ := readers_all hM
  unfold ghostCapV
  rw [readers_append, readers_append, readers_append]
  set rA := readers A N with hrA
  set rB := readers B N with hrB
  set rM := readers Mg N with hrM
  have hsA : (rA.flatMap CTree.legs).Sublist (A.flatMap CTree.legs) := List.filter_sublist.flatMap _
  have hsB : (rB.flatMap CTree.legs).Sublist (B.flatMap CTree.legs) := List.filter_sublist.flatMap _
  have hnd' : ((rA ++ (rM ++ rB)).flatMap CTree.legs).Nodup := by
    refine List.Sublist.nodup ?_ hnd
    simp only [List.flatMap_append]
    exact hsA.append (((List.filter_sublist).flatMap _).append hsB)
  have hperm : ((rA ++ (rM ++ rB)).flatMap CTree.legs).Perm ((rA ++ rB).flatMap CTree.legs ++ rM.flatMap CTree.legs) := by
    simp only [List.flatMap_append]
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  rw [sumVars_perm ldim hperm hnd', sumVars_append]
  refine sumVars_congr_on _ _ _ _ _ fun ℓ₁ hv => ?_
  rw [hM₁]
  have hdis : ∀ n ∈ Mg.flatMap CTree.legs, n ∉ (rA ++ rB).flatMap CTree.legs := by
    intro n hn hn'
    have hnd₂ := hnd
    simp only [List.flatMap_append] at hnd₂ hn'
    rcases List.mem_append.mp hn' with h | h
    · exact (List.nodup_append.mp hnd₂).2.2 n (hsA.subset h) n (List.mem_append_left _ hn) rfl
    · exact (List.nodup_append.mp (List.nodup_append.mp hnd₂).2.1).2.2 n hn n (hsB.subset h) rfl
  have hc : ∀ ℓ₂, Visits ldim (Mg.flatMap CTree.legs) ℓ₁ ℓ₂ →
      ((rA ++ (rM ++ rB)).map fun g => g.cupInd ℓ₂).prod * F ℓ₂ =
        ((rA ++ rB).map fun g => g.cupInd ℓ₁).prod * ((Mg.map fun g => g.cupInd ℓ₂).prod * F ℓ₂) := by
    intro ℓ₂ hv₂
    have he : ((rA ++ rB).map fun g => g.cupInd ℓ₂).prod = ((rA ++ rB).map fun g => g.cupInd ℓ₁).prod :=
      cupProd_congr _ fun n hn => (hv₂.2 n fun h => hdis n h hn)
    simp only [List.map_append, List.prod_append] at he ⊢
    rw [hM₂ ℓ₂]
    rw [show (rA.map fun g => g.cupInd ℓ₂).prod * ((Mg.map fun g => g.cupInd ℓ₂).prod *
      (rB.map fun g => g.cupInd ℓ₂).prod) * F ℓ₂ =
      ((rA.map fun g => g.cupInd ℓ₂).prod * (rB.map fun g => g.cupInd ℓ₂).prod) *
        ((Mg.map fun g => g.cupInd ℓ₂).prod * F ℓ₂) by ring, he]
  rw [sumVars_congr_on _ _ _ _ _ hc, sumVars_mul_left]

/-- A sum under a renaming that sends no other name onto the summed names. -/
theorem sumVars_comp (rng : ℕ → ℕ) (σ : ℕ → ℕ) (Φ : (ℕ → ℕ) → ℂ) :
    ∀ (ns : List ℕ) (b : ℕ → ℕ), (∀ n ∈ ns, ∀ m, σ m = n ↔ m = n) →
      sumVars rng ns (fun ℓ' => Φ (ℓ' ∘ σ)) b = sumVars rng ns Φ (b ∘ σ)
  | [], b, _ => rfl
  | n :: ns, b, h => by
    simp only [sumVars]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sumVars_comp rng σ Φ ns _ fun n' hn' => h n' (List.mem_cons_of_mem _ hn')]
    congr 1
    funext m
    simp only [Function.comp, Function.update]
    have hm := h n List.mem_cons_self m
    by_cases e : m = n
    · subst e
      have : σ m = m := hm.mpr rfl
      simp [this]
    · have : σ m ≠ n := fun h' => e (hm.mp h')
      simp [this, e]

/-- **Capping under a renaming** that fixes the legs of the ghosts and sends no other name onto them. -/
theorem ghostCapV_rename (ldim : ℕ → ℕ) (G : List CTree) (N : List ℕ) (R : List ℕ → ℂ) (σ : ℕ → ℕ)
    (hσ : ∀ n ∈ G.flatMap CTree.legs, ∀ m, σ m = n ↔ m = n) (b : ℕ → ℕ) :
    ghostCapV ldim G (N.map σ) (fun ℓ' => R ((N.map σ).map ℓ')) b =
      ghostCapV ldim G N (fun ℓ' => R (N.map ℓ')) (b ∘ σ) := by
  have hfix : ∀ n ∈ G.flatMap CTree.legs, σ n = n := fun n hn => (hσ n hn n).mpr rfl
  have hr : readers G (N.map σ) = readers G N := by
    unfold readers
    refine List.filter_congr fun g hg => ?_
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨n, hn, m, hm, e⟩
      have := (hσ n (List.mem_flatMap.mpr ⟨g, hg, hn⟩) m).mp e
      subst this
      exact ⟨m, hn, hm⟩
    · rintro ⟨n, hn, hnN⟩
      exact ⟨n, hn, n, hnN, hfix n (List.mem_flatMap.mpr ⟨g, hg, hn⟩)⟩
  have hrl : ∀ n ∈ (readers G N).flatMap CTree.legs, ∀ m, σ m = n ↔ m = n := fun n hn =>
    hσ n ((List.filter_sublist.flatMap _).subset hn)
  unfold ghostCapV
  rw [hr, ← sumVars_comp ldim σ _ _ b hrl]
  refine sumVars_congr _ _ _ _ _ fun ℓ' => ?_
  simp only [List.map_map]
  congr 1
  refine cupProd_congr _ fun n hn => ?_
  simp only [Function.comp]
  rw [hfix n ((List.filter_sublist.flatMap _).subset hn)]

/-- Capping with integrands that agree at every visited assignment. -/
theorem ghostCapV_congr_visits (ldim : ℕ → ℕ) (G : List CTree) (N : List ℕ) {F F' : (ℕ → ℕ) → ℂ} (b : ℕ → ℕ)
    (h : ∀ ℓ', (∀ n, n ∉ (readers G N).flatMap CTree.legs → ℓ' n = b n) → F ℓ' = F' ℓ') :
    ghostCapV ldim G N F b = ghostCapV ldim G N F' b := by
  unfold ghostCapV
  refine sumVars_congr_on _ _ _ _ _ fun ℓ' hv => ?_
  rw [h ℓ' hv.2]

/-- Capping at ghosts without legs is no capping. -/
theorem ghostCapV_legless (ldim : ℕ → ℕ) (A E B : List CTree) (hE : ∀ g ∈ E, g.legs = []) (N : List ℕ)
    (F : (ℕ → ℕ) → ℂ) (b : ℕ → ℕ) : ghostCapV ldim (A ++ (E ++ B)) N F b = ghostCapV ldim (A ++ B) N F b := by
  have hr : readers E N = [] := List.filter_eq_nil_iff.mpr fun g hg => by simp [hE g hg]
  unfold ghostCapV
  rw [readers_append, readers_append, readers_append, hr, List.nil_append]

/-- Capping read at two bases that agree off names neither summed nor read. -/
theorem ghostCapV_congr_base (ldim : ℕ → ℕ) (G : List CTree) (N : List ℕ) (R : List ℕ → ℂ) (W : List ℕ)
    (hW : ∀ n ∈ W, n ∉ N ∧ n ∉ G.flatMap CTree.legs) {b b' : ℕ → ℕ} (hb : ∀ n, n ∉ W → b n = b' n) :
    ghostCapV ldim G N (fun ℓ' => R (N.map ℓ')) b = ghostCapV ldim G N (fun ℓ' => R (N.map ℓ')) b' := by
  unfold ghostCapV
  refine sumVars_base_congr ldim W _ (fun ℓ₁ ℓ₂ h => ?_) _ b b' (fun n hn hnW =>
    (hW n hnW).2 ((List.filter_sublist.flatMap _).subset hn)) hb
  congr 1
  · refine cupProd_congr _ fun n hn => h n fun hnW => (hW n hnW).2 ((List.filter_sublist.flatMap _).subset hn)
  · exact congrArg R (List.map_congr_left fun n hn => h n fun hnW => (hW n hnW).1 hn)

end SymPlGH.Paper.Section14Record

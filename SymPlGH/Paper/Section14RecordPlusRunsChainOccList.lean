module

public import SymPlGH.Paper.Section14RecordPlusRunsChainPartition

/-!
# The list of the occurrences of a node in `D⁺` (Lemma 14.40, (R3))

`occList`: the occurrences of the node `Q` in an expression, leaf by leaf and port by port; it lists exactly the
occurrences (`mem_occList`), each once when `Q` has positive length (`occList_nodup`). For a flattened node `X` it is,
up to order, its direct roots followed by the blocks of its child slots inside the occurrences of its flattened parents
(`occList_perm`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Lists

theorem flatMap_append_perm_occ {α β : Type} (L : List α) (f g : α → List β) :
    (L.flatMap fun x => f x ++ g x).Perm (L.flatMap f ++ L.flatMap g) := by
  induction L with
  | nil => simp
  | cons x L ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      refine List.Perm.append_left _ ?_
      exact (List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc _ _ _)

theorem flatMap_swap_perm {α β γ : Type} (L₁ : List α) (L₂ : List β) (f : α → β → List γ) :
    (L₁.flatMap fun a => L₂.flatMap fun b => f a b).Perm (L₂.flatMap fun b => L₁.flatMap fun a => f a b) := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih =>
      simp only [List.flatMap_cons]
      exact (List.Perm.append_left _ ih).trans (flatMap_append_perm_occ L₂ _ _).symm

end Lists

section Occ

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The occurrences of the node `Q` in the expression `c`**, leaf by leaf and port by port. -/
def occList (c : CExpr S) (Q : ℕ) : List OccBlock :=
  (leavesFrom c 0).flatMap fun e => (leafPorts ws e.2).flatMap fun bp =>
    (portOccs ws Q bp.2).map fun kd => ⟨e.1, bp.1, kd.1, kd.2⟩

theorem mem_occList (c : CExpr S) (Q : ℕ) (B : OccBlock) : B ∈ occList ws c Q ↔ OccAt ws c Q B := by
  simp only [occList, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨e, he, bp, hbp, kd, hkd, rfl⟩
    exact ⟨e, he, rfl, bp, hbp, rfl, hkd⟩
  · rintro ⟨e, he, h1, bp, hbp, h2, hkd⟩
    exact ⟨e, he, bp, hbp, (B.off, B.rev), hkd, by cases B; simp_all⟩

theorem occList_leaves_nodup : ∀ (c : CExpr S) (o : ℕ), ((leavesFrom c o).map Prod.fst).Nodup := by
  have key : ∀ (c : CExpr S) (o : ℕ), (leavesFrom c o).map Prod.fst = List.range' o (leafCount c) := by
    intro c
    induction c <;> intro o <;> simp_all [leavesFrom, leafCount]
  intro c o
  rw [key]; exact List.nodup_range'

theorem portOccs_nodup (Q : ℕ) (hL : 0 < (ws.word Q).length) (p : ℕ × Bool) : (portOccs ws Q p).Nodup := by
  unfold portOccs
  refine List.Nodup.map_on ?_ (subOcc_nodup Q hL _ _)
  intro k hk k' hk' he
  have h1 := subOcc_inside Q _ _ k hk
  have h2 := subOcc_inside Q _ _ k' hk'
  obtain ⟨k1, k2⟩ := k
  obtain ⟨k1', k2'⟩ := k'
  simp only at h1 h2
  by_cases hp : p.2 <;> simp only [hp, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at he
  · obtain ⟨e1, e2⟩ := he
    have : k1 = k1' := by omega
    cases k2 <;> cases k2' <;> simp_all
  · exact Prod.ext he.1 he.2

theorem occList_nodup (c : CExpr S) (Q : ℕ) (hL : 0 < (ws.word Q).length) : (occList ws c Q).Nodup := by
  unfold occList
  refine List.nodup_flatMap.mpr ⟨fun e _ => ?_, ?_⟩
  · have hmap : ∀ bp : ℕ × (ℕ × Bool), ((portOccs ws Q bp.2).map fun kd => (⟨e.1, bp.1, kd.1, kd.2⟩ : OccBlock)).Nodup :=
      fun bp => (portOccs_nodup ws Q hL bp.2).map fun k k' h => by
        simp only [OccBlock.mk.injEq] at h; exact Prod.ext h.2.2.1 h.2.2.2
    cases e.2 with
    | identity w => simpa [leafPorts] using hmap (0, w)
    | cup w => simpa [leafPorts] using hmap (0, w)
    | cap w => simpa [leafPorts] using hmap (0, w)
    | table l s t =>
        simp only [leafPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine List.nodup_append.mpr ⟨hmap (0, s), hmap ((portWordAt ws s).length, t), ?_⟩
        intro B hB B' hB' he
        subst he
        obtain ⟨kd, hkd, rfl⟩ := List.mem_map.mp hB
        obtain ⟨kd', hkd', he⟩ := List.mem_map.mp hB'
        simp only [OccBlock.mk.injEq] at he
        have := portOccs_inside (ws := ws) Q _ kd hkd
        rw [← length_portWordAt (ws := ws) s] at this
        omega
    | _ => simp [leafPorts]
  · have hp := List.pairwise_map.mp (occList_leaves_nodup c 0)
    refine hp.imp_of_mem fun {e e'} _ _ hne => ?_
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro B hB hB'
    obtain ⟨bp, -, kd, -, rfl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hB
    obtain ⟨bp', -, kd', -, he⟩ := by simpa only [List.mem_flatMap, List.mem_map] using hB'
    simp only [OccBlock.mk.injEq] at he
    exact hne he.1.symm

/-- The direct roots of `X` in the expression `c`, leaf by leaf and port by port. -/
def occRootList (c : CExpr S) (n0 X : ℕ) : List OccBlock :=
  (leavesFrom c 0).flatMap fun e => (leafPorts ws e.2).flatMap fun bp =>
    (rootOccs ws n0 X bp.2.1).map fun kd =>
      if bp.2.2 then ⟨e.1, bp.1, (ws.word bp.2.1).length - kd.1 - (ws.word X).length, !kd.2⟩ else ⟨e.1, bp.1, kd.1, kd.2⟩

/-- **The occurrences of a flattened node are its direct roots and the blocks of its child slots** inside the
occurrences of its flattened parents, up to order and with multiplicities. -/
theorem occList_perm (c : CExpr S) {n0 X : ℕ} (hX : X < n0) :
    (occList ws c X).Perm (occRootList ws c n0 X ++ (List.range n0).flatMap fun i => (childSlotsOf ws X i).flatMap fun db =>
      (occList ws c i).map (subBlock (ws.word i).length db.1 (ws.word X).length db.2)) := by
  unfold occList occRootList
  -- split each port into roots and slots
  have step1 : ∀ (e : ℕ × CExpr S) (bp : ℕ × (ℕ × Bool)),
      ((portOccs ws X bp.2).map fun kd => (⟨e.1, bp.1, kd.1, kd.2⟩ : OccBlock)).Perm
        (((rootOccs ws n0 X bp.2.1).map fun kd =>
          if bp.2.2 then (⟨e.1, bp.1, (ws.word bp.2.1).length - kd.1 - (ws.word X).length, !kd.2⟩ : OccBlock)
          else ⟨e.1, bp.1, kd.1, kd.2⟩) ++
        ((List.range n0).flatMap fun i => (childSlotsOf ws X i).flatMap fun db =>
          ((subOcc ws i (bp.2.1 + 1) bp.2.1).map fun kd =>
            (if bp.2.2 then ((ws.word bp.2.1).length - kd.1 - (ws.word i).length, !kd.2) else kd)).map
            fun kd => subBlock (ws.word i).length db.1 (ws.word X).length db.2 ⟨e.1, bp.1, kd.1, kd.2⟩)) := by
    intro e bp
    unfold portOccs
    rw [List.map_map]
    refine ((subOcc_perm ws hX bp.2.1).map _).trans ?_
    rw [List.map_append]
    refine List.Perm.append ?_ (List.Perm.of_eq ?_)
    · refine List.Perm.of_eq (List.map_congr_left fun kd _ => ?_)
      by_cases hp : bp.2.2 <;> simp [hp]
    · unfold slotOccs
      rw [List.map_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      rw [List.map_flatMap]
      refine List.flatMap_congr fun db hdb => ?_
      obtain ⟨-, hlen⟩ := slotAt_len ws (slotAt_of_mem_childSlotsOf ws hdb)
      simp only [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have hin := subOcc_inside i _ _ k hk
      obtain ⟨k1, k2⟩ := k
      obtain ⟨d, b⟩ := db
      simp only at hin hlen
      simp only [Function.comp, compOcc, subBlock, OccBlock.mk.injEq, true_and]
      by_cases hp : bp.2.2 <;> cases k2 <;> cases b <;> simp [hp] <;> omega
  refine (List.Perm.flatMap_left _ fun e _ => List.Perm.flatMap_left _ fun bp _ => step1 e bp).trans ?_
  refine (List.Perm.flatMap_left _ fun e _ => flatMap_append_perm_occ _ _ _).trans ?_
  refine (flatMap_append_perm_occ _ _ _).trans (List.Perm.append_left _ ?_)
  -- reorder the slot blocks
  refine (List.Perm.flatMap_left _ fun e _ => (flatMap_swap_perm _ _ _).trans
    (List.Perm.flatMap_left _ fun i _ => flatMap_swap_perm _ _ _)).trans ?_
  refine (flatMap_swap_perm _ _ _).trans (List.Perm.flatMap_left _ fun i _ => ?_)
  refine (flatMap_swap_perm _ _ _).trans (List.Perm.flatMap_left _ fun db _ => List.Perm.of_eq ?_)
  rw [List.map_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  rw [List.map_flatMap]
  refine List.flatMap_congr fun bp _ => ?_
  simp only [portOccs, List.map_map]
  rfl

end Occ

end SymPlGH.Paper.Section14Record

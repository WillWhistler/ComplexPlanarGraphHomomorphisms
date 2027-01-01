module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivWrap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered

/-!
# The sides of the crossings after the subdivision (Lemma 14.8)

The keys of the crossings of the re-rooted record are distinct (`M2RelabFacts.invs_keys_nodup`); the subdivision adds
the crossing `K₀` with its passage not inverse, so the far side of `K₀` reads its string and the near side its dual
(`m2Subdiv_sideDual_K0`), every other side reads as in the re-rooted record (`m2Subdiv_sideDual`), and the occurrences
of an old node at a side other than those of `K₀` are those of the re-rooted record (`m2Subdiv_sideOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem crossingInvs_keys (r : Record) :
    (Record.crossingInvs r).map Prod.fst = (r.trees.flatMap RTree.crossData).map Prod.fst := by
  unfold Record.crossingInvs; rw [flatMap_crossingsKI, List.map_map]; rfl

theorem crossingItems_keys (r : Record) :
    (Record.crossingItems r).map Prod.fst = (r.trees.flatMap RTree.crossData).map Prod.fst := by
  unfold Record.crossingItems; rw [flatMap_crossingsKN, List.map_map]; rfl

theorem mem_crossingInvs_key {r : Record} {κ : ℕ} {b : Bool} (h : (κ, b) ∈ Record.crossingInvs r) :
    ∃ p, (κ, p) ∈ Record.crossingItems r := by
  unfold Record.crossingInvs at h
  rw [flatMap_crossingsKI] at h
  obtain ⟨c, hc, e⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at e
  refine ⟨c.2.1, ?_⟩
  unfold Record.crossingItems
  rw [flatMap_crossingsKN]
  exact List.mem_map.mpr ⟨c, hc, by rw [← e.1]⟩

section Relab

variable {r : Record} {d : ℕ} (F : M2RelabFacts r d)
include F

/-- **The keys of the crossings after the re-rooting are distinct.** -/
theorem M2RelabFacts.invs_keys_nodup : ((r.m2Relab d).crossingInvs.map Prod.fst).Nodup := by
  rw [crossingInvs_keys]
  refine ((F.trees_cross.map Prod.fst).nodup_iff).mpr ?_
  rw [List.map_map]
  have hnd : ((r.trees.flatMap RTree.crossData).map Prod.fst).Nodup := (List.nodup_append.mp F.allKeys).1
  have hinj : ∀ x ∈ r.trees.flatMap RTree.crossData, ∀ y ∈ r.trees.flatMap RTree.crossData,
      (Prod.fst ∘ crossFlip r.keyBound (r.m2Path d)) x = (Prod.fst ∘ crossFlip r.keyBound (r.m2Path d)) y →
        x.1 = y.1 := by
    intro x hx y hy e
    have h1 := F.crossKeys x hx
    have h2 := F.crossKeys y hy
    simp only [Function.comp_def, crossFlip] at e
    split_ifs at e <;> (try simp only at e) <;> omega
  have key : ∀ (l : List (ℕ × ℕ × Bool)), (∀ x ∈ l, x ∈ r.trees.flatMap RTree.crossData) → (l.map Prod.fst).Nodup →
      (l.map (Prod.fst ∘ crossFlip r.keyBound (r.m2Path d))).Nodup := by
    intro l hl hn
    induction l with
    | nil => exact List.nodup_nil
    | cons a l ih =>
      simp only [List.map_cons, List.nodup_cons] at hn ⊢
      refine ⟨fun hm => ?_, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hn.2⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
      exact hn.1 (List.mem_map.mpr ⟨b, hb, (hinj b (hl b (List.mem_cons_of_mem _ hb)) a (hl a List.mem_cons_self) e)⟩)
  exact key _ (fun x hx => hx) hnd

end Relab

theorem lookup_eq_of_mem_iff {l l' : List (ℕ × Bool)} (hl : (l.map Prod.fst).Nodup) (hl' : (l'.map Prod.fst).Nodup)
    {κ : ℕ} (h : ∀ b, (κ, b) ∈ l ↔ (κ, b) ∈ l') : l.lookup κ = l'.lookup κ := by
  by_cases hex : ∃ b, (κ, b) ∈ l
  · obtain ⟨b, hb⟩ := hex
    rw [lookup_some_of hl hb, lookup_some_of hl' ((h b).mp hb)]
  · push Not at hex
    rw [lookup_none_of hex, lookup_none_of fun b hb => hex b ((h b).mpr hb)]

section Sub

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r v rs : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The crossings of the subdivision with their passages**: those of the re-rooted record and `K₀`, not inverse, with
distinct keys. -/
theorem M2Run.m2Subdiv_invs (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (h : M2SameShape r v) (hs : m2Subdiv v d = some rs)
    (hps : intervalPieces (v.m2Fz d) ≠ []) :
    (∀ κ b, (κ, b) ∈ Record.crossingInvs rs ↔ (κ = 2 * v.keyBound ∧ b = false) ∨ (κ, b) ∈ Record.crossingInvs (v.m2Relab d)) ∧
      ((Record.crossingInvs rs).map Prod.fst).Nodup ∧ ((v.m2Relab d).crossingInvs.map Prod.fst).Nodup := by
  have Fv : M2RelabFacts v d := h.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hp := R.m2Subdiv_view_crossingsKI hu hI h hs
  rw [if_neg hps] at hp
  have hnd := Fv.invs_keys_nodup
  refine ⟨fun κ b => ?_, ?_, hnd⟩
  · unfold Record.crossingInvs
    rw [hp.mem_iff]; simp
  · unfold Record.crossingInvs at hnd ⊢
    refine ((hp.map Prod.fst).nodup_iff).mpr ?_
    simp only [List.singleton_append, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hnd⟩
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hm
    obtain ⟨p, hp'⟩ := mem_crossingInvs_key (r := v.m2Relab d) (κ := c.1) (b := c.2) hc
    have := (Fv.cross_rel hp').2
    omega

/-- **The sides of `K₀` after the subdivision**: the far side reads the string, the near side its dual. -/
theorem M2Run.m2Subdiv_sideDual_K0 (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (h : M2SameShape r v) (hs : m2Subdiv v d = some rs)
    (hps : intervalPieces (v.m2Fz d) ≠ []) :
    Record.sideDual rs (2 * v.keyBound) 1 = false ∧ Record.sideDual rs (2 * v.keyBound) 0 = true := by
  obtain ⟨hmem, hnd, -⟩ := R.m2Subdiv_invs hu hI h hs hps
  have hl := lookup_some_of hnd ((hmem _ false).mpr (.inl ⟨rfl, rfl⟩))
  unfold Record.sideDual
  rw [hl]
  exact ⟨rfl, rfl⟩

/-- **Every other side reads as in the re-rooted record.** -/
theorem M2Run.m2Subdiv_sideDual (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (h : M2SameShape r v) (hs : m2Subdiv v d = some rs)
    (hps : intervalPieces (v.m2Fz d) ≠ []) {κ : ℕ} (hκ : κ ≠ 2 * v.keyBound) (c : ℕ) :
    Record.sideDual rs κ c = Record.sideDual (v.m2Relab d) κ c := by
  obtain ⟨hmem, hnd, hnd'⟩ := R.m2Subdiv_invs hu hI h hs hps
  have hl : (Record.crossingInvs rs).lookup κ = (Record.crossingInvs (v.m2Relab d)).lookup κ :=
    lookup_eq_of_mem_iff hnd hnd' fun b => by
      rw [hmem]
      constructor
      · rintro (⟨rfl, -⟩ | h)
        · exact absurd rfl hκ
        · exact h
      · exact .inr
  unfold Record.sideDual
  rw [hl]

/-- **The occurrences of an old node at a side other than those of `K₀` are those of the re-rooted record.** -/
theorem M2Run.m2Subdiv_sideOcc (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (h : M2SameShape r v) (hs : m2Subdiv v d = some rs)
    (hps : intervalPieces (v.m2Fz d) ≠ []) (hCat : Cat.FlatRename) (hIv : RunInvCore K v) {q : ℕ}
    (hq : q < v.program.length) {κ : ℕ} (hκ : κ ≠ 2 * v.keyBound) (c : ℕ) (kd : ℕ × Bool) :
    Record.SideOcc Cat rs q κ c kd ↔ Record.SideOcc Cat (v.m2Relab d) q κ c kd := by
  have Fv : M2RelabFacts v d := h.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hperm := R.m2Subdiv_view_crossings hu hI h hs
  rw [if_neg hps] at hperm
  have hcr : ∀ p, (κ, p) ∈ Record.crossingItems rs ↔ (κ, p) ∈ Record.crossingItems (v.m2Relab d) := by
    intro p
    unfold Record.crossingItems
    rw [hperm.mem_iff]
    simp [hκ]
  have hrd : ∀ p e, (κ, p, e) ∈ Record.readoutItems rs ↔ (κ, p, e) ∈ Record.readoutItems (v.m2Relab d) :=
    fun p e => (R.m2Subdiv_view_readouts hu hI h hs).mem_iff
  have hE := progExt_of_extends Cat hCat hIv.backward (m2Subdiv_extends hs)
  have hR := m2Subdiv_ren (Cat := Cat) hs hCat hIv.backward
  have haddr : ∀ x < v.program.length, Cat.flatAddr rs.program x = extRen Cat v rs (Cat.flatAddr v.program x) :=
    fun x hx => (PlusCatalogue.plusRen_flatAddr _ hE.flat x hx).symm
  have hsd := R.m2Subdiv_sideDual hu hI h hs hps hκ c
  have key : ∀ p', ((κ, p') ∈ Record.crossingItems (v.m2Relab d) ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems (v.m2Relab d)) →
      (kd ∈ portOccs (Cat.plusProgram rs.program) (Cat.flatAddr rs.program q)
        (Cat.flatAddr rs.program p', Record.sideDual rs κ c) ↔
      kd ∈ portOccs (Cat.plusProgram (v.m2Relab d).program) (Cat.flatAddr (v.m2Relab d).program q)
        (Cat.flatAddr (v.m2Relab d).program p', Record.sideDual (v.m2Relab d) κ c)) := by
    intro p' hp'
    have hpl : p' < v.program.length := by
      rcases hp' with hp' | ⟨e, hp'⟩
      · obtain ⟨⟨κ₀, h₀⟩, -⟩ := Fv.cross_rel hp'
        exact crossNode_lt_core hIv h₀
      · exact readNode_lt_core hIv (Fv.read_rel.mp hp')
    rw [haddr q hq, haddr p' hpl, hsd,
      show (extRen Cat v rs (Cat.flatAddr v.program p'), Record.sideDual (v.m2Relab d) κ c) =
        renamePort (extRen Cat v rs) (Cat.flatAddr v.program p', Record.sideDual (v.m2Relab d) κ c) from rfl,
      portOccs_progRename hR]
    rfl
  unfold Record.SideOcc
  constructor
  · rintro ⟨h1, p', hp', hm⟩
    have hp'' : (κ, p') ∈ Record.crossingItems (v.m2Relab d) ∨ ∃ e, (κ, p', e) ∈ Record.readoutItems (v.m2Relab d) := by
      rcases hp' with hp' | ⟨e, hp'⟩
      · exact .inl ((hcr p').mp hp')
      · exact .inr ⟨e, (hrd p' e).mp hp'⟩
    refine ⟨?_, p', hp'', (key p' hp'').mp hm⟩
    rcases h1 with ⟨p₁, hp₁, hc⟩ | ⟨p₁, e, hp₁, hc⟩
    · exact .inl ⟨p₁, (hcr p₁).mp hp₁, hc⟩
    · exact .inr ⟨p₁, e, (hrd p₁ e).mp hp₁, hc⟩
  · rintro ⟨h1, p', hp', hm⟩
    refine ⟨?_, p', ?_, (key p' hp').mpr hm⟩
    · rcases h1 with ⟨p₁, hp₁, hc⟩ | ⟨p₁, e, hp₁, hc⟩
      · exact .inl ⟨p₁, (hcr p₁).mpr hp₁, hc⟩
      · exact .inr ⟨p₁, e, (hrd p₁ e).mpr hp₁, hc⟩
    · rcases hp' with hp' | ⟨e, hp'⟩
      · exact .inl ((hcr p').mpr hp')
      · exact .inr ⟨e, (hrd p' e).mpr hp'⟩

end Sub

/-- **The subdivision is covered by the catalogue**: it has the program and the expressions of the contraction with
its cups. -/
theorem m2Subdiv_covered {v rs r₁ : Record} {d : ℕ} (hs : m2Subdiv v d = some rs) (hcore : m2Core v d = some r₁)
    (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : RunInvCore K v) (hcov : Record.Covered Cat K v) :
    Record.Covered Cat K rs := by
  have h := m2Core_covered hCat hK hI hcov hcore
  unfold Record.Covered at h ⊢
  rw [m2Subdiv_program_core hs hcore, m2Subdiv_exprs_core hs hcore]
  exact h

end SymPlGH.Paper.Section14Record

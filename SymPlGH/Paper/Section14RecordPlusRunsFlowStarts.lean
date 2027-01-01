module

public import SymPlGH.Paper.Section14RecordPlusRunsFlowSum

/-!
# Every auxiliary run of `D⁺` starts once (Lemma 14.40, (R1))

The orientation of the letters of the datum (`orientW`: `-1` at a letter read as its dual, `1` otherwise) and the
orientation of the colour letters alone (`colourOrientW`) change their signs at the dual letter. By the balance of
the expansion with markers (`flow_balance`), over the expansion with identities at the legs, which closes, the values
of the two ends of a run add up to `0` for both weights. The value of a marker for the orientation is `1` exactly when
the wire leaves its local tensor at the leg (`Record.legLeaving`); for the orientation of the colour letters it is that
value at a colour leg and `0` at an auxiliary leg. So of the two ends of a run one is left and one is entered, and
both legs are auxiliary or neither: a run with an auxiliary end has exactly one start (`Record.runsArcs_starts`), the
third clause of `Record.RunsArcs`, from its second.

The letters of the datum are told apart by the expansion (`P.X.letterOf` is injective on the listed letters), and the
transports of the catalogue keep the colour letters (`PlusCatalogue.TransColour`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open Classical

/-! ## The leaves -/

section LeavesGen

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n}

theorem leavesFrom_map_fst : ∀ (c : CExpr S) (o : ℕ), (leavesFrom c o).map Prod.fst = List.range' o (leafCount c) := by
  intro c
  induction c <;> intro o <;> simp_all [leavesFrom, leafCount]

theorem leavesFrom_nodup (c : CExpr S) (o : ℕ) : ((leavesFrom c o).map Prod.fst).Nodup := by
  rw [leavesFrom_map_fst]; exact List.nodup_range'

theorem leaf_unique {c : CExpr S} {o p : ℕ} {x y : CExpr S} (hx : (p, x) ∈ leavesFrom c o)
    (hy : (p, y) ∈ leavesFrom c o) : x = y := by
  have := List.inj_on_of_nodup_map (leavesFrom_nodup c o) hx hy rfl
  simp only [Prod.mk.injEq, true_and] at this
  exact this

end LeavesGen

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

theorem leavesFrom_readsAt (i j : ℕ) :
    ∀ (w : Word) (off o : ℕ), ∀ e ∈ leavesFrom (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o,
      e.2 = .identity (Cat.emptyAddr r.program, false) ∨ ∃ k, ∃ hk : k < w.length, e.2 = Cat.legTag r.program i j (off + k) w[k]
  | [], off, o, e, he => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at he
      subst he; left; rfl
  | a :: w, off, o, e, he => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append] at he
      rcases he with he | he
      · rw [legTag_eq] at he
        simp only [leavesFrom, List.mem_singleton] at he
        subst he
        exact Or.inr ⟨0, by simp, by simp [legTag_eq]⟩
      · rcases leavesFrom_readsAt i j w (off + 1) _ e he with h | ⟨k, hk, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨k + 1, by simpa using hk, ?_⟩
          rw [h]; simp [Nat.add_assoc, Nat.add_comm 1 k]

/-- **The leaves of the pieces**: a leaf without an end, a local tensor, or the marker of a leg of a local tensor of
the record, with its letter. -/
theorem blk_leaf : ∀ {c : CExpr P.R.signature}, Blk Cat r.program (recQ Cat K r) c → ∀ (o : ℕ),
    ∀ e ∈ leavesFrom c o, Cat.FlowLeaf r.program e.2 ∨ (∃ k, e.2 = .occ k) ∨
      ∃ i j off a u v, Record.legWords Cat K r i j = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧
        (u ++ v)[off]? = some a ∧ e.2 = Cat.legTag r.program i j off a := by
  intro c hB
  induction hB with
  | plain h =>
      rename_i c
      intro o e he
      have hl : IsLeaf c := by cases c <;> simp_all [PlusCatalogue.FlowLeaf, IsLeaf]
      rw [(leavesFrom_leaf hl o).1, List.mem_singleton] at he
      subst he
      exact Or.inl h
  | occ hQ hu hv =>
      rename_i i j k u v
      intro o e he
      simp only [PlusCatalogue.wrapOcc, leavesFrom, List.mem_append, List.mem_singleton] at he
      have hl : ∀ b ∈ u ++ v, b ∈ Cat.letters := by
        intro b hb; rcases List.mem_append.mp hb with hb | hb
        · exact hu b hb
        · exact hv b hb
      rcases he with he | he | he
      · rcases leavesFrom_readsAt i j u 0 o e he with h | ⟨k', hk, h⟩
        · exact Or.inl (by rw [h]; trivial)
        · refine Or.inr (Or.inr ⟨i, j, k', u[k'], u, v, hQ, hl, ?_, by simpa using h⟩)
          rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
      · subst he; exact Or.inr (Or.inl ⟨k, rfl⟩)
      · rcases leavesFrom_readsAt i j v u.length _ e he with h | ⟨k', hk, h⟩
        · exact Or.inl (by rw [h]; trivial)
        · refine Or.inr (Or.inr ⟨i, j, u.length + k', v[k'], u, v, hQ, hl, ?_, h⟩)
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
  | comp _ _ ihf ihg =>
      intro o e he
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · exact ihf o e he
      · exact ihg _ e he
  | tensor _ _ ihf ihg =>
      intro o e he
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · exact ihf o e he
      · exact ihg _ e he

/-! ## The ends of the expansion with markers -/

section Ends

variable (wt : Fin P.R.letters → ℤ)

theorem endEntries_blk {e : ℕ × CExpr P.R.signature}
    (h : Cat.FlowLeaf r.program e.2 ∨ (∃ k, e.2 = .occ k) ∨
      ∃ i j off a u v, Record.legWords Cat K r i j = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧
        (u ++ v)[off]? = some a ∧ e.2 = Cat.legTag r.program i j off a) :
    endEntries Cat K r wt e = [] ∨
      ∃ i j off a u v, Record.legWords Cat K r i j = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧
        (u ++ v)[off]? = some a ∧ e.2 = Cat.legTag r.program i j off a ∧
        endEntries Cat K r wt e = [((e.1, 0), markerVal Cat K r wt (legCode i j off))] := by
  obtain ⟨o, c⟩ := e
  rcases h with h | ⟨k, h⟩ | ⟨i, j, off, a, u, v, hQ, hl, ha, h⟩
  · left
    cases c <;> simp_all [PlusCatalogue.FlowLeaf, endEntries, PlusCatalogue.GoodTable]
  · left; simp only at h; subst h; rfl
  · right
    simp only at h
    subst h
    exact ⟨i, j, off, a, u, v, hQ, hl, ha, rfl, by simp [endEntries, legTag_eq]⟩

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K)
include htr hcov

theorem tagged_leaf {e : ℕ × CExpr P.R.signature} (he : e ∈ leavesFrom (Record.plusTagged Cat K r).2 0) :
    Cat.FlowLeaf r.program e.2 ∨ (∃ k, e.2 = .occ k) ∨
      ∃ i j off a u v, Record.legWords Cat K r i j = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧
        (u ++ v)[off]? = some a ∧ e.2 = Cat.legTag r.program i j off a :=
  blk_leaf (Record.plusTagged_blk htr r hcov) 0 e he

omit htr hcov in
theorem markers_of_leaf {c : CExpr P.R.signature} {o' i j off : ℕ} {a : Letter}
    (h : (o', Cat.legTag r.program i j off a) ∈ leavesFrom c 0) :
    (o', legCode i j off, (Cat.leafAddr r.program a, true)) ∈ markers c := by
  simp only [markers, List.mem_filterMap]
  exact ⟨_, h, by simp [legTag_eq]⟩

/-- **A marker of the expansion with markers is the marker of a leg of a local tensor of the record.** -/
theorem tagged_marker {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (Record.plusTagged Cat K r).2) :
    ∃ i j off a u v, Record.legWords Cat K r i j = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧
      (u ++ v)[off]? = some a ∧ (e.1, Cat.legTag r.program i j off a) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
      e.2.1 = legCode i j off := by
  simp only [markers, List.mem_filterMap] at he
  obtain ⟨e', he', hm⟩ := he
  rcases tagged_leaf htr hcov he' with h | ⟨k, h⟩ | ⟨i, j, off, a, u, v, hQ, hl, ha, h⟩
  · obtain ⟨o, c⟩ := e'
    simp only at h hm
    cases c <;> simp_all [PlusCatalogue.FlowLeaf, PlusCatalogue.GoodTable]
  · obtain ⟨o, c⟩ := e'
    simp only at h hm
    subst h
    simp at hm
  · obtain ⟨o, c⟩ := e'
    simp only at h hm
    subst h
    simp only [legTag_eq] at hm
    simp only [Bool.and_self, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm
    subst hm
    exact ⟨i, j, off, a, u, v, hQ, hl, ha, he', rfl⟩

theorem runEnd_iff {y : ℕ × ℕ} : Record.RunEnd Cat K r y ↔
    ∃ i j off a u v, Record.legWords Cat K r i j = some (u, v) ∧ (∀ b ∈ u ++ v, b ∈ Cat.letters) ∧
      (u ++ v)[off]? = some a ∧ (y.1, Cat.legTag r.program i j off a) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
      y.2 = 0 := by
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, j, off, a, u, v, hQ, hl, ha, hle, -⟩ := tagged_marker htr hcov he
    exact ⟨i, j, off, a, u, v, hQ, hl, ha, hle, rfl⟩
  · rintro ⟨i, j, off, a, u, v, -, -, -, hle, h2⟩
    exact ⟨_, markers_of_leaf hle, by ext <;> simp [h2]⟩

/-- **The marker at a letter names its leg.** -/
theorem marker_code {y : ℕ × ℕ} {i j off : ℕ} {a : Letter}
    (hle : (y.1, Cat.legTag r.program i j off a) ∈ leavesFrom (Record.plusTagged Cat K r).2 0)
    {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (Record.plusTagged Cat K r).2) (hy : y = (e.1, 0)) :
    legOfCode e.2.1 = (i, j, off) := by
  obtain ⟨i', j', off', a', -, -, -, -, -, hle', hcode⟩ := tagged_marker htr hcov he
  have hy1 : y.1 = e.1 := by rw [hy]
  rw [← hy1] at hle'
  have := leaf_unique hle hle'
  simp only [legTag_eq, CExpr.table.injEq] at this
  rw [hcode, ← this.1, legOfCode_legCode]

theorem runStart_iff {y : ℕ × ℕ} {i j off : ℕ} {a : Letter}
    (hle : (y.1, Cat.legTag r.program i j off a) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) (h2 : y.2 = 0) :
    Record.RunStart Cat K r y ↔ Record.runStarts Cat K r i j off = true := by
  constructor
  · rintro ⟨e, he, hy, hs⟩
    rw [marker_code htr hcov hle he hy] at hs
    exact hs
  · intro hs
    refine ⟨_, markers_of_leaf hle, by ext <;> simp [h2], ?_⟩
    simp only [legOfCode_legCode]
    exact hs

theorem auxEnd_leg {y : ℕ × ℕ} {i j off : ℕ} {a : Letter}
    (hle : (y.1, Cat.legTag r.program i j off a) ∈ leavesFrom (Record.plusTagged Cat K r).2 0)
    (h : Record.AuxEnd Cat K r y) : Record.legAux Cat K r i j off = true := by
  obtain ⟨e, he, hy, hs⟩ := h
  unfold Record.markerAux at hs
  rw [marker_code htr hcov hle he hy] at hs
  exact hs

theorem ends_tagged_mem {p : (ℕ × ℕ) × ℤ} (hp : p ∈ tagEnds Cat K r wt (Record.plusTagged Cat K r).2 0) :
    Record.RunEnd Cat K r p.1 := by
  simp only [tagEnds, List.mem_flatMap] at hp
  obtain ⟨e, he, hp⟩ := hp
  rcases endEntries_blk wt (tagged_leaf htr hcov he) with h | ⟨i, j, off, a, u, v, hQ, hl, ha, h2, h⟩
  · rw [h] at hp; simp at hp
  · rw [h, List.mem_singleton] at hp
    subst hp
    obtain ⟨o, c⟩ := e
    simp only at h2
    subst h2
    exact (runEnd_iff htr hcov).mpr ⟨i, j, off, a, u, v, hQ, hl, ha, he, rfl⟩

theorem ends_tagged_nodup : ((tagEnds Cat K r wt (Record.plusTagged Cat K r).2 0).map Prod.fst).Nodup := by
  simp only [tagEnds, List.map_flatMap]
  rw [List.nodup_flatMap]
  have hkeys : ∀ e ∈ leavesFrom (Record.plusTagged Cat K r).2 0, ∀ y ∈ (endEntries Cat K r wt e).map Prod.fst,
      y = (e.1, 0) := by
    intro e he y hy
    rcases endEntries_blk wt (tagged_leaf htr hcov he) with h | ⟨i, j, off, a, u, v, -, -, -, -, h⟩
    · rw [h] at hy; simp at hy
    · rw [h] at hy; simpa using hy
  refine ⟨fun e he => ?_, ?_⟩
  · rcases endEntries_blk wt (tagged_leaf htr hcov he) with h | ⟨i, j, off, a, u, v, -, -, -, -, h⟩
    · rw [h]; simp
    · rw [h]; simp
  · have hp := List.pairwise_map.mp (leavesFrom_nodup (Record.plusTagged Cat K r).2 0)
    refine hp.imp_of_mem (fun {e e'} he he' hne => ?_)
    intro y hy hy'
    rw [hkeys e he y hy] at hy'
    have := hkeys e' he' _ hy'
    simp only [Prod.mk.injEq, and_true] at this
    exact hne this

omit htr hcov in
theorem ends_of_leaf {y : ℕ × ℕ} {i j off : ℕ} {a : Letter}
    (hle : (y.1, Cat.legTag r.program i j off a) ∈ leavesFrom (Record.plusTagged Cat K r).2 0) (h2 : y.2 = 0) :
    (y, markerVal Cat K r wt (legCode i j off)) ∈ tagEnds Cat K r wt (Record.plusTagged Cat K r).2 0 := by
  simp only [tagEnds, List.mem_flatMap]
  refine ⟨_, hle, ?_⟩
  have : y = (y.1, 0) := by ext <;> simp [h2]
  rw [this]
  simp [endEntries, legTag_eq]

end Ends

/-! ## Two ends in a set -/

section Pair

variable {C : ℕ × ℕ → Prop}

theorem endSum_zero : ∀ {L : List ((ℕ × ℕ) × ℤ)}, (∀ p ∈ L, ¬ C p.1) → endSum C L = 0
  | [], _ => rfl
  | p :: L, h => by
      rw [endSum_cons, if_neg (h p (List.mem_cons_self ..)), endSum_zero (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      ring

theorem endSum_single : ∀ {L : List ((ℕ × ℕ) × ℤ)}, (L.map Prod.fst).Nodup → ∀ {b : ℕ × ℕ} {vb : ℤ},
    (b, vb) ∈ L → (∀ p ∈ L, C p.1 → p.1 = b) → C b → endSum C L = vb
  | [], _, _, _, hb, _, _ => by simp at hb
  | p :: L, hnd, b, vb, hb, hC, hCb => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rw [endSum_cons]
      by_cases hp : p.1 = b
      · have hpe : p = (b, vb) := by
          rcases List.mem_cons.mp hb with h | h
          · exact h.symm
          · exact absurd ⟨_, h, hp.symm⟩ hnd.1
        subst hpe
        rw [if_pos hCb, endSum_zero (fun q hq hCq => hnd.1 ⟨q, hq, hC q (List.mem_cons_of_mem _ hq) hCq⟩)]
        ring
      · have hb' : (b, vb) ∈ L := by
          rcases List.mem_cons.mp hb with h | h
          · exact absurd (by rw [← h]) hp
          · exact h
        rw [if_neg (fun h => hp (hC p (List.mem_cons_self ..) h)),
          endSum_single hnd.2 hb' (fun q hq => hC q (List.mem_cons_of_mem _ hq)) hCb]
        ring

theorem endSum_pair : ∀ {L : List ((ℕ × ℕ) × ℤ)}, (L.map Prod.fst).Nodup → ∀ {a b : ℕ × ℕ} {va vb : ℤ},
    a ≠ b → (a, va) ∈ L → (b, vb) ∈ L → (∀ p ∈ L, C p.1 → p.1 = a ∨ p.1 = b) → C a → C b → endSum C L = va + vb
  | [], _, _, _, _, _, _, ha, _, _, _, _ => by simp at ha
  | p :: L, hnd, a, b, va, vb, hab, ha, hb, hC, hCa, hCb => by
      have hnd' := hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rw [endSum_cons]
      by_cases hpa : p.1 = a
      · have hpe : p = (a, va) := by
          rcases List.mem_cons.mp ha with h | h
          · exact h.symm
          · exact absurd ⟨_, h, hpa.symm⟩ hnd.1
        subst hpe
        have hb' : (b, vb) ∈ L := by
          rcases List.mem_cons.mp hb with h | h
          · exact absurd (by simp at h; exact h.1.symm) hab
          · exact h
        rw [if_pos hCa, endSum_single hnd.2 hb' (fun q hq hCq => ?_) hCb]
        rcases hC q (List.mem_cons_of_mem _ hq) hCq with h | h
        · exact absurd ⟨q, hq, h⟩ hnd.1
        · exact h
      · by_cases hpb : p.1 = b
        · have hpe : p = (b, vb) := by
            rcases List.mem_cons.mp hb with h | h
            · exact h.symm
            · exact absurd ⟨_, h, hpb.symm⟩ hnd.1
          subst hpe
          have ha' : (a, va) ∈ L := by
            rcases List.mem_cons.mp ha with h | h
            · exact absurd (by simp at h; exact h.1) hab
            · exact h
          rw [if_pos hCb, endSum_single hnd.2 ha' (fun q hq hCq => ?_) hCa]
          · ring
          rcases hC q (List.mem_cons_of_mem _ hq) hCq with h | h
          · exact h
          · exact absurd ⟨q, hq, h⟩ hnd.1
        · have ha' : (a, va) ∈ L := by
            rcases List.mem_cons.mp ha with h | h
            · exact absurd (by rw [← h]) hpa
            · exact h
          have hb' : (b, vb) ∈ L := by
            rcases List.mem_cons.mp hb with h | h
            · exact absurd (by rw [← h]) hpb
            · exact h
          rw [if_neg (fun h => (hC p (List.mem_cons_self ..) h).elim hpa hpb),
            endSum_pair hnd.2 hab ha' hb' (fun q hq => hC q (List.mem_cons_of_mem _ hq)) hCa hCb]
          ring

end Pair


/-! ## The weights -/

section Weights

variable (Cat)

/-- **The letters of the datum are told apart by the expansion**: no two listed letters have one letter of the datum. -/
def PlusCatalogue.LettersApart : Prop :=
  ∀ a ∈ Cat.letters, ∀ b ∈ Cat.letters, P.X.letterOf a = P.X.letterOf b → a = b

/-- **The orientation of a letter of the datum**: `-1` at a listed letter read as its dual, `1` otherwise. -/
def orientW (ℓ : Fin P.R.letters) : ℤ :=
  if ∃ a ∈ Cat.letters, P.X.letterOf a = ℓ ∧ a.2 = true then -1 else 1

/-- **The colour letters of the datum**: `1` at a listed colour letter, `0` otherwise. -/
def colourW (ℓ : Fin P.R.letters) : ℤ :=
  if ∃ a ∈ Cat.letters, P.X.letterOf a = ℓ ∧ Cat.isColour a = true then 1 else 0

/-- **The orientation of the colour letters.** -/
def colourOrientW (ℓ : Fin P.R.letters) : ℤ := orientW Cat ℓ * colourW Cat ℓ

variable {Cat} (hinj : Cat.LettersApart)
include hinj

theorem orientW_letter {a : Letter} (ha : a ∈ Cat.letters) :
    orientW Cat (P.X.letterOf a) = if a.2 then -1 else 1 := by
  unfold orientW
  by_cases h : a.2 = true
  · rw [if_pos ⟨a, ha, rfl, h⟩, if_pos h]
  · rw [if_neg, if_neg h]
    rintro ⟨b, hb, hba, hb2⟩
    rw [hinj b hb a ha hba] at hb2
    exact h hb2

theorem colourW_letter {a : Letter} (ha : a ∈ Cat.letters) :
    colourW Cat (P.X.letterOf a) = if Cat.isColour a then 1 else 0 := by
  unfold colourW
  by_cases h : Cat.isColour a = true
  · rw [if_pos ⟨a, ha, rfl, h⟩, if_pos h]
  · rw [if_neg, if_neg h]
    rintro ⟨b, hb, hba, hb2⟩
    rw [hinj b hb a ha hba] at hb2
    exact h hb2

omit hinj in
theorem isColour_flip (a : Letter) : Cat.isColour (a.1, !a.2) = Cat.isColour a := rfl

theorem weightOK_orient : WeightOK Cat (orientW Cat) where
  dual a ha := by
    rw [orientW_letter hinj (Cat.letters_dual a ha), orientW_letter hinj ha]
    cases a.2 <;> simp
  same a ha b hb h2 _ := by
    rw [orientW_letter hinj ha, orientW_letter hinj hb, h2]

theorem weightOK_colourOrient : WeightOK Cat (colourOrientW Cat) where
  dual a ha := by
    simp only [colourOrientW]
    rw [orientW_letter hinj (Cat.letters_dual a ha), orientW_letter hinj ha,
      colourW_letter hinj (Cat.letters_dual a ha), colourW_letter hinj ha, isColour_flip]
    generalize Cat.isColour a = b
    cases a.2 <;> cases b <;> simp
  same a ha b hb h2 hc := by
    simp only [colourOrientW]
    rw [orientW_letter hinj ha, orientW_letter hinj hb, colourW_letter hinj ha, colourW_letter hinj hb, h2, hc]

variable {i j off : ℕ} {a : Letter} {u v : Word} (hQ : Record.legWords Cat K r i j = some (u, v))
  (hl : ∀ b ∈ u ++ v, b ∈ Cat.letters) (ha : (u ++ v)[off]? = some a)
include hQ hl ha

theorem markerVal_orient :
    markerVal Cat K r (orientW Cat) (legCode i j off) = if Record.legLeaving Cat K r i j off then 1 else -1 := by
  have hal : a ∈ Cat.letters := hl a (List.mem_of_getElem? ha)
  have hg : (u ++ v).getD off (0, false) = a := by rw [List.getD_eq_getElem?_getD, ha]; rfl
  rw [markerVal_legCode Cat K r _ hQ, hg, orientW_letter hinj hal]
  unfold Record.legLeaving
  rw [hQ]
  simp only [hg]
  split_ifs <;> simp_all

theorem markerVal_colourOrient :
    markerVal Cat K r (colourOrientW Cat) (legCode i j off) =
      (if Record.legLeaving Cat K r i j off then 1 else -1) * (if Record.legAux Cat K r i j off then 0 else 1) := by
  have hal : a ∈ Cat.letters := hl a (List.mem_of_getElem? ha)
  have hg : (u ++ v).getD off (0, false) = a := by rw [List.getD_eq_getElem?_getD, ha]; rfl
  have hval := markerVal_orient (K := K) (r := r) hinj hQ hl ha
  rw [markerVal_legCode Cat K r _ hQ, hg] at hval ⊢
  have haux : Record.legAux Cat K r i j off = !Cat.isColour a := by
    unfold Record.legAux Record.legLetter
    rw [hQ]
    simp [ha]
  have hsplit : (if off < u.length then -colourOrientW Cat (P.X.letterOf a) else colourOrientW Cat (P.X.letterOf a)) =
      (if off < u.length then -orientW Cat (P.X.letterOf a) else orientW Cat (P.X.letterOf a)) *
        colourW Cat (P.X.letterOf a) := by
    simp only [colourOrientW]; split_ifs <;> ring
  rw [hsplit, hval, colourW_letter hinj hal, haux]
  cases Cat.isColour a <;> simp

end Weights

/-! ## Every auxiliary run starts once -/

/-- **(R1), the starts** (Lemma 14.40): at a well-typed covered record whose content is a box on the empty string, when
the letters of the datum are told apart and the transports keep the colour letters, and every run of `D⁺` has exactly
two ends, a run with an auxiliary end has exactly one start: of its two legs, the one where the wire leaves its local
tensor. -/
theorem Record.runsArcs_starts (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (harcs : ∀ x, RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x →
      ∃ a b, a ≠ b ∧ Record.RunEnd Cat K r a ∧ Record.RunEnd Cat K r b ∧
        RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a ∧
        RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x b ∧
        ∀ c, Record.RunEnd Cat K r c → RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x c →
          c = a ∨ c = b) :
    ∀ x, RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x →
      (∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a) →
      ∃! a, Record.RunStart Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a := by
  have hB := Record.plusTagged_blk htr r hcov
  have hL : LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) (Record.plusTagged Cat K r).2
      (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 := plusWithG_legRel Cat K r
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program) (Cat.idLeg r.program i j o a)
      [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨E, ps, hE⟩ := Record.plusWithG_closes Cat K r (Cat.idLeg r.program) hleg hl hold hwt hcov hroot hwords
  have hT : CExpr.Typed P.X (Cat.plusProgram r.program) (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 [] [] :=
    ⟨E, ps, hE⟩
  intro x hx ⟨z, hz, hxz⟩
  obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := harcs x hx
  set C : ℕ × ℕ → Prop := fun y => RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y with hCdef
  have hC : ∀ x' y' φ, RunJoins (Cat.plusProgram r.program) (Record.plusTagged Cat K r).2 0 x' y' φ → (C x' ↔ C y') :=
    fun x' y' φ h => ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ ⟨φ, h⟩),
      fun h2 => Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, h⟩))⟩
  have hzero : ∀ wt, WeightOK Cat wt → endSum C (tagEnds Cat K r wt (Record.plusTagged Cat K r).2 0) = 0 := by
    intro wt hw
    obtain ⟨-, -, h⟩ := flow_balance (C := C) hw hl hB hL hT hC
    simp only [slotSum_nil_right, sub_self] at h
    exact h.symm
  obtain ⟨ia, ja, oa, aa, ua, va, hQa, hla', haa, hlea, ha2⟩ := (runEnd_iff htr hcov).mp ha
  obtain ⟨ib, jb, ob, ab, ub, vb, hQb, hlb', hab', hleb, hb2⟩ := (runEnd_iff htr hcov).mp hb
  have hpair : ∀ wt, WeightOK Cat wt →
      markerVal Cat K r wt (legCode ia ja oa) + markerVal Cat K r wt (legCode ib jb ob) = 0 := by
    intro wt hw
    rw [← hzero wt hw]
    refine (endSum_pair (ends_tagged_nodup wt htr hcov) hab (ends_of_leaf wt hlea ha2)
      (ends_of_leaf wt hleb hb2) (fun p hp hCp => honly _ (ends_tagged_mem wt htr hcov hp) hCp) hla hlb).symm
  have e1 := hpair _ (weightOK_orient hinj)
  have e2 := hpair _ (weightOK_colourOrient hinj)
  rw [markerVal_orient hinj hQa hla' haa, markerVal_orient hinj hQb hlb' hab'] at e1
  rw [markerVal_colourOrient hinj hQa hla' haa, markerVal_colourOrient hinj hQb hlb' hab'] at e2
  have hzE : Record.RunEnd Cat K r z := by
    obtain ⟨e, he, hy, -⟩ := hz
    exact ⟨e, he, hy⟩
  have haux : Record.legAux Cat K r ia ja oa = true ∨ Record.legAux Cat K r ib jb ob = true := by
    rcases honly z hzE hxz with rfl | rfl
    · exact Or.inl (auxEnd_leg htr hcov hlea hz)
    · exact Or.inr (auxEnd_leg htr hcov hleb hz)
  have hstart_end : ∀ y, Record.RunStart Cat K r y → Record.RunEnd Cat K r y := fun y ⟨e, he, hy, _⟩ => ⟨e, he, hy⟩
  have hsa := runStart_iff htr hcov hlea ha2
  have hsb := runStart_iff htr hcov hleb hb2
  unfold Record.runStarts at hsa hsb
  cases hLa : Record.legLeaving Cat K r ia ja oa <;> cases hLb : Record.legLeaving Cat K r ib jb ob <;>
    simp only [hLa, hLb] at e1 e2 hsa hsb <;> norm_num at e1
  · -- b leaves
    have hAb : Record.legAux Cat K r ib jb ob = true := by
      rcases haux with h | h
      · rw [h] at e2; cases hAb' : Record.legAux Cat K r ib jb ob <;> simp_all
      · exact h
    refine ⟨b, ⟨hsb.mpr (by simp [hAb]), hlb⟩, fun y ⟨hy, hly⟩ => ?_⟩
    rcases honly y (hstart_end y hy) hly with rfl | rfl
    · exact absurd (hsa.mp hy) (by simp)
    · rfl
  · -- a leaves
    have hAa : Record.legAux Cat K r ia ja oa = true := by
      rcases haux with h | h
      · exact h
      · rw [h] at e2; cases hAa' : Record.legAux Cat K r ia ja oa <;> simp_all
    refine ⟨a, ⟨hsa.mpr (by simp [hAa]), hla⟩, fun y ⟨hy, hly⟩ => ?_⟩
    rcases honly y (hstart_end y hy) hly with rfl | rfl
    · rfl
    · exact absurd (hsb.mp hy) (by simp)

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerRefExprs
public import SymPlGH.Evaluation.Ordinary.Record.WitnessFit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledFacts

/-!
# The tags read by the guarded roles of the compiled expression

The readers are placed at the half-edges, including both sides of a gate (Lemmas 17.26 and 17.27). A
guarded group of the compiled layers is its role between the readers of its input sort ports and the readers of its
output sort ports, and the rule of configurations lets the role read exactly these readers: the `nIn` readers just
before it and the readers just after it. So every reference of a guarded role of the compiled expression (not the
root, not a plain role) points to a tag below the number of tags (`compiledAtomsS_guarded_refs_lt`). These are the
positions of the code legs of the guarded roles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- The word and the references of the positions after a list of layers. -/
def opsEnd : List (Layer N W) → List (CompiledLetter N) → List TagRef → ℕ → List (CompiledLetter N) × List TagRef
  | [], w, rs, _ => (w, rs)
  | ⟨pos, .read _⟩ :: rest, w, rs, t => opsEnd rest w (rs.set pos (false, t)) (t + 1)
  | ⟨pos, .role k⟩ :: rest, w, rs, t =>
      opsEnd rest (Layer.apply ρ.words ⟨pos, .role k⟩ w)
        (rs.take pos ++ cfg.out k (inRefs pos k.input.length rs) t ++ rs.drop (pos + k.input.length)) t

/-- **The operations of two lists of layers in turn.** -/
theorem layerOpsS_append : ∀ (L₁ L₂ : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef) (t : ℕ),
    layerOpsS ρ cfg (L₁ ++ L₂) w rs t = layerOpsS ρ cfg L₁ w rs t ++
      layerOpsS ρ cfg L₂ (opsEnd ρ cfg L₁ w rs t).1 (opsEnd ρ cfg L₁ w rs t).2 (t + readCount L₁)
  | [], L₂, w, rs, t => by simp [layerOpsS, opsEnd, readCount]
  | ⟨pos, .read a⟩ :: L₁, L₂, w, rs, t => by
    simp only [List.cons_append, layerOpsS, opsEnd, readCount, layerOpsS_append L₁ L₂ w _ (t + 1)]
    congr 3
    omega
  | ⟨pos, .role k⟩ :: L₁, L₂, w, rs, t => by
    simp only [List.cons_append, layerOpsS, opsEnd, readCount, layerOpsS_append L₁ L₂ _ _ t]

/-- The operations of reader layers are readers. -/
theorem layerOpsS_reads (pos : ℕ) : ∀ (ps : List (ℕ × CompiledLetter N)) (w : List (CompiledLetter N))
    (rs : List TagRef) (t : ℕ), ∀ r ∈ layerOpsS ρ cfg (ps.map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W)) w rs t,
      ∃ a, r.2.1 = .read a
  | [], _, _, _, r, hr => by simp [layerOpsS] at hr
  | p :: ps, w, rs, t, r, hr => by
    simp only [List.map_cons, layerOpsS, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨p.2, rfl⟩
    · exact layerOpsS_reads pos ps w _ _ r hr

/-- The components of the references of a configuration. -/
def refsNat (rs : TagRefs) : List ℕ := [rs.1.2, rs.2.1.2, rs.2.2.2]

/-- The positions of the taken references come from the list. -/
theorem refsNat_takeRefs {l : List TagRef} (hl : l ≠ []) : ∀ x ∈ refsNat (takeRefs l), ∃ r ∈ l, r.2 = x := by
  intro x hx
  obtain ⟨r₀, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hget : ∀ i, (r₀ :: l').getD i r₀ ∈ r₀ :: l' := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    rcases h : (r₀ :: l')[i]? with _ | r
    · simp
    · simpa using List.mem_of_getElem? h
  simp only [refsNat, takeRefs, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨r₀, List.mem_cons_self, rfl⟩
  · exact ⟨_, hget 1, rfl⟩
  · exact ⟨_, hget 2, rfl⟩

/-- A role that is neither the root nor plain has a sort port on its input. -/
theorem nIn_pos (k : CompiledRole N W) (hk : k ≠ .root) (hp : isPlain k = false) : 0 < nIn k := by
  cases k <;> simp_all [nIn, sortPorts, isPlain, CompiledRole.input]

/-- **The references of a guarded role at the reader count `t`**, after its `nIn` input readers, lie between `t - nIn`
and `t + nOut`. -/
theorem stdConfig_refs_lt (k : CompiledRole N W) (hk : k ≠ .root) (hp : isPlain k = false) (inR : List TagRef)
    (t : ℕ) (htn : nIn k ≤ t) : ∀ x ∈ refsNat ((stdConfig ρ.words).refs k inR t),
      t - nIn k ≤ x ∧ x < t + (sortPorts (k.output ρ.words)).length := by
  intro x hx
  have hl : (plainIdx k).map (fun i => inR.getD i (false, 0)) ++
      (backIdx k).map (fun j => ((false, t - nIn k + j) : TagRef)) ++
      (fwdIdx ρ.words k).map (fun j => ((false, t + j) : TagRef)) ≠ [] := by
    refine List.ne_nil_of_mem (a := ((false, t - nIn k + 0) : TagRef)) ?_
    simp only [List.mem_append, List.mem_map, backIdx, hp, Bool.false_eq_true, ↓reduceIte, List.mem_range]
    exact Or.inl (Or.inr ⟨0, nIn_pos k hk hp, rfl⟩)
  obtain ⟨r, hr, rfl⟩ := refsNat_takeRefs hl x hx
  simp only [plainIdx, backIdx, fwdIdx, hp, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append,
    List.mem_append, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · constructor <;> dsimp only <;> omega
  · constructor <;> dsimp only <;> omega

/-- **Every reference of a guarded role among the operations of admissible groups** points below the reader count
after them. -/
theorem groupsOps_refs_lt : ∀ (groups : List (Group N W)), (∀ g ∈ groups, g.Admissible) →
    ∀ (w : List (CompiledLetter N)) (rs : List TagRef) (t : ℕ),
    ∀ r ∈ layerOpsS ρ (stdConfig ρ.words) (groups.flatMap (Group.layers ρ.words)) w rs t, ∀ k, r.2.1 = .role k →
      k ≠ .root → isPlain k = false → ∀ x ∈ refsNat r.2.2.1, x < t + readCount (groups.flatMap (Group.layers ρ.words))
  | [], _, _, _, _, r, hr, _, _, _, _ => by simp [layerOpsS] at hr
  | g :: rest, hadm, w, rs, t, r, hr, k, hk, hroot, hp => by
    rw [List.flatMap_cons, layerOpsS_append, List.mem_append] at hr
    rw [List.flatMap_cons, readCount_append]
    rcases hr with hr | hr
    · cases g with
      | plain pos k' =>
        simp only [Group.layers, layerOpsS, List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        simp only [LayerOp.role.injEq] at hk
        subst hk
        have := isPlain_of_admissible pos k' (hadm _ List.mem_cons_self)
        rw [hp] at this
        cases this
      | guarded pos k' =>
        simp only [Group.layers] at hr
        rw [layerOpsS_append, layerOpsS_append, List.mem_append, List.mem_append] at hr
        rcases hr with (hr | hr) | hr
        · obtain ⟨a, ha⟩ := layerOpsS_reads ρ (stdConfig ρ.words) pos _ _ _ _ r hr
          rw [ha] at hk; cases hk
        · simp only [layerOpsS, List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr
          simp only [LayerOp.role.injEq] at hk
          subst hk
          intro x hx
          have hr0 : readCount ((sortPorts k'.input).map fun p => (⟨pos + p.1, .read p.2⟩ : Layer N W)) = nIn k' := by
            rw [readCount_reads]; rfl
          rw [hr0] at hx
          have := (stdConfig_refs_lt ρ k' hroot hp _ _ (by omega) x hx).2
          simp only [Group.layers, readCount_append, readCount_reads, readCount]
          simp only [nIn] at this
          omega
        · obtain ⟨a, ha⟩ := layerOpsS_reads ρ (stdConfig ρ.words) pos _ _ _ _ r hr
          rw [ha] at hk; cases hk
    · intro x hx
      have := groupsOps_refs_lt rest (fun g' hg' => hadm g' (List.mem_cons_of_mem _ hg')) _ _ _ r hr k hk hroot hp x hx
      omega

/-- **Every reference of a guarded role of the compiled expression points to a tag of the expression** (the positions
of the code legs of the guarded roles), when the groups are admissible and their layers run from `[A]` to the empty
word. -/
theorem compiledAtomsS_guarded_refs_lt (hinj : Function.Injective ρ.coupon) (groups : List (Group N W))
    (hadm : ∀ g ∈ groups, g.Admissible)
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (k : CompiledRole N W) (refs : TagRefs) (hk : k ≠ .root) (hp : isPlain k = false)
    (ha : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ compiledAtomsS ρ (stdConfig ρ.words) groups) :
    ∀ x ∈ refsNat refs, x < tagCount (compiledExpr ρ groups) := by
  rw [tagCount_compiledExpr ρ groups hfit]
  simp only [compiledAtomsS, compiledOpsS, List.map_cons, List.mem_cons, List.mem_map] at ha
  rcases ha with ha | ⟨r, hr, ha⟩
  · simp only [opAtom, Prod.mk.injEq] at ha
    have h := hinj (Fin.castAdd_injective _ _ ha.1)
    exact absurd h (by intro e; exact hk e)
  · rcases r with ⟨w', op, rs', t'⟩
    cases op with
    | read a =>
      simp only [opAtom, Prod.mk.injEq] at ha
      exact absurd ha.1 (Fin.ne_of_val_ne (by simp; omega))
    | role k' =>
      simp only [opAtom, Prod.mk.injEq] at ha
      obtain ⟨h1, rfl⟩ := ha
      have hk' : k' = k := hinj (Fin.castAdd_injective _ _ h1)
      subst hk'
      intro x hx
      have := groupsOps_refs_lt ρ groups hadm [.even] [(false, 0)] 0 _ hr k' rfl hk hp x hx
      omega

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

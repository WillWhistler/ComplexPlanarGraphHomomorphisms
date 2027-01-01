module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorbOcc
public import SymPlGH.Paper.Section14RecordNormRecRun

/-!
# The steps of the normal form, traced (proof of Lemma 14.23, `Trees`)

The normal form of a tree (`RTree.norm`) makes its steps one after another: a merging of two crossings, the absorption
of a crossing into a readout leaf, the removal of a crossing on a leg that ends nowhere. `RTree.normT` lists the same
steps with all their data (`TStep`): the keys, the nodes and passages of the crossings concerned, and the program at
the moment of the step (`normT_step`). A step acts on the crossings, the readout leaves and the contour of the trees,
on the program and the next fresh key (`TStep.apply`, an `NState`); it applies where its crossings and readout leaf
are present and their sides stand together in the contour (`TStep.Pre`). `NRun` is a sequence of such steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The steps with their data -/

/-- **A step of the normal form with its data**: the merging of the outer crossing `k₁` (by `p₁`, passage `inv₁`)
with the inner crossing `k₂` (by `p₂`, passage `inv₂`) into `key`; the absorption of the crossing `kc` (by `pc`,
passage `inv`) into the readout leaf `kr` (by `z`, with `d` absorbed crossings) as `key`; the removal of the crossing
`key` (by `p`, passage `inv`) on a leg that ends nowhere. Each with the program at the moment of the step. -/
inductive TStep
  | merge (key k₁ k₂ p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) (ws : WordProgram)
  | absorb (key kc kr pc : ℕ) (inv : Bool) (z d : ℕ) (ws : WordProgram)
  | stub (key p : ℕ) (inv : Bool)

/-- The step of the normal form. -/
def TStep.step : TStep → NormStep
  | .merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      .merge key k₁ k₂ (crossWord ws p₁ inv₁).length (crossWord ws p₂ inv₂).length (mergeNodes ws p₁ inv₁ p₂ inv₂).1
  | .absorb key kc kr pc inv z _ ws =>
      .absorb key kc kr (crossWord ws pc inv).length (ws.word z).length (ws.length + 2)
  | .stub key p inv => .stub key p inv

/-- The steps of a crossing over a tree in normal form, with their data. -/
def RTree.crossOnT (key p : ℕ) (inv : Bool) : RTree → (WordProgram × ℕ) → List TStep
  | .equality .nil, _ => [.stub key p inv]
  | .crossing k₂ p₂ inv₂ _, s => [.merge s.2 key k₂ p inv p₂ inv₂ s.1]
  | .readout kr _ z d, s => [.absorb s.2 key kr p inv z d s.1]
  | .equality (.cons _ _), _ => []
  | .corner _, _ => []

theorem crossOnT_step (key p : ℕ) (inv : Bool) (t : RTree) (s : WordProgram × ℕ) :
    (RTree.crossOnT key p inv t s).map TStep.step = (RTree.crossOn key p inv t s).2.2 := by
  match t with
  | .equality .nil => rfl
  | .equality (.cons _ _) => rfl
  | .crossing _ _ _ _ => rfl
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

mutual
/-- **The steps of the normal form of a tree, with their data.** -/
def RTree.normT : RTree → (WordProgram × ℕ) → List TStep
  | .equality cs, s => RForest.normT cs s
  | .crossing key p inv c, s => RTree.normT c s ++ RTree.crossOnT key p inv (c.norm s).1 (c.norm s).2.1
  | .readout _ _ _ _, _ => []
  | .corner _, _ => []

/-- The steps of the normal form of a forest, with their data. -/
def RForest.normT : RForest → (WordProgram × ℕ) → List TStep
  | .nil, _ => []
  | .cons t rest, s => RTree.normT t s ++ RForest.normT rest (t.norm s).2.1
end

mutual
theorem RTree.normT_step : ∀ (t : RTree) (s : WordProgram × ℕ), (t.normT s).map TStep.step = (t.norm s).2.2
  | .equality cs, s => by simp only [RTree.normT, RTree.norm, RForest.normT_step cs s]
  | .crossing key p inv c, s => by
    simp only [RTree.normT, RTree.norm, List.map_append, RTree.normT_step c s, crossOnT_step]
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.normT_step : ∀ (cs : RForest) (s : WordProgram × ℕ), (cs.normT s).map TStep.step = (cs.norm s).2.2
  | .nil, _ => rfl
  | .cons t rest, s => by
    simp only [RForest.normT, RForest.norm, List.map_append, RTree.normT_step t s, RForest.normT_step rest]
end

/-- The steps of the normal forms of a list of trees, with their data. -/
def normListT : List RTree → (WordProgram × ℕ) → List TStep
  | [], _ => []
  | t :: ts, s => t.normT s ++ normListT ts (t.norm s).2.1

theorem normListT_step : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    (normListT ts s).map TStep.step = (normList ts s).2.2
  | [], _ => rfl
  | t :: ts, s => by simp only [normListT, normList, List.map_append, RTree.normT_step, normListT_step ts]

/-! ## The crossings of a tree with their passages -/

mutual
/-- The crossings of a tree: key, node and passage. -/
def RTree.crossT : RTree → List (ℕ × ℕ × Bool)
  | .equality cs => cs.crossT
  | .crossing key p inv c => (key, p, inv) :: c.crossT
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The crossings of a forest: key, node and passage. -/
def RForest.crossT : RForest → List (ℕ × ℕ × Bool)
  | .nil => []
  | .cons t rest => t.crossT ++ rest.crossT
end

mutual
theorem RTree.crossT_kn : ∀ t : RTree, t.crossT.map (fun c => (c.1, c.2.1)) = t.crossingsKN
  | .equality cs => RForest.crossT_kn cs
  | .crossing key p inv c => by simp only [RTree.crossT, RTree.crossingsKN, List.map_cons, RTree.crossT_kn c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.crossT_kn : ∀ cs : RForest, cs.crossT.map (fun c => (c.1, c.2.1)) = cs.crossingsKN
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.crossT, RForest.crossingsKN, List.map_append, RTree.crossT_kn t, RForest.crossT_kn rest]
end

mutual
theorem RTree.crossT_ki : ∀ t : RTree, t.crossT.map (fun c => (c.1, c.2.2)) = t.crossingsKI
  | .equality cs => RForest.crossT_ki cs
  | .crossing key p inv c => by simp only [RTree.crossT, RTree.crossingsKI, List.map_cons, RTree.crossT_ki c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.crossT_ki : ∀ cs : RForest, cs.crossT.map (fun c => (c.1, c.2.2)) = cs.crossingsKI
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.crossT, RForest.crossingsKI, List.map_append, RTree.crossT_ki t, RForest.crossT_ki rest]
end

/-! ## The state of the trees during the normal form -/

/-- **The state of the trees during the normal form**: the crossings (key, node, passage), the readout leaves (key,
node, absorbed crossings), the contour, the program and the next fresh key. -/
structure NState where
  cross : List (ℕ × ℕ × Bool)
  reads : List (ℕ × ℕ × ℕ)
  cits : List (RItem ⊕ ℕ)
  ws : WordProgram
  b : ℕ

/-- **A list of items and corners in groups for the merging** of `k₁` and `k₂`. -/
def MergeSegsC (k₁ k₂ p₁ p₂ : ℕ) (L : List (RItem ⊕ ℕ)) : Prop :=
  ∃ segs : List (List (RItem ⊕ ℕ)), L = segs.flatten ∧ ∀ g ∈ segs,
    (∀ it, Sum.inl it ∈ g → ¬ MergeTouch k₁ k₂ it) ∨
    g = [.inl ⟨k₁, some false, p₁⟩, .inl ⟨k₂, some false, p₂⟩] ∨
    g = [.inl ⟨k₂, some true, p₂⟩, .inl ⟨k₁, some true, p₁⟩]

/-- **A list of items and corners in groups for the absorption** of `kc` into `kr`. -/
def AbsorbSegsC (kc kr pc z : ℕ) (L : List (RItem ⊕ ℕ)) : Prop :=
  ∃ segs : List (List (RItem ⊕ ℕ)), L = segs.flatten ∧ ∀ g ∈ segs,
    (∀ it, Sum.inl it ∈ g → ¬ AbsorbTouch kc kr it) ∨
    g = [.inl ⟨kc, some false, pc⟩, .inl ⟨kr, none, z⟩, .inl ⟨kc, some true, pc⟩]

/-- **A step acts on the state.** -/
def TStep.apply : TStep → NState → NState
  | .merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws, σ =>
      ⟨(key, (mergeNodes ws p₁ inv₁ p₂ inv₂).1, (mergeNodes ws p₁ inv₁ p₂ inv₂).2.1) ::
          σ.cross.filter (fun c => c.1 ≠ k₁ ∧ c.1 ≠ k₂),
        σ.reads, σ.cits.flatMap (liftSteps [(TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step]),
        (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2, σ.b + 1⟩
  | .absorb key kc kr pc inv z d ws, σ =>
      ⟨σ.cross.filter (fun c => c.1 ≠ kc), (key, ws.length + 2, d + 1) :: σ.reads.filter (fun c => c.1 ≠ kr),
        σ.cits.flatMap (liftSteps [(TStep.absorb key kc kr pc inv z d ws).step]),
        ws ++ absorbNodes ws pc z inv, σ.b + 1⟩
  | .stub _ _ _, σ => σ

/-- **Where a step applies**: at the program and the fresh key of the state, its crossings and readout leaf present,
their sides standing together in the contour. -/
def TStep.Pre : TStep → NState → Prop
  | .merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws, σ => ws = σ.ws ∧ key = σ.b ∧ k₁ ≠ k₂ ∧ (k₁, p₁, inv₁) ∈ σ.cross ∧
      (k₂, p₂, inv₂) ∈ σ.cross ∧ MergeSegsC k₁ k₂ p₁ p₂ σ.cits
  | .absorb key kc kr pc inv z d ws, σ => ws = σ.ws ∧ key = σ.b ∧ (kc, pc, inv) ∈ σ.cross ∧ (kr, z, d) ∈ σ.reads ∧
      AbsorbSegsC kc kr pc z σ.cits
  | .stub _ _ _, _ => False

/-- Two states with the same crossings and readout leaves, contour, program and fresh key. -/
def NState.Eqv (σ σ' : NState) : Prop :=
  (∀ c, c ∈ σ.cross ↔ c ∈ σ'.cross) ∧ (∀ c, c ∈ σ.reads ↔ c ∈ σ'.reads) ∧ σ.cits = σ'.cits ∧ σ.ws = σ'.ws ∧
    σ.b = σ'.b

theorem NState.Eqv.refl (σ : NState) : σ.Eqv σ := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, rfl, rfl⟩

theorem NState.Eqv.trans {σ σ' σ'' : NState} (h : σ.Eqv σ') (h' : σ'.Eqv σ'') : σ.Eqv σ'' :=
  ⟨fun c => (h.1 c).trans (h'.1 c), fun c => (h.2.1 c).trans (h'.2.1 c), h.2.2.1.trans h'.2.2.1,
    h.2.2.2.1.trans h'.2.2.2.1, h.2.2.2.2.trans h'.2.2.2.2⟩

theorem TStep.pre_eqv {x : TStep} {σ σ' : NState} (h : σ.Eqv σ') (hp : x.Pre σ) : x.Pre σ' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  cases x with
  | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
    obtain ⟨a, b, c, d, e, f⟩ := hp
    exact ⟨a.trans h₄, b.trans h₅, c, (h₁ _).mp d, (h₁ _).mp e, h₃ ▸ f⟩
  | absorb key kc kr pc inv z d ws =>
    obtain ⟨a, b, c, e, f⟩ := hp
    exact ⟨a.trans h₄, b.trans h₅, (h₁ _).mp c, (h₂ _).mp e, h₃ ▸ f⟩
  | stub => exact hp.elim

theorem TStep.apply_eqv (x : TStep) {σ σ' : NState} (h : σ.Eqv σ') : (x.apply σ).Eqv (x.apply σ') := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  cases x with
  | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
    refine ⟨fun c => ?_, h₂, by simp only [TStep.apply, h₃], rfl, by simp only [TStep.apply, h₅]⟩
    simp only [TStep.apply, List.mem_cons, List.mem_filter, h₁]
  | absorb key kc kr pc inv z d ws =>
    refine ⟨fun c => ?_, fun c => ?_, by simp only [TStep.apply, h₃], rfl, by simp only [TStep.apply, h₅]⟩
    · simp only [TStep.apply, List.mem_filter, h₁]
    · simp only [TStep.apply, List.mem_cons, List.mem_filter, h₂]
  | stub => exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- **A run of steps**, from one state to another. -/
def NRun : List TStep → NState → NState → Prop
  | [], σ, σ' => σ.Eqv σ'
  | x :: tr, σ, σ' => x.Pre σ ∧ NRun tr (x.apply σ) σ'

theorem NRun.eqv_left : ∀ {tr : List TStep} {σ₀ σ σ' : NState}, σ₀.Eqv σ → NRun tr σ σ' → NRun tr σ₀ σ'
  | [], _, _, _, h₀, h => h₀.trans h
  | x :: tr, _, _, _, h₀, ⟨hp, h⟩ =>
    ⟨TStep.pre_eqv (by obtain ⟨a, b, c, d, e⟩ := h₀; exact ⟨fun c => (a c).symm, fun c => (b c).symm, c.symm,
      d.symm, e.symm⟩) hp, NRun.eqv_left (x.apply_eqv h₀) h⟩

theorem NRun.eqv_right : ∀ {tr : List TStep} {σ σ' σ'' : NState}, NRun tr σ σ' → σ'.Eqv σ'' → NRun tr σ σ''
  | [], _, _, _, h, h' => h.trans h'
  | _ :: tr, _, _, _, ⟨hp, h⟩, h' => ⟨hp, NRun.eqv_right h h'⟩

theorem NRun.append : ∀ {l₁ l₂ : List TStep} {σ σ' σ'' : NState}, NRun l₁ σ σ' → NRun l₂ σ' σ'' → NRun (l₁ ++ l₂) σ σ''
  | [], _, _, _, _, h₁, h₂ => NRun.eqv_left h₁ h₂
  | _ :: l₁, _, _, _, _, ⟨hp, h₁⟩, h₂ => ⟨hp, NRun.append h₁ h₂⟩

/-! ## The parts of the trees, as lists -/

theorem RForest.crossT_flat : ∀ cs : RForest, cs.crossT = cs.trees.flatMap RTree.crossT
  | .nil => rfl
  | .cons t rest => by simp [RForest.crossT, RForest.trees, RForest.crossT_flat rest]

theorem RForest.readouts_flat : ∀ cs : RForest, cs.readoutsKND = cs.trees.flatMap RTree.readoutsKND
  | .nil => rfl
  | .cons t rest => by simp [RForest.readoutsKND, RForest.trees, RForest.readouts_flat rest]

theorem RForest.citems_flat : ∀ cs : RForest, cs.citems = cs.trees.flatMap RTree.citems
  | .nil => rfl
  | .cons t rest => by simp [RForest.citems, RForest.trees, RForest.citems_flat rest]

theorem RForest.keys_flat : ∀ cs : RForest, cs.keys = cs.trees.flatMap RTree.keys
  | .nil => rfl
  | .cons t rest => by simp [RForest.keys, RForest.trees, RForest.keys_flat rest]

theorem RForest.trees_ofTrees' : ∀ ts : List RTree, (RForest.ofTrees ts).trees = ts
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.trees, RForest.trees_ofTrees' ts]

section Parts

variable {α : Type} (F : RTree → List α) (G : RForest → List α)
  (hF : ∀ cs, F (.equality cs) = G cs) (hG : ∀ cs : RForest, G cs = cs.trees.flatMap F)
include hF hG

theorem spliceOne_flatMap (u : RTree) : (u.spliceOne).flatMap F = F u := by
  cases u with
  | equality cs => simp [RTree.spliceOne, hF, hG]
  | _ => simp [RTree.spliceOne]

theorem collapse_flatMap (ts : List RTree) : F (RTree.collapse ts) = ts.flatMap F := by
  match ts with
  | [] => rw [RTree.collapse, hF, hG]; rfl
  | [t] => simp [RTree.collapse]
  | t :: u :: ts => rw [RTree.collapse, hF, hG, RForest.trees_ofTrees']

end Parts

mutual
theorem RTree.crossT_keys : ∀ (t : RTree), ∀ c ∈ t.crossT, c.1 ∈ t.keys
  | .equality cs, c, h => RForest.crossT_keys cs c h
  | .crossing key p inv u, c, h => by
    simp only [RTree.crossT, List.mem_cons] at h
    rcases h with rfl | h
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.crossT_keys u c h]
  | .readout _ _ _ _, c, h => by simp [RTree.crossT] at h
  | .corner _, c, h => by simp [RTree.crossT] at h

theorem RForest.crossT_keys : ∀ (cs : RForest), ∀ c ∈ cs.crossT, c.1 ∈ cs.keys
  | .nil, c, h => by simp [RForest.crossT] at h
  | .cons t rest, c, h => by
    simp only [RForest.crossT, List.mem_append] at h
    rcases h with h | h
    · simp [RForest.keys, RTree.crossT_keys t c h]
    · simp [RForest.keys, RForest.crossT_keys rest c h]
end

mutual
theorem RTree.readouts_keys : ∀ (t : RTree), ∀ c ∈ t.readoutsKND, c.1 ∈ t.keys
  | .equality cs, c, h => RForest.readouts_keys cs c h
  | .crossing key p inv u, c, h => by
    simp only [RTree.readoutsKND] at h
    simp [RTree.keys, RTree.readouts_keys u c h]
  | .readout key _ _ _, c, h => by
    simp only [RTree.readoutsKND, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, c, h => by simp [RTree.readoutsKND] at h

theorem RForest.readouts_keys : ∀ (cs : RForest), ∀ c ∈ cs.readoutsKND, c.1 ∈ cs.keys
  | .nil, c, h => by simp [RForest.readoutsKND] at h
  | .cons t rest, c, h => by
    simp only [RForest.readoutsKND, List.mem_append] at h
    rcases h with h | h
    · simp [RForest.keys, RTree.readouts_keys t c h]
    · simp [RForest.keys, RForest.readouts_keys rest c h]
end

mutual
theorem RTree.citems_keys : ∀ (t : RTree), ∀ it, Sum.inl it ∈ t.citems → it.key ∈ t.keys
  | .equality cs, it, h => RForest.citems_keys cs it h
  | .crossing key p inv u, it, h => by
    simp only [RTree.citems, List.mem_cons, List.mem_append, List.mem_singleton, Sum.inl.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.citems_keys u it h]
    · simp [RTree.keys]
  | .readout key _ _ _, it, h => by
    simp only [RTree.citems, List.mem_singleton, Sum.inl.injEq] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.citems] at h

theorem RForest.citems_keys : ∀ (cs : RForest), ∀ it, Sum.inl it ∈ cs.citems → it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.citems] at h
  | .cons t rest, it, h => by
    simp only [RForest.citems, List.mem_append] at h
    rcases h with h | h
    · simp [RForest.keys, RTree.citems_keys t it h]
    · simp [RForest.keys, RForest.citems_keys rest it h]
end

/-! ## Steps on items they do not read -/

theorem liftSteps_corner (l : List NormStep) (c : ℕ) : liftSteps l (.inr c) = [.inr c] := rfl

theorem liftSteps_merge_free {key k₁ k₂ n₁ n₂ P : ℕ} {it : RItem} (h : ¬ MergeTouch k₁ k₂ it) :
    liftSteps [NormStep.merge key k₁ k₂ n₁ n₂ P] (.inl it) = [.inl it] := by
  simp only [liftSteps, NormStep.applyAll, List.foldl_cons, List.foldl_nil]
  rw [applyItems_merge_free (fun it' h' => by rw [List.mem_singleton] at h'; subst h'; exact h)]
  rfl

theorem liftSteps_absorb_free {key kc kr n m P : ℕ} {it : RItem} (h : ¬ AbsorbTouch kc kr it) :
    liftSteps [NormStep.absorb key kc kr n m P] (.inl it) = [.inl it] := by
  simp only [liftSteps, NormStep.applyAll, List.foldl_cons, List.foldl_nil]
  rw [applyItems_absorb_free (fun it' h' => by rw [List.mem_singleton] at h'; subst h'; exact h)]
  rfl

theorem flatMap_lift_merge_free {key k₁ k₂ n₁ n₂ P : ℕ} {L : List (RItem ⊕ ℕ)}
    (h : ∀ it, Sum.inl it ∈ L → ¬ MergeTouch k₁ k₂ it) :
    L.flatMap (liftSteps [NormStep.merge key k₁ k₂ n₁ n₂ P]) = L := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [List.flatMap_cons, ih fun it hit => h it (List.mem_cons_of_mem _ hit)]
    cases y with
    | inl it => rw [liftSteps_merge_free (h it List.mem_cons_self)]; rfl
    | inr c => rfl

theorem flatMap_lift_absorb_free {key kc kr n m P : ℕ} {L : List (RItem ⊕ ℕ)}
    (h : ∀ it, Sum.inl it ∈ L → ¬ AbsorbTouch kc kr it) :
    L.flatMap (liftSteps [NormStep.absorb key kc kr n m P]) = L := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [List.flatMap_cons, ih fun it hit => h it (List.mem_cons_of_mem _ hit)]
    cases y with
    | inl it => rw [liftSteps_absorb_free (h it List.mem_cons_self)]; rfl
    | inr c => rfl

/-! ## The normal form is a run of steps -/

/-- **A context of a tree**: crossings, readout leaves and items around it whose keys are not keys of the tree and
lie below the next fresh key. -/
def NCtx (X : List (ℕ × ℕ × Bool)) (Y : List (ℕ × ℕ × ℕ)) (A B : List (RItem ⊕ ℕ)) (Ks : List ℕ) (b : ℕ) : Prop :=
  (∀ c ∈ X, c.1 ∉ Ks ∧ c.1 < b) ∧ (∀ c ∈ Y, c.1 ∉ Ks ∧ c.1 < b) ∧ (∀ it, Sum.inl it ∈ A ++ B → it.key ∉ Ks ∧ it.key < b)

/-- **The keys after a normal form**: distinct, each an old key or a fresh one. -/
def KeysOut (Ks Ks' : List ℕ) (b b' : ℕ) : Prop :=
  Ks'.Nodup ∧ (∀ κ ∈ Ks', κ ∈ Ks ∨ (b ≤ κ ∧ κ < b')) ∧ b ≤ b'

theorem NState.eqv_mk {cr cr' : List (ℕ × ℕ × Bool)} {rd rd' : List (ℕ × ℕ × ℕ)} {ci ci' : List (RItem ⊕ ℕ)}
    {ws ws' : WordProgram} {b b' : ℕ} (h₁ : ∀ c, c ∈ cr ↔ c ∈ cr') (h₂ : ∀ c, c ∈ rd ↔ c ∈ rd') (h₃ : ci = ci')
    (h₄ : ws = ws') (h₅ : b = b') : NState.Eqv ⟨cr, rd, ci, ws, b⟩ ⟨cr', rd', ci', ws', b'⟩ :=
  ⟨h₁, h₂, h₃, h₄, h₅⟩

theorem keys_crossing (key p : ℕ) (inv : Bool) (c : RTree) : (RTree.crossing key p inv c).keys = key :: c.keys := rfl

theorem RTree.equality_nil_leaves : (RTree.equality .nil).leaves = 0 := rfl

mutual
theorem RTree.norm_run : ∀ (t : RTree) (s : WordProgram × ℕ), t.keys.Nodup → (∀ κ ∈ t.keys, κ < s.2) →
    t.StubFree → ∀ (X : List (ℕ × ℕ × Bool)) (Y : List (ℕ × ℕ × ℕ)) (A B : List (RItem ⊕ ℕ)),
    NCtx X Y A B t.keys s.2 →
    NRun (t.normT s) ⟨X ++ t.crossT, Y ++ t.readoutsKND, A ++ t.citems ++ B, s.1, s.2⟩
      ⟨X ++ (t.norm s).1.crossT, Y ++ (t.norm s).1.readoutsKND, A ++ (t.norm s).1.citems ++ B,
        (t.norm s).2.1.1, (t.norm s).2.1.2⟩ ∧
    KeysOut t.keys (t.norm s).1.keys s.2 (t.norm s).2.1.2
  | .equality cs, s, hnd, hlt, hsf, X, Y, A, B, hc => by
    obtain ⟨h₁, h₂⟩ := RForest.norm_run cs s hnd hlt hsf X Y A B hc
    have eC := collapse_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat
      (RForest.norm cs s).1
    have eR := collapse_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat
      (RForest.norm cs s).1
    have eI := collapse_flatMap RTree.citems RForest.citems (fun _ => rfl) RForest.citems_flat (RForest.norm cs s).1
    have eK := collapse_flatMap RTree.keys RForest.keys (fun _ => rfl) RForest.keys_flat (RForest.norm cs s).1
    simp only [RTree.normT, RTree.norm, RTree.crossT, RTree.readoutsKND, RTree.citems, RTree.keys, eC, eR, eI, eK]
    exact ⟨h₁, h₂⟩
  | .readout key k p d, s, _, _, _, X, Y, A, B, _ =>
    ⟨NState.Eqv.refl _, by simp [KeysOut, RTree.keys, RTree.norm]⟩
  | .corner c, s, _, _, _, X, Y, A, B, _ => ⟨NState.Eqv.refl _, by simp [KeysOut, RTree.keys, RTree.norm]⟩
  | .crossing key p inv c, s, hnd, hlt, hsf, X, Y, A, B, hc => by
    rw [keys_crossing] at hnd hlt
    have hkc : key ∉ c.keys := (List.nodup_cons.mp hnd).1
    have hcnd : c.keys.Nodup := (List.nodup_cons.mp hnd).2
    have hkey : key < s.2 := hlt key List.mem_cons_self
    obtain ⟨hcX, hcY, hcA⟩ := hc
    have hc' : NCtx (X ++ [(key, p, inv)]) Y (A ++ [.inl ⟨key, some false, p⟩]) (.inl ⟨key, some true, p⟩ :: B)
        c.keys s.2 := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun it hit => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcX x hx; exact ⟨fun h => a (List.mem_cons_of_mem _ h), b⟩
        · rw [List.mem_singleton] at hx; subst hx; exact ⟨hkc, hkey⟩
      · obtain ⟨a, b⟩ := hcY x hx; exact ⟨fun h => a (List.mem_cons_of_mem _ h), b⟩
      · rcases List.mem_append.mp hit with hit | hit
        · rcases List.mem_append.mp hit with hit | hit
          · obtain ⟨a, b⟩ := hcA it (List.mem_append_left _ hit); exact ⟨fun h => a (List.mem_cons_of_mem _ h), b⟩
          · rw [List.mem_singleton, Sum.inl.injEq] at hit; rw [hit]; exact ⟨hkc, hkey⟩
        · rcases List.mem_cons.mp hit with hit | hit
          · rw [Sum.inl.injEq] at hit; rw [hit]; exact ⟨hkc, hkey⟩
          · obtain ⟨a, b⟩ := hcA it (List.mem_append_right _ hit); exact ⟨fun h => a (List.mem_cons_of_mem _ h), b⟩
    obtain ⟨hr, hko, hkf, hb⟩ := RTree.norm_run c s hcnd (fun κ h => hlt κ (List.mem_cons_of_mem _ h)) hsf.2
      (X ++ [(key, p, inv)]) Y (A ++ [.inl ⟨key, some false, p⟩]) (.inl ⟨key, some true, p⟩ :: B) hc'
    have hst : (X ++ (RTree.crossing key p inv c).crossT) = (X ++ [(key, p, inv)]) ++ c.crossT := by
      simp [RTree.crossT]
    have hsi : A ++ (RTree.crossing key p inv c).citems ++ B =
        (A ++ [.inl ⟨key, some false, p⟩]) ++ c.citems ++ (.inl ⟨key, some true, p⟩ :: B) := by
      simp [RTree.citems]
    -- the keys of the normal form of `c`
    set c' := (c.norm s).1 with hc'def
    set s' := (c.norm s).2.1 with hs'def
    have hkc' : key ∉ c'.keys := fun h => by
      rcases hkf key h with h | ⟨h, -⟩
      · exact hkc h
      · omega
    have hoff : ∀ κ ∈ c'.keys, κ ∉ (key :: c.keys) → s.2 ≤ κ := fun κ h hn => by
      rcases hkf κ h with h' | ⟨h', -⟩
      · exact absurd (List.mem_cons_of_mem _ h') hn
      · exact h'
    have hnot : c'.leaves ≠ 0 := by
      rw [hc'def, RTree.norm_leaves]; exact Nat.pos_iff_ne_zero.mp hsf.1
    simp only [RTree.normT, RTree.norm]
    rw [← hc'def, ← hs'def]
    refine ⟨NRun.append (NRun.eqv_left (by rw [hst, hsi]; exact NState.Eqv.refl _) hr) ?_, ?_⟩
    · clear_value c' s'
      cases c' with
      | equality cs₀ =>
        cases cs₀ with
        | nil => exact absurd RTree.equality_nil_leaves hnot
        | cons u us =>
          simp only [RTree.crossOnT, RTree.crossOn]
          exact NState.eqv_mk (fun x => by simp [RTree.crossT]) (fun x => by simp [RTree.readoutsKND])
            (by simp [RTree.citems]) rfl rfl
      | corner cc =>
        simp only [RTree.crossOnT, RTree.crossOn]
        exact NState.eqv_mk (fun x => by simp [RTree.crossT]) (fun x => by simp [RTree.readoutsKND])
          (by simp [RTree.citems]) rfl rfl
      | crossing k₂ p₂ inv₂ c₂ =>
        rw [keys_crossing] at hko hkc' hoff
        have hk₂c₂ : k₂ ∉ c₂.keys := (List.nodup_cons.mp hko).1
        have hkk₂ : key ≠ k₂ := fun e => hkc' (e ▸ List.mem_cons_self)
        have hkc₂ : key ∉ c₂.keys := fun h => hkc' (List.mem_cons_of_mem _ h)
        -- items of the context are free
        have hAfree : ∀ it, Sum.inl it ∈ A ++ B → it.key ≠ key ∧ it.key ≠ k₂ := by
          intro it hit
          obtain ⟨a, b⟩ := hcA it hit
          refine ⟨fun e => a (e ▸ List.mem_cons_self), fun e => ?_⟩
          have := hoff k₂ List.mem_cons_self (fun h => a (e ▸ h))
          omega
        have hc₂free : ∀ it, Sum.inl it ∈ c₂.citems → it.key ≠ key ∧ it.key ≠ k₂ := by
          intro it hit
          have hk := RTree.citems_keys c₂ it hit
          exact ⟨fun e => hkc₂ (e ▸ hk), fun e => hk₂c₂ (e ▸ hk)⟩
        have hXfree : ∀ x ∈ X, x.1 ≠ key ∧ x.1 ≠ k₂ := by
          intro x hx
          obtain ⟨a, b⟩ := hcX x hx
          refine ⟨fun e => a (e ▸ List.mem_cons_self), fun e => ?_⟩
          have := hoff k₂ List.mem_cons_self (fun h => a (e ▸ h))
          omega
        have hc₂cross : ∀ x ∈ c₂.crossT, x.1 ≠ key ∧ x.1 ≠ k₂ := by
          intro x hx
          have hk := RTree.crossT_keys c₂ x hx
          exact ⟨fun e => hkc₂ (e ▸ hk), fun e => hk₂c₂ (e ▸ hk)⟩
        have mfree : ∀ it, (it.key ≠ key ∧ it.key ≠ k₂) → ¬ MergeTouch key k₂ it := by
          rintro it ⟨h₁, h₂⟩ ⟨h | h, -⟩ <;> contradiction
        simp only [RTree.crossOnT, RTree.crossOn, NRun]
        refine ⟨⟨rfl, rfl, hkk₂, by simp, by simp [RTree.crossT], ?_⟩, ?_⟩
        · refine ⟨[A, [.inl ⟨key, some false, p⟩, .inl ⟨k₂, some false, p₂⟩], c₂.citems,
            [.inl ⟨k₂, some true, p₂⟩, .inl ⟨key, some true, p⟩], B], by simp [RTree.citems], ?_⟩
          intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl
          · exact .inl fun it hit => mfree it (hAfree it (List.mem_append_left _ hit))
          · exact .inr (.inl rfl)
          · exact .inl fun it hit => mfree it (hc₂free it hit)
          · exact .inr (.inr rfl)
          · exact .inl fun it hit => mfree it (hAfree it (List.mem_append_right _ hit))
        · refine NState.eqv_mk (fun x => ?_) (fun x => by simp [RTree.readoutsKND]) ?_ rfl rfl
          · simp only [TStep.apply, RTree.crossT, List.mem_cons, List.mem_filter, List.mem_append,
              List.mem_singleton, decide_eq_true_eq, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | ⟨(hx | rfl) | rfl | hx, hn⟩)
              · exact .inr (.inl rfl)
              · exact .inl hx
              · exact absurd rfl hn.1
              · exact absurd rfl hn.2
              · exact .inr (.inr hx)
            · rintro (hx | rfl | hx)
              · exact .inr ⟨.inl (.inl hx), hXfree x hx⟩
              · exact .inl rfl
              · exact .inr ⟨.inr (.inr hx), hc₂cross x hx⟩
          · simp only [TStep.apply, TStep.step, RTree.citems, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil]
            rw [flatMap_lift_merge_free (fun it hit => mfree it (hAfree it (List.mem_append_left _ hit))),
              flatMap_lift_merge_free (fun it hit => mfree it (hc₂free it hit)),
              flatMap_lift_merge_free (fun it hit => mfree it (hAfree it (List.mem_append_right _ hit)))]
            simp [liftSteps, NormStep.applyAll, NormStep.applyItems, TStep.step, hkk₂, Ne.symm hkk₂]
      | readout kr kk z d =>
        rw [show (RTree.readout kr kk z d).keys = [kr] from rfl] at hko hkc' hoff
        have hkkr : key ≠ kr := fun e => hkc' (e ▸ List.mem_singleton_self _)
        have hAfree : ∀ it, Sum.inl it ∈ A ++ B → it.key ≠ key ∧ it.key ≠ kr := by
          intro it hit
          obtain ⟨a, b⟩ := hcA it hit
          refine ⟨fun e => a (e ▸ List.mem_cons_self), fun e => ?_⟩
          have := hoff kr (List.mem_singleton_self _) (fun h => a (e ▸ h))
          omega
        have hYfree : ∀ x ∈ Y, x.1 ≠ kr := by
          intro x hx
          obtain ⟨a, b⟩ := hcY x hx
          intro e
          have := hoff kr (List.mem_singleton_self _) (fun h => a (e ▸ h))
          omega
        have hXfree : ∀ x ∈ X, x.1 ≠ key := by
          intro x hx e
          exact (hcX x hx).1 (e ▸ List.mem_cons_self)
        have afree : ∀ it, (it.key ≠ key ∧ it.key ≠ kr) → ¬ AbsorbTouch key kr it := by
          rintro it ⟨h₁, h₂⟩ (⟨h, -⟩ | ⟨h, -⟩) <;> contradiction
        simp only [RTree.crossOnT, RTree.crossOn, NRun]
        refine ⟨⟨rfl, rfl, by simp, by simp [RTree.readoutsKND], ?_⟩, ?_⟩
        · refine ⟨[A, [.inl ⟨key, some false, p⟩, .inl ⟨kr, none, z⟩, .inl ⟨key, some true, p⟩], B],
            by simp [RTree.citems], ?_⟩
          intro g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact .inl fun it hit => afree it (hAfree it (List.mem_append_left _ hit))
          · exact .inr rfl
          · exact .inl fun it hit => afree it (hAfree it (List.mem_append_right _ hit))
        · refine NState.eqv_mk (fun x => ?_) (fun x => ?_) ?_ rfl rfl
          · simp only [TStep.apply, RTree.crossT, List.append_nil, List.mem_filter, List.mem_append,
              List.mem_singleton, decide_eq_true_eq, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨hx | rfl, hn⟩
              · exact hx
              · exact absurd rfl hn
            · intro hx; exact ⟨.inl hx, hXfree x hx⟩
          · simp only [TStep.apply, RTree.readoutsKND, List.mem_cons, List.mem_filter, List.mem_append,
              List.mem_singleton, decide_eq_true_eq, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | ⟨hx | rfl, hn⟩)
              · exact .inr rfl
              · exact .inl hx
              · exact absurd rfl hn
            · rintro (hx | rfl)
              · exact .inr ⟨.inl hx, hYfree x hx⟩
              · exact .inl rfl
          · simp only [TStep.apply, TStep.step, RTree.citems, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil]
            rw [flatMap_lift_absorb_free (fun it hit => afree it (hAfree it (List.mem_append_left _ hit))),
              flatMap_lift_absorb_free (fun it hit => afree it (hAfree it (List.mem_append_right _ hit)))]
            simp [liftSteps, NormStep.applyAll, NormStep.applyItems, TStep.step, hkkr, Ne.symm hkkr]
    · clear_value c' s'
      have hlt' : ∀ κ ∈ c'.keys, κ < s'.2 := fun κ h => by
        rcases hkf κ h with h' | ⟨-, h'⟩
        · have := hlt κ (List.mem_cons_of_mem _ h'); omega
        · exact h'
      have hsame : KeysOut (key :: c.keys) (key :: c'.keys) s.2 s'.2 := by
        refine ⟨List.nodup_cons.mpr ⟨hkc', hko⟩, fun κ hκ => ?_, hb⟩
        rcases List.mem_cons.mp hκ with rfl | hκ
        · exact .inl List.mem_cons_self
        · rcases hkf κ hκ with h' | h'
          · exact .inl (List.mem_cons_of_mem _ h')
          · exact .inr h'
      cases c' with
      | equality cs₀ =>
        cases cs₀ with
        | nil => exact absurd RTree.equality_nil_leaves hnot
        | cons u us => simp only [RTree.crossOn]; exact hsame
      | corner cc => simp only [RTree.crossOn]; exact hsame
      | crossing k₂ p₂ inv₂ c₂ =>
        simp only [RTree.crossOn, keys_crossing]
        rw [keys_crossing] at hko hkf hlt'
        refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, (List.nodup_cons.mp hko).2⟩, fun κ hκ => ?_, by omega⟩
        · have := hlt' s'.2 (List.mem_cons_of_mem _ h); omega
        · rcases List.mem_cons.mp hκ with rfl | hκ
          · exact .inr ⟨hb, by omega⟩
          · rcases hkf κ (List.mem_cons_of_mem _ hκ) with h' | ⟨h₁, h₂⟩
            · exact .inl (List.mem_cons_of_mem _ h')
            · exact .inr ⟨h₁, by omega⟩
      | readout kr kk z d =>
        simp only [RTree.crossOn]
        refine ⟨by simp [RTree.keys], fun κ hκ => ?_, by omega⟩
        simp only [RTree.keys, List.mem_singleton] at hκ
        subst hκ
        exact .inr ⟨hb, by omega⟩

theorem RForest.norm_run : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.keys.Nodup → (∀ κ ∈ cs.keys, κ < s.2) →
    cs.StubFree → ∀ (X : List (ℕ × ℕ × Bool)) (Y : List (ℕ × ℕ × ℕ)) (A B : List (RItem ⊕ ℕ)),
    NCtx X Y A B cs.keys s.2 →
    NRun (cs.normT s) ⟨X ++ cs.crossT, Y ++ cs.readoutsKND, A ++ cs.citems ++ B, s.1, s.2⟩
      ⟨X ++ (cs.norm s).1.flatMap RTree.crossT, Y ++ (cs.norm s).1.flatMap RTree.readoutsKND,
        A ++ (cs.norm s).1.flatMap RTree.citems ++ B, (cs.norm s).2.1.1, (cs.norm s).2.1.2⟩ ∧
    KeysOut cs.keys ((cs.norm s).1.flatMap RTree.keys) s.2 (cs.norm s).2.1.2
  | .nil, s, _, _, _, X, Y, A, B, _ => ⟨by simp only [RForest.normT, RForest.norm]; exact NState.Eqv.refl _,
      by simp [KeysOut, RForest.norm]⟩
  | .cons t rest, s, hnd, hlt, hsf, X, Y, A, B, hc => by
    have hkeys : (RForest.cons t rest).keys = t.keys ++ rest.keys := rfl
    rw [hkeys] at hnd hlt
    obtain ⟨hcX, hcY, hcA⟩ := hc
    rw [hkeys] at hcX hcY hcA
    have htnd := (List.nodup_append.mp hnd).1
    have hrnd := (List.nodup_append.mp hnd).2.1
    have hdis : ∀ κ ∈ t.keys, κ ∉ rest.keys := fun κ h₁ h₂ => (List.nodup_append.mp hnd).2.2 κ h₁ κ h₂ rfl
    -- the first tree, in the context of the others
    have hct : NCtx (X ++ rest.crossT) (Y ++ rest.readoutsKND) A (rest.citems ++ B) t.keys s.2 := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun it hit => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcX x hx; exact ⟨fun h => a (List.mem_append_left _ h), b⟩
        · have hk := RForest.crossT_keys rest x hx
          exact ⟨fun h => hdis _ h hk, hlt _ (List.mem_append_right _ hk)⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcY x hx; exact ⟨fun h => a (List.mem_append_left _ h), b⟩
        · have hk := RForest.readouts_keys rest x hx
          exact ⟨fun h => hdis _ h hk, hlt _ (List.mem_append_right _ hk)⟩
      · simp only [List.mem_append] at hit
        rcases hit with hit | hit | hit
        · obtain ⟨a, b⟩ := hcA it (List.mem_append_left _ hit); exact ⟨fun h => a (List.mem_append_left _ h), b⟩
        · have hk := RForest.citems_keys rest it hit
          exact ⟨fun h => hdis _ h hk, hlt _ (List.mem_append_right _ hk)⟩
        · obtain ⟨a, b⟩ := hcA it (List.mem_append_right _ hit); exact ⟨fun h => a (List.mem_append_left _ h), b⟩
    obtain ⟨hr₁, hko₁, hkf₁, hb₁⟩ := RTree.norm_run t s htnd (fun κ h => hlt κ (List.mem_append_left _ h)) hsf.1
      (X ++ rest.crossT) (Y ++ rest.readoutsKND) A (rest.citems ++ B) hct
    set t' := (t.norm s).1 with ht'
    set s₁ := (t.norm s).2.1 with hs₁
    -- the other trees, after the first
    have hlt₁ : ∀ κ ∈ t'.keys, κ < s₁.2 := fun κ h => by
      rcases hkf₁ κ h with h' | ⟨-, h'⟩
      · have := hlt κ (List.mem_append_left _ h'); omega
      · exact h'
    have hcr : NCtx (X ++ t'.crossT) (Y ++ t'.readoutsKND) (A ++ t'.citems) B rest.keys s₁.2 := by
      have hfresh : ∀ κ ∈ t'.keys, κ ∉ rest.keys := fun κ h h' => by
        rcases hkf₁ κ h with h₁ | ⟨h₁, -⟩
        · exact hdis κ h₁ h'
        · have := hlt κ (List.mem_append_right _ h'); omega
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun it hit => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcX x hx; exact ⟨fun h => a (List.mem_append_right _ h), by omega⟩
        · have hk := RTree.crossT_keys t' x hx
          exact ⟨hfresh _ hk, hlt₁ _ hk⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, b⟩ := hcY x hx; exact ⟨fun h => a (List.mem_append_right _ h), by omega⟩
        · have hk := RTree.readouts_keys t' x hx
          exact ⟨hfresh _ hk, hlt₁ _ hk⟩
      · simp only [List.mem_append] at hit
        rcases hit with (hit | hit) | hit
        · obtain ⟨a, b⟩ := hcA it (List.mem_append_left _ hit); exact ⟨fun h => a (List.mem_append_right _ h), by omega⟩
        · have hk := RTree.citems_keys t' it hit
          exact ⟨hfresh _ hk, hlt₁ _ hk⟩
        · obtain ⟨a, b⟩ := hcA it (List.mem_append_right _ hit); exact ⟨fun h => a (List.mem_append_right _ h), by omega⟩
    obtain ⟨hr₂, hko₂, hkf₂, hb₂⟩ := RForest.norm_run rest s₁ hrnd
      (fun κ h => by have := hlt κ (List.mem_append_right _ h); omega) hsf.2
      (X ++ t'.crossT) (Y ++ t'.readoutsKND) (A ++ t'.citems) B hcr
    have eC := spliceOne_flatMap RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat t'
    have eR := spliceOne_flatMap RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat t'
    have eI := spliceOne_flatMap RTree.citems RForest.citems (fun _ => rfl) RForest.citems_flat t'
    have eK := spliceOne_flatMap RTree.keys RForest.keys (fun _ => rfl) RForest.keys_flat t'
    simp only [RForest.normT, RForest.norm, List.flatMap_append, eC, eR, eI, eK]
    rw [← ht', ← hs₁]
    simp only [eC, eR, eI, eK]
    refine ⟨NRun.append (NRun.eqv_right (NRun.eqv_left ?_ hr₁) ?_) (NRun.eqv_right hr₂ ?_), ?_⟩
    · refine NState.eqv_mk (fun x => ?_) (fun x => ?_) (by simp [RForest.citems]) rfl rfl
      · simp only [RForest.crossT, List.mem_append]; tauto
      · simp only [RForest.readoutsKND, List.mem_append]; tauto
    · refine NState.eqv_mk (fun x => ?_) (fun x => ?_) (by simp) rfl rfl
      · simp only [List.mem_append]; tauto
      · simp only [List.mem_append]; tauto
    · refine NState.eqv_mk (fun x => ?_) (fun x => ?_) (by simp) rfl rfl
      · simp only [List.mem_append]; tauto
      · simp only [List.mem_append]; tauto
    · refine ⟨List.nodup_append.mpr ⟨hko₁, hko₂, fun a ha b hb e => ?_⟩, fun κ hκ => ?_, by omega⟩
      · subst e
        rcases hkf₁ a ha with h₁ | ⟨h₁, h₂⟩ <;> rcases hkf₂ a hb with h₃ | ⟨h₃, h₄⟩
        · exact hdis a h₁ h₃
        · have := hlt a (List.mem_append_left _ h₁); omega
        · have := hlt a (List.mem_append_right _ h₃); omega
        · omega
      · rcases List.mem_append.mp hκ with h | h
        · rcases hkf₁ κ h with h' | ⟨h₁, h₂⟩
          · exact .inl (List.mem_append_left _ h')
          · exact .inr ⟨h₁, by omega⟩
        · rcases hkf₂ κ h with h' | ⟨h₁, h₂⟩
          · exact .inl (List.mem_append_right _ h')
          · exact .inr ⟨by omega, h₂⟩
end

/-! ## The normal forms of a list of trees -/

theorem normListT_forest : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    normListT ts s = (RForest.ofTrees ts).normT s
  | [], _ => rfl
  | t :: ts, s => by simp only [normListT, RForest.ofTrees, RForest.normT, normListT_forest ts]

theorem normList_forest_state : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    (normList ts s).2.1 = ((RForest.ofTrees ts).norm s).2.1
  | [], _ => rfl
  | t :: ts, s => by simp only [normList, RForest.ofTrees, RForest.norm, normList_forest_state ts]

theorem normList_forest_flat {α : Type} (F : RTree → List α) (G : RForest → List α)
    (hF : ∀ cs, F (.equality cs) = G cs) (hG : ∀ cs : RForest, G cs = cs.trees.flatMap F) :
    ∀ (ts : List RTree) (s : WordProgram × ℕ),
    (normList ts s).1.flatMap F = ((RForest.ofTrees ts).norm s).1.flatMap F
  | [], _ => rfl
  | t :: ts, s => by
    simp only [normList, RForest.ofTrees, RForest.norm, List.flatMap_cons, List.flatMap_append,
      spliceOne_flatMap F G hF hG, normList_forest_flat F G hF hG ts]

theorem ofTrees_flat {α : Type} (G : RForest → List α) (F : RTree → List α)
    (hG : ∀ cs : RForest, G cs = cs.trees.flatMap F) (ts : List RTree) : G (RForest.ofTrees ts) = ts.flatMap F := by
  rw [hG, RForest.trees_ofTrees']

/-- **The normal forms of a list of trees are a run of steps.** -/
theorem normList_run (ts : List RTree) (s : WordProgram × ℕ) (hnd : (ts.flatMap RTree.keys).Nodup)
    (hlt : ∀ κ ∈ ts.flatMap RTree.keys, κ < s.2) (hsf : ∀ t ∈ ts, t.StubFree) :
    NRun (normListT ts s) ⟨ts.flatMap RTree.crossT, ts.flatMap RTree.readoutsKND, ts.flatMap RTree.citems, s.1, s.2⟩
      ⟨(normList ts s).1.flatMap RTree.crossT, (normList ts s).1.flatMap RTree.readoutsKND,
        (normList ts s).1.flatMap RTree.citems, (normList ts s).2.1.1, (normList ts s).2.1.2⟩ ∧
    KeysOut (ts.flatMap RTree.keys) ((normList ts s).1.flatMap RTree.keys) s.2 (normList ts s).2.1.2 := by
  have hsf' : (RForest.ofTrees ts).StubFree := by
    clear hnd hlt
    induction ts with
    | nil => trivial
    | cons t ts ih => exact ⟨hsf t List.mem_cons_self, ih fun u hu => hsf u (List.mem_cons_of_mem _ hu)⟩
  have eK := ofTrees_flat RForest.keys RTree.keys RForest.keys_flat ts
  have eC := ofTrees_flat RForest.crossT RTree.crossT RForest.crossT_flat ts
  have eR := ofTrees_flat RForest.readoutsKND RTree.readoutsKND RForest.readouts_flat ts
  have eI := ofTrees_flat RForest.citems RTree.citems RForest.citems_flat ts
  obtain ⟨h₁, h₂⟩ := RForest.norm_run (RForest.ofTrees ts) s (by rw [eK]; exact hnd) (by rw [eK]; exact hlt) hsf'
    [] [] [] [] ⟨by simp, by simp, by simp⟩
  rw [eC, eR, eI] at h₁
  rw [eK] at h₂
  simp only [List.nil_append, List.append_nil] at h₁
  rw [normListT_forest, normList_forest_flat RTree.crossT RForest.crossT (fun _ => rfl) RForest.crossT_flat,
    normList_forest_flat RTree.readoutsKND RForest.readoutsKND (fun _ => rfl) RForest.readouts_flat,
    normList_forest_flat RTree.citems RForest.citems (fun _ => rfl) RForest.citems_flat,
    normList_forest_flat RTree.keys RForest.keys (fun _ => rfl) RForest.keys_flat, normList_forest_state]
  exact ⟨h₁, h₂⟩

end SymPlGH.Paper.Section14Record

module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardedRefs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledFacts
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRun
public import SymPlGH.Evaluation.Ordinary.Record.WitnessFit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegsGrade

/-!
# The tags read by the readers and the plain roles of the compiled expression

See Lemma 17.27. The compiled layers run from `[A]` to the empty word, and a line swap and a collected
block keep the number of letters `A` of a word; so admissible groups running to the empty word contain a reader
(`readCount_pos_of_fit`). A reader of the compiled expression reads the tag of its count, below the number of readers
(`compiledAtomsS_reader_lt`). The references of the positions of the word are the tags of earlier readers or zero, and
a plain role reads the references of its input positions; so every reference of a plain role of the compiled expression
points to a tag of the expression (`compiledAtomsS_plain_refs_lt`). The positions of the code legs of the configured
data read the references of an atom of a coupon (`cfgKindG_coupon_idx_mem`) and the tag of a reader
(`cfgKindG_reader_idx`), and the root has no code leg (`cfgKindG_root_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand

section Counts

variable {N : ℕ} {W : Type} (words : W → List (LineLetter N))

/-- A role layer whose input and output words have the same number of letters `A` keeps that number. -/
theorem count_even_apply_role (k : CompiledRole N W) (pos : ℕ)
    (hk : (k.input).count .even = (k.output words).count .even) (w : List (CompiledLetter N))
    (h : (⟨pos, .role k⟩ : Layer N W).Fits w) :
    ((⟨pos, .role k⟩ : Layer N W).apply words w).count .even = w.count .even := by
  have hw := Layer.split_of_fits ⟨pos, .role k⟩ w h
  conv_rhs => rw [← hw]
  simp only [Layer.apply, LayerOp.input, LayerOp.output, List.count_append, hk]

/-- The letters of the lines are not `A`. -/
theorem count_even_map_ofLine (ls : List (LineLetter N)) : (ls.map CompiledLetter.ofLine).count .even = 0 :=
  List.count_eq_zero.mpr fun h => by
    obtain ⟨ℓ, -, hℓ⟩ := List.mem_map.mp h
    cases hℓ

/-- A line swap and a collected block keep the number of letters `A`. -/
theorem count_even_plain (k : CompiledRole N W) (hk : (∃ ℓ ℓ', k = .swap ℓ ℓ') ∨ ∃ w, k = .block w) :
    (k.input).count .even = (k.output words).count .even := by
  rcases hk with ⟨ℓ, ℓ', rfl⟩ | ⟨w, rfl⟩
  · simp [CompiledRole.input, CompiledRole.output, CompiledLetter.ofLine]
  · simp only [CompiledRole.input, CompiledRole.output, List.count_append, count_even_map_ofLine]
    simp

/-- **Admissible groups running without a reader keep the number of letters `A`.** -/
theorem count_even_run_of_readCount_zero : ∀ (groups : List (Group N W)), (∀ g ∈ groups, g.Admissible) →
    readCount (groups.flatMap (Group.layers words)) = 0 → ∀ w w' : List (CompiledLetter N),
    runLayers words w (groups.flatMap (Group.layers words)) = some w' → w'.count .even = w.count .even
  | [], _, _, w, w', h => by
    simp only [List.flatMap_nil, runLayers, Option.some.injEq] at h
    rw [h]
  | g :: rest, hadm, h0, w, w', h => by
    rw [List.flatMap_cons, readCount_append] at h0
    rw [List.flatMap_cons, runLayers_append] at h
    have hrest : readCount (rest.flatMap (Group.layers words)) = 0 := by omega
    have hg0 : readCount (g.layers words) = 0 := by omega
    have hadm' : ∀ g' ∈ rest, g'.Admissible := fun g' hg' => hadm g' (List.mem_cons_of_mem _ hg')
    have key : ∀ u, runLayers words w (g.layers words) = some u → u.count .even = w.count .even := by
      intro u hu
      cases g with
      | plain pos k =>
        have hk : (∃ ℓ ℓ', k = .swap ℓ ℓ') ∨ ∃ w, k = .block w := hadm _ List.mem_cons_self
        simp only [Group.layers, runLayers] at hu
        split_ifs at hu with hf
        rw [Option.some.injEq] at hu
        rw [← hu]
        exact count_even_apply_role words k pos (count_even_plain words k hk) w hf
      | guarded pos k =>
        have hroot : k ≠ .root := hadm _ List.mem_cons_self
        have hpos : readCount ((Group.guarded pos k).layers words) =
            (sortPorts k.input).length + (sortPorts (k.output words)).length := by
          simp only [Group.layers, readCount_append, readCount_reads, readCount]
          omega
        rw [hpos] at hg0
        cases k with
        | root => exact absurd rfl hroot
        | swap ℓ ℓ' =>
          have hin : sortPorts (CompiledRole.input (N := N) (W := W) (.swap ℓ ℓ')) = [] := by
            simp [sortPorts, CompiledRole.input, CompiledLetter.ofLine]
          have hout : sortPorts ((CompiledRole.swap (N := N) (W := W) ℓ ℓ').output words) = [] := by
            simp [sortPorts, CompiledRole.output, CompiledLetter.ofLine]
          simp only [Group.layers, hin, hout, List.map_nil, List.nil_append, List.append_nil, runLayers] at hu
          split_ifs at hu with hf
          rw [Option.some.injEq] at hu
          rw [← hu]
          exact count_even_apply_role words _ pos (count_even_plain words _ (Or.inl ⟨ℓ, ℓ', rfl⟩)) w hf
        | _ => simp [sortPorts, CompiledRole.input] at hg0
    rcases hu : runLayers words w (g.layers words) with _ | u
    · rw [hu] at h
      cases h
    · rw [hu, Option.bind_some] at h
      rw [count_even_run_of_readCount_zero rest hadm' hrest u w' h, key u hu]

/-- **Admissible groups running from `[A]` to the empty word contain a reader.** -/
theorem readCount_pos_of_fit (groups : List (Group N W)) (hadm : ∀ g ∈ groups, g.Admissible)
    (hfit : runLayers words [.even] (groups.flatMap (Group.layers words)) = some []) :
    0 < readCount (groups.flatMap (Group.layers words)) := by
  by_contra h
  have h0 : readCount (groups.flatMap (Group.layers words)) = 0 := by omega
  have := count_even_run_of_readCount_zero words groups hadm h0 [.even] [] hfit
  simp at this

end Counts

section Ops

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **A reader among the operations of layers reads the tag of its count**, between the count of the start and the
count after the layers. -/
theorem layerOpsS_read_count : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef) (t : ℕ),
    ∀ r ∈ layerOpsS ρ cfg Ls w rs t, ∀ a, r.2.1 = .read a →
      r.2.2.1 = readerRefs r.2.2.2 ∧ t ≤ r.2.2.2 ∧ r.2.2.2 < t + readCount Ls
  | [], _, _, _, r, hr, _, _ => by simp [layerOpsS] at hr
  | ⟨pos, .read b⟩ :: rest, w, rs, t, r, hr, a, ha => by
    simp only [layerOpsS, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨rfl, le_refl _, by simp only [readCount]; omega⟩
    · obtain ⟨h1, h2, h3⟩ := layerOpsS_read_count rest w _ (t + 1) r hr a ha
      exact ⟨h1, by omega, by simp only [readCount]; omega⟩
  | ⟨pos, .role k⟩ :: rest, w, rs, t, r, hr, a, ha => by
    simp only [layerOpsS, List.mem_cons] at hr
    rcases hr with rfl | hr
    · cases ha
    · obtain ⟨h1, h2, h3⟩ := layerOpsS_read_count rest _ _ t r hr a ha
      exact ⟨h1, h2, by simp only [readCount]; omega⟩

/-- **A reader of the compiled expression reads a tag of the expression.** -/
theorem compiledAtomsS_reader_lt (groups : List (Group N W))
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (x : CompiledLetter N)
    (t₀ : ℕ) (h : (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ compiledAtomsS ρ cfg groups) :
    t₀ < tagCount (compiledExpr ρ groups) := by
  rw [tagCount_compiledExpr ρ groups hfit]
  obtain ⟨⟨w, op, refs, t⟩, hr, he⟩ := List.mem_map.mp h
  simp only [compiledOpsS, List.mem_cons] at hr
  rcases hr with hr | hr
  · simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl, -, -⟩ := hr
    simp only [opAtom, Prod.mk.injEq] at he
    exact absurd he.1 (Fin.ne_of_val_ne (by simp; omega))
  · cases op with
    | read a =>
      obtain ⟨-, -, h3⟩ := layerOpsS_read_count ρ cfg _ _ _ _ _ hr a rfl
      simp only [opAtom, Prod.mk.injEq] at he
      have ht : t = t₀ := congrArg (fun r : TagRefs => r.1.2) he.2
      simp only [Nat.zero_add] at h3
      omega
    | role k =>
      simp only [opAtom, Prod.mk.injEq] at he
      exact absurd he.1 (Fin.ne_of_val_ne (by simp; omega))

/-- An entry of a list read with a default is an entry of the list or the default. -/
theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[i]? with _ | r
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

/-- **The references of a plain role among the operations of layers are zero or the tags of earlier readers**, when
the references of the positions of the word are. -/
theorem layerOpsS_plain_refs : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef) (t : ℕ),
    (∀ r ∈ rs, r.2 = 0 ∨ r.2 < t) → ∀ r ∈ layerOpsS ρ (stdConfig ρ.words) Ls w rs t, ∀ k, r.2.1 = .role k →
      isPlain k = true → ∀ x ∈ refsNat r.2.2.1, x = 0 ∨ x < t + readCount Ls
  | [], _, _, _, _, r, hr, _, _, _ => by simp [layerOpsS] at hr
  | ⟨pos, .read b⟩ :: rest, w, rs, t, hrs, r, hr, k, hk, hp => by
    simp only [layerOpsS, List.mem_cons] at hr
    rcases hr with rfl | hr
    · cases hk
    · have hrs' : ∀ r ∈ rs.set pos (false, t), r.2 = 0 ∨ r.2 < t + 1 := by
        intro r' hr'
        rcases List.mem_or_eq_of_mem_set hr' with h | rfl
        · rcases hrs r' h with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        · exact Or.inr (by simp)
      intro x hx
      rcases layerOpsS_plain_refs rest w _ (t + 1) hrs' r hr k hk hp x hx with h | h
      · exact Or.inl h
      · exact Or.inr (by simp only [readCount]; omega)
  | ⟨pos, .role k'⟩ :: rest, w, rs, t, hrs, r, hr, k, hk, hp => by
    have hin : ∀ r' ∈ inRefs pos k'.input.length rs, r'.2 = 0 ∨ r'.2 < t := fun r' hr' =>
      hrs r' (List.mem_of_mem_drop (List.mem_of_mem_take hr'))
    have hget : ∀ i, ((inRefs pos k'.input.length rs).getD i (false, 0)).2 = 0 ∨
        ((inRefs pos k'.input.length rs).getD i (false, 0)).2 < t := fun i => by
      rcases getD_mem_or (inRefs pos k'.input.length rs) i (false, 0) with h | h
      · exact hin _ h
      · rw [h]; exact Or.inl rfl
    simp only [layerOpsS, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp only [LayerOp.role.injEq] at hk
      subst hk
      intro x hx
      simp only [stdConfig, plainIdx, backIdx, fwdIdx, hp, ↓reduceIte, List.map_nil, List.append_nil] at hx
      by_cases hl : (sortIdx k').map (fun i => (inRefs pos k'.input.length rs).getD i (false, 0)) = []
      · rw [hl] at hx
        simp only [refsNat, takeRefs, List.getD_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact Or.inl rfl
      · obtain ⟨r', hr', rfl⟩ := refsNat_takeRefs hl x hx
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr'
        rcases hget i with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
    · have hrs' : ∀ r ∈ rs.take pos ++ (stdConfig ρ.words).out k' (inRefs pos k'.input.length rs) t ++
          rs.drop (pos + k'.input.length), r.2 = 0 ∨ r.2 < t := by
        intro r' hr'
        simp only [List.mem_append] at hr'
        rcases hr' with (h | h) | h
        · exact hrs r' (List.mem_of_mem_take h)
        · simp only [stdConfig, List.mem_map] at h
          obtain ⟨o, -, rfl⟩ := h
          cases o with
          | none => exact Or.inl rfl
          | some i => exact hget i
        · exact hrs r' (List.mem_of_mem_drop h)
      intro x hx
      rcases layerOpsS_plain_refs rest _ _ t hrs' r hr k hk hp x hx with h | h
      · exact Or.inl h
      · exact Or.inr (by simp only [readCount]; omega)

/-- **Every reference of a plain role of the compiled expression points to a tag of the expression.** -/
theorem compiledAtomsS_plain_refs_lt (hinj : Function.Injective ρ.coupon) (groups : List (Group N W))
    (hadm : ∀ g ∈ groups, g.Admissible)
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (k : CompiledRole N W) (hp : isPlain k = true) (refs : TagRefs)
    (ha : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ compiledAtomsS ρ (stdConfig ρ.words) groups) :
    ∀ x ∈ refsNat refs, x < tagCount (compiledExpr ρ groups) := by
  have hpos := readCount_pos_of_fit ρ.words groups hadm hfit
  rw [tagCount_compiledExpr ρ groups hfit]
  obtain ⟨⟨w, op, rs, t⟩, hr, he⟩ := List.mem_map.mp ha
  simp only [compiledOpsS, List.mem_cons] at hr
  rcases hr with hr | hr
  · simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl, rfl, -⟩ := hr
    simp only [opAtom, Prod.mk.injEq] at he
    have h := hinj (Fin.castAdd_injective _ _ he.1)
    subst h
    simp [isPlain] at hp
  · cases op with
    | read a =>
      simp only [opAtom, Prod.mk.injEq] at he
      exact absurd he.1 (Fin.ne_of_val_ne (by simp; omega))
    | role k' =>
      simp only [opAtom, Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      have hk' : k' = k := hinj (Fin.castAdd_injective _ _ h1)
      subst hk'
      intro x hx
      have := layerOpsS_plain_refs ρ _ _ _ _ (fun r hr => by simp at hr; subst hr; exact Or.inl rfl) _ hr k' rfl hp
        x hx
      omega

end Ops

/-! ## The positions of the code legs of the configured data -/

open Matrix LabelProp SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary CodeLegs

section LegIdx

variable {A : Type} {n : ℕ} {inp out : A → List (Fin n)} (legs : A → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)

/-- **The positions of the legs of an expression are positions of the legs of its atoms.** -/
theorem posIdx_prop (P : ℕ → Prop) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    (∀ a ∈ PExpr.atoms e, ∀ i, P (idx a i)) → ∀ j, P (posIdx legs idx e j)
  | _, _, .atom a, h, j => h a (by simp [PExpr.atoms]) j
  | _, _, .id _, _, j => j.elim0
  | _, _, .comp f g, h, j =>
    appendR_mem P _ _ (posIdx_prop P g fun a ha => h a (List.mem_append_right _ ha))
      (posIdx_prop P f fun a ha => h a (List.mem_append_left _ ha)) j
  | _, _, .tensor f g, h, j =>
    appendR_mem P _ _ (posIdx_prop P f fun a ha => h a (List.mem_append_left _ ha))
      (posIdx_prop P g fun a ha => h a (List.mem_append_right _ ha)) j

end LegIdx

/-- A tag read by a reference is among the references. -/
theorem refIdxTag_mem (refs : TagRefs) (m : ℕ) : refIdxTag refs m ∈ refsNat refs := by
  rcases m with _ | _ | m <;> simp [refIdxTag, refsNat]

section Cfg

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin T.letters → ι)
  (rq : ∀ y : Fin T.letters, Mat F.dim (ofList (someL σ') [y])
    (.tensor (ofList (someL σ') [y]) (kWord (ι := ι) 1)))
  (hrq : ∀ y, RReal (rq y))
  (Qc : ∀ y : Fin T.letters, PIdx Dp (kWord (ι := ι) 1) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [y]) b c) (Φ.Idx (ofList (someL σ') [y]) b c) ℂ)
  (hQc : ∀ y, LegDecomp C (rq y) (hrq y).mem (Qc y))
  (rqg : ∀ y : Fin T.letters, Mat F.dim (ofList (someL σ') [y])
    (.tensor (ofList (someL σ') [y]) (kWord (ι := ι) 1)))
  (hrqg : ∀ y, RReal (rqg y))
  (Qg : ∀ y : Fin T.letters, PIdx Dp (kWord (ι := ι) 1) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [y]) b c) (Φ.Idx (ofList (someL σ') [y]) b c) ℂ)
  (hQg : ∀ y, LegDecomp C (rqg y) (hrqg y).mem (Qg y)) {O : CodeOps F}
  (hO : OpsLiteral C O)
  (gC : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (ofList (someL σ') ((withReaders T.signature).output a.1)))
  (hgC : ∀ a, RReal (gC a))
  (rd : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1))))
  (hrd : ∀ a, RReal (rd a))
  (pass : ∀ a : RefAtom (withReaders T.signature),
    Mat F.dim (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1)))
      (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) codeLetter))
  (hpass : ∀ a, RReal (pass a)) (hP : ∀ a, Passage C (pass a) (hpass a).mem)

/-- The positions of the configured legs of a role read its references. -/
theorem cfgIdxB_mem (k : CompiledRole N W) (refs : TagRefs) (m : ℕ) (a : CfgAtom T.letters) (i : Fin (cfgLegsB a)) :
    cfgIdxB ρ k refs m a i ∈ refsNat refs := by
  rcases a with ⟨j, y⟩ | b
  · simp only [cfgIdxB]
    split_ifs <;> exact refIdxTag_mem _ _
  · exact i.elim0

/-- **The configured data at an atom of a coupon** by the kind of its role: guarded, plain, or neither. -/
theorem cfgKind_coupon_eq (c : Fin T.signature.coupons) (refs : TagRefs) :
    cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP (Fin.castAdd T.letters c, refs) =
      if isGuardedRole (roleOf c) then
        LegKind.guarded Φ C σ' rq hrq Qc hQc hO (Fin.castAdd T.letters c, refs) (cfgPortIn (roleOf c))
          (cfgPortOut ρ (roleOf c) ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
          (cfgIdxB ρ (roleOf c) refs ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
          (gC _) (hgC _)
      else if isPlain (roleOf c) then
        LegKind.guarded Φ C σ' rq hrq Qc hQc hO (Fin.castAdd T.letters c, refs) (cfgPortIn (roleOf c)) (fun _ => false)
          (cfgIdxB ρ (roleOf c) refs ((withReaders T.signature).input (Fin.castAdd T.letters c)).length)
          (gC _) (hgC _)
      else LegKind.noLeg Φ C σ' (Fin.castAdd T.letters c, refs) (gC _) (hgC _) := by
  unfold cfgKind
  rw [dite_eq_left (show (Fin.castAdd T.letters c).val < T.signature.coupons from c.isLt)]
  simp only [Fin.val_castAdd, Fin.eta]

/-- **The positions of the code legs of the configured data at an atom of a coupon read its references.** -/
theorem cfgKind_coupon_idx_mem (c : Fin T.signature.coupons) (refs : TagRefs) :
    ∀ i, (cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP (Fin.castAdd T.letters c, refs)).idx i ∈
      refsNat refs := by
  rw [cfgKind_coupon_eq]
  by_cases hg : isGuardedRole (roleOf c) = true
  · rw [ite_eq_left hg]
    exact posIdx_prop cfgLegsB _ (fun x => x ∈ refsNat refs) _ fun a _ i => cfgIdxB_mem ρ _ refs _ a i
  · rw [ite_eq_right hg]
    by_cases hp : isPlain (roleOf c) = true
    · rw [ite_eq_left hp]
      exact posIdx_prop cfgLegsB _ (fun x => x ∈ refsNat refs) _ fun a _ i => cfgIdxB_mem ρ _ refs _ a i
    · rw [ite_eq_right hp]
      exact fun i => i.elim0

/-- **The configured data at an atom of a coupon of a role that is neither guarded nor plain has no code leg.** -/
theorem cfgKind_coupon_legs (c : Fin T.signature.coupons) (refs : TagRefs)
    (hg : isGuardedRole (roleOf c) = false) (hp : isPlain (roleOf c) = false) :
    (cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP (Fin.castAdd T.letters c, refs)).legs =
      0 := by
  rw [cfgKind_coupon_eq]
  simp only [hg, hp, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **The code leg of the configured data at a reader reads the tag of its reference.** -/
theorem cfgKind_reader_idx (x : Fin T.letters) (r : TagRefs) :
    ∀ i, (cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP
      (Fin.natAdd T.signature.coupons x, r)).idx i = r.1.2 := by
  have hk : cfgKind ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP
      (Fin.natAdd T.signature.coupons x, r) =
      LegKind.codeLeft Φ C σ' _ (rd _) (hrd _) (pass _) (hpass _) (hP _) := by
    unfold cfgKind
    rw [dite_eq_right (show ¬ (Fin.natAdd T.signature.coupons x).val < T.signature.coupons by simp)]
  rw [hk]
  exact fun _ => rfl

/-- The tag indices read by a coupon are among its references. -/
theorem cfgKindG_coupon_idx_mem (c : Fin T.signature.coupons) (refs : TagRefs) :
    ∀ i, (cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP
      (Fin.castAdd T.letters c, refs)).idx i ∈ refsNat refs := by
  unfold cfgKindG
  by_cases h : gradeAtom roleOf (Fin.castAdd T.letters c, refs) = true
  · rw [ite_eq_left h]
    exact cfgKind_coupon_idx_mem ρ roleOf Φ C σ' rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP c refs
  · rw [ite_eq_right h]
    exact cfgKind_coupon_idx_mem ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP c refs

/-- An unguarded, non-plain coupon reads no code legs. -/
theorem cfgKindG_coupon_legs (c : Fin T.signature.coupons) (refs : TagRefs)
    (hg : isGuardedRole (roleOf c) = false) (hp : isPlain (roleOf c) = false) :
    (cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP
      (Fin.castAdd T.letters c, refs)).legs = 0 := by
  unfold cfgKindG
  by_cases h : gradeAtom roleOf (Fin.castAdd T.letters c, refs) = true
  · rw [ite_eq_left h]
    exact cfgKind_coupon_legs ρ roleOf Φ C σ' rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP c refs hg hp
  · rw [ite_eq_right h]
    exact cfgKind_coupon_legs ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP c refs hg hp

/-- The tag indices read by a reader are its references. -/
theorem cfgKindG_reader_idx (x : Fin T.letters) (r : TagRefs) :
    ∀ i, (cfgKindG ρ roleOf Φ C σ' rq hrq Qc hQc rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP
      (Fin.natAdd T.signature.coupons x, r)).idx i = r.1.2 := by
  unfold cfgKindG
  by_cases h : gradeAtom roleOf (Fin.natAdd T.signature.coupons x, r) = true
  · rw [ite_eq_left h]
    exact cfgKind_reader_idx ρ roleOf Φ C σ' rqg hrqg Qg hQg hO gC hgC rd hrd pass hpass hP x r
  · rw [ite_eq_right h]
    exact cfgKind_reader_idx ρ roleOf Φ C σ' rq hrq Qc hQc hO gC hgC rd hrd pass hpass hP x r

end Cfg

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

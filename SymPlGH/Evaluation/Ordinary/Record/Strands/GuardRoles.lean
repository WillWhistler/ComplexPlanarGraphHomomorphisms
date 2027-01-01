module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardShapes

/-!
# The block conditions of the copy, the splits, the cups, the caps and the edges from the tags of the coordinates

See Lemma 17.27. The block of a guarded role at a configuration and a label (`guardBlk`) satisfies the
block conditions read off by keys (`GuardKeysL`) when the coordinates carry their tags (`TagCoords`), the family at the
points of the tags is the configured family (`hΨ`), the families of the coupons read no tags (`hFc`) and the
coefficients are field elements (`CoefInclusion`). A nonzero entry has its coordinates in the supports of the
projectors of the readers of its ports at the labels its law prescribes (`coords_one_two`, `coords_two_zero`,
`coords_one_one`): its strands sit at the grades of the tags on `A` and at the transitions of the frames from their
left labels on a typed `X` (`xTrs`); the grades of a copy satisfy its grade law when the configured blocks keep the
grade laws of their roles (`GuardLaws`); the block conditions hold whenever the blocks are keyed at their carriers
(`copy_keysK`, …), and the blocks are keyed when the coordinates of two nonzero entries agree off the multiplicity
strands, which the carrier holds: the letter joining the multiplicity strands of a split, a cup and a cap, the
multiplicity letter of an edge (`copy_keys`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Roles

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) {trXL : Bool → J₀ → J₀ → G}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} (κ : Lp.K →+* ℂ) {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ} {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-! ## The constraints and the projectors of the ports -/

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The configuration steps of the copy role. -/
theorem copy_cs (τ : Config d) : roleCs lineR (tagSteps tagTr) ρ.words .copy τ =
    ([some (tagSteps tagTr τ.1)], [some (tagSteps tagTr τ.2.1), some (tagSteps tagTr τ.2.2)]) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The configuration steps of the split role. -/
theorem split_cs (b : Bool) (τ : Config d) : roleCs lineR (tagSteps tagTr) ρ.words (.split b) τ =
    ([some (tagSteps tagTr τ.1)], [some (tagSteps tagTr τ.2.1), some (tagSteps tagTr τ.2.2)]) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The configuration steps of the cup role. -/
theorem cup_cs (b : Bool) (τ : Config d) : roleCs lineR (tagSteps tagTr) ρ.words (.cup b) τ =
    ([some (tagSteps tagTr τ.1)], [some (tagSteps tagTr τ.2.1), some (tagSteps tagTr τ.2.2)]) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The configuration steps of the cap role. -/
theorem cap_cs (b : Bool) (τ : Config d) : roleCs lineR (tagSteps tagTr) ρ.words (.cap b) τ =
    ([some (tagSteps tagTr τ.1), some (tagSteps tagTr τ.2.1)], []) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The configuration steps of the edge role. -/
theorem edge_cs (b : Bool) (τ : Config d) : roleCs lineR (tagSteps tagTr) ρ.words (.edge b) τ =
    ([some (tagSteps tagTr τ.1)], [some (tagSteps tagTr τ.2.1)]) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [NeZero sd] in
/-- **The projector of the first input port of a guarded role with a sort first input letter**, at the first tag. -/
theorem inPort_first (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W)
    (hk : k = .copy ∨ (∃ b, k = .split b) ∨ (∃ b, k = .cup b) ∨ (∃ b, k = .cap b) ∨ ∃ b, k = .edge b)
    (τ : Config d) (x : Fin T.letters) :
    inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 x = Pt x τ.1 := by
  rcases hk with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rw [inProj_guarded ρ roleOf Pt Pg hinj _ rfl τ] <;>
    simp [portProj, portReaders, sortPorts, CompiledRole.input, PosFam.single, projAt, ptAt, refIdxTag, refs₀,
      cfgList, roleProj]

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [NeZero sd] in
/-- The projector of the second input port of a cap, at the second tag. -/
theorem cap_inPort₁ (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) (τ : Config d) (x : Fin T.letters) :
    inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs₀) 1 x = Pt x τ.2.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj _ rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.input, PosFam.single, projAt, ptAt, refIdxTag, refs₀,
      cfgList, roleProj]

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [NeZero sd] in
/-- **The projector of the first output port of a guarded role with one sort input letter**, at the second tag. -/
theorem outPort_first (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W)
    (hk : k = .copy ∨ (∃ b, k = .split b) ∨ (∃ b, k = .cup b) ∨ ∃ b, k = .edge b)
    (τ : Config d) (x : Fin T.letters) :
    outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 x = Pt x τ.2.1 := by
  rcases hk with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rw [outProj_guarded ρ roleOf Pt Pg hinj _ rfl τ] <;>
    simp [portProj, portReaders, sortPorts, CompiledRole.input, CompiledRole.output, nIn, PosFam.single, projAt,
      ptAt, refIdxTag, refs₀, cfgList, roleProj]

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [NeZero sd] in
/-- **The projector of the second output port of a copy, a split and a cup**, at the third tag. -/
theorem outPort_second (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W)
    (hk : k = .copy ∨ (∃ b, k = .split b) ∨ ∃ b, k = .cup b) (τ : Config d) (x : Fin T.letters) :
    outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 x = Pt x τ.2.2 := by
  rcases hk with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rw [outProj_guarded ρ roleOf Pt Pg hinj _ rfl τ] <;>
    simp [portProj, portReaders, sortPorts, CompiledRole.input, CompiledRole.output, nIn, PosFam.single, projAt,
      ptAt, refIdxTag, refs₀, cfgList, roleProj]

/-! ## The copy -/

/-- A nonzero entry of the copy role satisfies the copy condition on its strand tuples. -/
theorem copy_pat (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hGL : GuardLaws ρ roleOf tagTr lineR Pt Pg Fam) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam .copy τ l o i ≠ 0) :
    CopyCond crd (tagTr τ.1, tagTr τ.2.1, tagTr τ.2.2) (tupStrands crd Fr tup o) (tupStrands crd Fr tup i) := by
  obtain ⟨s, s₁, s₂, hs, hs₁₂, hP, hP₁, hP₂, -, -, -⟩ :=
    coords_one_two ρ roleOf tagTr lineR crd Pt Pg Fam TC .copy _ _ _ (isSortT_even ρ) (copy_input ρ _ rfl)
      (copy_output ρ _ rfl) τ (inPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ)
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ) (outPort_second ρ roleOf Pt Pg hinj _ (Or.inl rfl)
          τ) l o i hne
  have g := TC.grade _ s (TC.diag_a hP)
  have g₁ := TC.grade _ s₁ (TC.diag_a hP₁)
  have g₂ := TC.grade _ s₂ (TC.diag_a hP₂)
  refine ⟨hGL.law .copy τ l o i hne, ?_, ?_⟩
  · rw [hs₁₂, g₁, g₂, ofFn_of_eq_two (sOf_even ρ), ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]
  · rw [hs, g, ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]

/-- **The block conditions of a copy read off by keys** (Lemma 17.27), when its blocks are keyed at the carrier
(`hkey`). -/
theorem copy_keysK (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hGL : GuardLaws ρ roleOf tagTr lineR Pt Pg Fam) (c : Fin 3)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy (· = c) (copyPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam .copy (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) .copy c
      (· = c)
      (fun v v₁ v₂ _ => CopyCond crd (tagTr v, tagTr v₁, tagTr v₂)) (copyPos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam .copy (v, v₁, v₂) l) where
  pat v v₁ v₂ l o i h := copy_pat ρ roleOf tagTr lineR crd Pt Pg Fam hinj TC hGL (v, v₁, v₂) l o i h
  keyed := hkey
  sep _ _ _ _ := keysSep_one
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon .copy), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR .copy (v, v₁, v₂) l) o i
  blk refs h t p q hlaw := guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj .copy rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj .copy rfl
    (fun τ => hin_one ρ roleOf tagTr lineR Pt Pg TC .copy _ (isSortT_even ρ) (copy_input ρ _ rfl) τ
      (congrArg Prod.fst (copy_cs ρ tagTr lineR τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ))
    (fun τ => hout_two ρ roleOf tagTr lineR Pt Pg TC .copy _ _ (isSortT_even ρ) (isSortT_even ρ)
      (copy_output ρ _ rfl) τ (congrArg Prod.snd (copy_cs ρ tagTr lineR τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ) (outPort_second ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ))
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj .copy rfl hΨ hFc
    (fun τ => hin_one ρ roleOf tagTr lineR Pt Pg TC .copy _ (isSortT_even ρ) (copy_input ρ _ rfl) τ
      (congrArg Prod.fst (copy_cs ρ tagTr lineR τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ))
    (fun τ => hout_two ρ roleOf tagTr lineR Pt Pg TC .copy _ _ (isSortT_even ρ) (isSortT_even ρ)
      (copy_output ρ _ rfl) τ (congrArg Prod.snd (copy_cs ρ tagTr lineR τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ) (outPort_second ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ))
    refs h

/-! ## The splits -/

/-- A nonzero entry of the split role satisfies the split condition on its strand tuples. -/
theorem split_pat (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (b : Bool) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.split b) τ l o i ≠ 0) :
    SplitCond crd (xTrs tagTr lineR trXL l (.split b) τ) (tupStrands crd Fr tup o) (tupStrands crd Fr tup i) := by
  obtain ⟨s, s₁, s₂, hs, hs₁₂, hP, hP₁, hP₂, hl, hl₁, -⟩ :=
    coords_one_two ρ roleOf tagTr lineR crd Pt Pg Fam TC (.split b) _ _ _ (isSortT_odd ρ b) (split_input ρ b)
      (split_output ρ b) τ (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) τ)
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) τ) (outPort_second ρ roleOf Pt Pg hinj _ (Or.inr
          (Or.inl ⟨b, rfl⟩)) τ) l o i hne
  have g := TC.gradeX_on b _ s hP
  have g₁ := TC.gradeX_on b _ s₁ hP₁
  have g₂ := TC.grade _ s₂ (TC.diag_a hP₂)
  rw [hl] at g
  rw [hl₁] at g₁
  refine ⟨?_, ?_⟩
  · rw [hs₁₂, g₁, g₂, ofFn_of_eq_four (sOf_odd ρ b), ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]
  · rw [hs, g, ofFn_of_eq_four (sOf_odd ρ b)]
    simp [crdAt, crdIdx_crd]

/-- **The block conditions of a split read off by keys** (Lemma 17.27), when its blocks are keyed at the carrier
(`hkey`). -/
theorem split_keysK (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt) (b : Bool)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy (· = if b then 2 else 1) (splitPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.split b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.split b) (if b then 2 else 1)
      (· = if b then 2 else 1)
      (fun v v₁ v₂ l => SplitCond crd (xTrs tagTr lineR trXL l (.split b) (v, v₁, v₂))) (splitPos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.split b) (v, v₁, v₂) l) where
  pat v v₁ v₂ l o i h := split_pat ρ roleOf tagTr lineR crd Pt Pg Fam hinj TC b (v, v₁, v₂) l o i h
  keyed := hkey
  sep _ _ _ _ := keysSep_one
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon (.split b)), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR (.split b) (v, v₁, v₂) l) o i
  blk refs h t p q hlaw := guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.split b) rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj (.split b) rfl
    (fun τ => hin_one ρ roleOf tagTr lineR Pt Pg TC (.split b) _ (isSortT_odd ρ b) (split_input ρ b) τ
      (congrArg Prod.fst (split_cs ρ tagTr lineR b τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b,
          rfl⟩)) τ))
    (fun τ => hout_two ρ roleOf tagTr lineR Pt Pg TC (.split b) _ _ (isSortT_odd ρ b) (isSortT_even ρ)
      (split_output ρ b) τ (congrArg Prod.snd (split_cs ρ tagTr lineR b τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) τ) (outPort_second ρ roleOf Pt Pg hinj _
          (Or.inr (Or.inl ⟨b, rfl⟩)) τ))
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj (.split b) rfl hΨ hFc
    (fun τ => hin_one ρ roleOf tagTr lineR Pt Pg TC (.split b) _ (isSortT_odd ρ b) (split_input ρ b) τ
      (congrArg Prod.fst (split_cs ρ tagTr lineR b τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b,
          rfl⟩)) τ))
    (fun τ => hout_two ρ roleOf tagTr lineR Pt Pg TC (.split b) _ _ (isSortT_odd ρ b) (isSortT_even ρ)
      (split_output ρ b) τ (congrArg Prod.snd (split_cs ρ tagTr lineR b τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) τ) (outPort_second ρ roleOf Pt Pg hinj _
          (Or.inr (Or.inl ⟨b, rfl⟩)) τ))
    refs h

/-! ## The cups -/

/-- A nonzero entry of the cup role satisfies the cup condition on its strand tuples. -/
theorem cup_pat (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (b : Bool) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cup b) τ l o i ≠ 0) :
    CupCond crd (xTrs tagTr lineR trXL l (.cup b) τ) (tupStrands crd Fr tup o) (tupStrands crd Fr tup i) := by
  obtain ⟨s, s₁, s₂, hs, hs₁₂, hP, hP₁, hP₂, -, hl₁, hl₂⟩ :=
    coords_one_two ρ roleOf tagTr lineR crd Pt Pg Fam TC (.cup b) _ _ _ (isSortT_odd ρ b) (cup_input ρ b)
      (cup_output ρ b) τ (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) τ)
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) τ) (outPort_second ρ roleOf Pt Pg hinj _
          (Or.inr (Or.inr ⟨b, rfl⟩)) τ) l o i hne
  have g := TC.grade _ s (TC.diag_a hP)
  have g₁ := TC.gradeX_on b _ s₁ hP₁
  have g₂ := TC.gradeX_on (!b) _ s₂ hP₂
  rw [hl₁] at g₁
  rw [hl₂] at g₂
  refine ⟨?_, ?_⟩
  · rw [hs₁₂, g₁, g₂, ofFn_of_eq_four (sOf_odd ρ b), ofFn_of_eq_four (sOf_odd ρ (!b))]
    simp [crdAt, crdIdx_crd]
  · rw [hs, g, ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]

/-- **The block conditions of a cup of two odd letters read off by keys** (Lemma 17.27), when its blocks are keyed at
the carrier (`hkey`). -/
theorem cup_keysK (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (b : Bool)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy (· = if b then 3 else 2) (cupPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cup b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.cup b) (if b then 3 else 2)
      (· = if b then 3 else 2)
      (fun v v₁ v₂ l => CupCond crd (xTrs tagTr lineR trXL l (.cup b) (v, v₁, v₂))) (cupPos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cup b) (v, v₁, v₂) l) where
  pat v v₁ v₂ l o i h := cup_pat ρ roleOf tagTr lineR crd Pt Pg Fam hinj TC b (v, v₁, v₂) l o i h
  keyed := hkey
  sep _ _ _ _ := keysSep_one
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR (.cup b) (v, v₁, v₂) l) o i
  blk refs h t p q hlaw := guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.cup b) rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj (.cup b) rfl
    (fun τ => hin_one ρ roleOf tagTr lineR Pt Pg TC (.cup b) _ (isSortT_even ρ) (cup_input ρ b) τ
      (congrArg Prod.fst (cup_cs ρ tagTr lineR b τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b,
          rfl⟩))) τ))
    (fun τ => hout_two ρ roleOf tagTr lineR Pt Pg TC (.cup b) _ _ (isSortT_odd ρ b) (isSortT_odd ρ (!b))
      (cup_output ρ b) τ (congrArg Prod.snd (cup_cs ρ tagTr lineR b τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) τ) (outPort_second ρ roleOf Pt Pg hinj _
          (Or.inr (Or.inr ⟨b, rfl⟩)) τ))
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj (.cup b) rfl hΨ hFc
    (fun τ => hin_one ρ roleOf tagTr lineR Pt Pg TC (.cup b) _ (isSortT_even ρ) (cup_input ρ b) τ
      (congrArg Prod.fst (cup_cs ρ tagTr lineR b τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b,
          rfl⟩))) τ))
    (fun τ => hout_two ρ roleOf tagTr lineR Pt Pg TC (.cup b) _ _ (isSortT_odd ρ b) (isSortT_odd ρ (!b))
      (cup_output ρ b) τ (congrArg Prod.snd (cup_cs ρ tagTr lineR b τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) τ) (outPort_second ρ roleOf Pt Pg hinj _
          (Or.inr (Or.inr ⟨b, rfl⟩)) τ))
    refs h

/-! ## The caps -/

/-- A nonzero entry of the cap role satisfies the cap condition on its strand tuples. -/
theorem cap_pat (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (b : Bool) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cap b) τ l o i ≠ 0) :
    CapCond crd (xTrs tagTr lineR trXL l (.cap b) τ) (tupStrands crd Fr tup o) (tupStrands crd Fr tup i) := by
  obtain ⟨s₁, s₂, hs₁₂, hs₀, hP₁, hP₂, hl₁, hl₂⟩ :=
    coords_two_zero ρ roleOf tagTr lineR crd Pt Pg Fam TC (.cap b) _ _ (isSortT_odd ρ b) (cap_input ρ b)
      (cap_output ρ b) τ (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))) τ)
      (cap_inPort₁ ρ roleOf Pt Pg hinj b τ) l o i hne
  have g₁ := TC.gradeX_on b _ s₁ hP₁
  have g₂ := TC.gradeX_on (!b) _ s₂ hP₂
  rw [hl₁] at g₁
  rw [hl₂] at g₂
  refine ⟨hs₀, ?_⟩
  rw [hs₁₂, g₁, g₂, ofFn_of_eq_four (sOf_odd ρ b), ofFn_of_eq_four (sOf_odd ρ (!b))]
  simp [crdAt, crdIdx_crd]

/-- **The block conditions of a cap of two odd letters read off by keys** (Lemma 17.27), when its blocks are keyed at
the carrier (`hkey`). -/
theorem cap_keysK (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (b : Bool)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy (· = if b then 1 else 2) (capPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cap b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.cap b) (if b then 1 else 2)
      (· = if b then 1 else 2)
      (fun v v₁ v₂ l => CapCond crd (xTrs tagTr lineR trXL l (.cap b) (v, v₁, v₂))) (capPos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cap b) (v, v₁, v₂) l) where
  pat v v₁ v₂ l o i h := cap_pat ρ roleOf tagTr lineR crd Pt Pg Fam hinj TC b (v, v₁, v₂) l o i h
  keyed := hkey
  sep _ _ _ _ := keysSep_one
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR (.cap b) (v, v₁, v₂) l) o i
  blk refs h t p q hlaw := guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.cap b) rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj (.cap b) rfl
    (fun τ => hin_two ρ roleOf tagTr lineR Pt Pg TC (.cap b) _ _ (isSortT_odd ρ b) (isSortT_odd ρ (!b))
      (cap_input ρ b) τ (congrArg Prod.fst (cap_cs ρ tagTr lineR b τ))
      (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))) τ) (cap_inPort₁ ρ roleOf Pt Pg
          hinj b τ))
    (fun τ q _ _ _ => hout_zero ρ tagTr lineR (.cap b) τ (congrArg Prod.snd (cap_cs ρ tagTr lineR b τ)) q)
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj (.cap b) rfl hΨ hFc
    (fun τ => hin_two ρ roleOf tagTr lineR Pt Pg TC (.cap b) _ _ (isSortT_odd ρ b) (isSortT_odd ρ (!b))
      (cap_input ρ b) τ (congrArg Prod.fst (cap_cs ρ tagTr lineR b τ))
      (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))) τ) (cap_inPort₁ ρ roleOf Pt Pg
          hinj b τ))
    (fun τ q _ _ _ => hout_zero ρ tagTr lineR (.cap b) τ (congrArg Prod.snd (cap_cs ρ tagTr lineR b τ)) q)
    refs h

/-! ## The edges -/

/-- A nonzero entry of the edge role satisfies the edge condition on its strand tuples. -/
theorem edge_pat (hinj : ∀ k, roleOf (ρ.coupon k) = k) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (b : Bool) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.edge b) τ l o i ≠ 0) :
    EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) τ) (tupStrands crd Fr tup o) (tupStrands crd Fr tup i) := by
  obtain ⟨s, s', hs, hs', hP, hP', hl, hl'⟩ :=
    coords_one_one ρ roleOf tagTr lineR crd (Fr := Fr) (tup := tup) Pt Pg Fam (.edge b) _ _ (edge_input ρ b)
      (edge_output ρ b) τ
      (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩)))) τ)
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩))) τ) l o i hne
  have g := TC.gradeX_on b _ s hP
  have g' := TC.gradeX_on b _ s' hP'
  rw [hl] at g
  rw [hl'] at g'
  refine ⟨?_, ?_⟩
  · rw [hs', g', ofFn_of_eq_four (sOf_odd ρ b)]
    simp [crdAt, crdIdx_crd]
  · rw [hs, g, ofFn_of_eq_four (sOf_odd ρ b)]
    simp [crdAt, crdIdx_crd]

/-- **The block conditions of an edge read off by a set of keys** (Lemma 17.27), when its signed blocks are keyed at
the keys `key` (`hkey`) with rank one at every key besides the carrier (`hsep`). -/
theorem edge_keysK (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (b : Bool) (key : Fin 4 → Prop)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy key (edgePos crd)
      (fun o i => κ (edgeSign par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.edge b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsep : ∀ v v₁ v₂ l, KeysSep key (if b then 2 else 1) (edgePos crd)
      (fun o i => κ (edgeSign par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.edge b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.edge b) (if b then 2 else 1) key
      (fun v v₁ v₂ l => EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) (v, v₁, v₂))) (edgePos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.edge b) (v, v₁, v₂) l)
      (fun v v₁ v₂ l o i => κ (edgeSign par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.edge b) (v, v₁, v₂) l o i) where
  pat v v₁ v₂ l o i h := edge_pat ρ roleOf tagTr lineR crd Pt Pg Fam hinj TC b (v, v₁, v₂) l o i h
  keyed := hkey
  sep := hsep
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR (.edge b) (v, v₁, v₂) l) o i
  blk refs h t p q hlaw := guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.edge b) rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj (.edge b) rfl
    (fun τ => hin_one ρ roleOf tagTr lineR Pt Pg TC (.edge b) _ (isSortT_odd ρ b) (edge_input ρ b) τ
      (congrArg Prod.fst (edge_cs ρ tagTr lineR b τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨b, rfl⟩)))) τ))
    (fun τ => hout_one ρ roleOf tagTr lineR Pt Pg TC (.edge b) _ (isSortT_odd ρ b) (edge_output ρ b) τ
      (congrArg Prod.snd (edge_cs ρ tagTr lineR b τ)) (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr ⟨b,
          rfl⟩))) τ))
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj (.edge b) rfl hΨ hFc
    (fun τ => hin_one ρ roleOf tagTr lineR Pt Pg TC (.edge b) _ (isSortT_odd ρ b) (edge_input ρ b) τ
      (congrArg Prod.fst (edge_cs ρ tagTr lineR b τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨b, rfl⟩)))) τ))
    (fun τ => hout_one ρ roleOf tagTr lineR Pt Pg TC (.edge b) _ (isSortT_odd ρ b) (edge_output ρ b) τ
      (congrArg Prod.snd (edge_cs ρ tagTr lineR b τ)) (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr ⟨b,
          rfl⟩))) τ))
    refs h

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

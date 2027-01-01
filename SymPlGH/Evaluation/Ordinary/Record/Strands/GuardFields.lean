module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardRoles

/-!
# The block conditions of the fields and the leaves from the tags of the coordinates

See Lemma 17.27. The block of a field insertion, an odd field and an odd leaf at a configuration and a
label (`guardBlk`) satisfies the block conditions read off by keys (`GuardKeysL`) when the coordinates carry their tags
(`TagCoords`) and the lines have one coordinate at each pair of labels they join (`LineDims`): a nonzero entry has its
line from the label through the step of the line and its letters in the supports of the projectors of the readers of
its ports (`coords_line_one`, `coords_line_zero`); the strands of the line sit at the unit transition, those of `A` at
the grades of the tags and those of a typed `X` at the transitions of their frames from their left labels (`xTrs`).
The block conditions hold whenever the blocks are keyed at their carriers (`evenField_keysK`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Fields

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
/-- The configuration steps of the even field role. -/
theorem evenField_cs (r : Fin N) (τ : Config d) : roleCs lineR (tagSteps tagTr) ρ.words (.evenField r) τ =
    ([some (lineR (r, false)), some (tagSteps tagTr τ.1)], [some (tagSteps tagTr τ.2.1)]) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The configuration steps of the odd field role. -/
theorem oddField_cs (r : Fin N) (b : Bool) (τ : Config d) : roleCs lineR (tagSteps tagTr) ρ.words (.oddField r b) τ =
    ([some (lineR (r, !b)), some (tagSteps tagTr τ.1)], [some (tagSteps tagTr τ.2.1)]) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The configuration steps of the odd leaf role. -/
theorem oddLeaf_cs (r : Fin N) (b : Bool) (τ : Config d) : roleCs lineR (tagSteps tagTr) ρ.words (.oddLeaf r b) τ =
    ([some (lineR (r, b)), some (tagSteps tagTr τ.1)], []) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [NeZero sd] in
/-- **The projector of the input port of a role reading a line and a letter**, at the first tag. -/
theorem inPort_line (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W)
    (hk : (∃ r, k = .evenField r) ∨ (∃ r b, k = .oddField r b) ∨ ∃ r b, k = .oddLeaf r b)
    (τ : Config d) (x : Fin T.letters) :
    inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 x = Pt x τ.1 := by
  rcases hk with ⟨r, rfl⟩ | ⟨r, b, rfl⟩ | ⟨r, b, rfl⟩ <;>
    rw [inProj_guarded ρ roleOf Pt Pg hinj _ rfl τ] <;>
    simp [portProj, portReaders, sortPorts, CompiledRole.input, PosFam.single, projAt, ptAt, refIdxTag, refs₀,
      cfgList, roleProj]

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] [NeZero sd] in
/-- **The projector of the output port of a field**, at the second tag. -/
theorem outPort_field (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W)
    (hk : (∃ r, k = .evenField r) ∨ ∃ r b, k = .oddField r b) (τ : Config d) (x : Fin T.letters) :
    outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 x = Pt x τ.2.1 := by
  rcases hk with ⟨r, rfl⟩ | ⟨r, b, rfl⟩ <;>
    rw [outProj_guarded ρ roleOf Pt Pg hinj _ rfl τ] <;>
    simp [portProj, portReaders, sortPorts, CompiledRole.input, CompiledRole.output, nIn, PosFam.single, projAt,
      ptAt, refIdxTag, refs₀, cfgList, roleProj]

/-! ## The field insertion -/

/-- A nonzero entry of the even field role satisfies the even field condition on its strand tuples. -/
theorem evenField_pat (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (r : Fin N) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField
        r)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField
        r)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.evenField r) τ l o i ≠ 0) :
    EvenFieldCond crd (tagTr τ.1, tagTr τ.2.1, tagTr τ.2.2) 1 (tupStrands crd Fr tup o)
      (tupStrands crd Fr tup i) := by
  obtain ⟨s₀, s, s', hs, hs', hP, hP', hl₀, hl, hl'⟩ :=
    coords_line_one ρ roleOf tagTr lineR crd (Fr := Fr) (tup := tup) Pt Pg Fam hL (.evenField r) (r, false) _ _
      (evenField_input ρ r) (evenField_output ρ r) τ
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inl ⟨r, rfl⟩) τ) (outPort_field ρ roleOf Pt Pg hinj _ (Or.inl ⟨r, rfl⟩)
          τ) l o i hne
  have g := TC.grade _ s (TC.diag_a hP)
  have g' := TC.grade _ s' (TC.diag_a hP')
  refine ⟨?_, ?_⟩
  · rw [hs', g', ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]
  · rw [hs, TC.lineGrade (r, false) s₀, g, ofFn_of_eq_two (sOf_ofLine ρ (r, false)), ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]

/-- **The block conditions of a field insertion read off by keys** (Lemma 17.27), when its blocks are keyed at the
keys `key` (`hkey`) with rank one besides the carrier (`hsep`). -/
theorem evenField_keysK (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (r : Fin N) (c : Fin 3) (key : Fin 3 → Prop)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy key (evenFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.evenField r) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsep : ∀ v v₁ v₂ l, KeysSep key c (evenFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.evenField r) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.evenField r) c key
      (fun v v₁ v₂ _ => EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1) (evenFieldPos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.evenField r) (v, v₁, v₂) l) where
  pat v v₁ v₂ l o i h := evenField_pat ρ roleOf tagTr lineR crd Pt Pg Fam hL hinj TC r (v, v₁, v₂) l o i h
  keyed := hkey
  sep := hsep
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR (.evenField r) (v, v₁, v₂) l) o i
  blk refs h t p q hlaw := guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.evenField
      r) rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj (.evenField r) rfl
    (fun τ => hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.evenField r) (r, false) _ (isSortT_even ρ)
      (evenField_input ρ r) τ (congrArg Prod.fst (evenField_cs ρ tagTr lineR r τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inl ⟨r, rfl⟩) τ))
    (fun τ => hout_one ρ roleOf tagTr lineR Pt Pg TC (.evenField r) _ (isSortT_even ρ) (evenField_output ρ r) τ
      (congrArg Prod.snd (evenField_cs ρ tagTr lineR r τ)) (outPort_field ρ roleOf Pt Pg hinj _ (Or.inl ⟨r, rfl⟩) τ))
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj (.evenField r) rfl hΨ hFc
    (fun τ => hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.evenField r) (r, false) _ (isSortT_even ρ)
      (evenField_input ρ r) τ (congrArg Prod.fst (evenField_cs ρ tagTr lineR r τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inl ⟨r, rfl⟩) τ))
    (fun τ => hout_one ρ roleOf tagTr lineR Pt Pg TC (.evenField r) _ (isSortT_even ρ) (evenField_output ρ r) τ
      (congrArg Prod.snd (evenField_cs ρ tagTr lineR r τ)) (outPort_field ρ roleOf Pt Pg hinj _ (Or.inl ⟨r, rfl⟩) τ))
    refs h

/-! ## The odd field -/

/-- A nonzero entry of the odd field role satisfies the odd field condition on its strand tuples. -/
theorem oddField_pat (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (r : Fin N) (b : Bool) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r
        b)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r
        b)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddField r b) τ l o i ≠ 0) :
    OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) τ) 1 (tupStrands crd Fr tup o)
      (tupStrands crd Fr tup i) := by
  obtain ⟨s₀, s, s', hs, hs', hP, hP', -, -, hl'⟩ :=
    coords_line_one ρ roleOf tagTr lineR crd (Fr := Fr) (tup := tup) Pt Pg Fam hL (.oddField r b) (r, !b) _ _
      (oddField_input ρ r b) (oddField_output ρ r b) τ
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨r, b, rfl⟩)) τ) (outPort_field ρ roleOf Pt Pg hinj _ (Or.inr
          ⟨r, b, rfl⟩) τ) l o i hne
  have g := TC.grade _ s (TC.diag_a hP)
  have g' := TC.gradeX_on b _ s' hP'
  rw [hl'] at g'
  refine ⟨?_, ?_⟩
  · rw [hs', g', ofFn_of_eq_four (sOf_odd ρ b)]
    simp [crdAt, crdIdx_crd]
  · rw [hs, TC.lineGrade (r, !b) s₀, g, ofFn_of_eq_two (sOf_ofLine ρ (r, !b)), ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]

/-- **The block conditions of an odd field read off by keys** (Lemma 17.27), when its blocks are keyed at the keys
`key` (`hkey`) with rank one besides the carrier (`hsep`). -/
theorem oddField_keysK (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (r : Fin N) (b : Bool) (key : Fin 4 → Prop)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy key (oddFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddField r b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsep : ∀ v v₁ v₂ l, KeysSep key 3 (oddFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddField r b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.oddField r b) 3 key
      (fun v v₁ v₂ l => OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) (v, v₁, v₂)) 1) (oddFieldPos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddField r b) (v, v₁, v₂) l) where
  pat v v₁ v₂ l o i h := oddField_pat ρ roleOf tagTr lineR crd Pt Pg Fam hL hinj TC r b (v, v₁, v₂) l o i h
  keyed := hkey
  sep := hsep
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR (.oddField r b) (v, v₁, v₂) l) o i
  blk refs h t p q hlaw := guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.oddField r
      b) rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj (.oddField r b) rfl
    (fun τ => hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.oddField r b) (r, !b) _ (isSortT_even ρ)
      (oddField_input ρ r b) τ (congrArg Prod.fst (oddField_cs ρ tagTr lineR r b τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨r, b, rfl⟩)) τ))
    (fun τ => hout_one ρ roleOf tagTr lineR Pt Pg TC (.oddField r b) _ (isSortT_odd ρ b) (oddField_output ρ r b) τ
      (congrArg Prod.snd (oddField_cs ρ tagTr lineR r b τ)) (outPort_field ρ roleOf Pt Pg hinj _ (Or.inr ⟨r, b, rfl⟩)
          τ))
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj (.oddField r b) rfl hΨ hFc
    (fun τ => hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.oddField r b) (r, !b) _ (isSortT_even ρ)
      (oddField_input ρ r b) τ (congrArg Prod.fst (oddField_cs ρ tagTr lineR r b τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨r, b, rfl⟩)) τ))
    (fun τ => hout_one ρ roleOf tagTr lineR Pt Pg TC (.oddField r b) _ (isSortT_odd ρ b) (oddField_output ρ r b) τ
      (congrArg Prod.snd (oddField_cs ρ tagTr lineR r b τ)) (outPort_field ρ roleOf Pt Pg hinj _ (Or.inr ⟨r, b, rfl⟩)
          τ))
    refs h

/-! ## The odd leaf -/

/-- A nonzero entry of the odd leaf role satisfies the odd leaf condition on its strand tuples. -/
theorem oddLeaf_pat (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (r : Fin N) (b : Bool) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r
        b)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r
        b)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddLeaf r b) τ l o i ≠ 0) :
    OddLeafCond crd (xTrs tagTr lineR trXL l (.leaf r b) τ) 1 (tupStrands crd Fr tup o)
      (tupStrands crd Fr tup i) := by
  obtain ⟨s₀, s, hs, hs₀, hP, -, hl⟩ :=
    coords_line_zero ρ roleOf tagTr lineR crd (Fr := Fr) (tup := tup) Pt Pg Fam hL (.oddLeaf r b) (r, b) _
      (oddLeaf_input ρ r b) (oddLeaf_output ρ r b) τ
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr ⟨r, b, rfl⟩)) τ) l o i hne
  have g := TC.gradeX_on b _ s hP
  rw [hl] at g
  refine ⟨hs₀, ?_⟩
  rw [hs, TC.lineGrade (r, b) s₀, g, ofFn_of_eq_two (sOf_ofLine ρ (r, b)), ofFn_of_eq_four (sOf_odd ρ b)]
  simp [crdAt, crdIdx_crd]

/-- **The block conditions of an odd leaf read off by keys** (Lemma 17.27), when its blocks are keyed at the keys
`key` (`hkey`) with rank one besides the carrier (`hsep`). -/
theorem oddLeaf_keysK (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (r : Fin N) (b : Bool) (key : Fin 3 → Prop)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy key (oddLeafPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddLeaf r b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsep : ∀ v v₁ v₂ l, KeysSep key 1 (oddLeafPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddLeaf r b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.oddLeaf r b) 1 key
      (fun v v₁ v₂ l => OddLeafCond crd (xTrs tagTr lineR trXL l (.leaf r b) (v, v₁, v₂)) 1) (oddLeafPos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddLeaf r b) (v, v₁, v₂) l) where
  pat v v₁ v₂ l o i h := oddLeaf_pat ρ roleOf tagTr lineR crd Pt Pg Fam hL hinj TC r b (v, v₁, v₂) l o i h
  keyed := hkey
  sep := hsep
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR (.oddLeaf r b) (v, v₁, v₂) l) o i
  blk refs h t p q hlaw := guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.oddLeaf r
      b) rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj (.oddLeaf r b) rfl
    (fun τ => hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.oddLeaf r b) (r, b) _ (isSortT_odd ρ b)
      (oddLeaf_input ρ r b) τ (congrArg Prod.fst (oddLeaf_cs ρ tagTr lineR r b τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr ⟨r, b, rfl⟩)) τ))
    (fun τ q _ _ _ => hout_zero ρ tagTr lineR (.oddLeaf r b) τ (congrArg Prod.snd (oddLeaf_cs ρ tagTr lineR r b τ)) q)
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj (.oddLeaf r b) rfl hΨ hFc
    (fun τ => hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.oddLeaf r b) (r, b) _ (isSortT_odd ρ b)
      (oddLeaf_input ρ r b) τ (congrArg Prod.fst (oddLeaf_cs ρ tagTr lineR r b τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr ⟨r, b, rfl⟩)) τ))
    (fun τ q _ _ _ => hout_zero ρ tagTr lineR (.oddLeaf r b) τ (congrArg Prod.snd (oddLeaf_cs ρ tagTr lineR r b τ)) q)
    refs h

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

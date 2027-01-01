module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardFields
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ExchKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedRoleConds

/-!
# The block conditions of the line exchanges from the tags of the coordinates

See Lemmas 17.27 and 17.19. A line exchange reads a line and a typed `X` and writes the `X` and the line:
its input port is the `X` at the first tag, its output port the `X` at the second (`exch_inPort`, `exch_outPort`). A
nonzero entry of its block at a configuration and a label has the line from the label through its step, the input `X`
from there to the end of the input in the support of the projector of the first tag, the output `X` from the label in
the support of the projector of the second tag, and the line from there to the end (`coords_exch`). So its strands
sit at the transitions of the frames of the `X` and at the unit transition on the line (`exch_pat`); two nonzero
entries agree off the multiplicity strand of the `X`, the line having one coordinate at each pair of labels
(`exch_const`); and the block, signed by the crossings, satisfies the block conditions read off by keys with the
letter of the multiplicity strand as the carrier (`exch_keys`), as it does whenever it is keyed there (`exch_keysK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Exch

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

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The constraints of a line exchange: the line by its step and the `X` by the first tag on the input, the `X` by
the second tag and the line by its step on the output. -/
theorem exch_cs (ℓ : LineLetter N) (b : Bool) (τ : Config d) :
    roleCs lineR (tagSteps tagTr) ρ.words (.exch ℓ b) τ =
      ([some (lineR ℓ), some (tagSteps tagTr τ.1)], [some (tagSteps tagTr τ.2.1), some (lineR ℓ)]) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

/-- **The projector of the input port of a line exchange**, its `X` at the first tag. -/
theorem exch_inPort (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ : LineLetter N) (b : Bool) (τ : Config d)
    (x : Fin T.letters) :
    inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs₀) 1 x = Pt x τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj _ rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.input, PosFam.single, projAt, ptAt, refIdxTag, refs₀,
    cfgList, roleProj]

/-- **The projector of the output port of a line exchange**, its `X` at the second tag. -/
theorem exch_outPort (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ : LineLetter N) (b : Bool) (τ : Config d)
    (x : Fin T.letters) :
    outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs₀) 0 x = Pt x τ.2.1 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj _ rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.input, CompiledRole.output, nIn, PosFam.single, projAt,
    ptAt, refIdxTag, refs₀, cfgList, roleProj]

omit [NeZero n] in
/-- **The steps of an output of a letter and a line in the support of the projector of the port of the letter.** -/
theorem hout_letter_line (hL : LineDims ρ lineR Φ (someL σ')) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (k : CompiledRole N W) (ℓ : LineLetter N) (x : Fin T.letters) (hx : IsSortT ρ x)
    (hw : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) =
      [x, ρ.letter (CompiledLetter.ofLine ℓ)]) (τ : Config d)
    (hcs : (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 = [some (tagSteps tagTr τ.2.1), some (lineR ℓ)])
    (hQ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1)
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hfit : LabelsFit Φ (someL σ') _ q o)
    (hne : InSupp (posOp _ (outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) o) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 (lab q) := by
  rw [hcs]
  refine stepsOK_of_posOp_eq Φ (someL σ') hw _ _ q o rfl ?_ hfit hne
  intro m hm h hc s hs
  have hm2 : m < 2 := by simpa using hm
  interval_cases m
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    rw [hQ] at hs
    exact TC.step _ _ s hx hs
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
    subst hc
    exact line_step ρ lineR hL ℓ s

omit [NeZero n] in
/-- **The coordinates of a nonzero entry of a line exchange**: the line from the label through its step and the input
`X` from there to the end of the input, in the support of the projector of the first tag; the output `X` from the label
in the support of the projector of the second tag and the line from there to the end. -/
theorem coords_exch (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (ℓ : LineLetter N) (b : Bool) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) τ l o i ≠ 0) :
    ∃ (s₀ : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (s : Fin (pdim Φ (someL σ') (ρ.letter (.odd b)))) (s' : Fin (pdim Φ (someL σ') (ρ.letter (.odd b))))
      (s₀' : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s₀, tupT Φ (someL σ') (sOf ρ) tup _ s₀ j)) ++
          List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s, tupT Φ (someL σ') (sOf ρ) tup _ s j)) ∧
      tupStrands crd Fr tup o =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s', tupT Φ (someL σ') (sOf ρ) tup _ s' j)) ++
          List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s₀', tupT Φ (someL σ') (sOf ρ) tup _ s₀' j)) ∧
      InSupp (Pt (ρ.letter (.odd b)) τ.1) s ∧ InSupp (Pt (ρ.letter (.odd b)) τ.2.1) s' ∧
      coordLabels Φ (someL σ') _ s₀ = (l, lineR ℓ • l) ∧
      coordLabels Φ (someL σ') _ s = (lineR ℓ • l, endOf ρ tagTr lineR (.exch ℓ b) τ l) ∧
      coordLabels Φ (someL σ') _ s' = (l, (tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l) ∧
      coordLabels Φ (someL σ') _ s₀' =
        ((tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l, endOf ρ tagTr lineR (.exch ℓ b) τ l) := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs₀) l (endOf ρ tagTr lineR (.exch ℓ b) τ l) o i hne
  obtain ⟨s₀, s, hs, hl₀, hl₁, -, hsP⟩ :=
    word_two_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _ (exch_input ρ ℓ b) _ i p hpf hi
  obtain ⟨s', s₀', hs', hl', hl₀', hsQ, -⟩ :=
    word_two_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _ (exch_output ρ ℓ b) _ o q hqf ho
  rw [exch_inPort ρ roleOf Pt Pg hinj ℓ b τ] at hsP
  rw [exch_outPort ρ roleOf Pt Pg hinj ℓ b τ] at hsQ
  have st₀ := line_step ρ lineR hL ℓ s₀
  rw [hl₀, lab_zero, hp0] at st₀
  dsimp only at st₀
  have st' := TC.step _ _ s' (isSortT_odd ρ b) hsQ
  rw [hl', lab_zero, hq0] at st'
  dsimp only at st'
  refine ⟨s₀, s, s', s₀', hs, hs', hsP, hsQ, ?_, ?_, ?_, ?_⟩
  · rw [hl₀, lab_zero, hp0, st₀]
  · rw [hl₁, st₀, lab_eq_last p 2 (by rw [exch_input ρ ℓ b]; rfl), hpl]
  · rw [hl', lab_zero, hq0, st']
  · rw [hl₀', st', lab_eq_last q 2 (by rw [exch_output ρ ℓ b]; rfl), hql]

/-- The block pattern of the exchange role. -/
theorem exch_pat (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (ℓ : LineLetter N) (b : Bool) (τ : Config d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) τ l o i ≠ 0) :
    ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) τ) 1 (tupStrands crd Fr tup o) (tupStrands crd Fr tup i) := by
  obtain ⟨s₀, s, s', s₀', hs, hs', hP, hP', hl₀, hl, hl', hl₀'⟩ :=
    coords_exch ρ roleOf tagTr lineR crd Pt Pg Fam hL hinj TC ℓ b τ l o i hne
  have g := TC.gradeX_on b _ s hP
  have g' := TC.gradeX_on b _ s' hP'
  rw [hl] at g
  rw [hl'] at g'
  refine ⟨?_, ?_⟩
  · rw [hs', g', TC.lineGrade ℓ s₀', ofFn_of_eq_four (sOf_odd ρ b), ofFn_of_eq_two (sOf_ofLine ρ ℓ)]
    simp [crdAt, crdIdx_crd]
  · rw [hs, g, TC.lineGrade ℓ s₀, ofFn_of_eq_two (sOf_ofLine ρ ℓ), ofFn_of_eq_four (sOf_odd ρ b)]
    simp [crdAt, crdIdx_crd]

/-- **The block conditions of a line exchange read off by a set of keys** (Lemma 17.27), when its signed blocks are
keyed at the keys `key` (`hkey`) with rank one at every key besides the carrier (`hsep`). -/
theorem exch_keysK (par : Fin sd → ZMod 2) (hL : LineDims ρ lineR Φ (someL σ')) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (ℓ : LineLetter N) (b : Bool) (key : Fin 6 → Prop)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hkey : ∀ v v₁ v₂ l, KeyedBy key (exchPos crd)
      (fun o i => κ (exchSg par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsep : ∀ v v₁ v₂ l, KeysSep key (if b then 2 else 1) (exchPos crd)
      (fun o i => κ (exchSg par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.exch ℓ b) (if b then 2 else 1) key
      (fun v v₁ v₂ l => ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) (v, v₁, v₂)) 1) (exchPos crd)
      (fun v v₁ v₂ l => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) (v, v₁, v₂) l)
      (fun v v₁ v₂ l o i => κ (exchSg par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i) where
  pat v v₁ v₂ l o i h := exch_pat ρ roleOf tagTr lineR crd Pt Pg Fam hL hinj TC ℓ b (v, v₁, v₂) l o i h
  keyed := hkey
  sep := hsep
  incl v v₁ v₂ l o i := hCI (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs₀) (cfgList (v, v₁, v₂)) l
    (endOf ρ tagTr lineR (.exch ℓ b) (v, v₁, v₂) l) o i
  blk refs h t p q hlaw :=
    guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.exch ℓ b) rfl hΨ hFc refs h t p q hlaw
  fit refs _ t p q hlaw o i h := guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj (.exch ℓ b) rfl
    (fun τ => hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.exch ℓ b) ℓ _ (isSortT_odd ρ b) (exch_input ρ ℓ b) τ
      (congrArg Prod.fst (exch_cs ρ tagTr lineR ℓ b τ)) (exch_inPort ρ roleOf Pt Pg hinj ℓ b τ))
    (fun τ => hout_letter_line ρ roleOf tagTr lineR Pt Pg hL TC (.exch ℓ b) ℓ _ (isSortT_odd ρ b)
      (exch_output ρ ℓ b) τ (congrArg Prod.snd (exch_cs ρ tagTr lineR ℓ b τ))
      (exch_outPort ρ roleOf Pt Pg hinj ℓ b τ))
    refs t p q hlaw o i h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj (.exch ℓ b) rfl hΨ hFc
    (fun τ => hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.exch ℓ b) ℓ _ (isSortT_odd ρ b) (exch_input ρ ℓ b) τ
      (congrArg Prod.fst (exch_cs ρ tagTr lineR ℓ b τ)) (exch_inPort ρ roleOf Pt Pg hinj ℓ b τ))
    (fun τ => hout_letter_line ρ roleOf tagTr lineR Pt Pg hL TC (.exch ℓ b) ℓ _ (isSortT_odd ρ b)
      (exch_output ρ ℓ b) τ (congrArg Prod.snd (exch_cs ρ tagTr lineR ℓ b τ))
      (exch_outPort ρ roleOf Pt Pg hinj ℓ b τ))
    refs h

end Exch

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

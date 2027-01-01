module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutSectors
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardRoles
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardCounit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardFields
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyStrands
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FieldFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RootFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The read legs of `A` of the configured family, role by role

At a guarded group $P,Q$ are its input and output support projectors, and the coordinates restrict to the read
projections; at the blocks of type Q, the twist of a corner of `A`; the tags and labels, hence the twists of the legs
of `A`, are fixed before the bits are summed (Lemmas 17.26 and 17.27).

A nonzero entry of the configured family has its coordinates in the supports of the projectors of the tags its
references read, at labels fitting a path between the outer labels (`cfgFamily_ports`). At a guarded role and at the
input of a collected block every leg of `A` is read so: its coordinate lies in the support of the projector of a tag
of the configuration, with a first label fixed by the outer label and the steps before it (`PortA`; `copy_portA`,
`split_portA`, `cup_portA`, `counit_portA`, `field_portA`, `block_portA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Ports

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (Pt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The sets of the read legs of `A`**: at the `m`-th position a coordinate of `A` lies in the support of the
projector of the tag `vs m`, with first label `ls m`; the coordinates of the other letters are free. -/
def PortA (vs : ℕ → Fin d) (ls : ℕ → J₀) : ℕ → ∀ x : Fin T.letters, Fin (pdim Φ (someL σ') x) → Prop :=
  fun m x s => x = ρ.letter .even → InSupp (Pt x (vs m)) s ∧ (coordLabels Φ (someL σ') x s).1 = ls m

/-- **A word without a letter lies in sets that are free off the letter.** -/
theorem wordIn_of_not_mem (xa : Fin T.letters) :
    ∀ (w : List (Fin T.letters)) (Q : ℕ → ∀ x : Fin T.letters, Fin (pdim Φ (someL σ') x) → Prop)
      (o : WordIdx (pdim Φ (someL σ')) w), (∀ m x s, x ≠ xa → Q m x s) → xa ∉ w → WordIn Q w o
  | [], _, _, _, _ => trivial
  | x :: w, Q, (t, o), hQ, hw => by
    refine ⟨hQ 0 x t fun h => hw (h ▸ List.mem_cons_self), ?_⟩
    exact wordIn_of_not_mem xa w (fun m => Q (m + 1)) o (fun m x s hx => hQ (m + 1) x s hx)
      fun h => hw (List.mem_cons_of_mem _ h)

/-- **A word without `A` lies in the sets of the read legs of `A`.** -/
theorem wordIn_portA_of_not_mem (vs : ℕ → Fin d) (ls : ℕ → J₀) (w : List (Fin T.letters))
    (o : WordIdx (pdim Φ (someL σ')) w) (hw : ρ.letter .even ∉ w) : WordIn (PortA ρ Φ σ' Pt vs ls) w o :=
  wordIn_of_not_mem Φ σ' (ρ.letter .even) w _ o (fun _ _ _ hx h => absurd h hx) hw

omit [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The letter of a line is not `A`. -/
theorem line_ne_even (ℓ : LineLetter N) : ρ.letter (CompiledLetter.ofLine ℓ) ≠ ρ.letter .even := fun h => by
  have := ρ.letter_injective h
  simp [CompiledLetter.ofLine] at this

set_option hygiene false in
local notation "KF" z:max => kronFam Φ (someL σ')
  (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
  (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
  (cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pt z) (Fam z))

open scoped Notation.WOK Notation.WIK

set_option hygiene false in
local notation "τc" z:max refs:max => refConfig (z, z) refs

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
    (coordLabels Φ (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels Φ (someL σ') x s).1)

include hinj in
/-- **The projector of the input port of a collected block** is the projector of its first tag. -/
theorem block_inPort (w : W) (τ : Config d) (x : Fin T.letters) :
    inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pt (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) 0 x = Pt x τ.1 := by
  simp only [inProj, Fin.addCases_left, hinj]
  simp [isGuardedRole, isPlain, portProj, portReaders, sortPorts, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList]

include hinj hshift in
/-- **The read legs of `A` of a copy**: the outputs at the second and third tags from the label and its step by the
second, the input at the first tag from the label. -/
theorem copy_portA (z : List (Fin d)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ')) (WOK .copy)) (i : WordIdx (pdim Φ (someL σ')) (WIK .copy))
    (hne : (KF z) (Fin.castAdd T.letters (ρ.coupon .copy), refs) b c o i ≠ 0) :
    WordIn (PortA ρ Φ σ' Pt (fun m => if m = 0 then (τc z refs).2.1 else (τc z refs).2.2)
        (fun m => if m = 0 then b else (tagSteps tagTr (τc z refs).2.1 : Equiv.Perm J₀) • b)) _ o ∧
      WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).1) (fun _ => b)) _ i := by
  obtain ⟨⟨q, hq0, -, hqf⟩, ⟨p, hp0, -, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pt Fam z (Fin.castAdd T.letters (ρ.coupon .copy), refs) b c o i
      (by unfold kronFam at hne; exact hne)
  rw [outProj_canon ρ roleOf Φ (someL σ') Pt Pt _ z refs] at ho
  rw [inProj_canon roleOf Φ (someL σ') Pt Pt _ z refs] at hi
  refine ⟨wordIn_two (copy_output ρ _ rfl) _ q o hqf ho _ fun t t' ht ht' hl hl' => ?_,
    wordIn_one (copy_input ρ _ rfl) _ p i hpf hi _ fun t ht hl => ?_⟩
  · rw [outPort_first ρ roleOf Pt Pt hinj .copy (Or.inl rfl)] at ht
    rw [outPort_second ρ roleOf Pt Pt hinj .copy (Or.inl rfl)] at ht'
    have st := hshift _ _ t (isSortT_even ρ) ht
    rw [hl, lab_zero, hq0] at st
    refine ⟨fun _ => ⟨ht, ?_⟩, fun _ => ⟨ht', ?_⟩⟩
    · rw [hl, lab_zero, hq0]
      rfl
    · rw [hl']
      exact st
  · rw [inPort_first ρ roleOf Pt Pt hinj .copy (Or.inl rfl)] at ht
    exact fun _ => ⟨ht, by rw [hl, lab_zero, hp0]⟩

include hinj hshift in
/-- **The read leg of `A` of a split**: its second output at the third tag, from the step of the label by the
second. -/
theorem split_portA (ob : Bool) (z : List (Fin d)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ')) (WOK (.split ob))) (i : WordIdx (pdim Φ (someL σ')) (WIK (.split ob)))
    (hne : (KF z) (Fin.castAdd T.letters (ρ.coupon (.split ob)), refs) b c o i ≠ 0) :
    WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).2.2)
        (fun _ => (tagSteps tagTr (τc z refs).2.1 : Equiv.Perm J₀) • b)) _ o ∧
      WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).1) (fun _ => b)) _ i := by
  obtain ⟨⟨q, hq0, -, hqf⟩, -, ho, -⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pt Fam z (Fin.castAdd T.letters (ρ.coupon (.split ob)), refs) b c o i
    (by unfold kronFam at hne; exact hne)
  rw [outProj_canon ρ roleOf Φ (someL σ') Pt Pt _ z refs] at ho
  refine ⟨wordIn_two (split_output ρ ob) _ q o hqf ho _ fun t t' ht ht' hl hl' => ?_,
    wordIn_portA_of_not_mem ρ Φ σ' Pt _ _ _ i (by rw [split_input]; simpa using (letter_odd_ne_even ρ ob).symm)⟩
  rw [outPort_first ρ roleOf Pt Pt hinj (.split ob) (Or.inr (Or.inl ⟨ob, rfl⟩))] at ht
  rw [outPort_second ρ roleOf Pt Pt hinj (.split ob) (Or.inr (Or.inl ⟨ob, rfl⟩))] at ht'
  have st := hshift _ _ t (isSortT_odd ρ ob) ht
  rw [hl, lab_zero, hq0] at st
  refine ⟨fun h => absurd h (letter_odd_ne_even ρ ob), fun _ => ⟨ht', ?_⟩⟩
  rw [hl']
  exact st

include hinj in
/-- **The read leg of `A` of a cup**: its input at the first tag from the label. -/
theorem cup_portA (ob : Bool) (z : List (Fin d)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ')) (WOK (.cup ob))) (i : WordIdx (pdim Φ (someL σ')) (WIK (.cup ob)))
    (hne : (KF z) (Fin.castAdd T.letters (ρ.coupon (.cup ob)), refs) b c o i ≠ 0) :
    WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).1) (fun _ => b)) _ o ∧
      WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).1) (fun _ => b)) _ i := by
  obtain ⟨-, ⟨p, hp0, -, hpf⟩, -, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pt Fam z (Fin.castAdd T.letters (ρ.coupon (.cup ob)), refs) b c o i
    (by unfold kronFam at hne; exact hne)
  rw [inProj_canon roleOf Φ (someL σ') Pt Pt _ z refs] at hi
  refine ⟨wordIn_portA_of_not_mem ρ Φ σ' Pt _ _ _ o ?_, wordIn_one (cup_input ρ ob) _ p i hpf hi _ fun t ht hl => ?_⟩
  · rw [cup_output]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨(letter_odd_ne_even ρ ob).symm, (letter_odd_ne_even ρ (!ob)).symm⟩
  · rw [inPort_first ρ roleOf Pt Pt hinj (.cup ob) (Or.inr (Or.inr (Or.inl ⟨ob, rfl⟩)))] at ht
    exact fun _ => ⟨ht, by rw [hl, lab_zero, hp0]⟩

include hinj in
/-- **The read leg of `A` of the counit**: its input at the first tag from the label. -/
theorem counit_portA (z : List (Fin d)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ')) (WOK .counit)) (i : WordIdx (pdim Φ (someL σ')) (WIK .counit))
    (hne : (KF z) (Fin.castAdd T.letters (ρ.coupon .counit), refs) b c o i ≠ 0) :
    WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).1) (fun _ => b)) _ i := by
  obtain ⟨-, ⟨p, hp0, -, hpf⟩, -, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pt Fam z (Fin.castAdd T.letters (ρ.coupon .counit), refs) b c o i
    (by unfold kronFam at hne; exact hne)
  rw [inProj_canon roleOf Φ (someL σ') Pt Pt _ z refs] at hi
  refine wordIn_one (counit_input ρ) _ p i hpf hi _ fun t ht hl => ?_
  rw [counit_inPort ρ roleOf Pt Pt hinj] at ht
  exact fun _ => ⟨ht, by rw [hl, lab_zero, hp0]⟩

include hinj in
/-- **The read leg of `A` at the input of a collected block**: at the first tag from the label. -/
theorem block_portA (w : W) (z : List (Fin d)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ')) (WOK (.block w))) (i : WordIdx (pdim Φ (someL σ')) (WIK (.block w)))
    (hne : (KF z) (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) b c o i ≠ 0) :
    WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).1) (fun _ => b)) _ i := by
  obtain ⟨-, ⟨p, hp0, -, hpf⟩, -, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pt Fam z (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) b c o i
    (by unfold kronFam at hne; exact hne)
  rw [inProj_canon roleOf Φ (someL σ') Pt Pt _ z refs] at hi
  refine wordIn_one (block_input ρ w) _ p i hpf hi _ fun t ht hl => ?_
  rw [block_inPort ρ roleOf Φ σ' Pt hinj] at ht
  exact fun _ => ⟨ht, by rw [hl, lab_zero, hp0]⟩

include hinj in
/-- **The read legs of `A` of a field insertion**: its input `A` at the first tag from the step of the label by the
line, and at an even field its output at the second tag from the label. -/
theorem field_portA (k : CompiledRole N W) (ℓ : LineLetter N) (hL : LineDims ρ lineR Φ (someL σ'))
    (hk : (∃ r, k = .evenField r ∧ ℓ = (r, false)) ∨ ∃ r ob, k = .oddField r ob ∧ ℓ = (r, !ob))
    (z : List (Fin d)) (refs : TagRefs) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ')) (WOK k)) (i : WordIdx (pdim Φ (someL σ')) (WIK k))
    (hne : (KF z) (Fin.castAdd T.letters (ρ.coupon k), refs) b c o i ≠ 0) :
    WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).2.1) (fun _ => b)) _ o ∧
      WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).1) (fun _ => lineR ℓ • b)) _ i := by
  obtain ⟨⟨q, hq0, -, hqf⟩, ⟨p, hp0, -, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pt Fam z (Fin.castAdd T.letters (ρ.coupon k), refs) b c o i
      (by unfold kronFam at hne; exact hne)
  rw [outProj_canon ρ roleOf Φ (someL σ') Pt Pt _ z refs] at ho
  rw [inProj_canon roleOf Φ (someL σ') Pt Pt _ z refs] at hi
  have hwi : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) =
      [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter .even] := by
    rcases hk with ⟨r, rfl, rfl⟩ | ⟨r, ob, rfl, rfl⟩
    · exact evenField_input ρ r
    · exact oddField_input ρ r ob
  have hk' : (∃ r, k = .evenField r) ∨ (∃ r ob, k = .oddField r ob) ∨ ∃ r ob, k = .oddLeaf r ob := by
    rcases hk with ⟨r, rfl, -⟩ | ⟨r, ob, rfl, -⟩
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr (Or.inl ⟨r, ob, rfl⟩)
  have hin : WordIn (PortA ρ Φ σ' Pt (fun _ => (τc z refs).1) (fun _ => lineR ℓ • b)) _ i := by
    refine wordIn_two hwi _ p i hpf hi _ fun t t' _ ht' hl hl' => ?_
    rw [inPort_line ρ roleOf Pt Pt hinj k hk'] at ht'
    have st := line_step ρ lineR hL ℓ t
    rw [hl, lab_zero, hp0] at st
    refine ⟨fun h => absurd h (line_ne_even ρ ℓ), fun _ => ⟨ht', ?_⟩⟩
    rw [hl']
    exact st
  rcases hk with ⟨r, rfl, rfl⟩ | ⟨r, ob, rfl, rfl⟩
  · refine ⟨wordIn_one (evenField_output ρ r) _ q o hqf ho _ fun t ht hl => ?_, hin⟩
    rw [outPort_field ρ roleOf Pt Pt hinj _ (Or.inl ⟨r, rfl⟩)] at ht
    exact fun _ => ⟨ht, by rw [hl, lab_zero, hq0]⟩
  · refine ⟨wordIn_portA_of_not_mem ρ Φ σ' Pt _ _ _ o ?_, hin⟩
    rw [oddField_output]
    simpa using (letter_odd_ne_even ρ ob).symm

end Ports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

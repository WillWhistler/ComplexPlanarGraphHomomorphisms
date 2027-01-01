module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutSlots
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGuard
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitPortKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardShapes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardFields
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardExch
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TagConds
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The keyed blocks of the guarded roles at the cut with matrix indices

See Lemma 17.27.

A nonzero entry of the block of a guarded role at a configuration and a label has its coordinates at the positions of
its words in sets given by the projectors of the tags at fixed labels (`PortSet`; `ports_one_two`, …): the labels its
law prescribes from the label. In the frames at the cut with matrix indices the slots of the coordinates keep the other
strands, are live on these sets (every coordinate of `A` is live and the projectors of the tags of a typed `X` are
supported on live coordinates in the blocks of the centre choices of the tag: `hliveA`, `hptXlive`, `hptXblk`), fix
their own strands there and the tuples fix the coordinates
there. The units of the slots commute with the projectors of the tags and the grade projectors in the gauge, and read
through the letter columns they are the units of the letters in the gauge (`gUnits`). So when the coupon families of the
guarded roles carry the units of their letters as their routing prescribes, with grade projectors keeping the labels and
commuting with the units of the slots (those in the gauge, or the projectors of the tags), the nonzero entries of their
blocks are keyed at the carriers (`copy_hkM`, `split_hkM`, `cup_hkM`, `cap_hkM`, `edge_hkM`, `evenField_hkM`,
`oddField_hkM`, `oddLeaf_hkM`, `exch_hkM`): the hypotheses of the keyed conditions of the roles (`roleCondsL_of_tagsK`);
so are those of the readers (`readerA_hkM`, and `readerX_hkM` when the Kronecker operators of the reader of a typed `X`
have their nonzero entries at live coordinates in the blocks of the centre choices of the tag).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Tuples in sets at the positions of words of one and two letters -/

section WordSets

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

without_info_trees
variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}

/-- Every tuple of the empty word lies in every sets. -/
theorem wordIn_nil {w : List (Fin n)} (hw : w = []) (Q : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop)
    (o : WordIdx (pdim Φ σ) w) : WordIn Q w o := by
  subst hw
  trivial

/-- **A tuple of a word of one letter fitting a path in the support of a projector by position lies in sets** that
contain the coordinates in the support of the projector at the labels of the path. -/
theorem wordIn_one {w : List (Fin n)} {x : Fin n} (hw : w = [x]) (P : PosFam (pdim Φ σ)) (q : Path J₀ w)
    (o : WordIdx (pdim Φ σ) w) (hq : LabelsFit Φ σ w q o) (hne : InSupp (posOp w P) o)
    (Q : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hQ : ∀ t, InSupp (P 0 x) t → coordLabels Φ σ x t = (lab q 0, lab q 1) → Q 0 x t) : WordIn Q w o := by
  subst hw
  obtain ⟨t, u⟩ := o
  obtain ⟨h1, -⟩ := hq
  refine ⟨hQ t (inSupp_posOp_cons hne).1 ?_, trivial⟩
  rw [h1]
  simp [lab]

/-- **A tuple of a word of two letters fitting a path in the support of a projector by position lies in sets** that
contain the pairs of coordinates in the supports of the projectors at the consecutive labels of the path. -/
theorem wordIn_two {w : List (Fin n)} {x x' : Fin n} (hw : w = [x, x']) (P : PosFam (pdim Φ σ)) (q : Path J₀ w)
    (o : WordIdx (pdim Φ σ) w) (hq : LabelsFit Φ σ w q o) (hne : InSupp (posOp w P) o)
    (Q : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hQ : ∀ t t', InSupp (P 0 x) t → InSupp (P 1 x') t' → coordLabels Φ σ x t = (lab q 0, lab q 1) →
      coordLabels Φ σ x' t' = (lab q 1, lab q 2) → Q 0 x t ∧ Q 1 x' t') : WordIn Q w o := by
  subst hw
  obtain ⟨t₁, t₂, u⟩ := o
  obtain ⟨h1, h2, -⟩ := hq
  obtain ⟨hne₁, hne'⟩ := inSupp_posOp_cons hne
  have e1 : coordLabels Φ σ x t₁ = (lab q 0, lab q 1) := by
    rw [h1]
    simp [lab]
  have e2 : coordLabels Φ σ x' t₂ = (lab q 1, lab q 2) := by
    rw [h2]
    simp only [lab, List.length_cons, List.length_nil]
    rfl
  obtain ⟨hq1, hq2⟩ := hQ t₁ t₂ hne₁ (inSupp_posOp_cons hne').1 e1 e2
  exact ⟨hq1, hq2, trivial⟩

end WordSets

/-! ## The sets of the ports of the guarded roles -/

section Ports

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

without_info_trees
variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) {trXL : Bool → J₀ → J₀ → G}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι)
  {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The sets of the ports of a word**: below its length, at the `m`-th position the coordinates of a sort letter in
the support of the projector of the `m`-th tag, at the `m`-th pair of labels. -/
def PortSet (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) : ℕ → ∀ x : Fin T.letters,
    Fin (pdim Φ (someL σ') x) → Prop :=
  fun m x t => m < len ∧ (IsSortT ρ x → InSupp (Pt x (vs m)) t) ∧ coordLabels Φ (someL σ') x t = Ls m

/-- **The ports of a nonzero entry of a role from one letter to two**: the input at the first tag between the label and
the end of the input, the outputs at the second and third tags through the step of the second. -/
theorem ports_one_two (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W) (x x₁ x₂ : Fin T.letters)
    (hx₁ : IsSortT ρ x₁) (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x₁, x₂]) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hQ₀ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1)
    (hQ₁ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.2.2) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 2 (fun m => if m = 0 then τ.2.1 else τ.2.2)
        (fun m => if m = 0 then (l, (tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l)
          else ((tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l, endOf ρ tagTr lineR k τ l))) _ o ∧
      WordIn (PortSet ρ Φ σ' Pt 1 (fun _ => τ.1) (fun _ => (l, endOf ρ tagTr lineR k τ l))) _ i := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  refine ⟨wordIn_two hw' _ q o hqf ho _ fun t t' ht ht' hl hl' => ?_, wordIn_one hw _ p i hpf hi _ fun t ht hl => ?_⟩
  · rw [hQ₀] at ht
    rw [hQ₁] at ht'
    have st := TC.step _ _ t hx₁ ht
    rw [hl, lab_zero, hq0] at st
    dsimp only at st
    refine ⟨⟨by norm_num, fun _ => ht, ?_⟩, ⟨by norm_num, fun _ => ht', ?_⟩⟩
    · rw [hl, lab_zero, hq0, st]
      simp only [↓reduceIte]
    · rw [hl', st, lab_eq_last q 2 (by rw [hw']; rfl), hql]
      simp only [one_ne_zero, ↓reduceIte]
  · rw [hP] at ht
    refine ⟨by norm_num, fun _ => ht, ?_⟩
    rw [hl, lab_zero, hp0, lab_eq_last p 1 (by rw [hw]; rfl), hpl]


/-- **The ports of a nonzero entry of a role from one letter to one**: the input at the first tag and the output at the
second, both between the label and the end of the input. -/
theorem ports_one_one (k : CompiledRole N W) (x x' : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x']) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hQ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 1 (fun _ => τ.2.1) (fun _ => (l, endOf ρ tagTr lineR k τ l))) _ o ∧
      WordIn (PortSet ρ Φ σ' Pt 1 (fun _ => τ.1) (fun _ => (l, endOf ρ tagTr lineR k τ l))) _ i := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  refine ⟨wordIn_one hw' _ q o hqf ho _ fun t ht hl => ?_, wordIn_one hw _ p i hpf hi _ fun t ht hl => ?_⟩
  · rw [hQ] at ht
    refine ⟨by norm_num, fun _ => ht, ?_⟩
    rw [hl, lab_zero, hq0, lab_eq_last q 1 (by rw [hw']; rfl), hql]
  · rw [hP] at ht
    refine ⟨by norm_num, fun _ => ht, ?_⟩
    rw [hl, lab_zero, hp0, lab_eq_last p 1 (by rw [hw]; rfl), hpl]

/-- **The input ports of a nonzero entry of a role from two letters to none**: at the first and second tags through
the step of the first, from the label back to it. -/
theorem ports_two_zero (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W) (x₁ x₂ : Fin T.letters)
    (hx₁ : IsSortT ρ x₁) (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x₁, x₂])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = []) (τ : Config d)
    (hP₀ : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hP₁ : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 2 (fun m => if m = 0 then τ.1 else τ.2.1)
      (fun m => if m = 0 then (l, (tagSteps tagTr τ.1 : Equiv.Perm J₀) • l)
        else ((tagSteps tagTr τ.1 : Equiv.Perm J₀) • l, l))) _ i := by
  obtain ⟨⟨q, hq0, hql, -⟩, ⟨p, hp0, hpl, hpf⟩, -, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  have hlen : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length = 0 := by
    rw [hw']
    rfl
  have hc : endOf ρ tagTr lineR k τ l = l := by
    rw [← hql, ← hq0]
    exact congrArg q (Fin.ext (by rw [Fin.val_last, Fin.val_zero]; exact hlen))
  refine wordIn_two hw _ p i hpf hi _ fun t t' ht ht' hl hl' => ?_
  rw [hP₀] at ht
  rw [hP₁] at ht'
  have st := TC.step _ _ t hx₁ ht
  rw [hl, lab_zero, hp0] at st
  dsimp only at st
  refine ⟨⟨by norm_num, fun _ => ht, ?_⟩, ⟨by norm_num, fun _ => ht', ?_⟩⟩
  · rw [hl, lab_zero, hp0, st]
    simp only [↓reduceIte]
  · rw [hl', st, lab_eq_last p 2 (by rw [hw]; rfl), hpl, hc]
    simp only [one_ne_zero, ↓reduceIte]

/-- **The ports of a nonzero entry of a role from a line and a letter to one letter**: the line from the label through
its step, the input letter at the first tag from there, the output at the second, the inputs and the output between the
label and the end of the input. -/
theorem ports_line_one (hL : LineDims ρ lineR Φ (someL σ')) (k : CompiledRole N W) (ℓ : LineLetter N)
    (x x' : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) =
      [ρ.letter (CompiledLetter.ofLine ℓ), x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x']) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.1)
    (hQ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 1 (fun _ => τ.2.1) (fun _ => (l, endOf ρ tagTr lineR k τ l))) _ o ∧
      WordIn (PortSet ρ Φ σ' Pt 2 (fun _ => τ.1)
        (fun m => if m = 0 then (l, lineR ℓ • l) else (lineR ℓ • l, endOf ρ tagTr lineR k τ l))) _ i := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  refine ⟨wordIn_one hw' _ q o hqf ho _ fun t ht hl => ?_, wordIn_two hw _ p i hpf hi _ fun t t' _ ht' hl hl' => ?_⟩
  · rw [hQ] at ht
    exact ⟨by norm_num, fun _ => ht, by rw [hl, lab_zero, hq0, lab_eq_last q 1 (by rw [hw']; rfl), hql]⟩
  · rw [hP] at ht'
    have st := line_step ρ lineR hL ℓ t
    rw [hl, lab_zero, hp0] at st
    dsimp only at st
    refine ⟨⟨by norm_num, fun hs => absurd rfl (hs ℓ), ?_⟩, ⟨by norm_num, fun _ => ht', ?_⟩⟩
    · rw [hl, lab_zero, hp0, st]
      simp only [↓reduceIte]
    · rw [hl', st, lab_eq_last p 2 (by rw [hw]; rfl), hpl]
      simp only [one_ne_zero, ↓reduceIte]

/-- **The input ports of a nonzero entry of a role from a line and a letter to none**: the line from the label through
its step, the letter at the first tag from there back to the label. -/
theorem ports_line_zero (hL : LineDims ρ lineR Φ (someL σ')) (k : CompiledRole N W) (ℓ : LineLetter N)
    (x : Fin T.letters)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) =
      [ρ.letter (CompiledLetter.ofLine ℓ), x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = []) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 2 (fun _ => τ.1)
      (fun m => if m = 0 then (l, lineR ℓ • l) else (lineR ℓ • l, l))) _ i := by
  obtain ⟨⟨q, hq0, hql, -⟩, ⟨p, hp0, hpl, hpf⟩, -, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  have hlen : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length = 0 := by
    rw [hw']
    rfl
  have hc : endOf ρ tagTr lineR k τ l = l := by
    rw [← hql, ← hq0]
    exact congrArg q (Fin.ext (by rw [Fin.val_last, Fin.val_zero]; exact hlen))
  refine wordIn_two hw _ p i hpf hi _ fun t t' _ ht' hl hl' => ?_
  rw [hP] at ht'
  have st := line_step ρ lineR hL ℓ t
  rw [hl, lab_zero, hp0] at st
  dsimp only at st
  refine ⟨⟨by norm_num, fun hs => absurd rfl (hs ℓ), ?_⟩, ⟨by norm_num, fun _ => ht', ?_⟩⟩
  · rw [hl, lab_zero, hp0, st]
    simp only [↓reduceIte]
  · rw [hl', st, lab_eq_last p 2 (by rw [hw]; rfl), hpl, hc]
    simp only [one_ne_zero, ↓reduceIte]

/-- **The ports of a nonzero entry of a line exchange**: the line from the label through its step and the input letter
from there to the end, at the first tag; the output letter from the label at the second tag and the line from its step
to the end. -/
theorem ports_exch (hL : LineDims ρ lineR Φ (someL σ')) (TC : TagCoords ρ tagTr trXL Fr tup Pt) (k : CompiledRole N W)
    (ℓ : LineLetter N) (x : Fin T.letters) (hx : IsSortT ρ x)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) =
      [ρ.letter (CompiledLetter.ofLine ℓ), x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) =
      [x, ρ.letter (CompiledLetter.ofLine ℓ)]) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.1)
    (hQ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 2 (fun _ => τ.2.1)
        (fun m => if m = 0 then (l, (tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l)
          else ((tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l, endOf ρ tagTr lineR k τ l))) _ o ∧
      WordIn (PortSet ρ Φ σ' Pt 2 (fun _ => τ.1)
        (fun m => if m = 0 then (l, lineR ℓ • l) else (lineR ℓ • l, endOf ρ tagTr lineR k τ l))) _ i := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  refine ⟨wordIn_two hw' _ q o hqf ho _ fun t t' ht _ hl hl' => ?_,
    wordIn_two hw _ p i hpf hi _ fun t t' _ ht' hl hl' => ?_⟩
  · rw [hQ] at ht
    have st := TC.step _ _ t hx ht
    rw [hl, lab_zero, hq0] at st
    dsimp only at st
    refine ⟨⟨by norm_num, fun _ => ht, ?_⟩, ⟨by norm_num, fun hs => absurd rfl (hs ℓ), ?_⟩⟩
    · rw [hl, lab_zero, hq0, st]
      simp only [↓reduceIte]
    · rw [hl', st, lab_eq_last q 2 (by rw [hw']; rfl), hql]
      simp only [one_ne_zero, ↓reduceIte]
  · rw [hP] at ht'
    have st := line_step ρ lineR hL ℓ t
    rw [hl, lab_zero, hp0] at st
    dsimp only at st
    refine ⟨⟨by norm_num, fun hs => absurd rfl (hs ℓ), ?_⟩, ⟨by norm_num, fun _ => ht', ?_⟩⟩
    · rw [hl, lab_zero, hp0, st]
      simp only [↓reduceIte]
    · rw [hl', st, lab_eq_last p 2 (by rw [hw]; rfl), hpl]
      simp only [one_ne_zero, ↓reduceIte]


/-- **The sets of the labels of a word**: below its length, at the `m`-th position the coordinates at the `m`-th pair
of labels. -/
def LabelSet (len : ℕ) (Ls : ℕ → J₀ × J₀) : ℕ → ∀ x : Fin T.letters, Fin (pdim Φ (someL σ') x) → Prop :=
  fun m x t => m < len ∧ coordLabels Φ (someL σ') x t = Ls m

/-- **The coordinates of a nonzero entry of the block of a family on words equal to a one-letter word lie in sets**
that contain the pairs of coordinates at the outer labels on which the Kronecker operator of the family is nonzero. -/
theorem wordIn_one_entry {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ')) v) (i : WordIdx (pdim Φ (someL σ')) u)
    (h : (kronAt Φ (someL σ') v b c * M b c * (kronAt Φ (someL σ') u b c)ᴴ) o i ≠ 0)
    (Q : ℕ → ∀ y : Fin T.letters, Fin (pdim Φ (someL σ') y) → Prop)
    (hQ : ∀ t t', coordLabels Φ (someL σ') x t = (b, c) → coordLabels Φ (someL σ') x t' = (b, c) →
      readerKron Φ (someL σ') x (castFam Φ (someL σ') hu hv M) t t' ≠ 0 → Q 0 x t ∧ Q 0 x t') :
    WordIn Q v o ∧ WordIn Q u i := by
  subst hu hv
  obtain ⟨t, u₁⟩ := o
  obtain ⟨t', u₂⟩ := i
  obtain ⟨⟨ξ, hξ⟩, ⟨η, hη⟩⟩ := exists_ne_of_mul_conj_ne h
  have hl := coordLabels_of_kronAt_one_ne Φ (someL σ') hξ
  have hl' := coordLabels_of_kronAt_one_ne Φ (someL σ') hη
  have hK : readerKron Φ (someL σ') x (castFam Φ (someL σ') rfl rfl M) t t' ≠ 0 := by
    rw [readerKron_eq_entry Φ (someL σ') x _ b c t t' hl]
    exact h
  obtain ⟨h1, h2⟩ := hQ t t' hl hl' hK
  exact ⟨⟨h1, trivial⟩, ⟨h2, trivial⟩⟩


/-- **The entry of the block of a family on a one-letter word**: the Kronecker operator of the family at coordinates at
the outer labels, zero elsewhere. -/
theorem kron_one_apply_eq {x : Fin T.letters}
    (N : ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ') [x]) b c) (Φ.Idx (ofList (someL σ') [x]) b c) ℂ) (b c : J₀)
    (t t' : Fin (pdim Φ (someL σ') x)) (u₁ u₂ : Unit) :
    (kronAt Φ (someL σ') [x] b c * N b c * (kronAt Φ (someL σ') [x] b c)ᴴ) (t, u₁) (t', u₂) =
      if coordLabels Φ (someL σ') x t = (b, c) ∧ coordLabels Φ (someL σ') x t' = (b, c) then
        readerKron Φ (someL σ') x N t t' else 0 := by
  cases u₁
  cases u₂
  split_ifs with h
  · exact (readerKron_eq_entry Φ (someL σ') x N b c t t' h.1).symm
  · by_contra hne
    obtain ⟨⟨ξ, hξ⟩, ⟨η, hη⟩⟩ := exists_ne_of_mul_conj_ne hne
    exact h ⟨coordLabels_of_kronAt_one_ne Φ (someL σ') hξ, coordLabels_of_kronAt_one_ne Φ (someL σ') hη⟩

/-- **A letter operator keeping the labels and commuting with the Kronecker operator of a family on words equal to a
one-letter word commutes with the block of the family**, as the operator at the position of the letter. -/
theorem reader_posOp_comm {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ) (b c : J₀)
    (Lo : ∀ y : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') y)) (Fin (pdim Φ (someL σ') y)) ℂ)
    (hLo : ∀ y s s', Lo y s s' ≠ 0 → coordLabels Φ (someL σ') y s = coordLabels Φ (someL σ') y s')
    (hc : Lo x * readerKron Φ (someL σ') x (castFam Φ (someL σ') hu hv M) =
      readerKron Φ (someL σ') x (castFam Φ (someL σ') hu hv M) * Lo x) :
    posOp v (PosFam.single 0 Lo) * (kronAt Φ (someL σ') v b c * M b c * (kronAt Φ (someL σ') u b c)ᴴ) =
      kronAt Φ (someL σ') v b c * M b c * (kronAt Φ (someL σ') u b c)ᴴ * posOp u (PosFam.single 0 Lo) := by
  subst hu hv
  have hK : ∀ (t t' : Fin (pdim Φ (someL σ') x)) (u₁ u₂ : Unit),
      (kronAt Φ (someL σ') [x] b c * M b c * (kronAt Φ (someL σ') [x] b c)ᴴ) (t, u₁) (t', u₂) =
        if coordLabels Φ (someL σ') x t = (b, c) ∧ coordLabels Φ (someL σ') x t' = (b, c) then
          readerKron Φ (someL σ') x (castFam Φ (someL σ') rfl rfl M) t t' else 0 :=
    kron_one_apply_eq Φ σ' (castFam Φ (someL σ') rfl rfl M) b c
  have hP : ∀ (t s : Fin (pdim Φ (someL σ') x)) (u₁ u₂ : Unit),
      posOp [x] (PosFam.single 0 Lo) ((t, u₁) : WordIdx (pdim Φ (someL σ')) [x]) (s, u₂) = Lo x t s := by
    intro t s u₁ u₂
    rw [posOp_cons_apply, posOp_nil_apply, mul_one]
    simp [PosFam.single]
  ext ⟨t, u₁⟩ ⟨t', u₂⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  have hL : ∀ s, posOp [x] (PosFam.single 0 Lo) ((t, u₁) : WordIdx (pdim Φ (someL σ')) [x]) (s, ()) *
      (kronAt Φ (someL σ') [x] b c * M b c * (kronAt Φ (someL σ') [x] b c)ᴴ) (s, ()) (t', u₂) =
        if coordLabels Φ (someL σ') x t = (b, c) ∧ coordLabels Φ (someL σ') x t' = (b, c) then
          Lo x t s * readerKron Φ (someL σ') x (castFam Φ (someL σ') rfl rfl M) s t' else 0 := by
    intro s
    rw [hP, hK s t' () u₂]
    by_cases h0 : Lo x t s = 0
    · simp [h0]
    · rw [hLo x t s h0, mul_ite, mul_zero]
  have hR : ∀ s, (kronAt Φ (someL σ') [x] b c * M b c * (kronAt Φ (someL σ') [x] b c)ᴴ) (t, u₁) (s, ()) *
      posOp [x] (PosFam.single 0 Lo) ((s, ()) : WordIdx (pdim Φ (someL σ')) [x]) (t', u₂) =
        if coordLabels Φ (someL σ') x t = (b, c) ∧ coordLabels Φ (someL σ') x t' = (b, c) then
          readerKron Φ (someL σ') x (castFam Φ (someL σ') rfl rfl M) t s * Lo x s t' else 0 := by
    intro s
    rw [hP, hK t s u₁ ()]
    by_cases h0 : Lo x s t' = 0
    · simp [h0]
    · rw [← hLo x s t' h0, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl fun s _ => hL s, Finset.sum_congr rfl fun s _ => hR s]
  split_ifs
  · rw [← Matrix.mul_apply, ← Matrix.mul_apply, hc]
  · simp

end Ports

/-- An element of a list given by an equation is the element of the given list. -/
theorem getElem_of_eq' {α : Type} {w w' : List α} (h : w = w') (m : ℕ) (hm : m < w.length) :
    w[m] = w'[m]'(h ▸ hm) := by
  subst h
  rfl

/-! ## Operators keeping the labels and blocks read through the letter columns -/

section Columns

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

without_info_trees
variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Option ι)

/-- **The Kronecker operator of blocks of a letter on its word followed by the empty word** is the sum of the blocks
placed on the coordinates of the letter by its letter columns. -/
theorem readerKron_listEndFib (x : Fin T.letters)
    (D : ∀ b c : J₀, Matrix (Φ.Idx (.letter (σL x)) b c) (Φ.Idx (.letter (σL x)) b c) ℂ) :
    readerKron Φ σL x (fun b c => listEndFib Φ b c (D b c)) =
      ∑ b : J₀, ∑ c : J₀, letterCol Φ σL x b c * D b c * (letterCol Φ σL x b c)ᴴ := by
  ext s s'
  simp only [readerKron, kronTot, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => kronAt_listEndFib Φ σL x b c (D b c) s s'

/-- **An operator on the coordinates of a letter keeping the labels maps the letter columns at a pair of labels into
themselves**: it acts on them as its block read through them. -/
theorem mul_letterCol_of_labels (x : Fin T.letters) (P : Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hP : ∀ s s', P s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s') (b c : J₀) :
    P * letterCol Φ σL x b c = letterCol Φ σL x b c * ((letterCol Φ σL x b c)ᴴ * P * letterCol Φ σL x b c) := by
  ext s i
  have hl : (P * letterCol Φ σL x b c) s i = P s (totEquiv Φ σL x ⟨(b, c), i⟩) := by
    simp [Matrix.mul_apply, letterCol]
  rw [hl, Matrix.mul_apply]
  simp only [letterCol_conj_apply]
  rcases h : (totEquiv Φ σL x).symm s with ⟨⟨b', c'⟩, i'⟩
  obtain rfl : s = totEquiv Φ σL x ⟨(b', c'), i'⟩ := (Equiv.symm_apply_eq _).mp h
  by_cases hbc : (b', c') = (b, c)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
    rw [Finset.sum_eq_single i']
    · simp [letterCol]
    · intro j _ hj
      have hne : totEquiv Φ σL x ⟨(b', c'), i'⟩ ≠ totEquiv Φ σL x ⟨(b', c'), j⟩ := by
        rw [Ne, (totEquiv Φ σL x).apply_eq_iff_eq]
        intro e
        exact hj (eq_of_heq (Sigma.mk.inj e).2).symm
      simp [letterCol, hne]
    · simp
  · have h0 : P (totEquiv Φ σL x ⟨(b', c'), i'⟩) (totEquiv Φ σL x ⟨(b, c), i⟩) = 0 := by
      by_contra hne
      have e := hP _ _ hne
      rw [coordLabels_totEquiv, coordLabels_totEquiv] at e
      exact hbc e
    rw [h0]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have hne : totEquiv Φ σL x ⟨(b', c'), i'⟩ ≠ totEquiv Φ σL x ⟨(b, c), j⟩ := by
      intro e
      have e' := congrArg (coordLabels Φ σL x) e
      rw [coordLabels_totEquiv, coordLabels_totEquiv] at e'
      exact hbc e'
    simp [letterCol, hne]

/-- **An operator on the coordinates of a letter keeping the labels commutes with the Kronecker operator of blocks on
the word of the letter followed by the empty word** when its blocks read through the letter columns commute with the
blocks. -/
theorem comm_readerKron_listEndFib (x : Fin T.letters) (P : Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hP : ∀ s s', P s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (D : ∀ b c : J₀, Matrix (Φ.Idx (.letter (σL x)) b c) (Φ.Idx (.letter (σL x)) b c) ℂ)
    (hD : ∀ b c, (letterCol Φ σL x b c)ᴴ * P * letterCol Φ σL x b c * D b c =
      D b c * ((letterCol Φ σL x b c)ᴴ * P * letterCol Φ σL x b c)) :
    P * readerKron Φ σL x (fun b c => listEndFib Φ b c (D b c)) =
      readerKron Φ σL x (fun b c => listEndFib Φ b c (D b c)) * P := by
  have hPh : ∀ s s', Pᴴ s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s' := fun s s' h =>
    (hP s' s fun h0 => h (by rw [Matrix.conjTranspose_apply, h0, star_zero])).symm
  have hR : ∀ b c, (letterCol Φ σL x b c)ᴴ * P =
      (letterCol Φ σL x b c)ᴴ * P * letterCol Φ σL x b c * (letterCol Φ σL x b c)ᴴ := fun b c => by
    have e := congrArg Matrix.conjTranspose (mul_letterCol_of_labels Φ σL x Pᴴ hPh b c)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at e ⊢
    exact e
  rw [readerKron_listEndFib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc P * (letterCol Φ σL x b c * D b c * (letterCol Φ σL x b c)ᴴ) =
        P * letterCol Φ σL x b c * D b c * (letterCol Φ σL x b c)ᴴ := by simp only [Matrix.mul_assoc]
    _ = letterCol Φ σL x b c * ((letterCol Φ σL x b c)ᴴ * P * letterCol Φ σL x b c) * D b c *
          (letterCol Φ σL x b c)ᴴ := by rw [mul_letterCol_of_labels Φ σL x P hP b c]
    _ = letterCol Φ σL x b c * ((letterCol Φ σL x b c)ᴴ * P * letterCol Φ σL x b c * D b c) *
          (letterCol Φ σL x b c)ᴴ := by simp only [Matrix.mul_assoc]
    _ = letterCol Φ σL x b c * (D b c * ((letterCol Φ σL x b c)ᴴ * P * letterCol Φ σL x b c)) *
          (letterCol Φ σL x b c)ᴴ := by rw [hD b c]
    _ = letterCol Φ σL x b c * D b c *
          ((letterCol Φ σL x b c)ᴴ * P * letterCol Φ σL x b c * (letterCol Φ σL x b c)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = letterCol Φ σL x b c * D b c * ((letterCol Φ σL x b c)ᴴ * P) := by rw [← hR b c]
    _ = letterCol Φ σL x b c * D b c * (letterCol Φ σL x b c)ᴴ * P := by simp only [Matrix.mul_assoc]

end Columns

/-- **Operators commuting commute after conjugation by an isometry.** -/
theorem conj_comm_of_comm {m : Type} [Fintype m] [DecidableEq m] (U A A' : Matrix m m ℂ) (hU : Uᴴ * U = 1)
    (h : A * A' = A' * A) : U * A * Uᴴ * (U * A' * Uᴴ) = U * A' * Uᴴ * (U * A * Uᴴ) := by
  calc U * A * Uᴴ * (U * A' * Uᴴ) = U * A * (Uᴴ * U) * A' * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (A * A') * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (A' * A) * Uᴴ := by rw [h]
    _ = U * A' * (Uᴴ * U) * A * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * A' * Uᴴ * (U * A * Uᴴ) := by simp only [Matrix.mul_assoc]

/-! ## The guarded roles at the cut -/

section CutRoles

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq


without_info_trees
open scoped Notation.PΦ_2_strands

without_info_trees
open scoped Notation.CoreT

without_info_trees
open scoped Notation.MTup

without_info_trees
open scoped Notation.GPt

without_info_trees
open scoped Notation.GPg

without_info_trees
open scoped Notation.CutRow

without_info_trees
open scoped Notation.CutCol

without_info_trees
open scoped Notation.MFr

without_info_trees
open scoped Notation.WO

without_info_trees
open scoped Notation.WI

without_info_trees
open scoped Notation.FA

without_info_trees
open scoped Notation.RowL

without_info_trees
open scoped Notation.ColL

without_info_trees
open scoped Notation.RowPt

without_info_trees
open scoped Notation.ColPt

without_info_trees
open scoped Notation.PtL

without_info_trees
open scoped Notation.SRA

without_info_trees
open scoped Notation.SCA

without_info_trees
open scoped Notation.SRX

without_info_trees
open scoped Notation.SCX

without_info_trees
open scoped Notation.TIP

without_info_trees
open scoped Notation.KRA

without_info_trees
open scoped Notation.KCA

without_info_trees
open scoped Notation.KRX

without_info_trees
open scoped Notation.KCX

without_info_trees
open scoped Notation.SHR

without_info_trees
open scoped Notation.SHC

without_info_trees
open scoped Notation.TCM

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "WOR" x => ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "WIR" x => ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))

without_info_trees
variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (liveI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Bool)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)

/-- **The units of the letters in a gauge**: the units of every letter conjugated by the unitaries of the letter. -/
def gUnits
    (Mu : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
    (i : Blk) (p q : Fin B) :
    ∀ x : Fin T.letters, ∀ a b : J₀, Matrix (R.Idx (.letter (someL σ' x)) a b) (R.Idx (.letter (someL σ' x)) a b) ℂ :=
  fun x a b => gg.U (.letter (someL σ' x)) a b * Mu (someL σ' x) i p q a b * (gg.U (.letter (someL σ' x)) a b)ᴴ

/-- A coordinate of `A` in the support of the projector of a tag in the gauge carries the tag index of the tag. -/
theorem famT_of_inSupp {v : Fin d} {t : Fin (pdim PΦ (someL σ') (ρ.letter .even))}
    (h : InSupp (GPt (ρ.letter .even) v) t) : (CoreT _ t).2.1 = tagIx _ v := by
  rw [gaugePt_sort ρ P gg σ' fam tagIx ptX (isSortT_even ρ) (letter_odd_ne_even ρ) v] at h
  by_contra hf
  exact inSupp_diagonal h (ite_eq_right hf)

/-- The projectors of the tags in the gauge keep the labels when those of a typed `X` do. -/
theorem gaugePt_labels (hptXl : ∀ b v s s', ptX (ρ.letter (.odd b)) v s s' ≠ 0 →
      coordLabels PΦ (someL σ') _ s = coordLabels PΦ (someL σ') _ s')
    (x : Fin T.letters) (v : Fin d) (s s' : Fin (pdim PΦ (someL σ') x)) (h : GPt x v s s' ≠ 0) :
    coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s' := by
  by_cases hx : ∃ b, ρ.letter (.odd b) = x
  · obtain ⟨b, rfl⟩ := hx
    rw [gaugePt_odd] at h
    exact hptXl b v s s' h
  · push Not at hx
    rw [gaugePt_of_ne ρ P gg σ' fam tagIx ptX hx v] at h
    by_cases hs : s = s'
    · rw [hs]
    · exact absurd (Matrix.diagonal_apply_ne _ hs) h

/-- The units of the letters at a letter carrying no matrix units are the identity. -/
theorem letterOps_not_acts (S : ∀ x, ActsT ρ x → IdxShift (Fin (pdim PΦ (someL σ') x)) Blk B) (i : Blk) (r s : Fin B)
    (x : Fin T.letters) (h : ¬ ActsT ρ x) : letterOps (ActsT ρ) S i r s x = 1 := by
  show (if h' : ActsT ρ x then (S x h').op i r s else 1) = 1
  exact dite_eq_right h

/-- **Units of the letters commuting with the diagonal operators of functions of the core commute with the
projectors of the tags in the gauge**, when they commute with the projectors of a typed `X`. -/
theorem cutOps_comm_gaugePt (S : ∀ x, ActsT ρ x → IdxShift (Fin (pdim PΦ (someL σ') x)) Blk B) (i : Blk) (r s : Fin B)
    (hS : ∀ x (f : (J₀ × J₀) × Gy (someL σ' x) × (Blk × Blk) × Fin K → ℂ),
      letterOps (ActsT ρ) S i r s x * Matrix.diagonal (fun t => f (CoreT x t)) =
        Matrix.diagonal (fun t => f (CoreT x t)) * letterOps (ActsT ρ) S i r s x)
    (hX : ∀ b v, letterOps (ActsT ρ) S i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
      ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) S i r s (ρ.letter (.odd b)))
    (x : Fin T.letters) (v : Fin d) :
    letterOps (ActsT ρ) S i r s x * GPt x v = GPt x v * letterOps (ActsT ρ) S i r s x := by
  by_cases hx : ∃ b, ρ.letter (.odd b) = x
  · obtain ⟨b, rfl⟩ := hx
    rw [gaugePt_odd]
    exact hX b v
  · push Not at hx
    by_cases hA : x = ρ.letter .even
    · subst hA
      rw [gaugePt_sort ρ P gg σ' fam tagIx ptX (isSortT_even ρ) hx v]
      exact hS _ fun p => if p.2.1 = tagIx _ v then 1 else 0
    · have hna : ¬ ActsT ρ x := by
        rintro (h | ⟨b, h⟩)
        · exact hA h
        · exact hx b h.symm
      rw [letterOps_not_acts ρ P gg σ' S i r s x hna, Matrix.one_mul, Matrix.mul_one]

variable (hexM : ∀ x, ActsT ρ x → ∀ (l l' : J₀) (c : R.Idx (.letter (someL σ' x)) l l') (r q : Fin B),
    liveI _ l l' c = true → ∃ c', liveI _ l l' c' = true ∧ fam _ l l' c' = fam _ l l' c ∧
      blkX _ l l' c' = blkX _ l l' c ∧ multX _ l l' c' = multX _ l l' c ∧ rowI _ l l' c' = r ∧ colI _ l l' c' = q)
  (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)
  (hL : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * ML (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).1 = i ∧ rowI _ a b c = s ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = r then 1 else 0)
  (hR : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * MR (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).2 = i ∧ colI _ a b c = r ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = s then 1 else 0)
  (hliveA : ∀ s : Fin (pdim PΦ (someL σ') (ρ.letter .even)), liveT P gg σ' liveI (ρ.letter .even) s = true)
  (hptXlive : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → liveT P gg σ' liveI (ρ.letter (.odd b)) s = true)
  (blkXv : Bool → Fin d → Blk × Blk)
  (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
    (coreT P gg σ' fam blkX multX (ρ.letter (.odd b)) s).2.2.1 = blkXv b v)

include hL in
/-- **The units of the row slots read through the letter columns are the left units of the letters in the gauge.** -/
theorem colBlocks_cutRow_eq (i : Blk) (r s : Fin B) (x : Fin T.letters) (h : ActsT ρ x) :
    colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutRow i r s) x = gUnits gg σ' ML i r s x := by
  funext a b
  ext c' c
  rw [colBlocks_cutRow ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h i r s a b c' c]
  show _ = (gg.U (.letter (someL σ' x)) a b * ML (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ) c' c
  rw [hL x h i r s a b, Matrix.of_apply]

include hR in
/-- **The units of the column slots read through the letter columns are the right units of the letters in the gauge**,
with the indices exchanged. -/
theorem colBlocks_cutCol_eq (i : Blk) (r s : Fin B) (x : Fin T.letters) (h : ActsT ρ x) :
    colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutCol i r s) x = gUnits gg σ' MR i s r x := by
  funext a b
  ext c' c
  rw [colBlocks_cutCol ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h i r s a b c' c]
  show _ = (gg.U (.letter (someL σ' x)) a b * MR (someL σ' x) i s r a b * (gg.U (.letter (someL σ' x)) a b)ᴴ) c' c
  rw [hR x h i s r a b, Matrix.of_apply]

include hL in
/-- **The units of the row slots commute with the Kronecker operator of blocks of a letter carrying matrix units** on
its word followed by the empty word, when the left units of the letter in the gauge commute with the blocks. -/
theorem cutRow_comm_readerKron (x : Fin T.letters) (h : ActsT ρ x)
    (D : ∀ b c : J₀, Matrix ((PΦ).Idx (.letter (someL σ' x)) b c) ((PΦ).Idx (.letter (someL σ' x)) b c) ℂ)
    (hD : ∀ (i : Blk) (r s : Fin B) (b c : J₀),
      gUnits gg σ' ML i r s x b c * D b c = D b c * gUnits gg σ' ML i r s x b c)
    (i : Blk) (r s : Fin B) :
    letterOps (ActsT ρ) CutRow i r s x * readerKron PΦ (someL σ') x (fun b c => listEndFib PΦ b c (D b c)) =
      readerKron PΦ (someL σ') x (fun b c => listEndFib PΦ b c (D b c)) * letterOps (ActsT ρ) CutRow i r s x :=
  comm_readerKron_listEndFib PΦ (someL σ') x _
    (labels_cutRow ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX i r s x) D fun b c => by
      have e := congrFun (congrFun
        (colBlocks_cutRow_eq ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL i r s x h) b) c
      rw [show (letterCol PΦ (someL σ') x b c)ᴴ * letterOps (ActsT ρ) CutRow i r s x * letterCol PΦ (someL σ') x b c =
        gUnits gg σ' ML i r s x b c from e]
      exact hD i r s b c

include hR in
/-- **The units of the column slots commute with the Kronecker operator of blocks of a letter carrying matrix units**
on its word followed by the empty word, when the right units of the letter in the gauge commute with the blocks. -/
theorem cutCol_comm_readerKron (x : Fin T.letters) (h : ActsT ρ x)
    (D : ∀ b c : J₀, Matrix ((PΦ).Idx (.letter (someL σ' x)) b c) ((PΦ).Idx (.letter (someL σ' x)) b c) ℂ)
    (hD : ∀ (i : Blk) (r s : Fin B) (b c : J₀),
      gUnits gg σ' MR i r s x b c * D b c = D b c * gUnits gg σ' MR i r s x b c)
    (i : Blk) (r s : Fin B) :
    letterOps (ActsT ρ) CutCol i r s x * readerKron PΦ (someL σ') x (fun b c => listEndFib PΦ b c (D b c)) =
      readerKron PΦ (someL σ') x (fun b c => listEndFib PΦ b c (D b c)) * letterOps (ActsT ρ) CutCol i r s x :=
  comm_readerKron_listEndFib PΦ (someL σ') x _
    (labels_cutCol ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX i r s x) D fun b c => by
      have e := congrFun (congrFun
        (colBlocks_cutCol_eq ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR i r s x h) b) c
      rw [show (letterCol PΦ (someL σ') x b c)ᴴ * letterOps (ActsT ρ) CutCol i r s x * letterCol PΦ (someL σ') x b c =
        gUnits gg σ' MR i s r x b c from e]
      exact hD i s r b c

include hL in
/-- The operator at a position of a letter carrying matrix units of the units of the row slots is that of the left
units in the gauge. -/
theorem shapeAt_cutRow (i : Blk) (r s : Fin B) (w : List (Fin T.letters)) (m : ℕ) (hm : m < w.length)
    (h : ActsT ρ w[m]) :
    shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutRow i r s)) w m =
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i r s) w m :=
  shapeAt_congr PΦ (someL σ') _ _ w m hm
    (colBlocks_cutRow_eq ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL i r s w[m] h)

include hR in
/-- The operator at a position of a letter carrying matrix units of the units of the column slots is that of the
right units in the gauge, with the indices exchanged. -/
theorem shapeAt_cutCol (i : Blk) (r s : Fin B) (w : List (Fin T.letters)) (m : ℕ) (hm : m < w.length)
    (h : ActsT ρ w[m]) :
    shapeAt PΦ (someL σ') (colBlocks PΦ (someL σ') (letterOps (ActsT ρ) CutCol i r s)) w m =
      shapeAt PΦ (someL σ') (gUnits gg σ' MR i s r) w m :=
  shapeAt_congr PΦ (someL σ') _ _ w m hm
    (colBlocks_cutCol_eq ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR i r s w[m] h)

include hliveA in
/-- **The row index fixes the first strand of `A` on the sets of the ports.** -/
theorem idxStrand_rowA_port (h : ActsT ρ (ρ.letter .even)) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    IdxStrand MTup (ρ.letter .even) (CutRow _ h) ⟨0, by rw [sOf_even]; omega⟩
      (PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter .even)) :=
  idxStrand_rowA ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX h _ (Ls m).1
    (tagIx _ (vs m)) (fun _ ht =>
      ⟨congrArg Prod.fst ht.2.2, famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht.2.1 (isSortT_even ρ))⟩)
    fun t _ => hliveA t

include hliveA in
/-- **The column index fixes the second strand of `A` on the sets of the ports.** -/
theorem idxStrand_colA_port (h : ActsT ρ (ρ.letter .even)) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    IdxStrand MTup (ρ.letter .even) (CutCol _ h) ⟨1, by rw [sOf_even]; omega⟩
      (PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter .even)) :=
  idxStrand_colA ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX h _ (Ls m).2
    (tagIx _ (vs m)) (fun _ ht =>
      ⟨congrArg Prod.snd ht.2.2, famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht.2.1 (isSortT_even ρ))⟩)
    fun t _ => hliveA t

include hptXlive in
/-- The coordinates of a typed `X` on the sets of the ports are live. -/
theorem portSet_live_X (b : Bool) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b)))) (ht : PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter (.odd b)) t) :
    liveT P gg σ' liveI (ρ.letter (.odd b)) t = true := by
  have hs := ht.2.1 (isSortT_odd ρ b)
  rw [gaugePt_odd] at hs
  exact hptXlive b (vs m) t hs

include hptXblk in
/-- The coordinates of a typed `X` on the sets of the ports lie in the blocks of the centre choices of their tag. -/
theorem portSet_blk_X (b : Bool) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b)))) (ht : PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter (.odd b)) t) :
    (coreT P gg σ' fam blkX multX (ρ.letter (.odd b)) t).2.2.1 = blkXv b (vs m) := by
  have hs := ht.2.1 (isSortT_odd ρ b)
  rw [gaugePt_odd] at hs
  exact hptXblk b (vs m) t hs

include hptXlive hptXblk in
/-- **The row index fixes the row strand of a typed `X` on the sets of the ports.** -/
theorem idxStrand_rowX_port (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) (len : ℕ) (vs : ℕ → Fin d)
    (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    IdxStrand MTup (ρ.letter (.odd b)) (CutRow _ h) ⟨0, by rw [sOf_odd]; omega⟩
      (PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter (.odd b))) :=
  idxStrand_rowX ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX b h _ (Ls m).1
    (blkXv b (vs m)).1 (fun t ht => ⟨congrArg Prod.fst ht.2.2,
      congrArg Prod.fst (portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b len vs Ls m t ht)⟩)
    (portSet_live_X ρ P gg σ' fam tagIx liveI ptX hptXlive b len vs Ls m)

include hptXlive hptXblk in
/-- **The column index fixes the column strand of a typed `X` on the sets of the ports.** -/
theorem idxStrand_colX_port (b : Bool) (h : ActsT ρ (ρ.letter (.odd b))) (len : ℕ) (vs : ℕ → Fin d)
    (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    IdxStrand MTup (ρ.letter (.odd b)) (CutCol _ h) ⟨3, by rw [sOf_odd]; omega⟩
      (PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter (.odd b))) :=
  idxStrand_colX ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX b h _ (Ls m).2
    (blkXv b (vs m)).2 (fun t ht => ⟨congrArg Prod.snd ht.2.2,
      congrArg Prod.snd (portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b len vs Ls m t ht)⟩)
    (portSet_live_X ρ P gg σ' fam tagIx liveI ptX hptXlive b len vs Ls m)

include hinjA hinjX in
/-- **The tuple fixes the coordinate on the sets of the ports.** -/
theorem tupInj_port (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx) (x : Fin T.letters)
    (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) :
    TupInj MTup x (PortSet ρ PΦ σ' GPt len vs Ls m x) :=
  tupInj_cut ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE encX ιA
    hinjA hinjX H x _ (Ls m) fun _ ht => ht.2.2

without_info_trees
variable (hinj : ∀ k, roleOf (ρ.coupon k) = k) (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
  (hptX : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
    (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).2 = tagTr v • (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).1)
  (hptXl : ∀ b v s s', ptX (ρ.letter (.odd b)) v s s' ≠ 0 →
    coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s = coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s')
  (hXr : ∀ b v i r s, letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)))
  (hXc : ∀ b v i r s, letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)))

include hXr in
/-- The units of the row slots commute with the projectors of the tags in the gauge. -/
theorem cutRow_comm_gaugePt (i : Blk) (r s : Fin B) (x : Fin T.letters) (v : Fin d) :
    letterOps (ActsT ρ) CutRow i r s x * GPt x v = GPt x v * letterOps (ActsT ρ) CutRow i r s x :=
  cutOps_comm_gaugePt ρ P gg σ' fam tagIx blkX multX ptX CutRow i r s
    (cutRow_comm_diag ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX i r s) (fun b v => hXr b v i r s) x v

include hXc in
/-- The units of the column slots commute with the projectors of the tags in the gauge. -/
theorem cutCol_comm_gaugePt (i : Blk) (r s : Fin B) (x : Fin T.letters) (v : Fin d) :
    letterOps (ActsT ρ) CutCol i r s x * GPt x v = GPt x v * letterOps (ActsT ρ) CutCol i r s x :=
  cutOps_comm_gaugePt ρ P gg σ' fam tagIx blkX multX ptX CutCol i r s
    (cutCol_comm_diag ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX i r s) (fun b v => hXc b v i r s) x v

/-- The unit strand of a typed `X` at the cut is constant. -/
theorem unit_cutX (b : Bool) (t t' : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = if b then 1 else 2) :
    tupT PΦ (someL σ') (sOf ρ) MTup _ t j = tupT PΦ (someL σ') (sOf ρ) MTup _ t' j := by
  have h0 : j.val ≠ 0 := by rw [hj]; split <;> omega
  have h3 : j.val ≠ 3 := by rw [hj]; split <;> omega
  have hm : j.val ≠ multIdx b := by rw [hj]; unfold multIdx; cases b <;> simp
  rw [tupT_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t j h0 h3 hm,
    tupT_cutX_unit ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t' j h0 h3 hm]

/-- The signs of the crossings of an edge are one when every strand coordinate is even. -/
theorem edgeSign_par_zero {K : Type} [CommRing K] (xs : List (Fin sd)) :
    edgeSign (K := K) (fun _ : Fin sd => (0 : ZMod 2)) xs = 1 := by
  simp only [edgeSign, mul_zero, bitSign_zero, mul_one]

/-- The signs of the crossings of a line exchange are one when every strand coordinate is even. -/
theorem exchSg_par_zero {K : Type} [CommRing K] (xs : List (Fin sd)) :
    exchSg (K := K) (fun _ : Fin sd => (0 : ZMod 2)) xs = 1 := by
  simp only [exchSg, mul_zero, bitSign_zero, mul_one]

without_info_trees
variable (Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PΦ (someL σ') x)) (Fin (pdim PΦ (someL σ') x)) ℂ)
  (hPgl : ∀ x v s s', Pg x v s s' ≠ 0 → coordLabels PΦ (someL σ') x s = coordLabels PΦ (someL σ') x s')
  (hPgR : ∀ i r s x v, letterOps (ActsT ρ) CutRow i r s x * Pg x v = Pg x v * letterOps (ActsT ρ) CutRow i r s x)
  (hPgC : ∀ i r s x v, letterOps (ActsT ρ) CutCol i r s x * Pg x v = Pg x v * letterOps (ActsT ρ) CutCol i r s x)

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC in
/-- **The nonzero entries of the block of a copy at the cut are keyed at its row letter** (Lemma 17.19), when its
coupon family carries the right units of its input to those of its second output and the right units of its first
output to the left units of its second. -/
theorem copy_hkM
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO .copy) 1 a c * (FA .copy) z r a c =
          (FA .copy) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI .copy) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO .copy) 0 a c * (FA .copy) z r a c =
          shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO .copy) 1 a c * (FA .copy) z r a c)
    (v v₁ v₂ : Fin d) (l : J₀) :
    KeyedBy (· = 0) (copyPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam .copy (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have TC := cut_tag_coords_m ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA
    encE encX ιA ptX H hinjA hinjX hptX
  have hwo := copy_output ρ _ (rfl : ρ.coupon .copy = ρ.coupon .copy)
  have hwi := copy_input ρ _ (rfl : ρ.coupon .copy = ρ.coupon .copy)
  have ho0 : 0 < (WO .copy).length := by rw [hwo]; simp
  have ho1 : 1 < (WO .copy).length := by rw [hwo]; simp
  have hi0 : 0 < (WI .copy).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO .copy)[0] := by rw [getElem_of_eq' hwo]; exact hA
  have hao1 : ActsT ρ (WO .copy)[1] := by rw [getElem_of_eq' hwo]; exact hA
  have hai0 : ActsT ρ (WI .copy)[0] := by rw [getElem_of_eq' hwi]; exact hA
  refine copy_keyedM crd CutRow CutCol (ρ.letter .even) hA (sOf_even ρ) hwo hwi _ (fun i r r' => ?_)
    (fun i r r' => ?_) _ _ (fun o i h => ports_one_two ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam TC .copy _ _ _
      (isSortT_even ρ) hwi hwo (v, v₁, v₂) (inPort_first ρ roleOf GPt Pg hinj _ (Or.inl rfl) _)
      (outPort_first ρ roleOf GPt Pg hinj _ (Or.inl rfl) _) (outPort_second ρ roleOf GPt Pg hinj _ (Or.inl rfl) _)
      l o i h)
    (slotKeeps_rowA ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX hA)
    (slotKeeps_colA ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX hA)
    (fun m => SRA hA _ _ _ m) (fun m => ⟨SCA hA _ _ _ m, SCA hA _ _ _ m⟩)
    (fun m => ⟨tupInj_port ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE
      encX ιA ptX hinjA hinjX H _ _ _ _ m, tupInj_port ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc
      rowI colI blkX multX encA encE encX ιA ptX hinjA hinjX H _ _ _ _ m⟩)
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl .copy (v, v₁, v₂) l _ _ (ColL i r r') (ColL i r r')
      (ColPt i r r') (hPgC i r r') (ColPt i r r') (hPgC i r r') 1 0 ?_
    rw [shapeAt_cutCol ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR i r r' _ 1 ho1 hao1,
      shapeAt_cutCol ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r' r).1
  · refine guard_out ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl .copy (v, v₁, v₂) l _ _ (ColL i r' r) (RowL i r r')
      (ColPt i r' r) (hPgC i r' r) (RowPt i r r') (hPgR i r r') 0 1 ?_
    rw [shapeAt_cutCol ρ P gg σ' fam rowI colI blkX multX liveI MR hexM hinjA hinjX hR i r' r _ 0 ho0 hao0,
      shapeAt_cutRow ρ P gg σ' fam rowI colI blkX multX liveI ML hexM hinjA hinjX hL i r r' _ 1 ho1 hao1]
    exact (hF _ _ _ _ i r r').2


include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hptXblk in
/-- **The nonzero entries of the block of a split at the cut are keyed at the multiplicity strand of its `X`**
(Lemma 17.19), when its coupon family carries the left units of the `X` of its input to those of its first output, the
right units of its input to those of its second output and the right units of its first output to the left units of its
second. -/
theorem split_hkM (b : Bool)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO (.split b)) 0 a c * (FA (.split b)) z r a c =
          (FA (.split b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.split b)) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO (.split b)) 1 a c * (FA (.split b)) z r a c =
          (FA (.split b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.split b)) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO (.split b)) 0 a c * (FA (.split b)) z r a c =
          shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO (.split b)) 1 a c * (FA (.split b)) z r a c)
    (v v₁ v₂ : Fin d) (l : J₀) :
    KeyedBy (· = if b then 2 else 1) (splitPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.split b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := split_output ρ b
  have hwi := split_input ρ b
  have ho0 : 0 < (WO (.split b)).length := by rw [hwo]; simp
  have ho1 : 1 < (WO (.split b)).length := by rw [hwo]; simp
  have hi0 : 0 < (WI (.split b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.split b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hao1 : ActsT ρ (WO (.split b))[1] := by rw [getElem_of_eq' hwo]; exact hA
  have hai0 : ActsT ρ (WI (.split b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  refine split_keyedM crd CutRow CutCol b (ρ.letter (.odd b)) (ρ.letter .even) hX hA (sOf_odd ρ b) (sOf_even ρ) hwo
    hwi _ (fun i r r' => ?_) (fun i r r' => ?_) (fun i r r' => ?_) _ _
    (fun o i h => ports_one_two ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      TCM (.split b) _ _ _ (isSortT_odd ρ b) hwi hwo (v, v₁, v₂)
      (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _)
      (outPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _)
      (outPort_second ρ roleOf GPt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) _) l o i h)
    (KRX b hX) (KCX b hX) (KRA hA) (KCA hA) (fun t t' => unit_cutX ρ P gg σ' fam mult enc rowI colI blkX multX encA
      encE encX ιA b t t' _ rfl)
    (fun m => ⟨SRX b hX _ _ _ m, SRX b hX _ _ _ m⟩) (fun m => ⟨SCX b hX _ _ _ m, SCX b hX _ _ _ m⟩)
    (fun m => SRA hA _ _ _ m) (fun m => SCA hA _ _ _ m) (fun m => ⟨TIP _ _ _ _ m, TIP _ _ _ _ m⟩)
    (fun m => TIP _ _ _ _ m)
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.split b) (v, v₁, v₂) l _ _ (RowL i r r')
      (RowL i r r') (RowPt i r r') (hPgR i r r') (RowPt i r r') (hPgR i r r') 0 0 ?_
    rw [SHR i r r' _ 0 ho0 hao0, SHR i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r r').1
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.split b) (v, v₁, v₂) l _ _ (ColL i r r')
      (ColL i r r') (ColPt i r r') (hPgC i r r') (ColPt i r r') (hPgC i r r') 1 0 ?_
    rw [SHC i r r' _ 1 ho1 hao1, SHC i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r' r).2.1
  · refine guard_out ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.split b) (v, v₁, v₂) l _ _ (ColL i r' r)
      (RowL i r r') (ColPt i r' r) (hPgC i r' r) (RowPt i r r') (hPgR i r r') 0 1 ?_
    rw [SHC i r' r _ 0 ho0 hao0, SHR i r r' _ 1 ho1 hao1]
    exact (hF _ _ _ _ i r r').2.2

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hptXblk in
/-- **The nonzero entries of the block of a cup of `X` at the cut are keyed at the multiplicity strands of its
outputs** (Lemma 17.19), when its coupon family carries the left units of its input to those of its first output, the
right units of its input to those of its second output and the right units of its first output to the left units of its
second. -/
theorem cup_hkM (b : Bool)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO (.cup b)) 0 a c * (FA (.cup b)) z r a c =
          (FA (.cup b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.cup b)) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO (.cup b)) 1 a c * (FA (.cup b)) z r a c =
          (FA (.cup b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.cup b)) 0 a c ∧
        shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WO (.cup b)) 0 a c * (FA (.cup b)) z r a c =
          shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WO (.cup b)) 1 a c * (FA (.cup b)) z r a c)
    (v v₁ v₂ : Fin d) (l : J₀) :
    KeyedBy (· = if b then 3 else 2) (cupPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cup b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hY : ActsT ρ (ρ.letter (.odd (!b))) := Or.inr ⟨!b, rfl⟩
  have hwo := cup_output ρ b
  have hwi := cup_input ρ b
  have ho0 : 0 < (WO (.cup b)).length := by rw [hwo]; simp
  have ho1 : 1 < (WO (.cup b)).length := by rw [hwo]; simp
  have hi0 : 0 < (WI (.cup b)).length := by rw [hwi]; simp
  have hao0 : ActsT ρ (WO (.cup b))[0] := by rw [getElem_of_eq' hwo]; exact hX
  have hao1 : ActsT ρ (WO (.cup b))[1] := by rw [getElem_of_eq' hwo]; exact hY
  have hai0 : ActsT ρ (WI (.cup b))[0] := by rw [getElem_of_eq' hwi]; exact hA
  refine cup_keyedM crd CutRow CutCol b (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) (ρ.letter .even) hX hY hA
    (sOf_odd ρ b) (sOf_odd ρ (!b)) (sOf_even ρ) hwo hwi _ (fun i r r' => ?_) (fun i r r' => ?_) (fun i r r' => ?_) _ _
    (fun o i h => ports_one_two ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      TCM (.cup b) _ _ _ (isSortT_odd ρ b) hwi hwo (v, v₁, v₂)
      (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) _)
      (outPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) _)
      (outPort_second ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr ⟨b, rfl⟩)) _) l o i h)
    (KRX b hX) (KCX b hX) (KRX (!b) hY) (KCX (!b) hY) (KRA hA) (KCA hA)
    (fun t t' => unit_cutX ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t t' _ rfl)
    (fun t t' => unit_cutX ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (!b) t t' _
      (by cases b <;> rfl))
    (fun m => SRX b hX _ _ _ m) (fun m => SCX b hX _ _ _ m) (fun m => SRX (!b) hY _ _ _ m)
    (fun m => SCX (!b) hY _ _ _ m) (fun m => SRA hA _ _ _ m) (fun m => SCA hA _ _ _ m) (fun m => TIP _ _ _ _ m)
    (fun m => TIP _ _ _ _ m) (fun m => TIP _ _ _ _ m)
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cup b) (v, v₁, v₂) l _ _ (RowL i r r')
      (RowL i r r') (RowPt i r r') (hPgR i r r') (RowPt i r r') (hPgR i r r') 0 0 ?_
    rw [SHR i r r' _ 0 ho0 hao0, SHR i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r r').1
  · refine guard_comm ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cup b) (v, v₁, v₂) l _ _ (ColL i r r')
      (ColL i r r') (ColPt i r r') (hPgC i r r') (ColPt i r r') (hPgC i r r') 1 0 ?_
    rw [SHC i r r' _ 1 ho1 hao1, SHC i r r' _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r' r).2.1
  · refine guard_out ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cup b) (v, v₁, v₂) l _ _ (ColL i r' r)
      (RowL i r r') (ColPt i r' r) (hPgC i r' r) (RowPt i r r') (hPgR i r r') 0 1 ?_
    rw [SHC i r' r _ 0 ho0 hao0, SHR i r r' _ 1 ho1 hao1]
    exact (hF _ _ _ _ i r r').2.2

include hexM hinjA hinjX hL hR hliveA hptXlive hinj H hptX hptXl hXr hXc hPgl hPgR hPgC hptXblk in
/-- **The nonzero entries of the block of a cap of `X` at the cut are keyed at the multiplicity strand of its first
input** (Lemma 17.19), when after its coupon family the right units of its first input act as the left units of its
second and the left units of its first input as the right units of its second. -/
theorem cap_hkM (b : Bool)
    (hF : ∀ (z : List (Fin d)) (r : TagRefs) (a c : J₀) (i : Blk) (p q : Fin B),
      (FA (.cap b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.cap b)) 0 a c =
          (FA (.cap b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.cap b)) 1 a c ∧
        (FA (.cap b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' ML i p q) (WI (.cap b)) 0 a c =
          (FA (.cap b)) z r a c * shapeAt PΦ (someL σ') (gUnits gg σ' MR i p q) (WI (.cap b)) 1 a c)
    (v v₁ v₂ : Fin d) (l : J₀) :
    KeyedBy (· = if b then 1 else 2) (capPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam (.cap b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hY : ActsT ρ (ρ.letter (.odd (!b))) := Or.inr ⟨!b, rfl⟩
  have hwo := cap_output ρ b
  have hwi := cap_input ρ b
  have hi0 : 0 < (WI (.cap b)).length := by rw [hwi]; simp
  have hi1 : 1 < (WI (.cap b)).length := by rw [hwi]; simp
  have hai0 : ActsT ρ (WI (.cap b))[0] := by rw [getElem_of_eq' hwi]; exact hX
  have hai1 : ActsT ρ (WI (.cap b))[1] := by rw [getElem_of_eq' hwi]; exact hY
  refine cap_keyedM crd CutRow CutCol b (ρ.letter (.odd b)) (ρ.letter (.odd (!b))) hX hY (sOf_odd ρ b)
    (sOf_odd ρ (!b)) hwo hwi _ (fun i r r' => ?_) (fun i r r' => ?_) _
    (fun o i h => ports_two_zero ρ roleOf tagTr lineR PΦ σ' GPt Pg Fam
      TCM (.cap b) _ _ (isSortT_odd ρ b) hwi hwo (v, v₁, v₂)
      (inPort_first ρ roleOf GPt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))) _)
      (cap_inPort₁ ρ roleOf GPt Pg hinj b _) l o i h)
    (KRX b hX) (KCX b hX) (KRX (!b) hY) (KCX (!b) hY)
    (fun t t' => unit_cutX ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t t' _ rfl)
    (fun t t' => unit_cutX ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA (!b) t t' _
      (by cases b <;> rfl))
    (fun m => SRX b hX _ _ _ m) (fun m => SCX b hX _ _ _ m) (fun m => SRX (!b) hY _ _ _ m)
    (fun m => SCX (!b) hY _ _ _ m) (fun m => TIP _ _ _ _ m) (fun m => TIP _ _ _ _ m)
  · refine guard_in ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cap b) (v, v₁, v₂) l _ _ (RowL i r r')
      (ColL i r' r) (RowPt i r r') (hPgR i r r') (ColPt i r' r) (hPgC i r' r) 1 0 ?_
    rw [SHR i r r' _ 1 hi1 hai1, SHC i r' r _ 0 hi0 hai0]
    exact (hF _ _ _ _ i r r').1.symm
  · refine guard_in ρ roleOf tagTr lineR GPt Pg Fam PtL hPgl (.cap b) (v, v₁, v₂) l _ _ (RowL i r r')
      (ColL i r' r) (RowPt i r r') (hPgR i r r') (ColPt i r' r) (hPgC i r' r) 0 1 ?_
    rw [SHR i r r' _ 0 hi0 hai0, SHC i r' r _ 1 hi1 hai1]
    exact (hF _ _ _ _ i r r').2

include hexM hinjA hinjX hR hliveA H hptXl hXc in
/-- **The nonzero entries of the block of the reader of `A` at the cut are keyed at its first strand** (Lemma 17.19),
when the Kronecker operators of the families of the reader are the projectors of the tags (`hRd`). -/
theorem readerA_hkM
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron PΦ (someL σ') (ρ.letter .even)
      (readerFam PΦ (someL σ') (Fam z) (ρ.letter .even) t) = GPt (ρ.letter .even) (z.getD t 0))
    (v : Fin d) (l : J₀) :
    KeyedBy (· = readerCarrier ρ (ρ.letter .even)) (readerPos crd (sOf ρ (ρ.letter .even)))
      (fun o i => readerBlk tagTr Fam (ρ.letter .even) v l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  have hA : ActsT ρ (ρ.letter .even) := Or.inl rfl
  have hwo := withReaders_output_reader T.signature (ρ.letter .even)
  have hwi := withReaders_input_reader T.signature (ρ.letter .even)
  have hRv : readerKron PΦ (someL σ') (ρ.letter .even)
      (castFam PΦ (someL σ') hwi hwo (Fam [v] (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs 0))) =
        GPt (ρ.letter .even) v :=
    hRd [v] 0
  refine readerA_keyedM crd CutCol (ρ.letter .even) hA (sOf_even ρ) _
    (by simp [readerCarrier, readerMult, letterOf_letter]) hwo hwi _ (fun i r r' => ?_)
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v) (fun _ => (l, tagTr v • l)))
    (PortSet ρ PΦ σ' GPt 1 (fun _ => v) (fun _ => (l, tagTr v • l))) (fun o i h => ?_) (KCA hA)
    (fun m => ⟨SCA hA _ _ _ m, SCA hA _ _ _ m⟩) (fun m => ⟨TIP _ _ _ _ m, TIP _ _ _ _ m⟩)
  · refine reader_posOp_comm PΦ σ' hwi hwo _ _ _ _ (ColL i r r') ?_
    rw [hRv]
    exact (ColPt i r r') (ρ.letter .even) v
  · refine wordIn_one_entry PΦ σ' hwi hwo _ _ _ o i h _ fun t t' hl hl' hK => ?_
    rw [hRv] at hK
    exact ⟨⟨by norm_num, fun _ => ⟨t', Or.inl hK⟩, hl⟩, ⟨by norm_num, fun _ => ⟨t, Or.inr hK⟩, hl'⟩⟩

include hexM hinjA hinjX H in
/-- **The nonzero entries of the block of the reader of a typed `X` at the cut are keyed at its multiplicity strand**
(Lemma 17.19), when the units of the row and column slots commute with the Kronecker operators of the families of the
reader (`hcR`, `hcC`), whose nonzero entries are at live coordinates (`hrd`) in the blocks of the centre choices of
the tag (`hrdb`). -/
theorem readerX_hkM (b : Bool)
    (hcR : ∀ (z : List (Fin d)) (t : ℕ) (i : Blk) (r s : Fin B),
      letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)) *
          readerKron PΦ (someL σ') (ρ.letter (.odd b)) (readerFam PΦ (someL σ') (Fam z) (ρ.letter (.odd b)) t) =
        readerKron PΦ (someL σ') (ρ.letter (.odd b)) (readerFam PΦ (someL σ') (Fam z) (ρ.letter (.odd b)) t) *
          letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)))
    (hcC : ∀ (z : List (Fin d)) (t : ℕ) (i : Blk) (r s : Fin B),
      letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)) *
          readerKron PΦ (someL σ') (ρ.letter (.odd b)) (readerFam PΦ (someL σ') (Fam z) (ρ.letter (.odd b)) t) =
        readerKron PΦ (someL σ') (ρ.letter (.odd b)) (readerFam PΦ (someL σ') (Fam z) (ρ.letter (.odd b)) t) *
          letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)))
    (hrd : ∀ (z : List (Fin d)) (t : ℕ) (s s' : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b)))),
      readerKron PΦ (someL σ') (ρ.letter (.odd b)) (readerFam PΦ (someL σ') (Fam z) (ρ.letter (.odd b)) t) s s' ≠ 0 →
        liveT P gg σ' liveI (ρ.letter (.odd b)) s = true ∧ liveT P gg σ' liveI (ρ.letter (.odd b)) s' = true)
    (blkXv : Bool → Fin d → Blk × Blk)
    (hrdb : ∀ (z : List (Fin d)) (t : ℕ) (s s' : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b)))),
      readerKron PΦ (someL σ') (ρ.letter (.odd b)) (readerFam PΦ (someL σ') (Fam z) (ρ.letter (.odd b)) t) s s' ≠ 0 →
        (coreT P gg σ' fam blkX multX (ρ.letter (.odd b)) s).2.2.1 = blkXv b (z.getD t 0) ∧
          (coreT P gg σ' fam blkX multX (ρ.letter (.odd b)) s').2.2.1 = blkXv b (z.getD t 0))
    (v : Fin d) (l : J₀) :
    KeyedBy (· = readerCarrier ρ (ρ.letter (.odd b))) (readerPos crd (sOf ρ (ρ.letter (.odd b))))
      (fun o i => readerBlk tagTr Fam (ρ.letter (.odd b)) v l o i)
      (fun o => tupStrands crd MFr MTup o) (fun i => tupStrands crd MFr MTup i) := by
  have hX : ActsT ρ (ρ.letter (.odd b)) := Or.inr ⟨b, rfl⟩
  have hwo := withReaders_output_reader T.signature (ρ.letter (.odd b))
  have hwi := withReaders_input_reader T.signature (ρ.letter (.odd b))
  let Q : ℕ → ∀ y : Fin T.letters, Fin (pdim PΦ (someL σ') y) → Prop := fun m y t =>
    LabelSet PΦ σ' 1 (fun _ => (l, tagTr v • l)) m y t ∧ liveT P gg σ' liveI y t = true ∧
      (coreT P gg σ' fam blkX multX y t).2.2.1 = blkXv b v
  have hSR : ∀ m, IdxStrand MTup (ρ.letter (.odd b)) (CutRow _ hX) ⟨0, by rw [sOf_odd]; omega⟩
      (Q m (ρ.letter (.odd b))) :=
    fun m => idxStrand_rowX ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX b hX _
      (l, tagTr v • l).1 (blkXv b v).1 (fun _ ht => ⟨congrArg Prod.fst ht.1.2, congrArg Prod.fst ht.2.2⟩)
      fun _ ht => ht.2.1
  have hSC : ∀ m, IdxStrand MTup (ρ.letter (.odd b)) (CutCol _ hX) ⟨3, by rw [sOf_odd]; omega⟩
      (Q m (ρ.letter (.odd b))) :=
    fun m => idxStrand_colX ρ P gg σ' fam mult enc rowI colI blkX multX liveI encA encE encX ιA hexM hinjA hinjX b hX _
      (l, tagTr v • l).2 (blkXv b v).2 (fun _ ht => ⟨congrArg Prod.snd ht.1.2, congrArg Prod.snd ht.2.2⟩)
      fun _ ht => ht.2.1
  have hTI : ∀ m, TupInj MTup (ρ.letter (.odd b)) (Q m (ρ.letter (.odd b))) := fun m =>
    tupInj_cut ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx enc rowI colI blkX multX encA encE encX ιA hinjA
      hinjX H _ _ (l, tagTr v • l) fun _ ht => ht.1.2
  refine readerX_keyedM crd CutRow CutCol b (ρ.letter (.odd b)) hX (sOf_odd ρ b) _ (readerCarrier_odd ρ b) hwo hwi _
    (fun i r r' => ?_) (fun i r r' => ?_) Q Q
    (fun o i h => wordIn_one_entry PΦ σ' hwi hwo _ _ _ o i h _ fun t t' hl hl' hK =>
      ⟨⟨⟨by norm_num, hl⟩, (hrd [v] 0 t t' hK).1, (hrdb [v] 0 t t' hK).1⟩,
        ⟨⟨by norm_num, hl'⟩, (hrd [v] 0 t t' hK).2, (hrdb [v] 0 t t' hK).2⟩⟩)
    (KRX b hX) (KCX b hX)
    (fun t t' => unit_cutX ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t t' _ rfl)
    (fun m => ⟨hSR m, hSR m⟩) (fun m => ⟨hSC m, hSC m⟩) (fun m => ⟨hTI m, hTI m⟩)
  · exact reader_posOp_comm PΦ σ' hwi hwo _ _ _ _ (RowL i r r') (hcR [v] 0 i r r')
  · exact reader_posOp_comm PΦ σ' hwi hwo _ _ _ _ (ColL i r r') (hcC [v] 0 i r r')

end CutRoles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

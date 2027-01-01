module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TagConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFamComm
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainSteps
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupTuples
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The conditions of the plain atoms from the tags of the coordinates

See Lemma 17.27. A plain role reads no tag but at its sort input, through the grade projector of
the tag of its reference, so its configured family at a list of tags reads the list only there; between a label and
the end of the steps of its input it gives the block of the coupon at the list (`couponBlk`, `endOfP`). Where the law
holds the fibre block at the tags is this block (`tagBlock_coupon`, `last_eq_endOfP`). The nonzero entries of the block
fit the label paths of the law and the fibre block vanishes off the law, when the nonzero entries of the block step
their label paths as the law prescribes (`plain_fitP`, `plain_lawP`), because a plain role prescribes every step
(`admP_plain_eq`).

The union of the blocks of a line swap of each grade is its block at the unit grade (`tagSwapU`). In frames which put
the lines at the unit grade on index pairs that do not depend on the labels, its strands are fixed and its gate is one
at them, so it satisfies the keyed block conditions (`swap_keysT`). The union of the blocks of a collected block at a
grade is the sum of its blocks at the tags of that grade (`tagBlockU`; Lemma 17.27). When its family
commutes with the projectors of the tags at its sort
ports, a nonzero entry carries one coordinate of `A` on its input and after its lines on its output, from the label to
its step (`block_U_entry`). The gate reads the class of the first tag on both strands of `A` (`rdDiag_grade_crd`,
`rdDiag_grade_supp`: the input resolution folded back to the first reader), so at an input on the projector of the
first tag the union is the block at that tag (`tagBlockU_single`) and the gate is one (`blockGate_one`); when a strand
of `A` with the left label determines the coordinate, the row letter is a function of the input and the gate accepts
only the coordinate of the tag, so the collected block satisfies the keyed block conditions (`block_keysT`). Both give
the conditions of the plain atoms (`plainCondsL_of_tags`, from `plainCondsL_of_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section PlainTags

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ}
  (σ' : Fin T.letters → ι) {e : Fin d ≃ Fin Dp}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The block of a coupon at a list of tags between two labels**: its family configured by the projectors of the
readers at the tags of the list, at the canonical references, in Kronecker coordinates between the labels. -/
def couponBlk (c : Fin T.signature.coupons) (z : List (Fin d)) (l l' : J₀) :
    AtomBlock Φ σ' (Fin.castAdd T.letters c) :=
  kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters c)) l l' *
    cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z) (Fam z)
      (Fin.castAdd T.letters c, refs₀) l l' *
    (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters c)) l l')ᴴ

/-- **The union of the blocks of a line swap of each grade**: at the unit grade its block from a label to the steps of
the label by its two lines, zero at the other grades. -/
def tagSwapU (ℓ ℓ' : LineLetter N) (l : J₀) (g : G) :
    AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))) :=
  if g = 1 then couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.swap ℓ ℓ')) [] l (lineR ℓ' (lineR ℓ l)) else 0

/-- **The union of the blocks of a coupon of each grade** (Lemma 17.27): the sum of its blocks at the tags of that
transition, from a label to the step of the label by the transition. -/
def tagBlockU (c : Fin T.signature.coupons) (l : J₀) (g : G) : AtomBlock Φ σ' (Fin.castAdd T.letters c) :=
  ∑ v ∈ Finset.univ.filter (fun v => tagTr v = g), couponBlk ρ roleOf Φ σ' Pt Pg Fam c [v] l (g • l)

/-- **The end label of the input of a role** at a configuration from the label of its left face, the plain roles read
at their tags: the end of the steps its law prescribes on its input. -/
def endOfP (k : CompiledRole N W) (τ : Config d) (l : J₀) : J₀ :=
  stepEnd (roleCsP lineR (tagSteps tagTr) ρ.words k τ).1 l

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The input of a line swap ends at the steps of its label by its two lines. -/
theorem endOfP_swap (ℓ ℓ' : LineLetter N) (τ : Config d) (l : J₀) :
    endOfP ρ tagTr lineR (.swap ℓ ℓ') τ l = lineR ℓ' (lineR ℓ l) := by
  simp [endOfP, roleCsP, roleTagsP, isGuardedRole, keepsTag, wordCs, CompiledRole.input, CompiledLetter.ofLine,
    stepEnd, Equiv.Perm.smul_def]

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The input of a collected block ends at the step of its label by the transition of the first tag. -/
theorem endOfP_block (w : W) (τ : Config d) (l : J₀) : endOfP ρ tagTr lineR (.block w) τ l = tagTr τ.1 • l := by
  rw [endOfP, roleCsP_block]
  rfl

omit [DecidableEq G] in
/-- **Where the law holds the input of a plain role ends at the end of its steps.** -/
theorem last_eq_endOfP (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isPlain k = true)
    (zz : List (Fin d) × List (Fin d)) (refs : TagRefs)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (h : fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q) :
    p (Fin.last _) = endOfP ρ tagTr lineR k (refConfig zz refs) (p 0) := by
  obtain ⟨-, -, hp, -⟩ := fibreLawP_adm lineR (tagSteps tagTr) ρ roleOf zz h
  rw [atomCsP_coupon, hinj] at hp
  have hli : (roleCsP lineR (tagSteps tagTr) ρ.words k (refConfig zz refs)).1.length =
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length := by
    rw [withReaders_input_coupon, ρ.input_eq, List.length_map]
    exact wordCs_length lineR _ _
  have e := stepsOK_end _ (lab p) (roleCsP_plain_isSome lineR (tagSteps tagTr) ρ.words hk _).1 hp
  rw [hli, lab_last, lab_zero] at e
  exact e

omit [DecidableEq G] [NeZero n] in
/-- **An admissible pair of label paths at a plain role is its law.** -/
theorem fibreLawP_of_adm (hinj : ∀ k, roleOf (ρ.coupon k) = k) {k : CompiledRole N W} (hk : isPlain k = true)
    (zz : List (Fin d) × List (Fin d)) (refs : TagRefs)
    {p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))}
    {q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))}
    (h : AdmP lineR (tagSteps tagTr) ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p q) :
    fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q := by
  classical
  have hex : ∃ q', AdmP lineR (tagSteps tagTr) ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p q' :=
    ⟨q, h⟩
  unfold fibreLawP
  rw [dite_eq_left hex]
  exact congrArg some (admP_plain_eq lineR (tagSteps tagTr) ρ roleOf zz hinj hk refs hex.choose_spec h rfl).2

omit [DecidableEq G] [NeZero n] [MulAction G J₀] in
/-- **The block of a line swap reads no tags**: its family is the family of its coupon. -/
theorem couponBlk_swap (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (ℓ ℓ' : LineLetter N) (z z' : List (Fin d)) (l l' : J₀) :
    couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.swap ℓ ℓ')) z l l' =
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.swap ℓ ℓ')) z' l l' := by
  have hin : ∀ z : List (Fin d), inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z)
      (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs₀) = 1 := fun z => by
    simp only [inProj, Fin.addCases_left, hinj]
    rfl
  have hout : ∀ z : List (Fin d), outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z)
      (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs₀) = 1 := fun z => by
    simp only [outProj, Fin.addCases_left, hinj]
    rfl
  unfold couponBlk cfgFamily
  rw [projFamily_of_one (ho := hout z) (hi := hin z), projFamily_of_one (ho := hout z') (hi := hin z'),
    hFc z z' _ refs₀ refs₀]

omit [CommGroup G] [DecidableEq G] [NeZero n] [MulAction G J₀] in
/-- **The block of a collected block reads only its first tag.** -/
theorem couponBlk_block (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (w : W) (z z' : List (Fin d)) (hz : z.getD 0 0 = z'.getD 0 0) (l l' : J₀) :
    couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) z l l' =
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) z' l l' := by
  have hin : inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) =
      inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z') (ptAt Φ (someL σ') Pg z')
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) := by
    simp only [inProj, Fin.addCases_left, hinj]
    show portProj (ptAt Φ (someL σ') Pg z) (portReaders (W := W) (CompiledRole.block (N := N) w).input)
        (refIdxTag refs₀) =
      portProj (ptAt Φ (someL σ') Pg z') (portReaders (W := W) (CompiledRole.block (N := N) w).input)
        (refIdxTag refs₀)
    rw [show portReaders (W := W) (CompiledRole.block (N := N) w).input = [⟨0, .read .even⟩] from rfl,
      portProj_singleton, portProj_singleton]
    congr 1
    funext x
    exact congrArg (Pg x) hz
  have hout : outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) =
      outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z') (ptAt Φ (someL σ') Pg z')
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) := by
    simp only [outProj, Fin.addCases_left, hinj]
    rfl
  unfold couponBlk cfgFamily projFamily
  rw [hin, hout, hFc z z' _ refs₀ refs₀]

variable {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}

omit [DecidableEq G] [NeZero n] [MulAction G J₀] in
/-- **The fibre block of an atom of a coupon at the tags is its block at the canonical list of its configuration**
between the end labels of the path, when its family at the points of the tags is the configured family (`hΨ`) and
the families of the coupons read no tags (`hFc`). -/
theorem tagBlock_coupon
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (c : Fin T.signature.coupons) (refs : TagRefs) (h : (Fin.castAdd T.letters c, refs) ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters c))) :
    tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters c, refs) t p =
      couponBlk ρ roleOf Φ σ' Pt Pg Fam c (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)) (p 0)
        (p (Fin.last _)) := by
  unfold tagBlock couponBlk
  rw [hΨ t _ h, cfgFamily_canon ρ roleOf Φ (someL σ') Pt Pg Fam hFc]

omit [DecidableEq G] [NeZero n] in
/-- **The nonzero entries of the block of a plain role fit the label paths of the law**, when the nonzero entries of
its blocks step their label paths as its law prescribes (`hio`). -/
theorem plain_fitP (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isPlain k = true)
    (hio : ∀ (τ : Config d) (l c : J₀)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))),
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon k) (cfgList τ) l c o i ≠ 0 →
      p 0 = l → p (Fin.last _) = c → q 0 = l → q (Fin.last _) = c →
      LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
      StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words k τ).1 (lab p) ∧
        StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words k τ).2 (lab q))
    (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon k) (cfgList (refConfig (List.ofFn t, List.ofFn t) refs))
      (p 0) (endOfP ρ tagTr lineR k (refConfig (List.ofFn t, List.ofFn t) refs) (p 0)) o i ≠ 0) :
    LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i := by
  obtain ⟨⟨q', hq0, hql, hqf⟩, ⟨p', hp0, hpl, hpf⟩, -, -⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList (refConfig (List.ofFn t, List.ofFn t) refs))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0)
      (endOfP ρ tagTr lineR k (refConfig (List.ofFn t, List.ofFn t) refs) (p 0)) o i hne
  obtain ⟨hsp, hsq⟩ := hio _ (p 0) _ p' q' o i hne hp0 hpl hq0 hql hqf hpf
  have hA : AdmP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p' q' := by
    refine ⟨hq0.trans hp0.symm, hql.trans hpl.symm, ?_, ?_⟩
    · rw [atomCsP_coupon, hinj]
      exact hsp
    · rw [atomCsP_coupon, hinj]
      exact hsq
  obtain ⟨rfl, rfl⟩ := admP_plain_eq lineR (tagSteps tagTr) ρ roleOf _ hinj hk refs
    (fibreLawP_adm lineR (tagSteps tagTr) ρ roleOf _ hlaw) hA hp0.symm
  exact ⟨hqf, hpf⟩

omit [DecidableEq G] [NeZero n] in
/-- **The fibre block of a plain role vanishes off the law** at tuples fitting label paths with common ends, when its
family at the points of the tags is the configured family (`hΨ`), the families of the coupons read no tags (`hFc`)
and the nonzero entries of its blocks step their label paths as its law prescribes (`hio`). -/
theorem plain_lawP (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isPlain k = true)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hio : ∀ (τ : Config d) (l c : J₀)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))),
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon k) (cfgList τ) l c o i ≠ 0 →
      p 0 = l → p (Fin.last _) = c → q 0 = l → q (Fin.last _) = c →
      LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
      StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words k τ).1 (lab p) ∧
        StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words k τ).2 (lab q))
    (refs : TagRefs) (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S) :
    ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))), EndsAgree p q →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
        (Fin.castAdd T.letters (ρ.coupon k), refs) p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) t p o i = 0 := by
  intro t p q hE hlaw o i ho hi
  by_contra hne
  apply hlaw
  rw [tagBlock_coupon ρ roleOf Φ σ' Pt Pg Fam hΨ hFc _ refs h t p] at hne
  obtain ⟨hsp, hsq⟩ := hio _ (p 0) (p (Fin.last _)) p q o i hne rfl rfl hE.1 hE.2 ho hi
  have hA : AdmP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p q := by
    refine ⟨hE.1, hE.2, ?_, ?_⟩
    · rw [atomCsP_coupon, hinj]
      exact hsp
    · rw [atomCsP_coupon, hinj]
      exact hsq
  exact fibreLawP_of_adm ρ roleOf tagTr lineR hinj hk _ refs hA

/-! ## The line swaps -/

/-- **The lines of a word of lines step every fitting label path by their permutations.** -/
theorem stepsOK_lines (hL : LineDims ρ lineR Φ (someL σ')) (ls : List (LineLetter N)) {w : List (Fin T.letters)}
    (hw : w = ls.map fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) (p : Path J₀ w)
    (i : WordIdx (pdim Φ (someL σ')) w) (hfit : LabelsFit Φ (someL σ') w p i) :
    StepsOK (ls.map fun ℓ => some (lineR ℓ)) (lab p) := by
  refine stepsOK_of_posOp_eq Φ (someL σ') hw 1 _ p i (by simp) (fun m hm h hc => ?_) hfit ?_
  · have hm' : m < ls.length := by simpa using hm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hm', Option.map_some, Option.some.injEq] at hc
    subst hc
    have e : (ls.map fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)).get ⟨m, hm⟩ =
        ρ.letter (CompiledLetter.ofLine (ls[m]'hm')) := by
      simp
    rw [e]
    intro s _
    exact line_step ρ lineR hL _ s
  · rw [posOp_one]
    exact ⟨i, Or.inl (by simp)⟩

variable (trXL : Bool → J₀ → J₀ → G) (κ : Lp.K →+* ℂ) {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  (lix : LineLetter N → Fin n × Fin n)

omit [NeZero n] [NeZero d] in
/-- **The strands of the coordinates of two lines** in frames which put the lines at the unit grade on the index pairs
`lix` of the lines. -/
theorem two_lines_strands (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (ℓ ℓ' : LineLetter N) {w : List (Fin T.letters)}
    (hw : w = [ρ.letter (CompiledLetter.ofLine ℓ), ρ.letter (CompiledLetter.ofLine ℓ')])
    (i : WordIdx (pdim Φ (someL σ')) w) :
    tupStrands crd Fr tup i =
      [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2), crd (1, (lix ℓ').1), crd (1, (lix ℓ').2)] := by
  subst hw
  obtain ⟨s₀, s₁, u⟩ := i
  simp only [tupStrands, toListS_tupCoords_cons, ofFn_of_eq_two (sOf_ofLine ρ ℓ), ofFn_of_eq_two (sOf_ofLine ρ ℓ'),
    TC.lineGrade, hlineTup]
  rfl

omit [NeZero d] [MulAction G J₀] in
/-- **The diagonal reader entry of a line read off by keys at the unit transition**: one exactly at the index of its
strand at the label. -/
theorem rdDiag_line_crd [Fintype G] (trX : Bool → J₀ → Fin d → G) (K : KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d))
    (m : LineLetter N) (j : Fin 4) (v : Fin d) (l : J₀) (μ : Fin n) :
    rdDiag crd (keyFrRL tagTr trX κ crd K Fr tup) (.reader (ρ.letter (CompiledLetter.ofLine m)) j) v l (crd (1, μ)) =
      if lineIdxAt (K.lineIdx m l) j = μ then 1 else 0 := by
  simp only [rdDiag, readerL, gradedL_crd, blockL, id, ↓reduceIte, keyFrRL_line, Matrix.single_apply, and_self]

/-- **The gate of a line swap is one at the strands of its lines** when the index pairs of the lines do not depend on
the labels. -/
theorem swapGate_lix [Fintype G] (K : KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d))
    (hK : ∀ m l, K.lineIdx m l = lix m) (ℓ ℓ' : LineLetter N) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    swapGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd K Fr tup) ℓ ℓ' t refs l
      [crd (1, (lix ℓ').1), crd (1, (lix ℓ').2), crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]
      [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2), crd (1, (lix ℓ').1), crd (1, (lix ℓ').2)] = 1 := by
  simp [swapGate, rdDiag_line_crd, hK, lineIdxAt]

omit [DecidableEq G] in
/-- **The nonzero entries of a line swap step their label paths by its lines.** -/
theorem swap_hio (hL : LineDims ρ lineR Φ (someL σ')) (ℓ ℓ' : LineLetter N) (τ : Config d) (l c : J₀)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (_ : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.swap ℓ ℓ')) (cfgList τ) l c o i ≠ 0)
    (_ : p 0 = l) (_ : p (Fin.last _) = c) (_ : q 0 = l) (_ : q (Fin.last _) = c)
    (ho : LabelsFit Φ (someL σ') _ q o) (hi : LabelsFit Φ (someL σ') _ p i) :
    StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words (.swap ℓ ℓ') τ).1 (lab p) ∧
      StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words (.swap ℓ ℓ') τ).2 (lab q) := by
  have hcs : roleCsP lineR (tagSteps tagTr) ρ.words (.swap ℓ ℓ') τ =
      ([ℓ, ℓ'].map fun m => some (lineR m), [ℓ', ℓ].map fun m => some (lineR m)) := by
    simp [roleCsP, roleTagsP, isGuardedRole, keepsTag, wordCs, CompiledRole.input, CompiledRole.output,
      CompiledLetter.ofLine]
  rw [hcs]
  exact ⟨stepsOK_lines ρ lineR Φ σ' hL [ℓ, ℓ'] (swap_input ρ ℓ ℓ') p i hi,
    stepsOK_lines ρ lineR Φ σ' hL [ℓ', ℓ] (swap_output ρ ℓ ℓ') q o ho⟩

/-- **The blocks of the atoms read off by keys from the tags with the unions of the plain roles of the tags**: the
unions of the blocks of the line swaps (`tagSwapU`) and of the collected blocks (`tagBlockU`), and the lines on index
pairs that do not depend on the labels, with the keys `kE` of the edge, `kX` of the exchanges and `kEv`, `kOd`, `kLf`
of the fields and the odd leaves (by default their carriers). -/
abbrev TagKeyBlocksP (kE : Bool → Fin 4 → Prop := fun b j => j = if b then 2 else 1)
    (kX : LineLetter N → Bool → Fin 6 → Prop := fun _ b j => j = if b then 2 else 1)
    (kEv : Fin N → Fin 3 → Prop := fun _ j => j = 0) (kOd : Fin N → Bool → Fin 4 → Prop := fun _ _ j => j = 3)
    (kLf : Fin N → Bool → Fin 3 → Prop := fun _ _ j => j = 1) :
    KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d) :=
  TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (tagSwapU ρ roleOf lineR Φ σ' Pt Pg Fam)
    (tagBlockU ρ roleOf tagTr Φ σ' Pt Pg Fam) (fun ℓ _ => lix ℓ) kE kX kEv kOd kLf

variable {kE : Bool → Fin 4 → Prop} {kX : LineLetter N → Bool → Fin 6 → Prop}
variable {kEv : Fin N → Fin 3 → Prop} {kOd : Fin N → Bool → Fin 4 → Prop} {kLf : Fin N → Bool → Fin 3 → Prop}

open scoped Notation.PK

omit [NeZero n] in
/-- The keyed union of a line swap is the union of its blocks of the tags. -/
theorem tagKeyBlocksP_swap (ℓ ℓ' : LineLetter N) :
    (PK).swap ℓ ℓ' = tagSwapU ρ roleOf lineR Φ σ' Pt Pg Fam ℓ ℓ' := rfl

omit [NeZero n] in
/-- The keyed index pair of a line is its index pair. -/
theorem tagKeyBlocksP_lineIdx (m : LineLetter N) (l : J₀) : (PK).lineIdx m l = lix m := rfl

/-- **The block conditions of a line swap read off by keys from the tags of the coordinates** (Lemma 17.27): its
union at the unit grade is its block, whose nonzero entries keep the strands of the first line and the second strand
of the second line, the lines sitting at the unit grade on index pairs that do not depend on the labels (`hlineTup`),
so its gate is one at them; its law prescribes only the steps of its lines. -/
theorem swap_keysT [Fintype G] (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam) (hL : LineDims ρ lineR Φ (someL σ'))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (ℓ ℓ' : LineLetter N) :
    PlainKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.swap ℓ ℓ') (0 : Fin 1)
      (fun l g => SwapCond crd g ((keyCS crd PK) ℓ l).1 ((keyCS crd PK) ℓ l).2
        ((keyCS crd PK) ℓ' (lineR ℓ l)).2) (swapPos crd) (fun _ _ => 1)
      (fun refs t l ys xs => swapGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd PK Fr tup) ℓ ℓ' t refs l
        ys xs)
      ((PK).swap ℓ ℓ') where
  pat l g o i h := by
    have hg : g = 1 := by
      by_contra hg
      apply h
      rw [tagKeyBlocksP_swap]
      simp [tagSwapU, hg]
    subst hg
    rw [two_lines_strands ρ tagTr Φ σ' Pt trXL crd lix TC hlineTup ℓ' ℓ (swap_output ρ ℓ ℓ') o,
      two_lines_strands ρ tagTr Φ σ' Pt trXL crd lix TC hlineTup ℓ ℓ' (swap_input ρ ℓ ℓ') i]
    simp [SwapCond, crdAt, crdIdx_crd, tagKeyBlocksP_lineIdx]
  keyed _ _ _ := keyedOn_of_union (fun _ _ _ _ _ _ j hj => absurd (Fin.fin_one_eq_zero j) hj)
    (fun _ _ _ _ _ _ _ j hj => absurd (Fin.fin_one_eq_zero j) hj)
    (fun _ _ _ _ _ _ _ j hj => absurd (Fin.fin_one_eq_zero j) hj)
  incl l g o i := by
    rw [tagKeyBlocksP_swap]
    unfold tagSwapU
    split_ifs
    · exact hCI (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs₀) [] l _ o i
    · exact ⟨0, by simp⟩
  blk refs h t p q hlaw o i _ _ := by
    rw [two_lines_strands ρ tagTr Φ σ' Pt trXL crd lix TC hlineTup ℓ' ℓ (swap_output ρ ℓ ℓ') o,
      two_lines_strands ρ tagTr Φ σ' Pt trXL crd lix TC hlineTup ℓ ℓ' (swap_input ρ ℓ ℓ') i,
      swapGate_lix ρ tagTr lineR Φ σ' trXL κ crd lix PK (fun _ _ => rfl), map_one, one_mul, tagKeyBlocksP_swap]
    unfold tagSwapU
    rw [ite_eq_left rfl, tagBlock_coupon ρ roleOf Φ σ' Pt Pg Fam hΨ hFc _ refs h t p,
      last_eq_endOfP ρ roleOf tagTr lineR hinj (.swap ℓ ℓ') rfl _ refs p q hlaw, endOfP_swap,
      couponBlk_swap ρ roleOf Φ σ' Pt Pg Fam hinj hFc ℓ ℓ' _ []]
  fit refs _ t p q hlaw o i hne := by
    rw [tagKeyBlocksP_swap] at hne
    unfold tagSwapU at hne
    rw [ite_eq_left rfl] at hne
    refine plain_fitP ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.swap ℓ ℓ') rfl
      (swap_hio ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hL ℓ ℓ') refs t p q hlaw o i ?_
    rw [endOfP_swap, couponBlk_swap ρ roleOf Φ σ' Pt Pg Fam hinj hFc ℓ ℓ' _ []]
    exact hne
  law refs h := plain_lawP ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.swap ℓ ℓ') rfl hΨ hFc
    (swap_hio ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hL ℓ ℓ') refs h

/-! ## The collected blocks -/

omit [NeZero n] [NeZero d] in
/-- **The coordinate of `A` after lines in the support of a projector at its position**: a tuple of coordinates of lines
followed by `A`, fitting a label path, with a nonzero diagonal entry of the operator of a projector at the position of
`A`, has its coordinate of `A` in the support of the projector, between the labels of the path at that position, and its
strands are those of the lines at the unit grade on their index pairs `lix`, then those of the coordinate of `A`. -/
theorem lines_A_out (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (Q : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ) :
    ∀ (ls : List (LineLetter N)) {v : List (Fin T.letters)}
      (_ : v = ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]) (q : Path J₀ v)
      (o : WordIdx (pdim Φ (someL σ')) v), LabelsFit Φ (someL σ') _ q o →
      InSupp (posOp v (PosFam.single ls.length Q)) o →
      ∃ s : Fin (pdim Φ (someL σ') (ρ.letter .even)), InSupp (Q (ρ.letter .even)) s ∧
        coordLabels Φ (someL σ') _ s = (lab q ls.length, lab q (ls.length + 1)) ∧
        tupStrands crd Fr tup o = ls.flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) ++
          List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s, tupT Φ (someL σ') (sOf ρ) tup _ s j))
  | [], v, hv, q, o, hfit, hS => by
    obtain rfl : v = [ρ.letter .even] := hv
    obtain ⟨s, u⟩ := o
    refine ⟨s, ?_, ?_, ?_⟩
    · simpa [PosFam.single] using (inSupp_posOp_cons hS).1
    · show coordLabels Φ (someL σ') _ s = (lab q 0, lab q (0 + 1))
      rw [lab_zero]
      exact hfit.1
    · unfold tupStrands
      rw [toListS_tupCoords_cons]
      simp [toListS]
  | ℓ :: ls, v, hv, q, o, hfit, hS => by
    obtain rfl : v = ρ.letter (CompiledLetter.ofLine ℓ) ::
        (ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]) := hv
    obtain ⟨s₀, o'⟩ := o
    have hS' := (inSupp_posOp_cons hS).2
    have hsh : PosFam.shift 1 (PosFam.single (ℓ :: ls).length Q) = PosFam.single ls.length Q := by
      funext k
      simp only [PosFam.shift, PosFam.single, List.length_cons, Nat.add_right_cancel_iff]
    rw [hsh] at hS'
    obtain ⟨s, hs, hl, hst⟩ := lines_A_out TC hlineTup Q ls rfl (fun i => q i.succ) o' hfit.2 hS'
    refine ⟨s, hs, ?_, ?_⟩
    · rw [hl, lab_succ q ls.length (by simp), lab_succ q (ls.length + 1) (by simp)]
      rfl
    · unfold tupStrands at hst ⊢
      rw [toListS_tupCoords_cons]
      dsimp only
      rw [hst, ofFn_of_eq_two (sOf_ofLine ρ ℓ), TC.lineGrade, hlineTup, hlineTup]
      simp

omit [CommGroup G] [DecidableEq G] [NeZero n] [NeZero d] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- A function of the lines alone, collected over the pairs of the lines with the labels before them. -/
theorem flatMap_pairsFrom_fst {β : Type} (f : LineLetter N → List β) :
    ∀ (ls : List (LineLetter N)) (x : J₀), (pairsFrom lineR x ls).flatMap (fun pr => f pr.1) = ls.flatMap f
  | [], _ => rfl
  | ℓ :: ls, x => by
    simp only [pairsFrom, List.flatMap_cons, flatMap_pairsFrom_fst f ls]

omit [NeZero n] in
/-- **The strands of the lines of a collected block read off by keys** are those of its lines on their index pairs at
the unit grade, whatever the labels. -/
theorem blockCodes_lix (w : W) (l : J₀) :
    blockCodes ρ lineR (keyCL crd (TagKeyBlocksP ρ roleOf tagTr lineR Φ σ' Pt Pg Fam lix kE kX kEv kOd kLf)) w l =
      (ρ.words w).flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) := by
  unfold blockCodes
  simp only [digits_keyCL, tagKeyBlocksP_lineIdx]
  exact flatMap_pairsFrom_fst lineR (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) _ _

/-- **The cups of the lines of a collected block read off by keys are one** at the strands of its lines. -/
theorem blockCupVal_lix (par : Fin sd → ZMod 2) (w : W) (l : J₀) :
    blockCupVal ρ lineR
      (keyPlainML κ crd par (TagKeyBlocksP ρ roleOf tagTr lineR Φ σ' Pt Pg Fam lix kE kX kEv kOd kLf) Fr tup)
      (keyCL crd (TagKeyBlocksP ρ roleOf tagTr lineR Φ σ' Pt Pg Fam lix kE kX kEv kOd kLf)) w l = 1 := by
  unfold blockCupVal blockPairs
  rw [← List.map_reverse]
  generalize (pairsFrom lineR l (ρ.words w)).reverse = L
  induction L with
  | nil => rfl
  | cons pr L ih =>
    rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.prod_cons, ih, mul_one]
    simp [keyPlainML, digits_keyCL, tagKeyBlocksP_lineIdx]

omit [MulAction G J₀] in
/-- **The output of a nonzero entry of the block of a collected block is in the support of the grade projector of its
tag at its `A`**, when the families of the collected blocks commute with the grade projectors of their sort ports
(`hcomm`). -/
theorem block_out_supp (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (w : W) (z : List (Fin d)) (l c : J₀)
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hne : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) z l c o i ≠ 0) :
    InSupp (posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))
      (PosFam.single (ρ.words w).length (projAt (ptAt Φ (someL σ') Pg z) 0))) o := by
  have h1 := hcomm z w [] 0 l c
  have hr : ((stdConfig ρ.words).refs (CompiledRole.block w) [] 0).1.2 = 0 := rfl
  rw [hr, hFc z z _ _ refs₀, portReaders_block, portProj_singleton,
    show portReaders (W := W) (CompiledRole.block (N := N) w).input = [⟨0, .read .even⟩] from rfl,
    portProj_singleton] at h1
  dsimp only at h1
  have hout : outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) = 1 := by
    simp only [outProj, Fin.addCases_left, hinj]
    rfl
  have hin : inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) =
      PosFam.single 0 (projAt (ptAt Φ (someL σ') Pg z) 0) := by
    simp only [inProj, Fin.addCases_left, hinj]
    show portProj (ptAt Φ (someL σ') Pg z) (portReaders (W := W) (CompiledRole.block (N := N) w).input)
      (refIdxTag refs₀) = _
    rw [show portReaders (W := W) (CompiledRole.block (N := N) w).input = [⟨0, .read .even⟩] from rfl,
      portProj_singleton]
    rfl
  have key : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) z l c =
      kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))) l c *
          (kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))
            l c)ᴴ *
        posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))
          (PosFam.single (ρ.words w).length (projAt (ptAt Φ (someL σ') Pg z) 0)) *
        (kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))) l c *
          Fam z (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) l c *
          (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))
            l c)ᴴ) := by
    unfold couponBlk cfgFamily projFamily
    rw [hout, hin, posOp_one, Matrix.mul_one, kronAt_gram, Matrix.one_mul]
    have h1' := congrArg (fun M => kronAt Φ (someL σ')
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))) l c * M *
        (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))) l c)ᴴ)
      h1
    simp only [Matrix.mul_assoc] at h1' ⊢
    exact h1'
  rw [key, kronAt_mul_conjTranspose, Matrix.mul_apply] at hne
  obtain ⟨o', -, ho'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h2 := left_ne_zero_of_mul ho'
  rw [Matrix.diagonal_mul] at h2
  exact ⟨o', Or.inl (right_ne_zero_of_mul h2)⟩

omit [CommGroup G] [NeZero n] [NeZero d] [MulAction G J₀] in
/-- **A nonzero diagonal entry of the Kronecker operator of a family on a one-letter word** at a coordinate with labels
`(b, c)` gives a nonzero entry of the block of the family at `(b, c)` whose input carries the strands of the
coordinate. -/
theorem kron_one_exists {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ) (b c : J₀)
    (s : Fin (pdim Φ (someL σ') x)) (hl : coordLabels Φ (someL σ') x s = (b, c))
    (h : readerKron Φ (someL σ') x (castFam Φ (someL σ') hu hv M) s s ≠ 0) :
    ∃ (o : WordIdx (pdim Φ (someL σ')) v) (i : WordIdx (pdim Φ (someL σ')) u),
      (kronAt Φ (someL σ') v b c * M b c * (kronAt Φ (someL σ') u b c)ᴴ) o i ≠ 0 ∧
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x s, tupT Φ (someL σ') (sOf ρ) tup x s j)) := by
  subst hu hv
  refine ⟨(s, ()), (s, ()), ?_, ?_⟩
  · rw [readerKron_eq_entry Φ (someL σ') x _ b c s s hl] at h
    exact h
  · unfold tupStrands
    rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]

/-- **The diagonal entry of a grade reader of `A` read off by keys at a strand of a coordinate of `A` on the projector
of the tag at the left label is one**: the class reader of the tag accepts the strands of its coordinate, when the
Kronecker operator of the family of the reader of `A` at a tag is the projector of the tag (`hRd`). -/
theorem rdDiag_grade_crd [Fintype G] (trX : Bool → J₀ → Fin d → G) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron Φ (someL σ') (ρ.letter .even)
      (readerFam Φ (someL σ') (Fam z) (ρ.letter .even) t) = Pt (ρ.letter .even) (z.getD t 0))
    (j : Fin 4) (v : Fin d) (l : J₀) (s : Fin (pdim Φ (someL σ') (ρ.letter .even)))
    (hj : j.val < sOf ρ (ρ.letter .even)) (hP : Pt (ρ.letter .even) v s s ≠ 0)
    (hl : (coordLabels Φ (someL σ') _ s).1 = l) :
    rdDiag crd (keyFrRL tagTr trX κ crd PK Fr tup) (.gradeReader (ρ.letter .even) j) v l
      (crd (tagTr v, tupT Φ (someL σ') (sOf ρ) tup _ s ⟨j.val, hj⟩)) = 1 := by
  have st := TC.shift _ v s (isSortT_even ρ) ⟨s, Or.inl hP⟩
  have hl' : coordLabels Φ (someL σ') _ s = (l, tagTr v • l) := Prod.ext hl (by rw [st, hl])
  have hK : readerKron Φ (someL σ') (ρ.letter .even) (readerFam Φ (someL σ') (Fam [v]) (ρ.letter .even) 0) s s ≠
      0 := by
    rw [hRd [v] 0]
    simpa using hP
  obtain ⟨o, i, hne, hst⟩ := kron_one_exists ρ Φ σ' crd (withReaders_input_reader T.signature (ρ.letter .even))
    (withReaders_output_reader T.signature (ρ.letter .even))
    (Fam [v] (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs 0)) l (tagTr v • l) s hl' hK
  simp only [rdDiag, readerL, gradedL_crd, blockL, id, ↓reduceIte, keyFrRL, keyGradeReader, Matrix.diagonal_apply_eq]
  refine ite_eq_left ⟨o, i, hne, ?_⟩
  rw [hst]
  exact crdAt_ofFn crd _ _ ⟨j.val, hj⟩

/-- **A nonzero diagonal entry of a grade reader of `A` read off by keys** sits at the strand of the coordinate of `A`
on the projector of the tag at the left label, when the Kronecker operator of the family of the reader of `A` at a tag
is the projector of the tag (`hRd`). -/
theorem rdDiag_grade_supp [Fintype G] (trX : Bool → J₀ → Fin d → G) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron Φ (someL σ') (ρ.letter .even)
      (readerFam Φ (someL σ') (Fam z) (ρ.letter .even) t) = Pt (ρ.letter .even) (z.getD t 0))
    (j : Fin 4) (v : Fin d) (l : J₀) (z : Fin sd) (hj : j.val < sOf ρ (ρ.letter .even))
    (hz : rdDiag crd (keyFrRL tagTr trX κ crd PK Fr tup) (.gradeReader (ρ.letter .even) j) v l z ≠ 0) :
    ∃ s : Fin (pdim Φ (someL σ') (ρ.letter .even)), Pt (ρ.letter .even) v s s ≠ 0 ∧
      coordLabels Φ (someL σ') _ s = (l, tagTr v • l) ∧
      z = crd (tagTr v, tupT Φ (someL σ') (sOf ρ) tup _ s ⟨j.val, hj⟩) := by
  obtain ⟨h', μ, rfl, hF⟩ := exists_of_readerL_diag_ne crd hz
  simp only [keyFrRL, keyGradeReader] at hF
  split_ifs at hF with hh
  · rw [Matrix.diagonal_apply_eq] at hF
    split_ifs at hF with hex
    · obtain ⟨o, i, hne, hμ⟩ := hex
      obtain ⟨s, -, hs', hl, hP, -, -⟩ := reader_coords ρ crd (Fr := Fr) (tup := tup) Pt Fam hRd
        (fun v s s' => TC.diag _ v s s' (letter_odd_ne_even ρ)) [v] 0 l (tagTr v • l) o i hne
      refine ⟨s, by simpa using hP, hl, ?_⟩
      rw [hh, ← hμ, hs']
      exact congrArg (fun m => crd (tagTr v, m)) (crdAt_ofFn crd _ _ ⟨j.val, hj⟩)
    · exact absurd rfl hF
  · exact absurd rfl hF

/-- **The configured inputs of a collected block** at a list of tags: the grade projector of the first tag of the list
on its `A`. -/
theorem inProj_block (hinj : ∀ k, roleOf (ρ.coupon k) = k) (w : W) (z : List (Fin d)) :
    inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) =
      PosFam.single 0 (projAt (ptAt Φ (someL σ') Pg z) 0) := by
  simp only [inProj, Fin.addCases_left, hinj]
  show portProj (ptAt Φ (someL σ') Pg z) (portReaders (W := W) (CompiledRole.block (N := N) w).input)
    (refIdxTag refs₀) = _
  rw [show portReaders (W := W) (CompiledRole.block (N := N) w).input = [⟨0, .read .even⟩] from rfl,
    portProj_singleton]
  rfl

omit [NeZero n] in
/-- **A nonzero entry of the block of a collected block at a list of tags between two labels**: its input is a
coordinate of `A` between the two labels in the support of the grade projector of the first tag, its output fits a
label path between the labels and ends with lines on their index pairs and a coordinate of `A` in the support of that
projector, from the label after the lines to the end. -/
theorem block_entry (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (w : W) (z : List (Fin d)) (l c : J₀)
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hne : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) z l c o i ≠ 0) :
    ∃ (s s' : Fin (pdim Φ (someL σ') (ρ.letter .even)))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w))))),
      q 0 = l ∧ q (Fin.last _) = c ∧ LabelsFit Φ (someL σ') _ q o ∧
      InSupp (Pg (ρ.letter .even) (z.getD 0 0)) s ∧ coordLabels Φ (someL σ') _ s = (l, c) ∧
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s, tupT Φ (someL σ') (sOf ρ) tup _ s j)) ∧
      InSupp (Pg (ρ.letter .even) (z.getD 0 0)) s' ∧
      coordLabels Φ (someL σ') _ s' = (lab q (ρ.words w).length, c) ∧
      tupStrands crd Fr tup o = (ρ.words w).flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) ++
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s', tupT Φ (someL σ') (sOf ρ) tup _ s' j)) := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, -, hpi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam z (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) l c o i
      hne
  rw [inProj_block ρ roleOf Φ σ' Pt Pg hinj w z] at hpi
  obtain ⟨s, hs, hsl, hst⟩ := lines_A_out ρ tagTr Φ σ' Pt trXL crd lix TC hlineTup
    (projAt (ptAt Φ (someL σ') Pg z) 0) [] (block_input ρ w) p i hpf hpi
  obtain ⟨s', hs', hsl', hst'⟩ := lines_A_out ρ tagTr Φ σ' Pt trXL crd lix TC hlineTup
    (projAt (ptAt Φ (someL σ') Pg z) 0) (ρ.words w) (block_output ρ w) q o hqf
    (block_out_supp ρ roleOf Φ σ' Pt Pg Fam hinj hFc hcomm w z l c o i hne)
  have hlin : ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))).length =
      ([] : List (LineLetter N)).length + 1 := by
    rw [block_input]
    rfl
  have hlout : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))).length =
      (ρ.words w).length + 1 := by
    rw [block_output]
    simp
  refine ⟨s, s', q, hq0, hql, hqf, hs, ?_, ?_, hs', ?_, hst'⟩
  · rw [hsl, ← hlin, lab_last, hpl, List.length_nil, lab_zero, hp0]
  · rw [hst]
    rfl
  · rw [hsl', ← hlout, lab_last, hql]

omit [NeZero n] [NeZero d] in
/-- The coordinates of `A` on a grade projector carry the grade of the tag and step the labels by it, when the grade
projectors of `A` are the projectors of the tags (`hPgA`). -/
theorem pg_supp_of_eq (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hPgA : ∀ v, Pg (ρ.letter .even) v = Pt (ρ.letter .even) v) (v : Fin d)
    (s : Fin (pdim Φ (someL σ') (ρ.letter .even))) (hs : InSupp (Pg (ρ.letter .even) v) s) :
    grT Φ (someL σ') Fr.gr (ρ.letter .even) s = tagTr v ∧
      (coordLabels Φ (someL σ') (ρ.letter .even) s).2 = tagTr v • (coordLabels Φ (someL σ') (ρ.letter .even) s).1 := by
  rw [hPgA] at hs
  exact ⟨TC.grade v s (TC.diag_a hs), TC.shift _ v s (isSortT_even ρ) hs⟩

omit [CommGroup G] [DecidableEq G] [NeZero n] [NeZero d] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] [NeZero sd] in
/-- The indices of the strands of `A` at one transition are determined by the strand coordinates. -/
theorem ofFn_crd_inj {g g' : G} {ι ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n}
    (h : List.ofFn (fun k => crd (g, ι k)) = List.ofFn (fun k => crd (g', ι' k))) : ι = ι' := by
  funext j
  exact (Prod.mk.inj (crd.injective (congrFun (List.ofFn_injective h) j))).2

omit [DecidableEq G] [NeZero n] [NeZero d] [NeZero sd] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- The strands of lines on their index pairs are two per line. -/
theorem length_lineStrands (ls : List (LineLetter N)) :
    (ls.flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)])).length = 2 * ls.length := by
  induction ls with
  | nil => rfl
  | cons ℓ ls ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    ring

omit [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- **The index of a strand of `A` after the strands of lines.** -/
theorem crdAt_lines_A (ls : List (LineLetter N)) (g : G) (ι : Fin (sOf ρ (ρ.letter .even)) → Fin n) (j : ℕ)
    (hj : j < sOf ρ (ρ.letter .even)) :
    crdAt crd (ls.flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) ++ List.ofFn (fun k => crd (g, ι k)))
      (2 * ls.length + j) = ι ⟨j, hj⟩ := by
  have e : (ls.flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) ++
      List.ofFn (fun k => crd (g, ι k))).getD (2 * ls.length + j) 0 = crd (g, ι ⟨j, hj⟩) := by
    rw [List.getD_append_right _ _ _ _ (by rw [length_lineStrands]; omega), length_lineStrands,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hj]
  unfold crdAt
  rw [e, crdIdx_crd]

omit [CommGroup G] [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- **The index of a strand of `A`.** -/
theorem crdAt_A (g : G) (ι : Fin (sOf ρ (ρ.letter .even)) → Fin n) (j : ℕ) (hj : j < sOf ρ (ρ.letter .even)) :
    crdAt crd (List.ofFn (fun k => crd (g, ι k))) j = ι ⟨j, hj⟩ := by
  have e : (List.ofFn (fun k => crd (g, ι k))).getD j 0 = crd (g, ι ⟨j, hj⟩) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hj]
  unfold crdAt
  rw [e, crdIdx_crd]

omit [NeZero n] in
include crd in
/-- **The nonzero entries of a collected block step their label paths as its law prescribes**: its `A` by the
transition of the first tag on both sides, its lines by their permutations. -/
theorem block_hio (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (hL : LineDims ρ lineR Φ (someL σ'))
    (hPg : ∀ v s, InSupp (Pg (ρ.letter .even) v) s →
      grT Φ (someL σ') Fr.gr (ρ.letter .even) s = tagTr v ∧
        (coordLabels Φ (someL σ') (ρ.letter .even) s).2 = tagTr v • (coordLabels Φ (someL σ') (ρ.letter .even) s).1)
    (w : W) (τ : Config d) (l c : J₀)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hne : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) (cfgList τ) l c o i ≠ 0)
    (_ : p 0 = l) (_ : p (Fin.last _) = c) (_ : q 0 = l) (_ : q (Fin.last _) = c)
    (ho : LabelsFit Φ (someL σ') _ q o) (hi : LabelsFit Φ (someL σ') _ p i) :
    StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words (.block w) τ).1 (lab p) ∧
      StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words (.block w) τ).2 (lab q) := by
  rw [roleCsP_block]
  obtain ⟨-, -, -, hpi⟩ := cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
    (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) l c o i hne
  rw [inProj_block ρ roleOf Φ σ' Pt Pg hinj w (cfgList τ)] at hpi
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, hsl, -⟩ := lines_A_out ρ tagTr Φ σ' Pt trXL crd lix TC hlineTup
      (projAt (ptAt Φ (someL σ') Pg (cfgList τ)) 0) [] (block_input ρ w) p i hi hpi
    have hst := (hPg τ.1 s hs).2
    rw [hsl] at hst
    refine ⟨fun h hh => ?_, trivial⟩
    rw [← Option.some.inj hh]
    simpa using hst
  · refine stepsOK_of_posOp_eq Φ (someL σ') (block_output ρ w)
      (PosFam.single (ρ.words w).length (projAt (ptAt Φ (someL σ') Pg (cfgList τ)) 0)) _ q o (by simp)
      (fun m hm h hc => ?_) ho (block_out_supp ρ roleOf Φ σ' Pt Pg Fam hinj hFc hcomm w (cfgList τ) l c o i hne)
    rcases Nat.lt_or_ge m (ρ.words w).length with hlt | hge
    · have hc' : h = lineR ((ρ.words w)[m]'hlt) := by
        rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map,
          List.getElem?_eq_getElem hlt] at hc
        simp only [Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      subst hc'
      have e : ((ρ.words w).map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]).get ⟨m, hm⟩ =
          ρ.letter (CompiledLetter.ofLine ((ρ.words w)[m]'hlt)) := by
        simp [List.getElem_append_left, hlt]
      rw [e]
      intro s _
      exact line_step ρ lineR hL _ s
    · have hme : m = (ρ.words w).length := by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hm
        omega
      subst hme
      have hc' : h = tagSteps tagTr τ.1 := by
        rw [List.getElem?_append_right (by simp)] at hc
        simp at hc
        exact hc.symm
      subst hc'
      have e : ((ρ.words w).map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]).get
          ⟨(ρ.words w).length, hm⟩ = ρ.letter .even := by
        simp
      rw [e]
      intro s hs
      simp only [PosFam.single, ↓reduceIte] at hs
      have := (hPg τ.1 s hs).2
      simpa using this

/-- **The gate of a collected block is one at the strands of its lines and of a coordinate of `A` on the projector of
the first tag** at the left label: the cups of its lines at their strands, the class readers of the tag at the strands
of the coordinate. -/
theorem blockGate_one [Fintype G] (par : Fin sd → ZMod 2) (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron Φ (someL σ') (ρ.letter .even)
      (readerFam Φ (someL σ') (Fam z) (ρ.letter .even) t) = Pt (ρ.letter .even) (z.getD t 0))
    (w : W) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (s : Fin (pdim Φ (someL σ') (ρ.letter .even)))
    (hP : Pt (ρ.letter .even) (refConfig (List.ofFn t, List.ofFn t) refs).1 s s ≠ 0)
    (hl : (coordLabels Φ (someL σ') _ s).1 = l) (ys xs : List (Fin sd))
    (hys : ys = (ρ.words w).flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) ++
      List.ofFn (fun j => crd (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1,
        tupT Φ (someL σ') (sOf ρ) tup _ s j)))
    (hxs : xs = List.ofFn (fun j => crd (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1,
      tupT Φ (someL σ') (sOf ρ) tup _ s j))) :
    blockGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd PK Fr tup) (keyPlainML κ crd par PK Fr tup)
      (keyCL crd PK) w t refs l ys xs = 1 := by
  subst hys hxs
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have h1 : (1 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  unfold blockGate
  rw [ofFn_of_eq_two (sOf_even ρ)]
  rw [List.take_left' (length_lineStrands crd lix (ρ.words w)), blockCodes_lix, ite_eq_left rfl,
    blockCupVal_lix ρ roleOf tagTr lineR Φ σ' Pt Pg Fam κ crd lix par w l]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [rdDiag_grade_crd ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL κ crd lix (trXv tagTr trXL) TC hRd ⟨0, by norm_num⟩
      _ l s h0 hP hl,
    rdDiag_grade_crd ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL κ crd lix (trXv tagTr trXL) TC hRd ⟨1, by norm_num⟩
      _ l s h1 hP hl]
  simp

omit [NeZero n] in
include crd in
/-- **The nonzero entries of the union of the blocks of a collected block at the grade of the first tag fit the label
paths of the law**: the block at a tag of the same transition steps its label paths as the law of the configuration
prescribes. -/
theorem block_fitU (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (hL : LineDims ρ lineR Φ (someL σ'))
    (hPgA : ∀ v, Pg (ρ.letter .even) v = Pt (ρ.letter .even) v)
    (w : W) (refs : TagRefs) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) p = some q)
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hne : tagBlockU ρ roleOf tagTr Φ σ' Pt Pg Fam (ρ.coupon (.block w)) (p 0)
      (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i ≠ 0) :
    LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i := by
  unfold tagBlockU at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨v, hv, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hvg : tagTr v = tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1 := (Finset.mem_filter.mp hv).2
  have hB' : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w))
      (cfgList (v, (refConfig (List.ofFn t, List.ofFn t) refs).2)) (p 0)
      (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1 • p 0) o i ≠ 0 := by
    rwa [couponBlk_block ρ roleOf Φ σ' Pt Pg Fam hinj hFc w
      (cfgList (v, (refConfig (List.ofFn t, List.ofFn t) refs).2)) [v] rfl]
  obtain ⟨⟨q', hq0, hql, hqf⟩, ⟨p', hp0, hpl, hpf⟩, -, -⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList (v, (refConfig (List.ofFn t, List.ofFn t) refs).2))
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) _ _ o i hB'
  obtain ⟨hsp, hsq⟩ := block_hio ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL crd lix hinj hFc hcomm TC hlineTup hL
    (pg_supp_of_eq ρ tagTr Φ σ' Pt Pg trXL TC hPgA) w (v, (refConfig (List.ofFn t, List.ofFn t) refs).2) _ _ p' q' o
    i hB' hp0 hpl hq0 hql hqf hpf
  have hcs : roleCsP lineR (tagSteps tagTr) ρ.words (.block w) (v, (refConfig (List.ofFn t, List.ofFn t) refs).2) =
      roleCsP lineR (tagSteps tagTr) ρ.words (.block w) (refConfig (List.ofFn t, List.ofFn t) refs) := by
    rw [roleCsP_block, roleCsP_block]
    simp only [tagSteps, hvg]
  rw [hcs] at hsp hsq
  have hA : AdmP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon (.block w)), refs) p' q' := by
    refine ⟨hq0.trans hp0.symm, hql.trans hpl.symm, ?_, ?_⟩
    · rw [atomCsP_coupon, hinj]
      exact hsp
    · rw [atomCsP_coupon, hinj]
      exact hsq
  obtain ⟨rfl, rfl⟩ := admP_plain_eq lineR (tagSteps tagTr) ρ roleOf _ hinj rfl refs
    (fibreLawP_adm lineR (tagSteps tagTr) ρ roleOf _ hlaw) hA hp0.symm
  exact ⟨hqf, hpf⟩

omit [NeZero n] in
/-- The keyed union of a coupon is the union of its blocks of the tags. -/
theorem tagKeyBlocksP_block (c : Fin T.signature.coupons) :
    (PK).block c = tagBlockU ρ roleOf tagTr Φ σ' Pt Pg Fam c := rfl

end PlainTags

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

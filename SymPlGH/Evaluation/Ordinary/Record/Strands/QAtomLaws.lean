module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardPorts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainTagConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QLawSupp

/-!
# The fibre blocks of all atoms vanish off the law

This is necessary since the relative product is zero on mismatched ends; the frames at a pair of labels and a
transition; a field line is left untagged, and its right label specifies its left label (Lemma 17.27).

For a family of the atoms at the points of their tags in Kronecker coordinates, the fibre block of every atom vanishes
off the law of the configurations with the plain roles read at their tags (`fibreLawP`), at label paths with common
ends (`fibreBlkK_zero_of_laws`): at a guarded role by `guard_law`, at a plain role by `plain_lawP`, at the root
because every pair of paths with common ends is admissible (`root_fibreLawP`), and at a reader when the family of the
reader of a sort letter vanishes off the transition of its tag (`reader_fibreLawP`).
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

section AtomLaws

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)

/-- The only role neither guarded nor plain is the root. -/
theorem eq_root_of_unguarded {k : CompiledRole N W} (hg : isGuardedRole k = false) (hp : isPlain k = false) :
    k = .root := by
  cases k <;> simp_all [isGuardedRole, isPlain]

/-- A guarded role is not plain. -/
theorem isPlain_of_guarded {k : CompiledRole N W} (hg : isGuardedRole k = true) : isPlain k = false := by
  cases k <;> simp_all [isGuardedRole, isPlain]

/-- **At the root every pair of label paths with common ends is admissible**: its law is the output path. -/
theorem root_fibreLawP (hinj : ∀ k, roleOf (ρ.coupon k) = k) (zz : List (Fin d) × List (Fin d)) (refs : TagRefs)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))))
    (h0 : q 0 = p 0) (hl : q (Fin.last _) = p (Fin.last _)) :
    fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon .root), refs) p = some q := by
  have hnp : NotPlainAtom roleOf (Fin.castAdd T.letters (ρ.coupon .root), refs) := fun c hc => by
    rw [← Fin.castAdd_inj.mp hc, hinj]
    rfl
  have hcs : atomCs lineR (tagSteps tagTr) ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon .root), refs) =
      ([], [none]) := by
    rw [atomCs_coupon, hinj, roleCs_unguarded lineR (tagSteps tagTr) ρ .root rfl]
    rfl
  rw [fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf zz _ hnp]
  refine (fibreLaw_eq_some lineR (tagSteps tagTr) ρ roleOf zz _ (by rw [hcs]; simp) ?_ p q).2 ⟨h0, hl, ?_, ?_⟩
  · rw [hcs, ← roleCs_out_length' ρ tagTr lineR .root (refConfig zz refs), roleCs_unguarded lineR (tagSteps tagTr) ρ
      .root rfl]
    rfl
  · rw [hcs]
    trivial
  · rw [hcs]
    exact ⟨fun _ h => absurd h (by simp), trivial⟩

/-- **A reader keeps its law at the transition of its tag**: off the law at paths with common ends, the reader is of a
sort letter and its path does not step by the transition of the tag of its reference. -/
theorem reader_fibreLawP (zz : List (Fin d) × List (Fin d)) (x : Fin T.letters) (refs : TagRefs)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (h0 : q 0 = p 0) (hl : q (Fin.last _) = p (Fin.last _))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf zz (Fin.natAdd T.signature.coupons x, refs) p ≠ some q) :
    IsSortT ρ x ∧ p (Fin.last _) ≠ tagTr (refConfig zz refs).1 • p 0 := by
  classical
  have hnp : NotPlainAtom roleOf (Fin.natAdd T.signature.coupons x, refs) := fun c hc =>
    absurd (congrArg Fin.val hc) (by simp; omega)
  have hin : ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)).length = 1 := by
    rw [withReaders_input_reader]; rfl
  have hout : ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)).length = 1 := by
    rw [withReaders_output_reader]; rfl
  rw [fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf zz _ hnp] at hlaw
  by_contra hne
  apply hlaw
  have hcs : atomCs lineR (tagSteps tagTr) ρ roleOf zz (Fin.natAdd T.signature.coupons x, refs) =
      readerCs (tagSteps (J₀ := J₀) tagTr) ρ x (refConfig zz refs) :=
    atomCs_reader lineR (tagSteps tagTr) ρ roleOf zz x refs
  have hlen : (readerCs (tagSteps (J₀ := J₀) tagTr) ρ x (refConfig zz refs)).2.length = 1 := by
    unfold readerCs; split_ifs <;> rfl
  refine (fibreLaw_eq_some lineR (tagSteps tagTr) ρ roleOf zz (Fin.natAdd T.signature.coupons x, refs) ?_ ?_ p
    q).2 ⟨h0, hl, ?_, ?_⟩
  · rw [hcs]
    unfold readerCs; split_ifs <;> simp
  · rw [hcs, hlen, hout]
  · rw [hcs]
    unfold readerCs
    split_ifs with hs
    · refine ⟨fun g hg => ?_, trivial⟩
      cases hg
      rw [lab_one_of_length_one hin, lab_zero, tagSteps_smul]
      by_contra h'
      exact hne ⟨hs, h'⟩
    · exact ⟨fun _ h => absurd h (by simp), trivial⟩
  · rw [hcs]
    unfold readerCs
    split_ifs with hs
    · refine ⟨fun g hg => ?_, trivial⟩
      cases hg
      rw [lab_one_of_length_one hout, lab_zero, tagSteps_smul, h0, hl]
      by_contra h'
      exact hne ⟨hs, h'⟩
    · exact ⟨fun _ h => absurd h (by simp), trivial⟩

variable {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {e : Fin d ≃ Fin Dp}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {kt : ℕ} {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}

/-- **The fibre block of every atom vanishes off the law** (Lemma 17.27) at label paths with common ends, for the family
of the atoms at the points of their tags in Kronecker coordinates: when this family is the configured family (`hΨ`),
the families of the coupons read no tags (`hFc`), the projectors of the ports of the guarded roles step the labels as
their laws prescribe (`hin`, `hout`), the nonzero entries of the blocks of the plain roles step their label paths as
their laws prescribe (`hio`), and the family of the reader of a sort letter vanishes off the transition of the tag of
its reference (`hrd`). -/
theorem fibreBlkK_zero_of_laws (hinj : ∀ k, roleOf (ρ.coupon k) = k) (hsurj : ∀ c, ρ.coupon (roleOf c) = c)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)),
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hin : ∀ k : CompiledRole N W, isGuardedRole k = true → ∀ (τ : Config d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))),
      LabelsFit Φ (someL σ') _ p i →
      InSupp (posOp _ (inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
        (Fin.castAdd T.letters (ρ.coupon k), refs₀))) i →
      StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 (lab p))
    (hout : ∀ k : CompiledRole N W, isGuardedRole k = true → ∀ (τ : Config d)
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      LabelsFit Φ (someL σ') _ q o →
      InSupp (posOp _ (outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
        (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) o →
      StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 (lab q))
    (hio : ∀ k : CompiledRole N W, isPlain k = true → ∀ (τ : Config d) (l c : J₀)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))),
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon k) (cfgList τ) l c o i ≠ 0 →
      p 0 = l → p (Fin.last _) = c → q 0 = l → q (Fin.last _) = c →
      LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
      StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words k τ).1 (lab p) ∧
        StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words k τ).2 (lab q))
    (hrd : ∀ (t : Fin kt → Fin d) (x : Fin T.letters) (r : TagRefs) (b c : J₀), IsSortT ρ x →
      c ≠ tagTr ((List.ofFn t).getD r.1.2 0) • b →
      Ψ (Fin.natAdd T.signature.coupons x, r) (tagPointAt ι e t (idx _)) b c = 0)
    (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1))
    (h0 : q 0 = p 0) (hl : q (Fin.last _) = p (Fin.last _))
    (hlaw : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q) :
    fibreBlkK (fullCoords Φ (someL σ'))
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a => (withReaders T.signature).output a.1) (fun a => Ψ a (tagPointAt ι e t (idx a))))
      a p q = 0 := by
  apply fibreBlkK_kronFam_zero
  intro o i ho hi
  show tagBlock (e := e) legs idx Ψ a t p o i = 0
  obtain ⟨j, r⟩ := a
  revert p q o i
  induction j using Fin.addCases with
  | left c =>
    obtain ⟨k, rfl⟩ : ∃ k, ρ.coupon k = c := ⟨roleOf c, hsurj c⟩
    intro p q h0 hl hlaw o i ho hi
    cases hg : isGuardedRole k
    · cases hp : isPlain k
      · -- the root: every pair of paths with common ends is admissible
        obtain rfl := eq_root_of_unguarded hg hp
        exact absurd (root_fibreLawP ρ roleOf tagTr lineR hinj _ r p q h0 hl) hlaw
      · exact plain_lawP ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (S := Set.univ) hinj k hp (fun t a _ => hΨ t a) hFc
          (hio k hp) r (Set.mem_univ _) t p q ⟨h0, hl⟩ hlaw o i ho hi
    · have hnp : NotPlainAtom roleOf (Fin.castAdd T.letters (ρ.coupon k), r) := fun c hc => by
        rw [← Fin.castAdd_inj.mp hc, hinj]
        exact isPlain_of_guarded hg
      rw [fibreLawP_eq_fibreLaw lineR (tagSteps tagTr) ρ roleOf _ _ hnp] at hlaw
      exact guard_law ρ roleOf tagTr lineR Pt Pg Fam (S := Set.univ) hinj k hg (fun t a _ => hΨ t a) hFc (hin k hg)
        (hout k hg) r (Set.mem_univ _) t p q ⟨h0, hl⟩ hlaw o i ho hi
  | right x =>
    intro p q h0 hl hlaw o i ho hi
    obtain ⟨hs, hne⟩ := reader_fibreLawP ρ roleOf tagTr lineR _ x r p q h0 hl hlaw
    have hτ : (refConfig (List.ofFn t, List.ofFn t) r).1 = (List.ofFn t).getD r.1.2 0 := by
      obtain ⟨⟨b₀, p₀⟩, _, _⟩ := r
      simp only [refConfig, refTag, ite_self]
    rw [hτ] at hne
    unfold tagBlock
    rw [hrd t x r _ _ hs hne, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]

end AtomLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

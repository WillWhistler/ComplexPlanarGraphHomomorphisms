module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainTagConds

/-!
# The steps of the nonzero entries of the plain roles from the steps of the projectors

See Lemma 17.27.

A tuple of lines followed by `A`, fitting a label path, in the support of a projector at the position of `A` has its
coordinate of `A` in the support of the projector between the labels of the path at that position
(`lines_A_labels`). So the nonzero entries of a collected block step their label paths as its law prescribes when the
projectors of `A` step the labels of the coordinates in their supports by the tags (`block_hio_steps`), and those of a
line swap step them by its lines (`swap_hio`): the steps of the nonzero entries of every plain role (`plain_hio`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section PlainHio

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)
  (σ' : Fin T.letters → ι)
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

omit [CommGroup G] [DecidableEq G] [NeZero d] [MulAction G J₀] in
/-- **The coordinate of `A` after lines in the support of a projector at its position** lies in the support of the
projector, between the labels of the path at that position. -/
theorem lines_A_labels (Q : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ) :
    ∀ (ls : List (LineLetter N)) {v : List (Fin T.letters)}
      (_ : v = ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]) (q : Path J₀ v)
      (o : WordIdx (pdim Φ (someL σ')) v), LabelsFit Φ (someL σ') _ q o →
      InSupp (posOp v (PosFam.single ls.length Q)) o →
      ∃ s : Fin (pdim Φ (someL σ') (ρ.letter .even)), InSupp (Q (ρ.letter .even)) s ∧
        coordLabels Φ (someL σ') _ s = (lab q ls.length, lab q (ls.length + 1))
  | [], v, hv, q, o, hfit, hS => by
    obtain rfl : v = [ρ.letter .even] := hv
    obtain ⟨s, u⟩ := o
    refine ⟨s, ?_, ?_⟩
    · simpa [PosFam.single] using (inSupp_posOp_cons hS).1
    · show coordLabels Φ (someL σ') _ s = (lab q 0, lab q (0 + 1))
      rw [lab_zero]
      exact hfit.1
  | ℓ :: ls, v, hv, q, o, hfit, hS => by
    obtain rfl : v = ρ.letter (CompiledLetter.ofLine ℓ) ::
        (ls.map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even]) := hv
    obtain ⟨s₀, o'⟩ := o
    have hS' := (inSupp_posOp_cons hS).2
    have hsh : PosFam.shift 1 (PosFam.single (ℓ :: ls).length Q) = PosFam.single ls.length Q := by
      funext k
      simp only [PosFam.shift, PosFam.single, List.length_cons, Nat.add_right_cancel_iff]
    rw [hsh] at hS'
    obtain ⟨s, hs, hl⟩ := lines_A_labels Q ls rfl (fun i => q i.succ) o' hfit.2 hS'
    refine ⟨s, hs, ?_⟩
    rw [hl, lab_succ q ls.length (by simp), lab_succ q (ls.length + 1) (by simp)]
    rfl

omit [DecidableEq G] in
/-- **The nonzero entries of a collected block step their label paths as its law prescribes**: its `A` by the
transition of the first tag on both sides, when the projectors of `A` step the labels by the tags (`hPgS`), its lines
by their permutations. -/
theorem block_hio_steps (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (hL : LineDims ρ lineR Φ (someL σ'))
    (hPgS : ∀ v s, InSupp (Pg (ρ.letter .even) v) s →
      (coordLabels Φ (someL σ') (ρ.letter .even) s).2 = tagTr v • (coordLabels Φ (someL σ') (ρ.letter .even) s).1)
    (w : W) (τ : Config d) (l c : J₀)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hne : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) (cfgList τ) l c o i ≠ 0)
    (ho : LabelsFit Φ (someL σ') _ q o) (hi : LabelsFit Φ (someL σ') _ p i) :
    StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words (.block w) τ).1 (lab p) ∧
      StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words (.block w) τ).2 (lab q) := by
  rw [roleCsP_block]
  obtain ⟨-, -, -, hpi⟩ := cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
    (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) l c o i hne
  rw [inProj_block ρ roleOf Φ σ' Pt Pg hinj w (cfgList τ)] at hpi
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, hsl⟩ := lines_A_labels ρ Φ σ'
      (projAt (ptAt Φ (someL σ') Pg (cfgList τ)) 0) [] (block_input ρ w) p i hi hpi
    have hst := hPgS τ.1 s hs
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
      have := hPgS τ.1 s hs
      simpa using this

omit [DecidableEq G] in
/-- **The nonzero entries of every plain role step their label paths as its law prescribes** (the hypothesis `hio` of
the fibre law of the configured family). -/
theorem plain_hio (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (hL : LineDims ρ lineR Φ (someL σ'))
    (hPgS : ∀ v s, InSupp (Pg (ρ.letter .even) v) s →
      (coordLabels Φ (someL σ') (ρ.letter .even) s).2 = tagTr v • (coordLabels Φ (someL σ') (ρ.letter .even) s).1)
    (k : CompiledRole N W) (hk : isPlain k = true) (τ : Config d) (l c : J₀)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon k) (cfgList τ) l c o i ≠ 0)
    (hp0 : p 0 = l) (hpl : p (Fin.last _) = c) (hq0 : q 0 = l) (hql : q (Fin.last _) = c)
    (ho : LabelsFit Φ (someL σ') _ q o) (hi : LabelsFit Φ (someL σ') _ p i) :
    StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words k τ).1 (lab p) ∧
      StepsOK (roleCsP lineR (tagSteps tagTr) ρ.words k τ).2 (lab q) := by
  cases k with
  | swap ℓ ℓ' => exact swap_hio ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hL ℓ ℓ' τ l c p q o i hne hp0 hpl hq0 hql ho hi
  | block w =>
    exact block_hio_steps ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj hFc hcomm hL hPgS w τ l c p q o i hne ho hi
  | _ => exact absurd hk (by simp [isPlain])

end PlainHio

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

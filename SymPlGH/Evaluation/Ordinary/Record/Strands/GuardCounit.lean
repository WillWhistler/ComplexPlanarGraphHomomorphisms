module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedRoleConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RootFrames

/-!
# The block conditions of the counit from the tags of the coordinates

Section 17 (the counit, the adjoint of the unit of a COPY tree, carries the reader of its input
half-edge). The counit reads its input `A` with the grade projector of the tag of its input
(`counit_inPort`) and has no output, so its block at a configuration reads only that tag (`guardBlk_counit`); its block
at a tag and a label is the block of the configuration of that tag (`counitBlk`). When the coordinates of `A` in the
support of a grade projector have the grade of the tag and step the labels by it (`hPg`) and the configured blocks keep
the grade law of the counit (`GuardLaws`: a nonzero block reads the unit transition), the block satisfies the block
conditions of the counit read off by keys (`counit_keys`): a nonzero entry has its input at the unit transition, the
block where the law holds is the fibre block at the tags, its nonzero entries fit the label paths and the fibre block
vanishes off the law.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Counit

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
/-- The constraints of the counit: its input at the step of its first tag, no output. -/
theorem counit_cs (τ : Config d) :
    roleCs lineR (tagSteps tagTr) ρ.words .counit τ = ([some (tagSteps tagTr τ.1)], []) := by
  simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

/-- **The projector of the input port of the counit is the grade projector of its first tag.** -/
theorem counit_inPort (hinj : ∀ k, roleOf (ρ.coupon k) = k) (τ : Config d) (x : Fin T.letters) :
    inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) 0 x = Pg x τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj _ rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.input, PosFam.single, projAt, ptAt, refIdxTag, refs₀,
    cfgList, roleProj]

omit [DecidableEq G] in
/-- **The block of the counit at a configuration reads only its first tag.** -/
theorem guardBlk_counit (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (τ : Config d) (l : J₀) :
    guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam .counit τ l =
      guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam .counit (τ.1, τ.1, τ.1) l := by
  have hend : endOf ρ tagTr lineR .counit τ l = endOf ρ tagTr lineR .counit (τ.1, τ.1, τ.1) l := by
    simp only [endOf, counit_cs]
  have hin : inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) =
      inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList (τ.1, τ.1, τ.1)))
        (ptAt Φ (someL σ') Pg (cfgList (τ.1, τ.1, τ.1))) (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) := by
    rw [inProj_guarded ρ roleOf Pt Pg hinj _ rfl τ, inProj_guarded ρ roleOf Pt Pg hinj _ rfl (τ.1, τ.1, τ.1)]
    rfl
  have hout : outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) =
      outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList (τ.1, τ.1, τ.1)))
        (ptAt Φ (someL σ') Pg (cfgList (τ.1, τ.1, τ.1))) (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) := by
    rw [outProj_guarded ρ roleOf Pt Pg hinj _ rfl τ, outProj_guarded ρ roleOf Pt Pg hinj _ rfl (τ.1, τ.1, τ.1)]
    simp [portProj, portReaders, sortPorts, CompiledRole.output]
  unfold guardBlk
  rw [hend]
  simp only [cfgFamily, projFamily, hin, hout,
    hFc (cfgList τ) (cfgList (τ.1, τ.1, τ.1)) (ρ.coupon .counit) refs₀ refs₀]

/-- **The block of the counit at a tag and a label**: its block at the configuration of the tag. -/
def counitBlk (v : Fin d) (l : J₀) : AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon .counit)) :=
  guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam .counit (v, v, v) l

omit [DecidableEq G] in
/-- **The steps of the input of the counit in the support of the grade projector of its tag**, when the coordinates
of `A` in the support of a grade projector step the labels by its tag. -/
theorem counit_hin (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hPgS : ∀ v s, InSupp (Pg (ρ.letter .even) v) s →
      (coordLabels Φ (someL σ') (ρ.letter .even) s).2 = tagTr v • (coordLabels Φ (someL σ') (ρ.letter .even) s).1)
    (τ : Config d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (hfit : LabelsFit Φ (someL σ') _ p i)
    (hne : InSupp (posOp _ (inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon .counit), refs₀))) i) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words .counit τ).1 (lab p) := by
  rw [show (roleCs lineR (tagSteps tagTr) ρ.words .counit τ).1 = [some (tagSteps tagTr τ.1)] from
    congrArg Prod.fst (counit_cs ρ tagTr lineR τ)]
  refine stepsOK_of_posOp_eq Φ (someL σ') (counit_input ρ) _ _ p i rfl ?_ hfit hne
  intro m hm h hc s hs
  obtain rfl : m = 0 := by simpa using hm
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
  subst hc
  rw [counit_inPort ρ roleOf Pt Pg hinj τ] at hs
  exact hPgS τ.1 s hs

/-- **The block conditions of the counit read off by keys** from the tags of the coordinates Lemma 17.27: when
the coordinates of `A` in the support of a grade projector have the grade of its tag and step the labels by it
(`hPg`), the configured blocks keep the grade laws (`GuardLaws`), the family at the points of the tags is the
configured family (`hΨ`), the families of the coupons read no tags (`hFc`) and the coefficients are field elements
(`CoefInclusion`). -/
theorem counit_keys (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hPg : ∀ v s, InSupp (Pg (ρ.letter .even) v) s →
      grT Φ (someL σ') Fr.gr (ρ.letter .even) s = tagTr v ∧
        (coordLabels Φ (someL σ') (ρ.letter .even) s).2 = tagTr v • (coordLabels Φ (someL σ') (ρ.letter .even) s).1)
    (hGL : GuardLaws ρ roleOf tagTr lineR Pt Pg Fam)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam) :
    CounitKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e)
      (counitBlk ρ roleOf tagTr lineR Pt Pg Fam) where
  pat v l o i h := by
    obtain ⟨-, ⟨p, -, -, hpf⟩, -, hi⟩ :=
      cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList (v, v, v))
        (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) l (endOf ρ tagTr lineR .counit (v, v, v) l) o i h
    obtain ⟨s, hs, -, hsP⟩ := word_one_dec Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (counit_input ρ) _ i p hpf hi
    rw [counit_inPort ρ roleOf Pt Pg hinj (v, v, v)] at hsP
    have g := (hPg v s hsP).1
    have g1 : tagTr v = 1 := hGL.law .counit (v, v, v) l o i h
    have hs' : tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s, tupT Φ (someL σ') (sOf ρ) tup _ s j)) := hs
    refine ⟨toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup (counit_output ρ) o, ?_⟩
    rw [hs', g, g1, ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]
  guard v l o i h := hGL.law .counit (v, v, v) l o i h
  incl v l o i := hCI (Fin.castAdd T.letters (ρ.coupon .counit), refs₀) (cfgList (v, v, v)) l
    (endOf ρ tagTr lineR .counit (v, v, v) l) o i
  blk refs h t p q hlaw := by
    rw [guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj .counit rfl hΨ hFc refs h t p q hlaw,
      guardBlk_counit ρ roleOf tagTr lineR Pt Pg Fam hinj hFc]
    rfl
  fit refs _ t p q hlaw o i h := by
    refine guard_fit ρ roleOf tagTr lineR Pt Pg Fam hinj .counit rfl
      (fun τ p' i' hf hn => counit_hin ρ roleOf tagTr lineR Pt Pg hinj (fun v s hs => (hPg v s hs).2) τ p' i' hf hn)
      (fun τ q' _ _ _ => hout_zero ρ tagTr lineR .counit τ (congrArg Prod.snd (counit_cs ρ tagTr lineR τ)) q')
      refs t p q hlaw o i ?_
    rw [guardBlk_counit ρ roleOf tagTr lineR Pt Pg Fam hinj hFc]
    exact h
  law refs h := guard_law ρ roleOf tagTr lineR Pt Pg Fam hinj .counit rfl hΨ hFc
    (fun τ p' i' hf hn => counit_hin ρ roleOf tagTr lineR Pt Pg hinj (fun v s hs => (hPg v s hs).2) τ p' i' hf hn)
    (fun τ q' _ _ _ => hout_zero ρ tagTr lineR .counit τ (congrArg Prod.snd (counit_cs ρ tagTr lineR τ)) q')
    refs h

end Counit

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

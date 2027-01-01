module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindSupp
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The support of the sector-blind matrix part of a guarded role

See Lemma 17.27.

Where the law holds, the family of a guarded role at the tags, in Kronecker coordinates and restricted to the live
coordinates, is the block of the role at the configuration of the tags read at the live coordinates
(`liveFam_guard`). So the nonzero entries of its sector-blind matrix part lie in the sets of matrix parts of the live
coordinates in the sets that hold the nonzero entries of the block (`blindM_guard_ports`: the ports `ports_one_two`, …
of the M route), and they fit the label paths of the law when the nonzero entries of the block do (`blindM_guard_fits`:
`guard_fit`).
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

section GuardBlind

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ}
  (σ' : Fin T.letters → ι) {e : Fin d ≃ Fin Dp}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop) [∀ x, DecidablePred (live x)]
  {C : QCoordsK (liveCoords (fullCoords Φ (someL σ')) live)}
  (Bt : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1)) (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
  (τOf : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      Fin 2)

open scoped Notation.LF_WO_etc

variable (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
  (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)

include hΨ hFc hinj in
/-- **Where the law holds the restricted family of a guarded role at the tags is its block** at the configuration of
the tags, read at the live coordinates. -/
theorem liveFam_guard (k : CompiledRole N W) (hk : isGuardedRole k = true) (refs : TagRefs)
    (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (j : WordIdx (liveCoords (fullCoords Φ (someL σ')) live).dim
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (liveCoords (fullCoords Φ (someL σ')) live).dim
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) :
    (LF t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) j i =
      (GB k t refs p) (embW (liveEmb (fullCoords Φ (someL σ')) live) _ j)
        (embW (liveEmb (fullCoords Φ (someL σ')) live) _ i) :=
  congrFun (congrFun (guard_blk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (e := e) (S := S) (legs := legs) (idx := idx)
    (Ψ := Ψ) hinj k hk hΨ hFc refs h t p q hlaw) _) _

include hΨ hFc hinj in
/-- **The nonzero entries of the sector-blind matrix part of a guarded role lie in the sets of matrix parts** of the
live coordinates in sets holding the nonzero entries of its block at the configuration of the tags. -/
theorem blindM_guard_ports (k : CompiledRole N W) (hk : isGuardedRole k = true) (refs : TagRefs)
    (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (Qo Qi : ℕ → ∀ x : Fin T.letters, Fin (pdim Φ (someL σ') x) → Prop)
    (hport : ∀ o i, (GB k t refs p) o i ≠ 0 → WordIn Qo _ o ∧ WordIn Qi _ i)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) o i ≠ 0) :
    WordIn₀ (LiftSet₀ C.sp (LiveSet (fullCoords Φ (someL σ')) live Qo)) _ o ∧
      WordIn₀ (LiftSet₀ C.sp (LiveSet (fullCoords Φ (someL σ')) live Qi)) _ i := by
  have hs : ∀ j i₀, (LF t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) j i₀ ≠ 0 →
      WordIn₀ (LiveSet (fullCoords Φ (someL σ')) live Qo) _ j ∧
        WordIn₀ (LiveSet (fullCoords Φ (someL σ')) live Qi) _ i₀ := by
    intro j i₀ hj
    have e := liveFam_guard ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live hΨ hFc hinj k hk refs h t p q hlaw j i₀
    rw [e] at hj
    obtain ⟨h1, h2⟩ := hport _ _ hj
    exact ⟨(wordIn₀_liveSet_iff (fullCoords Φ (someL σ')) live Qo WO j).2 ((wordIn₀_iff_wordIn Qo WO _).2 h1),
      (wordIn₀_liveSet_iff (fullCoords Φ (someL σ')) live Qi WI i₀).2 ((wordIn₀_iff_wordIn Qi WI _).2 h2)⟩
  exact blindM_ports (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _))
    (LiveSet (fullCoords Φ (someL σ')) live Qo) (LiveSet (fullCoords Φ (someL σ')) live Qi) hs o i hne

include hΨ hFc hinj in
/-- **The nonzero entries of the sector-blind matrix part of a guarded role fit the label paths of the law** when the
nonzero entries of its block at the configuration of the tags fit them (`guard_fit`). -/
theorem blindM_guard_fits (k : CompiledRole N W) (hk : isGuardedRole k = true) (refs : TagRefs)
    (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (hfitG : ∀ o i, (GB k t refs p) o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (o : WordIdx C.dim₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx C.dim₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) o i ≠ 0) :
    Fits₀Of C.lab₀ _ q o ∧ Fits₀Of C.lab₀ _ p i := by
  have hs : ∀ j i₀, (LF t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) j i₀ ≠ 0 →
      Fits₀Of (liveCoords (fullCoords Φ (someL σ')) live).lab _ q j ∧
        Fits₀Of (liveCoords (fullCoords Φ (someL σ')) live).lab _ p i₀ := by
    intro j i₀ hj
    have e := liveFam_guard ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live hΨ hFc hinj k hk refs h t p q hlaw j i₀
    rw [e] at hj
    obtain ⟨h1, h2⟩ := hfitG _ _ hj
    exact ⟨(fits_live (fullCoords Φ (someL σ')) live WO q j).2 ((labelsFit_iff_fits Φ (someL σ') WO q _).1 h1),
      (fits_live (fullCoords Φ (someL σ')) live WI p i₀).2 ((labelsFit_iff_fits Φ (someL σ') WI p _).1 h2)⟩
  exact blindM_fits (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) p q hs
    o i hne

end GuardBlind

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

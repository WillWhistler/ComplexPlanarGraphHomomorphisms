module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QHreadCfg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindIncl
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the guarded roles read off from the family at the tags

See Lemma 17.27.

Where the family at the tags is the configured family (`hΨ`), the letters of a guarded role are read off from the
sector-blind matrix part of the family at the tags (`hread_role_LF`: the hypothesis `hread` of `qM₀TableK_role`, …)
under the condition of the role on the nonzero entries and the keying of the sector-blind matrix part of the
configured family (`hpat`, `hkey`), the field entries coming from the bit split of the family at the tags whose matrix
parts are images of field elements (`hbb`, `hcov`, `blindM_mem_range`).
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

section KeyLink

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

  (Btz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1)) (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
  (τz : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      Fin 2)


variable [DecidableEq G] {n : ℕ} [NeZero n] (κ : Lp.K →+* ℂ) {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (par : Fin sd → ZMod 2) (str : ∀ w : List (Fin T.letters), WordIdx C.dim₀ w → List (Fin sd))
  (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → G → QAtomBlock C.dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
  (blockU : ∀ c : Fin T.signature.coupons, J₀ → G → QAtomBlock C.dim₀ (Fin.castAdd T.letters c))
  (lineIdx : LineLetter N → J₀ → Fin n × Fin n)

variable {kyE : Bool → Fin 4 → Prop} {kyX : LineLetter N → Bool → Fin 6 → Prop} {kyEv : Fin N → Fin 3 → Prop}
  {kyO : Fin N → Bool → Fin 4 → Prop} {kyL : Fin N → Bool → Fin 3 → Prop}

open scoped Notation.KB Notation.CFB

include hΨ hFc hinj in
/-- **The letters of a guarded role at the configuration of the tags are read off from the sector-blind matrix part
of the family at the tags** (Lemma 17.27) when the condition of the role and the keying hold on the sector-blind
matrix part of the configured family and the matrix parts of the bit split of the family at the tags are images of
field elements. -/
theorem hread_role_LF
    (Btc : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
      Matrix (WordIdx C.μx ((withReaders T.signature).output a.1))
        (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
    (τc : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
      WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
        Fin 2)
    (k : CompiledRole N W) (hk : isGuardedRole k = true) {m : ℕ}
    (sl : Fin m → Slot N T.letters T.signature.coupons) (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n) (c : Fin m)
    (refs : TagRefs) (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (hBt : Btc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)) (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0)
        (p (Fin.last _)))
    (hτ : τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)) (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0)
        (p (Fin.last _)))
    (hL : (fun j => frCfg (qKeyFrL κ crd par KB str) t refs (sl j) (p 0)) =
      keyLetters κ pos c (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) k
        (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) o i) (fun o => str _ o) (fun i => str _ i))
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, ((CFB t) Btc τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _))) o i ≠ 0 →
      cond (str _ o) (str _ i))
    (hkey : KeyedBy (· = c) pos (fun o i => ((CFB t) Btc τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
      (p (Fin.last _))) o i) (fun o => str _ o) (fun i => str _ i))
    (hbb : BitBlocks (liveCoords (fullCoords Φ (someL σ')) live) (LF t) C Btc τc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ cond pos (fun j => frCfg (qKeyFrL κ crd par KB str) t refs (sl j) (p 0))
      (fun o i => blindM (LF t) Btc τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) o i)
      (fun o => str _ o) (fun i => str _ i) := by
  have e := blindM_LF_cfg ρ roleOf Φ σ' Pt Pg Fam live hΨ Btc τc t _ h (p 0) (p (Fin.last _))
  rw [e]
  refine hread_role_cfg ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live hΨ hFc hinj Btz τz κ crd par str swapU blockU
    lineIdx Btc τc k hk sl cond pos c refs h t p q hlaw hBt hτ hL hdet hpat hkey (fun o i => ?_)
  rw [← e]
  exact blindM_mem_range κ hbb hcov _ _ _ o i

end KeyLink

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

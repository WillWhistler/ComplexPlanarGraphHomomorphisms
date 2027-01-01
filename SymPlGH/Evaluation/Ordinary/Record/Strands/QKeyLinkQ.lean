module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGuardBlind
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKeyedStrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The matrix parts of the guarded roles at the configurations of the tags

See Lemma 17.27.

The family of matrix parts at a tag list (`qBlindBl`) is the sector-blind matrix part of the configured family at the
tag list, restricted to the live coordinates, with bit matrices and twists given at the tag lists. Where the law holds,
its matrix part of a guarded role at the configuration of the tags and the label of the left face (`qGuardBlk`, the
blocks of `QTagKeyBlocks`) is the sector-blind matrix part of the family of the role at the tags, between the outer
labels of the path, when the bit matrices and the twists at the tags are those at the canonical tuple of the
configuration (`qGuardBlk_blind`). So the letters of a copy read off by keys from these blocks are read off from its
sector-blind matrix part at the tags (`hread_copy`, and `hread_role` for the roles read by one key: `hread_split`,
`hread_cup`, `hread_cap`; the hypotheses `hread` of `qM₀TableK_copy`, `qM₀TableK_split`, …).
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

/-- **The family of matrix parts at a tag list**: the sector-blind matrix part of the configured family at the tag list
in Kronecker coordinates, restricted to the live coordinates. -/
def qBlindBl (z : List (Fin d)) : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    Matrix (WordIdx C.dim₀ ((withReaders T.signature).output a.1))
      (WordIdx C.dim₀ ((withReaders T.signature).input a.1)) ℂ :=
  blindM (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
    (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
    (liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt z) (ptAt Φ (someL σ') Pg z) (Fam z))))
    (Btz z) (τz z)

include hΨ hFc hinj in
/-- **Where the law holds the matrix part of a guarded role at the configuration of the tags is the sector-blind matrix
part of its family at the tags** between the outer labels of the path, when the bit matrices and the twists at the
tags are those at the canonical tuple of the configuration (`hBt`, `hτ`). -/
theorem qGuardBlk_blind (k : CompiledRole N W) (hk : isGuardedRole k = true) (refs : TagRefs)
    (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (hBt : Bt t (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) =
      Btz (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)) (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0)
        (p (Fin.last _)))
    (hτ : τOf t (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) =
      τz (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)) (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0)
        (p (Fin.last _))) :
    qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) k
        (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) =
      blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) := by
  have hend := last_eq_endOf ρ roleOf tagTr lineR hinj k hk _ refs p q hlaw
  have hF : liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)))
          (ptAt Φ (someL σ') Pg (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)))
          (Fam (cfgList (refConfig (List.ofFn t, List.ofFn t) refs)))))
        (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0) (p (Fin.last _)) =
      (LF t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) := by
    ext j i
    rw [liveFam_guard ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live hΨ hFc hinj k hk refs h t p q hlaw j i]
    unfold guardBlk
    rw [← hend]
    rfl
  unfold qGuardBlk qBlindBl
  rw [← hend]
  unfold blindM
  rw [hF, hBt, hτ]

variable [DecidableEq G] {n : ℕ} [NeZero n] (κ : Lp.K →+* ℂ) {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (par : Fin sd → ZMod 2) (str : ∀ w : List (Fin T.letters), WordIdx C.dim₀ w → List (Fin sd))
  (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → G → QAtomBlock C.dim₀ (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
  (blockU : ∀ c : Fin T.signature.coupons, J₀ → G → QAtomBlock C.dim₀ (Fin.castAdd T.letters c))
  (lineIdx : LineLetter N → J₀ → Fin n × Fin n)

variable {kyE : Bool → Fin 4 → Prop} {kyX : LineLetter N → Bool → Fin 6 → Prop} {kyEv : Fin N → Fin 3 → Prop}
  {kyO : Fin N → Bool → Fin 4 → Prop} {kyL : Fin N → Bool → Fin 3 → Prop}

open scoped Notation.KB

set_option hygiene false in
local notation "BMK" k:max refs:max t:max p:max =>
  blindM (LF t) (Bt t) (τOf t) (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _))

set_option hygiene false in
local notation "CFGL" t:max refs:max => cfgList (refConfig (List.ofFn t, List.ofFn t) refs)

include hΨ hFc hinj in
/-- **The letters of a guarded role read off by one key from its block at the configuration of the tags are read off
from its sector-blind matrix part** (Lemma 17.27), when they are the letters of its block (`hL`), under the
hypotheses of `keyLetters_readOff` on the sector-blind matrix part, where the law holds and the bit matrices and
twists at the tags are those of the configuration. -/
theorem hread_role (k : CompiledRole N W) (hk : isGuardedRole k = true) {m : ℕ}
    (sl : Fin m → Slot N T.letters T.signature.coupons) (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n) (c : Fin m)
    (refs : TagRefs) (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q)
    (hBt : Bt t (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) =
      Btz (CFGL t refs) (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0)
        (p (Fin.last _)))
    (hτ : τOf t (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) =
      τz (CFGL t refs) (Fin.castAdd T.letters (ρ.coupon k), refs₀) (p 0)
        (p (Fin.last _)))
    (hL : (fun j => frCfg (qKeyFrL κ crd par KB str) t refs (sl j) (p 0)) =
      keyLetters κ pos c (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) k
        (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) o i) (fun o => str _ o) (fun i => str _ i))
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, (BMK k refs t p) o i ≠ 0 →
      cond (str _ o) (str _ i))
    (hkey : KeyedBy (· = c) pos (fun o i => (BMK k refs t p) o i)
      (fun o => str _ o) (fun i => str _ i))
    (hincl : ∀ o i, ∃ c', κ c' = (BMK k refs t p) o i) :
    ReadOff κ cond pos (fun j => frCfg (qKeyFrL κ crd par KB str) t refs (sl j) (p 0))
      (fun o i => (BMK k refs t p) o i) (fun o => str _ o) (fun i => str _ i) := by
  rw [hL, qGuardBlk_blind ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live Bt τOf hΨ hFc hinj Btz τz k hk refs h t p q hlaw hBt
    hτ]
  exact keyLetters_readOff κ hdet hpat hkey hincl

end KeyLink

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

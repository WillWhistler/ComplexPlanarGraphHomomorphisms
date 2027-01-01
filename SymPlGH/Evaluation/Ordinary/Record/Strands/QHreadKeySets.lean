module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QHreadLF
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLettersRef
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QImplKeySets
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The letters of the gates read off by sets of keys from the family at the tags

See Lemma 17.27.

The letters of a guarded role read off by a set of keys from its matrix part at the configuration of the tags, at the
reference of the block, are read off from the sector-blind matrix part of the family at the tags when the sector-blind
matrix part of the configured family satisfies the condition of the role, is keyed at the keys with rank one off the
carrier, and the matrix parts of the bit split of the family at the tags are images of field elements
(`hread_role_LFS`, through `keySetLetters_ref_readOff`). The letters of the key blocks at the slots of an edge, a line
exchange, a field insertion, an odd field and an odd leaf are those read off by the key sets of the blocks at the
parities zero (`edge_hLW`, `exch_hLW`, `evenField_hLW`, `oddField_hLW`, `oddLeaf_hLW`).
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
/-- **The letters of a guarded role read off by a set of keys at the configuration of the tags are read off from the
sector-blind matrix part of the family at the tags** (Lemma 17.19), when they are the letters of its block (`hL`), the
condition of the role holds on the sector-blind matrix part of the configured family, it is keyed at the keys with
rank one off the carrier (`hkey`, `hsep`), the carrier is a key (`hc`), and the matrix parts of the bit split of the
family at the tags are images of field elements. -/
theorem hread_role_LFS
    (Btc : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
      Matrix (WordIdx C.μx ((withReaders T.signature).output a.1))
        (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
    (τc : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
      WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
        Fin 2)
    (k : CompiledRole N W) (hk : isGuardedRole k = true) {m : ℕ}
    (sl : Fin m → Slot N T.letters T.signature.coupons) (cond : List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n) (c : Fin m) (key : Fin m → Prop)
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
      keySetLetters κ key c
        (keyRefOf pos (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) k
          (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) o i) (fun o => str _ o) (fun i => str _ i)) pos
        (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) k
          (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) o i) (fun o => str _ o) (fun i => str _ i))
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, ((CFB t) Btc τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _))) o i ≠ 0 →
      cond (str _ o) (str _ i))
    (hkey : KeyedBy key pos (fun o i => ((CFB t) Btc τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
      (p (Fin.last _))) o i) (fun o => str _ o) (fun i => str _ i))
    (hsep : KeysSep key c pos (fun o i => ((CFB t) Btc τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0)
      (p (Fin.last _))) o i) (fun o => str _ o) (fun i => str _ i))
    (hc : key c)
    (hbb : BitBlocks (liveCoords (fullCoords Φ (someL σ')) live) (LF t) C Btc τc)
    (hcov : ∀ a (b c : J₀) τ j i, (QSplitK.ofBlocks hbb).M₀ a b c τ j i ∈ κ.range) :
    ReadOff κ cond pos (fun j => frCfg (qKeyFrL κ crd par KB str) t refs (sl j) (p 0))
      (fun o i => blindM (LF t) Btc τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) o i)
      (fun o => str _ o) (fun i => str _ i) := by
  have hLc := blindM_LF_cfg ρ roleOf Φ σ' Pt Pg Fam live hΨ Btc τc t _ h (p 0) (p (Fin.last _))
  have hG := qGuardBlk_blind ρ roleOf tagTr lineR Φ σ' Pt Pg Fam live (fun _ => Btc) (fun _ => τc) hΨ hFc hinj Btz τz
    k hk refs h t p q hlaw hBt hτ
  have hG' : (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) k
      (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) o i) =
      fun o i => blindM (LF t) Btc τc (Fin.castAdd T.letters (ρ.coupon k), refs) (p 0) (p (Fin.last _)) o i := by
    funext o i
    rw [hG]
  rw [hL, hG']
  exact keySetLetters_ref_readOff κ hdet (fun o i hne => hpat o i (by rw [← hLc]; exact hne))
    (by rw [hLc]; exact hkey) (by rw [hLc]; exact hsep) hc (fun o i => blindM_mem_range κ hbb hcov _ _ _ o i)

/-- **At the parities zero the letters of the key blocks at the slots of an edge are read off by the key set of its
block.** -/
theorem edge_hLW (b : Bool) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    (fun j => frCfg (qKeyFrL κ crd (fun _ => 0) KB str) t refs (Slot.edge b j) l) =
      keySetLetters κ (kyE b) (if b then 2 else 1)
        (keyRefOf (edgePos crd) (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz)
          (.edge b) (refConfig (List.ofFn t, List.ofFn t) refs) l o i) (fun o => str _ o) (fun i => str _ i))
        (edgePos crd) (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz)
          (.edge b) (refConfig (List.ofFn t, List.ofFn t) refs) l o i) (fun o => str _ o) (fun i => str _ i) := by
  funext j
  simp only [frCfg, qKeyFrL, edgeSign_par_zero, map_one, one_mul]
  rfl

/-- **At the parities zero the letters of the key blocks at the slots of a line exchange are read off by the key set
of its block.** -/
theorem exch_hLW (ℓ : LineLetter N) (b : Bool) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    (fun j => frCfg (qKeyFrL κ crd (fun _ => 0) KB str) t refs (Slot.exch ℓ b j) l) =
      keySetLetters κ (kyX ℓ b) (if b then 2 else 1)
        (keyRefOf (exchPos crd) (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz)
          (.exch ℓ b) (refConfig (List.ofFn t, List.ofFn t) refs) l o i) (fun o => str _ o) (fun i => str _ i))
        (exchPos crd) (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz)
          (.exch ℓ b) (refConfig (List.ofFn t, List.ofFn t) refs) l o i) (fun o => str _ o) (fun i => str _ i) := by
  funext j
  simp only [frCfg, qKeyFrL, exchSg_par_zero, map_one, one_mul]
  rfl

/-- **The letters of the key blocks at the slots of a field insertion are read off by the key set of its block.** -/
theorem evenField_hLW (r₀ : Fin N) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    (fun j => frCfg (qKeyFrL κ crd par KB str) t refs (Slot.even r₀ j) l) =
      keySetLetters κ (kyEv r₀) 0
        (keyRefOf (evenFieldPos crd) (fun o i => qGuardBlk ρ tagTr lineR
          (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) (.evenField r₀) (refConfig (List.ofFn t, List.ofFn t) refs)
            l o i) (fun o => str _ o) (fun i => str _ i))
        (evenFieldPos crd) (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz)
          (.evenField r₀) (refConfig (List.ofFn t, List.ofFn t) refs) l o i) (fun o => str _ o) (fun i => str _ i) := by
  funext j
  rfl

/-- **The letters of the key blocks at the slots of an odd field are read off by the key set of its block.** -/
theorem oddField_hLW (r₀ : Fin N) (b : Bool) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    (fun j => frCfg (qKeyFrL κ crd par KB str) t refs (Slot.oddF r₀ b j) l) =
      keySetLetters κ (kyO r₀ b) 3
        (keyRefOf (oddFieldPos crd) (fun o i => qGuardBlk ρ tagTr lineR
          (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) (.oddField r₀ b) (refConfig (List.ofFn t, List.ofFn t) refs)
            l o i) (fun o => str _ o) (fun i => str _ i))
        (oddFieldPos crd) (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz)
          (.oddField r₀ b) (refConfig (List.ofFn t, List.ofFn t) refs) l o i) (fun o => str _ o)
          (fun i => str _ i) := by
  funext j
  rfl

/-- **The letters of the key blocks at the slots of an odd leaf are read off by the key set of its block.** -/
theorem oddLeaf_hLW (r₀ : Fin N) (b : Bool) (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) :
    (fun j => frCfg (qKeyFrL κ crd par KB str) t refs (Slot.leaf r₀ b j) l) =
      keySetLetters κ (kyL r₀ b) 1
        (keyRefOf (oddLeafPos crd) (fun o i => qGuardBlk ρ tagTr lineR
          (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz) (.oddLeaf r₀ b) (refConfig (List.ofFn t, List.ofFn t) refs)
            l o i) (fun o => str _ o) (fun i => str _ i))
        (oddLeafPos crd) (fun o i => qGuardBlk ρ tagTr lineR (qBlindBl ρ roleOf Φ σ' Pt Pg Fam live Btz τz)
          (.oddLeaf r₀ b) (refConfig (List.ofFn t, List.ofFn t) refs) l o i) (fun o => str _ o) (fun i => str _ i) := by
  funext j
  rfl

end KeyLink

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

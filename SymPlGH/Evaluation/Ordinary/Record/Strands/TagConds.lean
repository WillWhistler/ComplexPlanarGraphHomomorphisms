module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardCounit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardExch
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedPlainConds

/-!
# The conditions of the atoms from the tags of the coordinates

See Lemma 17.27. With the coordinates carrying their tags (`TagCoords`), the blocks of the atoms read
off by keys are the blocks of the guarded roles at their configurations (`guardBlk`, `counitBlk`), the blocks of the
readers at their tags (`readerBlk`), the block of the root (`rootBlk`) and given unions of the blocks of the plain roles
(`TagKeyBlocks`, with the carriers of the role producers and of the readers, `readerCarrier`). The letters read off
from these blocks satisfy the conditions of the role atoms (`roleCondsL_of_tags`, from `roleCondsL_of_keys` and the
block conditions of every guarded role, the root and the counit) and of the reader atoms (`readerCondsL_of_tags`, from
`readerCondsL_of_keys`, `reader_keys` and `readerX_keys`). Both hold whenever the blocks are keyed at their carriers
(`roleCondsL_of_tagsK`, `readerCondsL_of_tagsK`), which coordinates of rank one give.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Tags

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ}
  (σ' : Fin T.letters → ι) (κ : Lp.K →+* ℂ) {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-- The strand of a letter that carries its multiplicity, on a typed `X` (the first strand elsewhere). -/
def readerMult (x : Fin T.letters) : ℕ :=
  match letterOf ρ x with
  | some (.odd b) => multIdx b
  | _ => 0

/-- **The carrier of the reader of a letter**: the multiplicity strand of a typed `X`, the first strand elsewhere. -/
def readerCarrier (x : Fin T.letters) : Fin (sOf ρ x) :=
  ⟨readerMult ρ x % sOf ρ x, Nat.mod_lt _ (sOf_pos ρ x)⟩

/-- The reader carrier of an odd letter is its multiplicity index. -/
theorem readerCarrier_odd (b : Bool) : (readerCarrier ρ (ρ.letter (.odd b))).val = multIdx b := by
  simp only [readerCarrier, readerMult, letterOf_letter, sOf_odd ρ b]
  cases b <;> simp [multIdx]

/-- **The blocks of the atoms from the tags of the coordinates**: the guarded roles at their configurations, the
counit at the configuration of its tag, the readers at their tags, the root, the given unions of the blocks of the
line swaps and of the collected blocks, the carriers of the role producers and of the readers, the keys of the edge and
of the exchanges (by default their carriers), and the index pairs of the strands of the lines. -/
def TagKeyBlocks
    (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → G → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
    (blockU : ∀ c : Fin T.signature.coupons, J₀ → G → AtomBlock Φ σ' (Fin.castAdd T.letters c))
    (lineIdx : LineLetter N → J₀ → Fin n × Fin n)
    (kEdge : Bool → Fin 4 → Prop := fun b j => j = if b then 2 else 1)
    (kExch : LineLetter N → Bool → Fin 6 → Prop := fun _ b j => j = if b then 2 else 1)
    (kEven : Fin N → Fin 3 → Prop := fun _ j => j = 0) (kOdd : Fin N → Bool → Fin 4 → Prop := fun _ _ j => j = 3)
    (kLeaf : Fin N → Bool → Fin 3 → Prop := fun _ _ j => j = 1) :
    KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d) where
  copy v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam .copy (v, v₁, v₂) l
  split b v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.split b) (v, v₁, v₂) l
  cup b v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cup b) (v, v₁, v₂) l
  cap b v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cap b) (v, v₁, v₂) l
  edge b v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.edge b) (v, v₁, v₂) l
  evenField r v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.evenField r) (v, v₁, v₂) l
  oddField r b v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddField r b) (v, v₁, v₂) l
  oddLeaf r b v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddLeaf r b) (v, v₁, v₂) l
  root := rootBlk ρ Fam
  counit := counitBlk ρ roleOf tagTr lineR Pt Pg Fam
  reader x := readerBlk tagTr Fam x
  exch ℓ b v v₁ v₂ l := guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) (v, v₁, v₂) l
  swap := swapU
  block := blockU
  cCopy := 0
  cSplit b := if b then 2 else 1
  cCup b := if b then 3 else 2
  cCap b := if b then 1 else 2
  cEdge b := if b then 2 else 1
  kEdge := kEdge
  cEven _ := 0
  cOdd _ _ := 3
  cLeaf _ _ := 1
  cReader x := readerCarrier ρ x
  cExch _ b := if b then 2 else 1
  kExch := kExch
  kEven := kEven
  kOdd := kOdd
  kLeaf := kLeaf
  lineIdx := lineIdx

variable {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ} {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (swapU : ∀ ℓ ℓ' : LineLetter N, J₀ → G → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))
  (blockU : ∀ c : Fin T.signature.coupons, J₀ → G → AtomBlock Φ σ' (Fin.castAdd T.letters c))
  (lineIdx : LineLetter N → J₀ → Fin n × Fin n)

/-- **The conditions of the role atoms from the tags of the coordinates with keyed blocks** (Lemma 17.27): as
`roleCondsL_of_tags`, with the blocks of the guarded roles keyed at their carriers (`hkCopy`, …, `hkExch`), the edge and
the exchanges at sets of keys `kE`, `kX` containing their carriers with rank one besides them (`hkEdge`, `hsEdge`,
`hkExch`, `hsExch`), the fields and the odd leaves at sets `kEv`, `kOd`, `kLf`, in place of
coordinates of rank one. -/
theorem roleCondsL_of_tagsK [Fintype G] (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
    (σc : Lp.K →+* Lp.K)
    (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (TC : TagCoords ρ tagTr trXL Fr tup Pt) (hL : LineDims ρ lineR Φ (someL σ'))
    (hPg : ∀ v s, InSupp (Pg (ρ.letter .even) v) s →
      grT Φ (someL σ') Fr.gr (ρ.letter .even) s = tagTr v ∧
        (coordLabels Φ (someL σ') (ρ.letter .even) s).2 = tagTr v • (coordLabels Φ (someL σ') (ρ.letter .even) s).1)
    (hGL : GuardLaws ρ roleOf tagTr lineR Pt Pg Fam)
    (hroot : ∀ (l : J₀) o i, rootBlk ρ Fam l o i ≠ 0 → ∀ c ∈ tupStrands crd Fr tup o, ∃ j, c = crd (1, j))
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hidx : ∀ (k : CompiledRole N W) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S →
      ∀ i, idx (Fin.castAdd T.letters (ρ.coupon k), refs) i < kt)
    (hkCopy : ∀ v v₁ v₂ l, KeyedBy (· = 0) (copyPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam .copy (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hkSplit : ∀ b v v₁ v₂ l, KeyedBy (· = if b then 2 else 1) (splitPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.split b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hkCup : ∀ b v v₁ v₂ l, KeyedBy (· = if b then 3 else 2) (cupPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cup b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hkCap : ∀ b v v₁ v₂ l, KeyedBy (· = if b then 1 else 2) (capPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.cap b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (kE : Bool → Fin 4 → Prop) (hkE : ∀ b, kE b (if b then 2 else 1))
    (hkEdge : ∀ b v v₁ v₂ l, KeyedBy (kE b) (edgePos crd)
      (fun o i => κ (edgeSign par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.edge b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsEdge : ∀ b v v₁ v₂ l, KeysSep (kE b) (if b then 2 else 1) (edgePos crd)
      (fun o i => κ (edgeSign par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.edge b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (kEv : Fin N → Fin 3 → Prop) (hkEv : ∀ r, kEv r 0)
    (hkEven : ∀ r v v₁ v₂ l, KeyedBy (kEv r) (evenFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.evenField r) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsEven : ∀ r v v₁ v₂ l, KeysSep (kEv r) 0 (evenFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.evenField r) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (kOd : Fin N → Bool → Fin 4 → Prop) (hkOd : ∀ r b, kOd r b 3)
    (hkOdd : ∀ r b v v₁ v₂ l, KeyedBy (kOd r b) (oddFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddField r b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsOdd : ∀ r b v v₁ v₂ l, KeysSep (kOd r b) 3 (oddFieldPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddField r b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (kLf : Fin N → Bool → Fin 3 → Prop) (hkLf : ∀ r b, kLf r b 1)
    (hkLeaf : ∀ r b v v₁ v₂ l, KeyedBy (kLf r b) (oddLeafPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddLeaf r b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsLeaf : ∀ r b v v₁ v₂ l, KeysSep (kLf r b) 1 (oddLeafPos crd)
      (fun o i => guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.oddLeaf r b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (kX : LineLetter N → Bool → Fin 6 → Prop) (hkX : ∀ ℓ b, kX ℓ b (if b then 2 else 1))
    (hkExch : ∀ ℓ b v v₁ v₂ l, KeyedBy (kX ℓ b) (exchPos crd)
      (fun o i => κ (exchSg par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hsExch : ∀ ℓ b v v₁ v₂ l, KeysSep (kX ℓ b) (if b then 2 else 1) (exchPos crd)
      (fun o i => κ (exchSg par (tupStrands crd Fr tup i)) *
        guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam (.exch ℓ b) (v, v₁, v₂) l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    RoleCondsL ρ roleOf tagTr lineR trXL crd
      (keyFrL κ crd par
        (TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam swapU blockU lineIdx kE kX kEv kOd kLf) Fr tup)
      (keyFrRL tagTr (trXv tagTr trXL) κ crd
        (TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam swapU blockU lineIdx kE kX kEv kOd kLf) Fr tup) frSh
      (keyPlainML κ crd par
        (TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam swapU blockU lineIdx kE kX kEv kOd kLf) Fr tup) σc par
      (κ := κ) (e := e) S kt Fr legs idx Ψ :=
  roleCondsL_of_keys ρ roleOf tagTr lineR trXL κ crd frSh σc par S kt Fr tup legs idx Ψ hinj hB htotL hsp
    (TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam swapU blockU lineIdx kE kX kEv kOd kLf) hidx
    (copy_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam hinj TC hGL 0 hΨ hFc hCI hkCopy)
    (fun b => split_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam hinj TC b hΨ hFc hCI (hkSplit b))
    (fun b => cup_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam hinj TC b hΨ hFc hCI (hkCup b))
    (fun b => cap_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam hinj TC b hΨ hFc hCI (hkCap b))
    (fun b => edge_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam par hinj TC b (kE b) hΨ hFc hCI (hkEdge b) (hsEdge b))
    hkE
    (fun r => evenField_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam hL hinj TC r 0 (kEv r) hΨ hFc hCI (hkEven r)
      (hsEven r))
    (fun r b => oddField_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam hL hinj TC r b (kOd r b) hΨ hFc hCI (hkOdd r b)
      (hsOdd r b))
    (fun r b => oddLeaf_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam hL hinj TC r b (kLf r b) hΨ hFc hCI (hkLeaf r b)
      (hsLeaf r b)) hkEv hkOd hkLf
    (fun ℓ b => exch_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam par hL hinj TC ℓ b (kX ℓ b) hΨ hFc hCI (hkExch ℓ b)
      (hsExch ℓ b)) hkX
    (root_keys ρ roleOf tagTr lineR κ crd Pt Pg Fam hinj hroot hΨ hFc hCI)
    (counit_keys ρ roleOf tagTr lineR κ crd Pt Pg Fam hinj hPg hGL hΨ hFc hCI)

/-- **The conditions of the reader atoms from the tags of the coordinates with keyed blocks** (Lemma 17.27): as
`readerCondsL_of_tags`, with the blocks of the readers keyed at their carriers (`hkA`, `hkX`) in place of coordinates of
rank one. -/
theorem readerCondsL_of_tagsK {kE : Bool → Fin 4 → Prop} {kX : LineLetter N → Bool → Fin 6 → Prop}
    {kEv : Fin N → Fin 3 → Prop} {kOd : Fin N → Bool → Fin 4 → Prop} {kLf : Fin N → Bool → Fin 3 → Prop}
    (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2) (σc : Lp.K →+* Lp.K)
    (par : Fin sd → ZMod 2) (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (htrXL : ∀ o (l : J₀) v, trXv tagTr trXL o l v • l = tagTr v • l)
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron Φ (someL σ') (ρ.letter .even)
      (readerFam Φ (someL σ') (Fam z) (ρ.letter .even) t) = Pt (ρ.letter .even) (z.getD t 0))
    (hSuppX : ∀ (b : Bool) (z : List (Fin d)) (t : ℕ) (l c : J₀), c ≠ tagTr (z.getD t 0) • l →
      Fam z (Fin.natAdd T.signature.coupons (ρ.letter (.odd b)), readerRefs t) l c = 0)
    (hFr : ∀ (z z' : List (Fin d)) (x : Fin T.letters) (r r' : TagRefs), z.getD r.1.2 0 = z'.getD r'.1.2 0 →
      Fam z (Fin.natAdd T.signature.coupons x, r) = Fam z' (Fin.natAdd T.signature.coupons x, r'))
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam)
    (hSsort : ∀ (x : CompiledLetter N) (t₀ : ℕ), (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S →
      IsSortT ρ (ρ.letter x))
    (hidx : ∀ (x : CompiledLetter N) (t₀ : ℕ), (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S →
      ∀ i, idx (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) i < kt)
    (hkA : ∀ v l, KeyedBy (· = readerCarrier ρ (ρ.letter .even)) (readerPos crd (sOf ρ (ρ.letter .even)))
      (fun o i => readerBlk tagTr Fam (ρ.letter .even) v l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
    (hkX : ∀ b v l, KeyedBy (· = readerCarrier ρ (ρ.letter (.odd b))) (readerPos crd (sOf ρ (ρ.letter (.odd b))))
      (fun o i => readerBlk tagTr Fam (ρ.letter (.odd b)) v l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    ReaderCondsL ρ roleOf tagTr lineR trXL crd
      (keyFrL κ crd par
        (TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam swapU blockU lineIdx kE kX kEv kOd kLf) Fr tup)
      (keyFrRL tagTr (trXv tagTr trXL) κ crd
        (TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam swapU blockU lineIdx kE kX kEv kOd kLf) Fr tup) frSh
      (keyPlainML κ crd par
        (TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam swapU blockU lineIdx kE kX kEv kOd kLf) Fr tup) σc par
      (κ := κ) (e := e) S kt Fr legs idx Ψ :=
  readerCondsL_of_keys ρ roleOf tagTr lineR trXL κ crd frSh σc par S kt Fr tup legs idx Ψ hB htotL hsp htrXL
    (TagKeyBlocks ρ roleOf tagTr lineR Φ σ' Pt Pg Fam swapU blockU lineIdx kE kX kEv kOd kLf) hSsort hidx fun x hx => by
      cases x with
      | even => exact reader_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam TC hRd hΨ hFr hCI _ hkA
      | odd b => exact readerX_keysK ρ roleOf tagTr lineR κ crd Pt Pg Fam TC b (hSuppX b) hΨ hFr hCI _ (hkX b)
      | line r b => exact absurd rfl (hx (r, b))

end Tags

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

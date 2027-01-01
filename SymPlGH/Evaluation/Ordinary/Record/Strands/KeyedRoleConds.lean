module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedStrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainGlue

/-!
# The conditions of the role atoms from blocks read off by keys

See Lemma 17.27. With the letters read off by keys from the blocks of the atoms (`keyFrL`,
`keyPlainML`), the conditions of the role atoms other than the plain ones (`RoleCondsL`) follow from conditions on the
blocks alone: for a guarded role (`GuardKeysL`) the nonzero entries of its block satisfy its condition, are keyed at a
set of keys with rank one at every key besides the carrier, are images of field elements, the block is the fibre block
at the tags where the law holds and its nonzero entries fit the label paths, and the fibre block vanishes off the law;
the letters read off by the carrier are then read off from the block (`GuardKeysL.read_off`, and
`GuardKeysL.readOff_mul` for a block times the sign of the crossings of the role); for the root and the counit
(`RootKeysL`, `CounitKeysL`) the same with the paths of their one letter of `A`, the block of the counit read at the tag
of its input and vanishing unless the tag reads the unit transition (`roleCondsL_of_keys`). The conditions of the roles
read their `X` ports at the transitions of their frames from the labels of their left faces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Conds

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} (κ : Lp.K →+* ℂ) {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (S : Set (RefAtom (withReaders T.signature))) (kt : ℕ) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
  (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
  (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The block conditions of a guarded role atom read off by the keys `key`, with carrier `c`**: the nonzero entries
of its block at every configuration and label satisfy the condition of the role at the configuration and the label
(`pat`) and every entry is the image of a field element (`incl`); the nonzero entries of the block `Bk` the letters are
read from (the block, or the block times the sign of the crossings of the role) are keyed at the keys (`keyed`: a
product support and a value depending only on the positions at the keys) with rank one at every key besides the
carrier (`sep`); at every atom of the role in the set, where the law holds the fibre block at the tags is the block of
the configuration at the label of the left face (`blk`) and its nonzero entries fit the label paths (`fit`), and the
fibre block vanishes off the law (`law`). -/
structure GuardKeysL (k : CompiledRole N W) {m : ℕ} (c : Fin m) (key : Fin m → Prop)
    (cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Bc : Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon k)))
    (Bk : Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon k)) := Bc) : Prop where
  pat : ∀ v v₁ v₂ l o i, Bc v v₁ v₂ l o i ≠ 0 → cond v v₁ v₂ l (tupStrands crd Fr tup o) (tupStrands crd Fr tup i)
  keyed : ∀ v v₁ v₂ l, KeyedBy key pos (fun o i => Bk v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o)
    (fun i => tupStrands crd Fr tup i)
  sep : ∀ v v₁ v₂ l, KeysSep key c pos (fun o i => Bk v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o)
    (fun i => tupStrands crd Fr tup i)
  incl : ∀ v v₁ v₂ l o i, ∃ c', κ c' = Bc v v₁ v₂ l o i
  blk : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
      some q →
    tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) t p =
      Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
        (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0)
  fit : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p =
      some q →
    ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (refConfig (List.ofFn t, List.ofFn t) refs).2.1
        (refConfig (List.ofFn t, List.ofFn t) refs).2.2 (p 0) o i ≠ 0 →
      LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i
  law : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))), EndsAgree p q →
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs) p ≠
      some q →
    ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) t p o i = 0

/-- **The block conditions of the root read off by keys**, its block depending only on the label: its nonzero entries
satisfy the condition of the root, every entry is the image of a field element, where the law holds the fibre block at
the tags is the block at the label of the left face and its nonzero entries fit the label paths, and the output of a
nonzero entry fits the constant path at its label (`fitU`). -/
structure RootKeysL (Bc : J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon .root))) : Prop where
  pat : ∀ l o i, Bc l o i ≠ 0 → rootCond crd (tupStrands crd Fr tup o) (tupStrands crd Fr tup i)
  incl : ∀ l o i, ∃ c', κ c' = Bc l o i
  blk : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon .root), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon .root), refs)
      p = some q →
    tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon .root), refs) t p = Bc (p 0)
  fit : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon .root), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon .root), refs)
      p = some q →
    ∀ o i, Bc (p 0) o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i
  fitU : ∀ l o i, Bc l o i ≠ 0 → LabelsFit Φ (someL σ') _
    (fun _ => l : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root)))) o

/-- **The block conditions of the counit read off by keys**, its block read at the tag of its input and the label: its
nonzero entries satisfy the condition of the counit (`pat`) and occur only at a tag reading the unit transition
(`guard`), every entry is the image of a field element, where the law holds the fibre block at the tags is the block at
the tag and the label of the left face and its nonzero entries fit the label paths, and the fibre block vanishes off
the law. -/
structure CounitKeysL (Bc : Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon .counit))) : Prop where
  pat : ∀ v l o i, Bc v l o i ≠ 0 → CounitCond crd (tupStrands crd Fr tup o) (tupStrands crd Fr tup i)
  guard : ∀ v l o i, Bc v l o i ≠ 0 → tagTr v = 1
  incl : ∀ v l o i, ∃ c', κ c' = Bc v l o i
  blk : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon .counit), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon .counit), refs) p = some q →
    tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon .counit), refs) t p =
      Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (p 0)
  fit : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon .counit), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit)))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon .counit), refs) p = some q →
    ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) refs).1 (p 0) o i ≠ 0 →
      LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i
  law : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon .counit), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .counit))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .counit)))), EndsAgree p q →
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon .counit), refs) p ≠ some q →
    ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon .counit), refs) t p o i = 0

variable {ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ} in
omit [Fintype G] [NeZero n] [NeZero sd] in
/-- **The letters read off by the carrier from the block of a guarded role are read off from the block**, when its
block conditions hold with the carrier as the one key and the condition and the positions determine the strand lists
(`hdet`). -/
theorem GuardKeysL.read_off {k : CompiledRole N W} {m : ℕ} {c : Fin m}
    {cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop}
    {pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n}
    {Bc : Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon k))}
    (H : GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) k c (· = c) cond pos Bc)
    (hdet : ∀ v v₁ v₂ l ys xs ys' xs', cond v v₁ v₂ l ys xs → cond v v₁ v₂ l ys' xs' →
      (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs') (v v₁ v₂ : Fin d) (l : J₀) :
    ReadOff κ (cond v v₁ v₂ l) pos (keyLetters κ pos c (fun o i => Bc v v₁ v₂ l o i)
        (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
      (fun o i => Bc v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) :=
  keyLetters_readOff κ (hdet v v₁ v₂ l) (H.pat v v₁ v₂ l) (H.keyed v v₁ v₂ l) (H.incl v v₁ v₂ l)

variable {ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ} in
omit [Fintype G] [NeZero sd] in
/-- **The letters read off by a set of keys from the block of a guarded role are read off from it** (Lemma 17.27), at
the reference of the block: when the block conditions hold with a set of keys containing the carrier and the condition
and the positions determine the strand lists (`hdet`). -/
theorem GuardKeysL.readOffSet {k : CompiledRole N W} {m : ℕ} {c : Fin m} {key : Fin m → Prop}
    {cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop}
    {pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n}
    {Bc : Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon k))}
    (H : GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) k c key cond pos Bc) (hc : key c)
    (hdet : ∀ v v₁ v₂ l ys xs ys' xs', cond v v₁ v₂ l ys xs → cond v v₁ v₂ l ys' xs' →
      (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs') (v v₁ v₂ : Fin d) (l : J₀) :
    ReadOff κ (cond v v₁ v₂ l) pos (keySetLetters κ key c
        (keyRefOf pos (fun o i => Bc v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o)
          (fun i => tupStrands crd Fr tup i)) pos (fun o i => Bc v v₁ v₂ l o i)
        (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
      (fun o i => Bc v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) :=
  keySetLetters_ref_readOff κ (hdet v v₁ v₂ l) (H.pat v v₁ v₂ l) (H.keyed v v₁ v₂ l) (H.sep v v₁ v₂ l) hc
    (H.incl v v₁ v₂ l)

variable {ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ} in
omit [Fintype G] [NeZero sd] in
/-- **The letters read off by a set of keys from the block of a guarded role times a sign are read off from it**
(Lemmas 17.20 and 17.27), at the reference of the block: when the block conditions hold with a set of keys containing
the carrier on the block times the sign `s` and the condition and the positions determine the strand lists (`hdet`). -/
theorem GuardKeysL.readOffSet_mul {k : CompiledRole N W} {m : ℕ} {c : Fin m} {key : Fin m → Prop}
    {cond : Fin d → Fin d → Fin d → J₀ → List (Fin sd) → List (Fin sd) → Prop}
    {pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n}
    {Bc : Fin d → Fin d → Fin d → J₀ → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon k))}
    (s : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))) →
      WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) → Lp.K)
    (H : GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) k c key cond pos Bc
      (fun v v₁ v₂ l o i => κ (s o i) * Bc v v₁ v₂ l o i)) (hc : key c)
    (hdet : ∀ v v₁ v₂ l ys xs ys' xs', cond v v₁ v₂ l ys xs → cond v v₁ v₂ l ys' xs' →
      (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs') (v v₁ v₂ : Fin d) (l : J₀) :
    ReadOff κ (cond v v₁ v₂ l) pos (keySetLetters κ key c
        (keyRefOf pos (fun o i => κ (s o i) * Bc v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o)
          (fun i => tupStrands crd Fr tup i)) pos (fun o i => κ (s o i) * Bc v v₁ v₂ l o i)
        (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i))
      (fun o i => κ (s o i) * Bc v v₁ v₂ l o i) (fun o => tupStrands crd Fr tup o)
      (fun i => tupStrands crd Fr tup i) :=
  keySetLetters_ref_readOff κ (hdet v v₁ v₂ l) (fun o i h => H.pat v v₁ v₂ l o i (right_ne_zero_of_mul h))
    (H.keyed v v₁ v₂ l) (H.sep v v₁ v₂ l) hc fun o i => by
      obtain ⟨c₀, hc₀⟩ := H.incl v v₁ v₂ l o i
      exact ⟨s o i * c₀, by rw [map_mul, hc₀]⟩

/-- **The conditions of the role atoms from their blocks read off by keys** (Lemma 17.27): with the letters read off
by keys from the blocks `K`, the conditions of the guarded roles, the root and the counit hold when their blocks satisfy
the block conditions (`Hcopy`, …, `Hcounit`) with the carrier as the one key, for the edge, the fields, the odd
leaves and the exchanges with their sets of keys containing the carrier (`hcEdge`, `hcEven`, `hcOdd`, `hcLeaf`,
`hcExch`), on the blocks times the signs of their crossings for the edge and the line
exchange, the frames are on index tuples (`hB`) determining the
coordinates of a total fibre at equal labels (`htotL`) with supports of tuples (`hsp`), and the positions of the code
legs are below the number of tags (`hidx`). -/
theorem roleCondsL_of_keys (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (K : KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d))
    (hidx : ∀ (k : CompiledRole N W) (refs : TagRefs), (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S →
      ∀ i, idx (Fin.castAdd T.letters (ρ.coupon k), refs) i < kt)
    (Hcopy : GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) .copy K.cCopy (· = K.cCopy)
      (fun v v₁ v₂ _ => CopyCond crd (tagTr v, tagTr v₁, tagTr v₂)) (copyPos crd) K.copy)
    (Hsplit : ∀ b, GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.split b) (K.cSplit b)
      (· = K.cSplit b) (fun v v₁ v₂ l => SplitCond crd (xTrs tagTr lineR trXL l (.split b) (v, v₁, v₂)))
      (splitPos crd) (K.split b))
    (Hcup : ∀ b, GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.cup b) (K.cCup b)
      (· = K.cCup b) (fun v v₁ v₂ l => CupCond crd (xTrs tagTr lineR trXL l (.cup b) (v, v₁, v₂))) (cupPos crd)
      (K.cup b))
    (Hcap : ∀ b, GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.cap b) (K.cCap b)
      (· = K.cCap b) (fun v v₁ v₂ l => CapCond crd (xTrs tagTr lineR trXL l (.cap b) (v, v₁, v₂))) (capPos crd)
      (K.cap b))
    (Hedge : ∀ b, GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.edge b) (K.cEdge b)
      (K.kEdge b) (fun v v₁ v₂ l => EdgeCond crd (xTrs tagTr lineR trXL l (.edge b) (v, v₁, v₂))) (edgePos crd)
      (K.edge b) (fun v v₁ v₂ l o i => κ (edgeSign par (tupStrands crd Fr tup i)) * K.edge b v v₁ v₂ l o i))
    (hcEdge : ∀ b, K.kEdge b (K.cEdge b))
    (Heven : ∀ r, GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.evenField r) (K.cEven r)
      (K.kEven r) (fun v v₁ v₂ _ => EvenFieldCond crd (tagTr v, tagTr v₁, tagTr v₂) 1) (evenFieldPos crd)
      (K.evenField r))
    (Hodd : ∀ r b, GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.oddField r b) (K.cOdd r b)
      (K.kOdd r b) (fun v v₁ v₂ l => OddFieldCond crd (xTrs tagTr lineR trXL l (.oddF r b) (v, v₁, v₂)) 1)
      (oddFieldPos crd) (K.oddField r b))
    (Hleaf : ∀ r b, GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.oddLeaf r b) (K.cLeaf r b)
      (K.kLeaf r b) (fun v v₁ v₂ l => OddLeafCond crd (xTrs tagTr lineR trXL l (.leaf r b) (v, v₁, v₂)) 1)
      (oddLeafPos crd) (K.oddLeaf r b))
    (hcEven : ∀ r, K.kEven r (K.cEven r)) (hcOdd : ∀ r b, K.kOdd r b (K.cOdd r b))
    (hcLeaf : ∀ r b, K.kLeaf r b (K.cLeaf r b))
    (Hexch : ∀ ℓ b, GuardKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.exch ℓ b) (K.cExch ℓ b)
      (K.kExch ℓ b) (fun v v₁ v₂ l => ExchCond crd (xTrs tagTr lineR trXL l (.exch ℓ b) (v, v₁, v₂)) 1)
      (exchPos crd) (K.exch ℓ b)
      (fun v v₁ v₂ l o i => κ (exchSg par (tupStrands crd Fr tup i)) * K.exch ℓ b v v₁ v₂ l o i))
    (hcExch : ∀ ℓ b, K.kExch ℓ b (K.cExch ℓ b))
    (Hroot : RootKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) K.root)
    (Hcounit : CounitKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) K.counit) :
    RoleCondsL ρ roleOf tagTr lineR trXL crd (keyFrL κ crd par K Fr tup)
      (keyFrRL tagTr (trXv tagTr trXL) κ crd K Fr tup) frSh (keyPlainML κ crd par K Fr tup) σc par (κ := κ) (e := e) S
      kt Fr legs idx Ψ := by
  have rCopy := fun v v₁ v₂ l => ReadOff.of_eq (funext (keyFrL_copy κ crd par K Fr tup v v₁ v₂ l))
    (Hcopy.read_off (fun _ _ _ _ => copyPos_det crd _) v v₁ v₂ l)
  have rSplit := fun b => (Hsplit b).read_off (fun _ _ _ _ => splitPos_det crd _)
  have rCup := fun b => (Hcup b).read_off (fun _ _ _ _ => cupPos_det crd _)
  have rCap := fun b => (Hcap b).read_off (fun _ _ _ _ => capPos_det crd _)
  have rEdge := fun b => (Hedge b).readOffSet_mul _ (hcEdge b) (fun _ _ _ _ => edgePos_det crd _)
  have rEven := fun r => (Heven r).readOffSet (hcEven r) (fun _ _ _ _ => evenFieldPos_det crd _ _)
  have rOdd := fun r b => (Hodd r b).readOffSet (hcOdd r b) (fun _ _ _ _ => oddFieldPos_det crd _ _)
  have rLeaf := fun r b => (Hleaf r b).readOffSet (hcLeaf r b) (fun _ _ _ _ => oddLeafPos_det crd _ _)
  have rExch := fun ℓ b => (Hexch ℓ b).readOffSet_mul _ (hcExch ℓ b) (fun _ _ _ _ => exchPos_det crd _ _)
  exact {
  form := fun k refs hk h => by
    cases k with
    | copy =>
      exact copy_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj refs Fr tup hB htotL legs idx Ψ
        K.copy rCopy (Hcopy.blk refs h) (Hcopy.fit refs h) (Hcopy.law refs h)
    | split b =>
      exact split_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj b refs Fr tup hB htotL legs idx Ψ
        (K.split b) (rSplit b) ((Hsplit b).blk refs h) ((Hsplit b).fit refs h) ((Hsplit b).law refs h)
    | cup b =>
      exact cup_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj b refs Fr tup hB htotL legs idx Ψ
        (K.cup b) (rCup b) ((Hcup b).blk refs h) ((Hcup b).fit refs h) ((Hcup b).law refs h)
    | cap b =>
      exact cap_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj b refs Fr tup hB htotL legs idx Ψ
        (K.cap b) (rCap b) ((Hcap b).blk refs h) ((Hcap b).fit refs h) ((Hcap b).law refs h)
    | edge b =>
      exact edge_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj b refs Fr tup hB htotL legs idx Ψ
        (K.edge b) (rEdge b) ((Hedge b).blk refs h) ((Hedge b).fit refs h) ((Hedge b).law refs h)
    | evenField r =>
      exact evenField_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj r refs Fr tup hB htotL legs
        idx Ψ (K.evenField r) (rEven r) ((Heven r).blk refs h) ((Heven r).fit refs h) ((Heven r).law refs h)
    | oddField r b =>
      exact oddField_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj r b refs Fr tup hB htotL legs
        idx Ψ (K.oddField r b) (rOdd r b) ((Hodd r b).blk refs h) ((Hodd r b).fit refs h) ((Hodd r b).law refs h)
    | oddLeaf r b =>
      exact oddLeaf_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj r b refs Fr tup hB htotL legs
        idx Ψ (K.oddLeaf r b) (rLeaf r b) ((Hleaf r b).blk refs h) ((Hleaf r b).fit refs h)
        ((Hleaf r b).law refs h)
    | root =>
      exact root_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj refs Fr tup hB htotL legs idx Ψ
        (fun l => keyLetters κ (rootPos crd) 0 (fun o i => K.root l o i)
          (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 0)
        (fun _ => rfl) K.root (fun _ => rfl) Hroot.pat Hroot.incl (Hroot.blk refs h) (Hroot.fit refs h)
    | counit =>
      exact counit_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj refs Fr tup hB htotL legs idx Ψ
        K.counit (fun _ _ _ _ => rfl) Hcounit.guard Hcounit.pat Hcounit.incl (Hcounit.blk refs h) (Hcounit.fit refs h)
        (Hcounit.law refs h)
    | exch ℓ b =>
      exact exch_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj ℓ b refs Fr tup hB htotL legs idx Ψ
        (K.exch ℓ b) (rExch ℓ b) ((Hexch ℓ b).blk refs h) ((Hexch ℓ b).fit refs h) ((Hexch ℓ b).law refs h)
    | swap _ _ => simp [isPlain] at hk
    | block _ => simp [isPlain] at hk
  idx_lt := hidx
  copyOut := fun refs h => copy_out_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par refs Fr tup hsp K.copy rCopy
    (Hcopy.fit refs h)
  copyKill := fun refs h => copy_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par refs Fr tup hsp K.copy
    rCopy (Hcopy.fit refs h)
  splitOut := fun b refs h => split_out_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par b refs Fr tup hsp
    (K.split b) (rSplit b) ((Hsplit b).fit refs h)
  splitKill := fun b refs h => split_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par b refs Fr tup hsp
    (K.split b) (rSplit b) ((Hsplit b).fit refs h)
  cupOut := fun b refs h => cup_out_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par b refs Fr tup hsp (K.cup b)
    (rCup b) ((Hcup b).fit refs h)
  cupKill := fun b refs h => cup_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par b refs Fr tup hsp (K.cup b)
    (rCup b) ((Hcup b).fit refs h)
  edgeOut := fun b refs h => edge_out_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par b refs Fr tup hsp
    (K.edge b) (rEdge b) ((Hedge b).fit refs h)
  edgeKill := fun b refs h => edge_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par b refs Fr tup hsp
    (K.edge b) (rEdge b) ((Hedge b).fit refs h)
  capKill := fun b refs h => cap_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par b refs Fr tup hsp (K.cap b)
    (rCap b) ((Hcap b).fit refs h)
  evenFieldOut := fun r refs h => evenField_out_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par r refs Fr tup hsp
    (K.evenField r) (rEven r) ((Heven r).fit refs h)
  evenFieldKill := fun r refs h => evenField_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par r refs Fr tup
    hsp (K.evenField r) (rEven r) ((Heven r).fit refs h)
  oddFieldOut := fun r b refs h => oddField_out_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par r b refs Fr tup
    hsp (K.oddField r b) (rOdd r b) ((Hodd r b).fit refs h)
  oddFieldKill := fun r b refs h => oddField_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par r b refs Fr tup
    hsp (K.oddField r b) (rOdd r b) ((Hodd r b).fit refs h)
  oddLeafKill := fun r b refs h => oddLeaf_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par r b refs Fr tup
    hsp (K.oddLeaf r b) (rLeaf r b) ((Hleaf r b).fit refs h)
  exchOut := fun ℓ b refs h => exch_out_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par ℓ b refs Fr tup hsp
    (K.exch ℓ b) (rExch ℓ b) ((Hexch ℓ b).fit refs h)
  exchKill := fun ℓ b refs h => exch_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par ℓ b refs Fr tup hsp
    (K.exch ℓ b) (rExch ℓ b) ((Hexch ℓ b).fit refs h)
  rootTr := fun l => root_tr crd (keyPlainML κ crd par K Fr tup)
    (fun l => keyLetters κ (rootPos crd) 0 (fun o i => K.root l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 0) (fun _ => rfl) l
  rootUnit := fun l ι' hk => root_unit_of_keys ρ crd (keyPlainML κ crd par K Fr tup) par Fr tup hsp
    (fun l => keyLetters κ (rootPos crd) 0 (fun o i => K.root l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i) 0)
    (fun _ => rfl) K.root (fun _ => rfl) Hroot.pat Hroot.fitU l ι' hk
  counitKill := fun refs h => counit_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par refs Fr tup hsp
    K.counit (fun _ _ _ _ => rfl) Hcounit.guard Hcounit.pat (Hcounit.fit refs h) }

end Conds

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

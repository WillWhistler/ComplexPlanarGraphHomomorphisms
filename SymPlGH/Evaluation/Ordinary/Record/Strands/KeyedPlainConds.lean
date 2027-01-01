module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedRoleConds

/-!
# The conditions of the reader and plain atoms from blocks read off by keys

See Lemma 17.27. With the letters read off by keys from the blocks of the atoms (`keyFrRL`,
`keyPlainML`), the readers at the transition of the tag on `A` and of the frame on a typed `X` (`keyReaderTr`), the
conditions of the reader atoms (`ReaderCondsL`) follow from conditions on the blocks of the readers of the sort letters
(`ReaderKeysL`), among them that a nonzero entry joins coordinates with equal strands, so that the reader letters are
diagonal (`readerCondsL_of_keys`). The conditions of the plain role atoms (`PlainCondsL`) follow from
conditions on the unions of their blocks of each grade (`PlainKeysL`): the union is read off by keys, its nonzero
entries are keyed at the carrier on the strand lists the gate admits, and the fibre block at a tag is the gate of the
tag times the union (`plainCondsL_of_keys`).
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

/-- **The block conditions of the reader of a letter read off by keys**: the nonzero entries of its block at every tag
and label satisfy the condition of the reader at its transition (`pat`; `keyReaderTr`, the transition of the tag on
`A` and of the frame on a typed `X`), are keyed at the carrier (`keyed`), every entry is the image of a field element
(`incl`), the nonzero entries fit the paths of the tag at their label (`fitU`); at every reader atom of the letter in
the set, where the law holds the fibre block at the tags is the block of the tag at the label of the left face (`blk`)
and its nonzero entries fit the label paths (`fit`), and the fibre block vanishes off the law (`law`). -/
structure ReaderKeysL (x : Fin T.letters) (c : Fin (sOf ρ x))
    (Bc : Fin d → J₀ → AtomBlock Φ σ' (Fin.natAdd T.signature.coupons x)) : Prop where
  pat : ∀ v l o i, Bc v l o i ≠ 0 →
    ReaderCond crd (keyReaderTr ρ tagTr (trXv tagTr trXL) x v l) (sOf ρ x) (tupStrands crd Fr tup o)
      (tupStrands crd Fr tup i)
  keyed : ∀ v l, KeyedBy (· = c) (readerPos crd (sOf ρ x)) (fun o i => Bc v l o i) (fun o => tupStrands crd Fr tup o)
    (fun i => tupStrands crd Fr tup i)
  incl : ∀ v l o i, ∃ c', κ c' = Bc v l o i
  fitU : ∀ v l o i, Bc v l o i ≠ 0 →
    LabelsFit Φ (someL σ') _ (fun k => if (k : ℕ) = 0 then l else tagTr v • l :
      Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))) o ∧
    LabelsFit Φ (someL σ') _ (fun k => if (k : ℕ) = 0 then l else tagTr v • l :
      Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) i
  blk : ∀ t₀ : ℕ, (Fin.natAdd T.signature.coupons x, readerRefs t₀) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons x, readerRefs t₀) p = some q →
    tagBlock (e := e) legs idx Ψ (Fin.natAdd T.signature.coupons x, readerRefs t₀) t p =
      Bc (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 (p 0)
  fit : ∀ t₀ : ℕ, (Fin.natAdd T.signature.coupons x, readerRefs t₀) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))),
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons x, readerRefs t₀) p = some q →
    ∀ o i, Bc (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 (p 0) o i ≠ 0 →
      LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i
  law : ∀ t₀ : ℕ, (Fin.natAdd T.signature.coupons x, readerRefs t₀) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x))), EndsAgree p q →
    fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons x, readerRefs t₀) p ≠ some q →
    ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
      tagBlock (e := e) legs idx Ψ (Fin.natAdd T.signature.coupons x, readerRefs t₀) t p o i = 0

/-- **The block conditions of a plain role atom read off by keys from the unions of its blocks of each grade**: the
nonzero entries of the union `U` at every label and grade satisfy the condition (`pat`), at the label and the grade `gr`
of the tags they are keyed at the carrier on the strand lists the gate of the tags admits (`keyed`), and every entry is
the image of a field element (`incl`); at every atom of the role in the set, where the law holds the fibre block at the
tags is the gate of the tags times the union at the label of the left face and the grade of the tags (`blk`) and the
nonzero entries of the union fit the label paths (`fit`), and the fibre block vanishes off the law (`law`). -/
structure PlainKeysL (k : CompiledRole N W) {m : ℕ} (c : Fin m) (cond : J₀ → G → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n) (gr : TagRefs → (Fin kt → Fin d) → G)
    (gate : TagRefs → (Fin kt → Fin d) → J₀ → List (Fin sd) → List (Fin sd) → Lp.K)
    (U : J₀ → G → AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon k))) : Prop where
  pat : ∀ l g o i, U l g o i ≠ 0 → cond l g (tupStrands crd Fr tup o) (tupStrands crd Fr tup i)
  keyed : ∀ refs t l, KeyedOn (· = c) pos (fun o i => U l (gr refs t) o i) (fun o => tupStrands crd Fr tup o)
    (fun i => tupStrands crd Fr tup i) (fun ys xs => gate refs t l ys xs ≠ 0)
  incl : ∀ l g o i, ∃ c', κ c' = U l g o i
  blk : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
      p = some q →
    ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) t p o i =
        κ (gate refs t (p 0) (tupStrands crd Fr tup o) (tupStrands crd Fr tup i)) * U (p 0) (gr refs t) o i
  fit : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
      p = some q →
    ∀ o i, U (p 0) (gr refs t) o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i
  law : ∀ refs : TagRefs, (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))), EndsAgree p q →
    fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
      p ≠ some q →
    ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
      tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) t p o i = 0

omit [Fintype G] [DecidableEq G] [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- **The transition of the reader of a letter steps a label as its tag does** when the transitions of the frames of
the typed `X` do. -/
theorem keyReaderTr_smul (htrXL : ∀ o (l : J₀) v, trXv tagTr trXL o l v • l = tagTr v • l) (a : Fin T.letters)
    (v : Fin d) (l : J₀) : keyReaderTr ρ tagTr (trXv tagTr trXL) a v l • l = tagTr v • l := by
  unfold keyReaderTr
  split
  · exact htrXL _ _ _
  · rfl

omit [Fintype G] in
/-- **The conditions of the reader atoms from their blocks read off by keys** (Lemma 17.27): with the reader letters
read off by keys from the blocks `K`, at the transition of the tag on `A` and of the frame on a typed `X`, the
conditions of the readers hold when the transitions of the frames step the labels as the tags do (`htrXL`), the readers
in the set are readers of sort letters (`hSsort`) and the blocks of these readers satisfy the block conditions
(`HR`). -/
theorem readerCondsL_of_keys (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (htrXL : ∀ o (l : J₀) v, trXv tagTr trXL o l v • l = tagTr v • l)
    (K : KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d))
    (hSsort : ∀ (x : CompiledLetter N) (t₀ : ℕ), (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S →
      IsSortT ρ (ρ.letter x))
    (hidx : ∀ (x : CompiledLetter N) (t₀ : ℕ), (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) ∈ S →
      ∀ i, idx (Fin.natAdd T.signature.coupons (ρ.letter x), readerRefs t₀) i < kt)
    (HR : ∀ x : CompiledLetter N, IsSortT ρ (ρ.letter x) →
      ReaderKeysL ρ roleOf tagTr lineR trXL κ crd S kt Fr tup legs idx Ψ (e := e) (ρ.letter x)
        (K.cReader (ρ.letter x)) (K.reader (ρ.letter x))) :
    ReaderCondsL ρ roleOf tagTr lineR trXL crd (keyFrL κ crd par K Fr tup)
      (keyFrRL tagTr (trXv tagTr trXL) κ crd K Fr tup) frSh (keyPlainML κ crd par K Fr tup) σc par (κ := κ) (e := e) S
      kt Fr legs idx Ψ where
  form x t₀ h := reader_lform_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par (ρ.letter x) t₀ Fr tup hB htotL
    legs idx Ψ (K.cReader (ρ.letter x)) (keyReaderTr ρ tagTr (trXv tagTr trXL) (ρ.letter x)) (K.reader (ρ.letter x))
    (keyFrRL_sort_off tagTr (trXv tagTr trXL) κ crd K Fr tup x (hSsort x t₀ h))
    (keyFrRL_sort tagTr (trXv tagTr trXL) κ crd K Fr tup x (hSsort x t₀ h) (sOf_sort_bounds x (hSsort x t₀ h)).2)
    (HR x (hSsort x t₀ h)).pat (HR x (hSsort x t₀ h)).keyed (HR x (hSsort x t₀ h)).incl
    ((HR x (hSsort x t₀ h)).blk t₀ h) ((HR x (hSsort x t₀ h)).fit t₀ h) ((HR x (hSsort x t₀ h)).law t₀ h)
  idx_lt := hidx
  diag x t₀ hS l v :=
    ⟨keyReaderTr ρ tagTr (trXv tagTr trXL) (ρ.letter x) v l, keyReaderTr_smul ρ tagTr trXL htrXL _ v l,
      fun j h' hh => keyFrRL_sort_off tagTr (trXv tagTr trXL) κ crd K Fr tup x (hSsort x t₀ hS) l j v h' hh⟩
  supp x t₀ hS t l h ι' ι _ hne := by
    have hx := hSsort x t₀ hS
    have old := reader_supp_of_keys ρ tagTr crd _ (ρ.letter x) (sOf_sort_bounds x hx).1 (kt := kt) t₀ Fr tup hsp
      (K.cReader (ρ.letter x)) (keyReaderTr ρ tagTr (trXv tagTr trXL) (ρ.letter x)) (K.reader (ρ.letter x))
      (keyFrRL_sort tagTr (trXv tagTr trXL) κ crd K Fr tup x hx (sOf_sort_bounds x hx).2)
      (HR x hx).pat (HR x hx).keyed (HR x hx).fitU
    by_cases hh : h = keyReaderTr ρ tagTr (trXv tagTr trXL) (ρ.letter x)
      (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 l
    · subst hh
      exact old t l ι' ι hne
    · refine absurd ?_ hne
      simp only [tensorIdx, Matrix.of_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, (sOf_sort_bounds x hx).1⟩) ?_
      simp only [readerMatsAt, frRAt, keyFrRL_sort_off tagTr (trXv tagTr trXL) κ crd K Fr tup x hx l _ _ h hh,
        Matrix.map_apply, Matrix.zero_apply, map_zero]

/-- **The conditions of the plain role atoms from the unions of their blocks read off by keys** (Lemma 17.27): with
the plain letters read off by keys from the unions of the blocks `K`, the conditions of the line swaps and the
collected blocks hold when their unions satisfy the block conditions (`Hswap`, `Hblock`), the strands of a line at a
label are in the support at its labels (`hLine`) and the nonzero entries of the unions of a collected block have their
tuples of `A` in the supports at the end labels (`hAo`, `hAi`); the reader letters they read, of the lines and the
grade readers of `A`, are diagonal (`keyFrRL_isDiag`). -/
theorem plainCondsL_of_keys (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (K : KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d))
    (hidx : ∀ (k : CompiledRole N W) (refs : TagRefs), isPlain k = true →
      (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ i, idx (Fin.castAdd T.letters (ρ.coupon k), refs) i < kt)
    (hLine : ∀ ℓ (l : J₀), grSuppOn crd (sOf ρ) Fr.sp (ρ.letter (CompiledLetter.ofLine ℓ)) l (lineR ℓ l)
      ((keyCL crd K) ℓ l))
    (Hswap : ∀ ℓ ℓ', PlainKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.swap ℓ ℓ') (0 : Fin 1)
      (fun l g => SwapCond crd g ((keyCS crd K) ℓ l).1 ((keyCS crd K) ℓ l).2
        ((keyCS crd K) ℓ' (lineR ℓ l)).2) (swapPos crd) (fun _ _ => 1)
      (fun refs t l ys xs => swapGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd K Fr tup) ℓ ℓ' t refs l ys xs)
      (K.swap ℓ ℓ'))
    (Hblock : ∀ w, PlainKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.block w) (1 : Fin 2)
      (fun l g => BlockCond crd g (blockCodes ρ lineR (keyCL crd K) w l)) (blockPos crd (2 * (ρ.words w).length))
      (fun refs t => tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1)
      (fun refs t l ys xs => blockGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd K Fr tup)
        (keyPlainML κ crd par K Fr tup) (keyCL crd K) w t refs l ys xs)
      (K.block (ρ.coupon (.block w))))
    (hAo : ∀ w l g o i, K.block (ρ.coupon (.block w)) l g o i ≠ 0 → ∀ ι' : Fin (sOf ρ (ρ.letter .even)) → Fin n,
      tupStrands crd Fr tup o =
        blockCodes ρ lineR (keyCL crd K) w l ++ digits (sOf ρ) (ρ.letter .even) (trCoord crd g ι') →
      Fr.sp (ρ.letter .even) l (g • l) g ι')
    (hAi : ∀ w l g o i, K.block (ρ.coupon (.block w)) l g o i ≠ 0 → ∀ ι : Fin (sOf ρ (ρ.letter .even)) → Fin n,
      tupStrands crd Fr tup i = digits (sOf ρ) (ρ.letter .even) (trCoord crd g ι) →
      Fr.sp (ρ.letter .even) l (g • l) g ι) :
    PlainCondsL ρ roleOf tagTr lineR trXL crd (keyFrL κ crd par K Fr tup)
      (keyFrRL tagTr (trXv tagTr trXL) κ crd K Fr tup) frSh (keyPlainML κ crd par K Fr tup) σc par (κ := κ) (e := e) S
      kt Fr legs idx Ψ (keyCL crd K) where
  form k refs hk h := by
    cases k with
    | swap ℓ ℓ' =>
      exact swap_lformP_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par hinj ℓ ℓ' refs Fr tup hB htotL legs
        idx Ψ _ (keyCS crd K) (fun _ => rfl) (keyFrRL_isDiag tagTr (trXv tagTr trXL) κ crd K Fr tup)
        (fun j v h l' hh => keyFrRL_line_off tagTr (trXv tagTr trXL) κ crd K Fr tup ℓ' l' j v h hh)
        (fun m v l' z => keyFrRL_line_codes tagTr (trXv tagTr trXL) κ crd K Fr tup m v l' z) (K.swap ℓ ℓ')
        (fun _ _ => rfl) (Hswap ℓ ℓ').pat (Hswap ℓ ℓ').incl ((Hswap ℓ ℓ').blk refs h) ((Hswap ℓ ℓ').fit refs h)
        ((Hswap ℓ ℓ').law refs h)
    | block w =>
      exact block_lformP_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ σc par (keyCL crd K) hinj w refs Fr tup
        hB htotL legs idx Ψ _ (fun l j => keyPlainML_block κ crd par K Fr tup w l j)
        (keyFrRL_isDiag tagTr (trXv tagTr trXL) κ crd K Fr tup)
        (fun l' j v h hh => keyFrRL_grade_off tagTr (trXv tagTr trXL) κ crd K Fr tup (ρ.letter .even) l' j v h hh)
        (fun l' ℓ y x hne => keyPlainML_lineCup κ crd par K Fr tup ℓ l' y x hne)
        (K.block (ρ.coupon (.block w))) (fun _ _ => rfl) (Hblock w).pat ((Hblock w).keyed refs) (Hblock w).incl
        ((Hblock w).blk refs h) ((Hblock w).fit refs h) ((Hblock w).law refs h)
    | root => simp [isPlain] at hk
    | copy => simp [isPlain] at hk
    | counit => simp [isPlain] at hk
    | split _ => simp [isPlain] at hk
    | cup _ => simp [isPlain] at hk
    | edge _ => simp [isPlain] at hk
    | cap _ => simp [isPlain] at hk
    | evenField _ => simp [isPlain] at hk
    | oddField _ _ => simp [isPlain] at hk
    | oddLeaf _ _ => simp [isPlain] at hk
    | exch _ _ => simp [isPlain] at hk
  idx_lt := hidx
  lineReaders m l j v h hh := keyFrRL_line_off tagTr (trXv tagTr trXL) κ crd K Fr tup m l j v h hh
  aReaders l j v h hh := keyFrRL_grade_off tagTr (trXv tagTr trXL) κ crd K Fr tup (ρ.letter .even) l j v h hh
  swapKeep _ _ _ := keepLetter_blockL crd _
  blockKeep w l j :=
    (congrArg (KeepLetter crd) (keyPlainML_block κ crd par K Fr tup w l j)).mpr (keepLetter_blockL crd _)
  lineCup l ℓ y x hne := keyPlainML_lineCup κ crd par K Fr tup ℓ l y x hne
  lineSupp := hLine
  swapOut ℓ ℓ' refs h := swap_out_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par ℓ ℓ' refs Fr tup hsp _
    (keyCS crd K)
    (fun _ => rfl) (keyFrRL_isDiag tagTr (trXv tagTr trXL) κ crd K Fr tup)
    (fun j v h l' hh => keyFrRL_line_off tagTr (trXv tagTr trXL) κ crd K Fr tup ℓ' l' j v h hh)
    (fun m v l' z => keyFrRL_line_codes tagTr (trXv tagTr trXL) κ crd K Fr tup m v l' z) (K.swap ℓ ℓ')
    (fun _ _ => rfl) (Hswap ℓ ℓ').pat ((Hswap ℓ ℓ').fit refs h)
  swapKill ℓ ℓ' refs h := swap_kill_of_keys ρ roleOf tagTr lineR trXL crd _ _ frSh _ par ℓ ℓ' refs Fr tup hsp _
    (keyCS crd K)
    (fun _ => rfl) (keyFrRL_isDiag tagTr (trXv tagTr trXL) κ crd K Fr tup)
    (fun j v h l' hh => keyFrRL_line_off tagTr (trXv tagTr trXL) κ crd K Fr tup ℓ' l' j v h hh)
    (fun m v l' z => keyFrRL_line_codes tagTr (trXv tagTr trXL) κ crd K Fr tup m v l' z) (K.swap ℓ ℓ')
    (fun _ _ => rfl) (Hswap ℓ ℓ').pat ((Hswap ℓ ℓ').fit refs h)
  blockOut w refs h := block_out_of_keys ρ tagTr lineR trXL crd _ _ frSh _ par (keyCL crd K) w refs Fr tup _
    (fun l j => keyPlainML_block κ crd par K Fr tup w l j)
    (keyFrRL_isDiag tagTr (trXv tagTr trXL) κ crd K Fr tup)
    (fun l' j v h hh => keyFrRL_grade_off tagTr (trXv tagTr trXL) κ crd K Fr tup (ρ.letter .even) l' j v h hh)
    (fun l' ℓ y x hne => keyPlainML_lineCup κ crd par K Fr tup ℓ l' y x hne)
    (K.block (ρ.coupon (.block w))) (fun _ _ => rfl) (Hblock w).pat ((Hblock w).keyed refs) (hAo w)
  blockKill w refs h := block_kill_of_keys ρ tagTr lineR trXL crd _ _ frSh _ par (keyCL crd K) w refs Fr tup _
    (fun l j => keyPlainML_block κ crd par K Fr tup w l j)
    (keyFrRL_isDiag tagTr (trXv tagTr trXL) κ crd K Fr tup)
    (fun l' j v h hh => keyFrRL_grade_off tagTr (trXv tagTr trXL) κ crd K Fr tup (ρ.letter .even) l' j v h hh)
    (fun l' ℓ y x hne => keyPlainML_lineCup κ crd par K Fr tup ℓ l' y x hne)
    (K.block (ρ.coupon (.block w))) (fun _ _ => rfl) (Hblock w).pat ((Hblock w).keyed refs) (hAi w)

end Conds

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

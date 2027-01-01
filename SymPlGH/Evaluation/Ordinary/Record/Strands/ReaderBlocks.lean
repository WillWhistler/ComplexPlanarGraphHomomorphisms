module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardShapes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderKron

/-!
# The block conditions of the readers and the root from the tags of the coordinates

The readers are placed at the half-edges, and the product is the identity on the indicated corner and zero
elsewhere (Lemma 17.27). The block of a family on one-letter words at a pair of labels is the
Kronecker operator of the family at the coordinates with those labels (`readerKron_eq_entry`, `kron_one_entry`). When
the Kronecker operator of the family of the reader of `A` at a tag is the projector of the tag (`hRd`), the block of the
reader at a tag and a label (`readerBlk`) has its nonzero entries on one coordinate on the projector, between the label
and its step by the transition of the tag (`reader_coords`), and satisfies the block conditions of a reader read off by
keys (`reader_keys`), as it does whenever it is keyed at its carrier (`reader_keysK`, `readerX_keysK`). The reader of a
typed `X` is read on the label support of its family: when its family at a tag vanishes off the step of the label by the
tag, its block satisfies the block conditions read at the transition of the frame of `X`, with the multiplicity strand
as the carrier (`readerX_keys`). The block of the root at a label (`rootBlk`), its family from the label to itself,
satisfies the block conditions of the root (`root_keys`) when a nonzero entry has its output strands at the unit
transition, the unit of `A` lying in the unit grade (`hroot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Families on one-letter words -/

section OneLetter

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) (s : Fin T.letters → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σL x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σL x)) l l' → Fin (s x) → Fin k)

omit [DecidableEq G] [NeZero sd] in
/-- **The Kronecker operator of a family on a one-letter word** at a coordinate with labels `(b, c)` is the block of the
family at `(b, c)`. -/
theorem readerKron_eq_entry (x : Fin T.letters)
    (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σL [x]) a c) (Φ.Idx (ofList σL [x]) a c) ℂ) (b c : J₀)
    (t t' : Fin (pdim Φ σL x)) (hl : coordLabels Φ σL x t = (b, c)) :
    readerKron Φ σL x M t t' = (kronAt Φ σL [x] b c * M b c * (kronAt Φ σL [x] b c)ᴴ) (t, ()) (t', ()) := by
  have hz : ∀ a c', (a, c') ≠ (b, c) →
      (kronAt Φ σL [x] a c' * M a c' * (kronAt Φ σL [x] a c')ᴴ) (t, ()) (t', ()) = 0 := by
    intro a c' hne
    by_contra h0
    obtain ⟨⟨ξ, hξ⟩, -⟩ := exists_ne_of_mul_conj_ne h0
    exact hne ((coordLabels_of_kronAt_one_ne Φ σL hξ).symm.trans hl)
  simp only [readerKron, kronTot, Matrix.sum_apply]
  rw [Finset.sum_eq_single b (fun a _ ha => Finset.sum_eq_zero fun c' _ => hz a c' (fun e => ha (Prod.mk.inj e).1))
      (by simp),
    Finset.sum_eq_single c (fun c' _ hc' => hz b c' (fun e => hc' (Prod.mk.inj e).2)) (by simp)]

/-- **A nonzero entry of the block of a family on words equal to a one-letter word**: its coordinates at the outer
labels, the Kronecker operator of the family on the one-letter word nonzero there, the tuples fitting every path between
the outer labels. -/
theorem kron_one_entry {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList σL v) b c) (Φ.Idx (ofList σL u) b c) ℂ) (b c : J₀)
    (o : WordIdx (pdim Φ σL) v) (i : WordIdx (pdim Φ σL) u)
    (h : (kronAt Φ σL v b c * M b c * (kronAt Φ σL u b c)ᴴ) o i ≠ 0) :
    ∃ t t' : Fin (pdim Φ σL x),
      toListS s v (tupCoords Φ σL crd s gr tup v o) =
        List.ofFn (fun j => crd (grT Φ σL gr x t, tupT Φ σL s tup x t j)) ∧
      toListS s u (tupCoords Φ σL crd s gr tup u i) =
        List.ofFn (fun j => crd (grT Φ σL gr x t', tupT Φ σL s tup x t' j)) ∧
      coordLabels Φ σL x t = (b, c) ∧ coordLabels Φ σL x t' = (b, c) ∧
      readerKron Φ σL x (castFam Φ σL hu hv M) t t' ≠ 0 ∧
      (∀ q : Path J₀ v, q 0 = b → q (Fin.last _) = c → LabelsFit Φ σL v q o) ∧
      (∀ p : Path J₀ u, p 0 = b → p (Fin.last _) = c → LabelsFit Φ σL u p i) := by
  subst hu hv
  obtain ⟨t, u₁⟩ := o
  obtain ⟨t', u₂⟩ := i
  obtain ⟨⟨ξ, hξ⟩, ⟨η, hη⟩⟩ := exists_ne_of_mul_conj_ne h
  have hl := coordLabels_of_kronAt_one_ne Φ σL hξ
  have hl' := coordLabels_of_kronAt_one_ne Φ σL hη
  refine ⟨t, t', ?_, ?_, hl, hl', ?_, fun q hq0 hql => ⟨?_, trivial⟩, fun p hp0 hpl => ⟨?_, trivial⟩⟩
  · rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]
  · rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil]
  · rw [readerKron_eq_entry Φ σL x _ b c t t' hl]
    exact h
  · rw [hl, hq0, ← hql]
    rfl
  · rw [hl', hp0, ← hpl]
    rfl

end OneLetter

/-! ## The readers and the root -/

section Readers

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

/-- **The block of the reader of a letter at a tag and a label**: the family of the reader at the tag between the label
and its step by the transition of the tag. -/
def readerBlk (x : Fin T.letters) (v : Fin d) (l : J₀) : AtomBlock Φ σ' (Fin.natAdd T.signature.coupons x) :=
  kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)) l (tagTr v • l) *
    Fam [v] (Fin.natAdd T.signature.coupons x, readerRefs 0) l (tagTr v • l) *
    (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)) l (tagTr v • l))ᴴ

omit [DecidableEq G] [NeZero n] [NeZero sd] in
/-- **Where the law holds the input of a reader of a sort letter ends at the step of its label by the tag.** -/
theorem reader_end (x : Fin T.letters) (hx : IsSortT ρ x) (t₀ : ℕ) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons x, readerRefs t₀) p = some q) :
    p (Fin.last _) = tagTr (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 • p 0 := by
  have hs := (adm_of_fibreLaw ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t)
    (Fin.natAdd T.signature.coupons x, readerRefs t₀) p q hlaw).2.2.1
  rw [atomCs_reader] at hs
  unfold readerCs at hs
  rw [ite_eq_left hx] at hs
  rw [← lab_eq_last p 1 (by rw [withReaders_input_reader]; rfl), ← lab_zero p]
  exact hs.1 _ rfl

omit [DecidableEq G] [NeZero n] [MulAction G J₀] [NeZero sd] in
/-- **The fibre block of a reader at the tags** is the family of the reader at its tag between the ends of the path,
when its family at the points of the tags is the configured family (`hΨ`) and reads only its tag (`hFr`). -/
theorem reader_tagBlock
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFr : ∀ (z z' : List (Fin d)) (x : Fin T.letters) (r r' : TagRefs), z.getD r.1.2 0 = z'.getD r'.1.2 0 →
      Fam z (Fin.natAdd T.signature.coupons x, r) = Fam z' (Fin.natAdd T.signature.coupons x, r'))
    (x : Fin T.letters) (t₀ : ℕ) (h : (Fin.natAdd T.signature.coupons x, readerRefs t₀) ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))) :
    tagBlock (e := e) legs idx Ψ (Fin.natAdd T.signature.coupons x, readerRefs t₀) t p =
      kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)) (p 0)
          (p (Fin.last _)) *
        Fam [(refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1]
          (Fin.natAdd T.signature.coupons x, readerRefs 0) (p 0) (p (Fin.last _)) *
        (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x))
          (p 0) (p (Fin.last _)))ᴴ := by
  unfold tagBlock
  rw [hΨ t _ h, cfgFamily_reader ρ roleOf Φ (someL σ') _ _ _ x (readerRefs t₀),
    hFr (List.ofFn t) [(refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1] _ (readerRefs t₀) (readerRefs 0) rfl]

omit [DecidableEq G] in
/-- **Where the law holds the fibre block of a reader at the tags is its block** at the tag and the label of the left
face. -/
theorem reader_blk
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFr : ∀ (z z' : List (Fin d)) (x : Fin T.letters) (r r' : TagRefs), z.getD r.1.2 0 = z'.getD r'.1.2 0 →
      Fam z (Fin.natAdd T.signature.coupons x, r) = Fam z' (Fin.natAdd T.signature.coupons x, r'))
    (x : Fin T.letters) (hx : IsSortT ρ x) (t₀ : ℕ) (h : (Fin.natAdd T.signature.coupons x, readerRefs t₀) ∈ S)
    (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons x, readerRefs t₀) p = some q) :
    tagBlock (e := e) legs idx Ψ (Fin.natAdd T.signature.coupons x, readerRefs t₀) t p =
      readerBlk tagTr Fam x (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 (p 0) := by
  rw [reader_tagBlock ρ roleOf Pt Pg Fam hΨ hFr x t₀ h t p, reader_end ρ roleOf tagTr lineR x hx t₀ t p q hlaw]
  rfl

omit [CommGroup G] [NeZero n] [MulAction G J₀] [NeZero d] in
/-- **A nonzero entry of the family of a reader** sits on two coordinates of its letter at the outer labels, its tuples
fitting every path between them. -/
theorem reader_entry (x : Fin T.letters) (z : List (Fin d)) (t : ℕ) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)))
    (h : (kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)) b c *
      Fam z (Fin.natAdd T.signature.coupons x, readerRefs t) b c *
      (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)) b c)ᴴ) o i ≠ 0) :
    ∃ s s' : Fin (pdim Φ (someL σ') x),
      tupStrands crd Fr tup o =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x s, tupT Φ (someL σ') (sOf ρ) tup x s j)) ∧
      tupStrands crd Fr tup i =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr x s', tupT Φ (someL σ') (sOf ρ) tup x s' j)) ∧
      coordLabels Φ (someL σ') x s = (b, c) ∧ coordLabels Φ (someL σ') x s' = (b, c) ∧
      (∀ q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons x)), q 0 = b →
        q (Fin.last _) = c → LabelsFit Φ (someL σ') _ q o) ∧
      (∀ p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons x)), p 0 = b →
        p (Fin.last _) = c → LabelsFit Φ (someL σ') _ p i) := by
  obtain ⟨s, s', hs, hs', hl, hl', -, hq, hp⟩ :=
    kron_one_entry Φ (someL σ') crd (sOf ρ) Fr.gr tup (withReaders_input_reader T.signature x)
      (withReaders_output_reader T.signature x) _ b c o i h
  exact ⟨s, s', hs, hs', hl, hl', hq, hp⟩

omit [CommGroup G] [NeZero n] [MulAction G J₀] in
/-- **A nonzero entry of the family of the reader of `A`** sits on one coordinate on the projector of the tag read, at
the outer labels, when the Kronecker operator of the family of the reader is the projector of its tag. -/
theorem reader_coords
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron Φ (someL σ') (ρ.letter .even)
      (readerFam Φ (someL σ') (Fam z) (ρ.letter .even) t) = Pt (ρ.letter .even) (z.getD t 0))
    (hdiag : ∀ v s s', Pt (ρ.letter .even) v s s' ≠ 0 → s = s') (z : List (Fin d)) (t : ℕ) (b c : J₀)
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.natAdd T.signature.coupons (ρ.letter .even))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter .even))))
    (h : (kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.natAdd T.signature.coupons (ρ.letter .even)))
        b c * Fam z (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs t) b c *
      (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter .even)))
        b c)ᴴ) o i ≠ 0) :
    ∃ s : Fin (pdim Φ (someL σ') (ρ.letter .even)),
      tupStrands crd Fr tup o = List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr (ρ.letter .even) s,
        tupT Φ (someL σ') (sOf ρ) tup (ρ.letter .even) s j)) ∧
      tupStrands crd Fr tup i = List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr (ρ.letter .even) s,
        tupT Φ (someL σ') (sOf ρ) tup (ρ.letter .even) s j)) ∧
      coordLabels Φ (someL σ') (ρ.letter .even) s = (b, c) ∧ Pt (ρ.letter .even) (z.getD t 0) s s ≠ 0 ∧
      (∀ q : Path J₀ ((withReaders T.signature).output (Fin.natAdd T.signature.coupons (ρ.letter .even))),
        q 0 = b → q (Fin.last _) = c → LabelsFit Φ (someL σ') _ q o) ∧
      (∀ p : Path J₀ ((withReaders T.signature).input (Fin.natAdd T.signature.coupons (ρ.letter .even))),
        p 0 = b → p (Fin.last _) = c → LabelsFit Φ (someL σ') _ p i) := by
  obtain ⟨s, s', hs, hs', hl, -, hK, hq, hp⟩ :=
    kron_one_entry Φ (someL σ') crd (sOf ρ) Fr.gr tup (withReaders_input_reader T.signature (ρ.letter .even))
      (withReaders_output_reader T.signature (ρ.letter .even)) _ b c o i h
  have hK' : Pt (ρ.letter .even) (z.getD t 0) s s' ≠ 0 := by
    rw [← hRd z t]
    exact hK
  obtain rfl := hdiag _ s s' hK'
  exact ⟨s, hs, hs', hl, hK', hq, hp⟩

/-- **The block conditions of the reader of `A` read off by keys** (Lemma 17.27), when its blocks are keyed at the
carrier (`hkey`). -/
theorem reader_keysK (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron Φ (someL σ') (ρ.letter .even)
      (readerFam Φ (someL σ') (Fam z) (ρ.letter .even) t) = Pt (ρ.letter .even) (z.getD t 0))
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFr : ∀ (z z' : List (Fin d)) (x : Fin T.letters) (r r' : TagRefs), z.getD r.1.2 0 = z'.getD r'.1.2 0 →
      Fam z (Fin.natAdd T.signature.coupons x, r) = Fam z' (Fin.natAdd T.signature.coupons x, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam) (c : Fin (sOf ρ (ρ.letter .even)))
    (hkey : ∀ v l, KeyedBy (· = c) (readerPos crd (sOf ρ (ρ.letter .even)))
      (fun o i => readerBlk tagTr Fam (ρ.letter .even) v l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    ReaderKeysL ρ roleOf tagTr lineR trXL κ crd S kt Fr tup legs idx Ψ (e := e) (ρ.letter .even) c
      (readerBlk tagTr Fam (ρ.letter .even)) where
  pat v l o i h := by
    obtain ⟨s, hs, hs', -, hP, -, -⟩ :=
      reader_coords ρ crd (Fr := Fr) (tup := tup) Pt Fam hRd (fun v s s' => TC.diag _ v s s' (letter_odd_ne_even ρ))
        [v] 0 l (tagTr v • l) o i h
    have g : grT Φ (someL σ') Fr.gr (ρ.letter .even) s =
        keyReaderTr ρ tagTr (trXv tagTr trXL) (ρ.letter .even) v l := by
      rw [TC.grade v s hP]
      simp only [keyReaderTr, letterOf_letter]
    rw [hs, hs', g]
    exact ⟨List.length_ofFn, List.length_ofFn, fun j =>
      ⟨by rw [getD_ofFn_crd, crdAt_ofFn], by rw [getD_ofFn_crd, crdAt_ofFn]⟩⟩
  keyed := hkey
  incl v l o i := by
    obtain ⟨c', hc'⟩ := hCI (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs 0) [v] l (tagTr v • l) o i
    rw [cfgFamily_reader ρ roleOf Φ (someL σ') _ _ _ (ρ.letter .even) (readerRefs 0)] at hc'
    exact ⟨c', hc'⟩
  fitU v l o i h := by
    obtain ⟨s, -, -, -, -, hq, hp⟩ :=
      reader_coords ρ crd (Fr := Fr) (tup := tup) Pt Fam hRd (fun v s s' => TC.diag _ v s s' (letter_odd_ne_even ρ))
        [v] 0 l (tagTr v • l) o i h
    exact ⟨hq _ (by simp) (by simp), hp _ (by simp) (by simp)⟩
  blk t₀ h t p q hlaw :=
    reader_blk ρ roleOf tagTr lineR Pt Pg Fam hΨ hFr (ρ.letter .even) (isSortT_even ρ) t₀ h t p q hlaw
  fit t₀ _ t p q hlaw o i h := by
    have hend := reader_end ρ roleOf tagTr lineR (ρ.letter .even) (isSortT_even ρ) t₀ t p q hlaw
    have hA := adm_of_fibreLaw ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons (ρ.letter .even), readerRefs t₀) p q hlaw
    obtain ⟨s, -, -, -, -, hq, hp⟩ :=
      reader_coords ρ crd (Fr := Fr) (tup := tup) Pt Fam hRd (fun v s s' => TC.diag _ v s s' (letter_odd_ne_even ρ))
        [(refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1] 0 (p 0) _ o i h
    exact ⟨hq q hA.1 (hA.2.1.trans hend), hp p rfl hend⟩
  law t₀ h := reader_hlaw_of_steps (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR) (ρ.letter .even)
    (isSortT_even ρ) t₀ legs idx Ψ fun t p q hE o i _ _ hne => by
      rw [reader_tagBlock ρ roleOf Pt Pg Fam hΨ hFr (ρ.letter .even) t₀ h t p] at hne
      obtain ⟨s, -, -, hl, hP, -, -⟩ :=
        reader_coords ρ crd (Fr := Fr) (tup := tup) Pt Fam hRd
          (fun v s s' => TC.diag _ v s s' (letter_odd_ne_even ρ)) _ 0 (p 0) (p (Fin.last _)) o i hne
      have st := TC.step _ _ s (isSortT_even ρ) ⟨s, Or.inl hP⟩
      rw [hl] at st
      dsimp only at st
      refine ⟨?_, ?_⟩
      · rw [lab_eq_last p 1 (by rw [withReaders_input_reader]; rfl), lab_zero]
        exact st
      · rw [lab_eq_last q 1 (by rw [withReaders_output_reader]; rfl), lab_zero, hE.1, hE.2]
        exact st

/-- **The block conditions of the reader of a typed `X` read off by keys** (Lemma 17.27), when its blocks are keyed at
the carrier (`hkey`). -/
theorem readerX_keysK (TC : TagCoords ρ tagTr trXL Fr tup Pt) (b : Bool)
    (hSuppX : ∀ (z : List (Fin d)) (t : ℕ) (l c : J₀), c ≠ tagTr (z.getD t 0) • l →
      Fam z (Fin.natAdd T.signature.coupons (ρ.letter (.odd b)), readerRefs t) l c = 0)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFr : ∀ (z z' : List (Fin d)) (x : Fin T.letters) (r r' : TagRefs), z.getD r.1.2 0 = z'.getD r'.1.2 0 →
      Fam z (Fin.natAdd T.signature.coupons x, r) = Fam z' (Fin.natAdd T.signature.coupons x, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam) (c : Fin (sOf ρ (ρ.letter (.odd b))))
    (hkey : ∀ v l, KeyedBy (· = c) (readerPos crd (sOf ρ (ρ.letter (.odd b))))
      (fun o i => readerBlk tagTr Fam (ρ.letter (.odd b)) v l o i)
      (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)) :
    ReaderKeysL ρ roleOf tagTr lineR trXL κ crd S kt Fr tup legs idx Ψ (e := e) (ρ.letter (.odd b)) c
      (readerBlk tagTr Fam (ρ.letter (.odd b))) where
  pat v l o i h := by
    obtain ⟨s, s', hs, hs', hl, hl', -, -⟩ :=
      reader_entry ρ crd (Fr := Fr) (tup := tup) Fam (ρ.letter (.odd b)) [v] 0 l (tagTr v • l) o i h
    have g : ∀ u, coordLabels Φ (someL σ') (ρ.letter (.odd b)) u = (l, tagTr v • l) →
        grT Φ (someL σ') Fr.gr (ρ.letter (.odd b)) u =
          keyReaderTr ρ tagTr (trXv tagTr trXL) (ρ.letter (.odd b)) v l := by
      intro u hu
      rw [TC.gradeX b u, hu]
      simp only [keyReaderTr, letterOf_letter]
    rw [hs, hs', g s hl, g s' hl']
    exact ⟨List.length_ofFn, List.length_ofFn, fun j =>
      ⟨by rw [getD_ofFn_crd, crdAt_ofFn], by rw [getD_ofFn_crd, crdAt_ofFn]⟩⟩
  keyed := hkey
  incl v l o i := by
    obtain ⟨c', hc'⟩ := hCI (Fin.natAdd T.signature.coupons (ρ.letter (.odd b)), readerRefs 0) [v] l (tagTr v • l) o i
    rw [cfgFamily_reader ρ roleOf Φ (someL σ') _ _ _ (ρ.letter (.odd b)) (readerRefs 0)] at hc'
    exact ⟨c', hc'⟩
  fitU v l o i h := by
    obtain ⟨_, _, -, -, -, -, hq, hp⟩ :=
      reader_entry ρ crd (Fr := Fr) (tup := tup) Fam (ρ.letter (.odd b)) [v] 0 l (tagTr v • l) o i h
    exact ⟨hq _ (by simp) (by simp), hp _ (by simp) (by simp)⟩
  blk t₀ h t p q hlaw :=
    reader_blk ρ roleOf tagTr lineR Pt Pg Fam hΨ hFr (ρ.letter (.odd b)) (isSortT_odd ρ b) t₀ h t p q hlaw
  fit t₀ _ t p q hlaw o i h := by
    have hend := reader_end ρ roleOf tagTr lineR (ρ.letter (.odd b)) (isSortT_odd ρ b) t₀ t p q hlaw
    have hA := adm_of_fibreLaw ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t)
      (Fin.natAdd T.signature.coupons (ρ.letter (.odd b)), readerRefs t₀) p q hlaw
    obtain ⟨_, _, -, -, -, -, hq, hp⟩ :=
      reader_entry ρ crd (Fr := Fr) (tup := tup) Fam (ρ.letter (.odd b))
        [(refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1] 0 (p 0) _ o i h
    exact ⟨hq q hA.1 (hA.2.1.trans hend), hp p rfl hend⟩
  law t₀ h := reader_hlaw_of_steps (ρ := ρ) (roleOf := roleOf) (tagTr := tagTr) (lineR := lineR)
    (ρ.letter (.odd b)) (isSortT_odd ρ b) t₀ legs idx Ψ fun t p q hE o i _ _ hne => by
      rw [reader_tagBlock ρ roleOf Pt Pg Fam hΨ hFr (ρ.letter (.odd b)) t₀ h t p] at hne
      have hF : Fam [(refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1]
          (Fin.natAdd T.signature.coupons (ρ.letter (.odd b)), readerRefs 0) (p 0) (p (Fin.last _)) ≠ 0 := by
        intro h0
        rw [h0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply] at hne
        exact hne rfl
      have st : p (Fin.last _) = tagTr (refConfig (List.ofFn t, List.ofFn t) (readerRefs t₀)).1 • p 0 := by
        by_contra hst
        exact hF (hSuppX _ 0 (p 0) (p (Fin.last _)) hst)
      refine ⟨?_, ?_⟩
      · rw [lab_eq_last p 1 (by rw [withReaders_input_reader]; rfl), lab_zero]
        exact st
      · rw [lab_eq_last q 1 (by rw [withReaders_output_reader]; rfl), lab_zero, hE.1, hE.2]
        exact st

/-- **The block of the root at a label**: its family from the label to itself, in Kronecker coordinates. -/
def rootBlk (l : J₀) : AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon .root)) :=
  kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .root))) l l *
    Fam [] (Fin.castAdd T.letters (ρ.coupon .root), refs₀) l l *
    (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root))) l l)ᴴ

omit [DecidableEq G] [NeZero n] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] [NeZero d] in
/-- A path on the empty input of the root ends where it starts. -/
theorem root_path_last (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .root)))) :
    p (Fin.last _) = p 0 :=
  congrArg p (Fin.ext (by rw [Fin.val_last, Fin.val_zero, root_input ρ]; rfl))

/-- **The block conditions of the root read off by keys** (Lemma 17.27): its output sits at the unit grade, the
unit of `A` lying in the unit grade (`hroot`). -/
theorem root_keys (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hroot : ∀ (l : J₀) o i, rootBlk ρ Fam l o i ≠ 0 → ∀ c ∈ tupStrands crd Fr tup o, ∃ j, c = crd (1, j))
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam) :
    RootKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (rootBlk ρ Fam) where
  pat l o i h := by
    obtain ⟨⟨ξ, hξ⟩, -⟩ := exists_ne_of_mul_conj_ne h
    obtain ⟨q, -, -, hqf⟩ := exists_fit_of_kronAt_ne Φ (someL σ') _ l l o ξ hξ
    obtain ⟨s, hs, -⟩ :=
      toListS_tupCoords_one_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup _ (root_output ρ) o q hqf
    have hs' : tupStrands crd Fr tup o =
        List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s, tupT Φ (someL σ') (sOf ρ) tup _ s j)) := hs
    have hmem := hroot l o i h
    rw [hs', ofFn_of_eq_two (sOf_even ρ)] at hmem
    obtain ⟨j', hj'⟩ := hmem _ (List.mem_cons_self ..)
    have g : grT Φ (someL σ') Fr.gr _ s = 1 := congrArg Prod.fst (crd.injective hj')
    refine ⟨?_, toListS_tupCoords_zero Φ (someL σ') crd (sOf ρ) Fr.gr tup (root_input ρ) i⟩
    rw [hs', g, ofFn_of_eq_two (sOf_even ρ)]
    simp [crdAt, crdIdx_crd]
  incl l o i := by
    obtain ⟨c', hc'⟩ := hCI (Fin.castAdd T.letters (ρ.coupon .root), refs₀) [] l l o i
    rw [cfgFamily_unguarded ρ roleOf Φ (someL σ') _ _ _ (ρ.coupon .root) (by rw [hinj]; rfl)] at hc'
    exact ⟨c', hc'⟩
  blk refs h t p q _ := by
    unfold tagBlock rootBlk
    rw [hΨ t _ h, cfgFamily_unguarded ρ roleOf Φ (someL σ') _ _ _ (ρ.coupon .root) (by rw [hinj]; rfl),
      root_path_last ρ p, hFc (List.ofFn t) [] _ refs refs₀]
  fit refs _ t p q hlaw o i h := by
    obtain ⟨⟨ξ, hξ⟩, ⟨η, hη⟩⟩ := exists_ne_of_mul_conj_ne h
    obtain ⟨q', hq0, hql, hqf⟩ := exists_fit_of_kronAt_ne Φ (someL σ') _ (p 0) (p 0) o ξ hξ
    obtain ⟨p', hp0, -, hpf⟩ := exists_fit_of_kronAt_ne Φ (someL σ') _ (p 0) (p 0) i η hη
    obtain ⟨hq0', hql', -, -⟩ := adm_of_fibreLaw ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon .root), refs) p q hlaw
    have hpp : p' = p := path_eq_of_lab_le fun j hj => by
      have hj0 : j = 0 := by
        rw [root_input ρ] at hj
        simpa using hj
      subst hj0
      rw [lab_zero, lab_zero, hp0]
    have hqq : q' = q := path_eq_of_lab_le fun j hj => by
      have hj1 : j ≤ 1 := by
        rw [root_output ρ] at hj
        simpa using hj
      interval_cases j
      · rw [lab_zero, lab_zero, hq0, hq0']
      · rw [lab_eq_last q' 1 (by rw [root_output ρ]; rfl), lab_eq_last q 1 (by rw [root_output ρ]; rfl), hql, hql',
          root_path_last ρ p]
    rw [← hpp, ← hqq]
    exact ⟨hqf, hpf⟩
  fitU l o i h := by
    obtain ⟨⟨ξ, hξ⟩, -⟩ := exists_ne_of_mul_conj_ne h
    obtain ⟨q', hq0, hql, hqf⟩ := exists_fit_of_kronAt_ne Φ (someL σ') _ l l o ξ hξ
    have hc : q' = fun _ => l := path_eq_of_lab_le fun j hj => by
      have hj1 : j ≤ 1 := by
        rw [root_output ρ] at hj
        simpa using hj
      interval_cases j
      · rw [lab_zero, hq0]
        simp [lab]
      · rw [lab_eq_last q' 1 (by rw [root_output ρ]; rfl), hql]
        simp [lab]
    rw [← hc]
    exact hqf

end Readers

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

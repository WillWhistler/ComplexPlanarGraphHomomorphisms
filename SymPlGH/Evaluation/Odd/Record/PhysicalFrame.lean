module

public import SymPlGH.Evaluation.Odd.Record.LegFamily
public import SymPlGH.Decision.Spaces.Diagram

/-!
# The physical frame of the planar maps with free code legs

Lemma 13.19 (on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s` copies of `K`;
moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into the same
slot there), Lemma 13.27 (the reading map takes a leg on the first side to the second reference and merges it there),
Lemma 13.28 (one full exterior frame is kept; on the free legs code COPY, symmetric exchanges and counit are used, a
pin being the merge into a specified exterior slot, so that any number of occurrences gives one actual tensor at the
boundary of the frame and the remaining free legs, followed by a fixed linear reading), Lemma 15.19.

A *physical frame* (`PhysicalFrame`) places the record datum in a palette alphabet `B`. A code leg
has a sort `s` and takes the values `legSet s` among the `q` leg values: the slots of its sort (the
merges of a line of the code of `s` into the reference identify it with `n_s` copies of the regular
summand); leg values of distinct sorts are distinct. A reference carries a block of legs directly to
its right (`Block p`, with the sorts of its legs and its word: the reference cable followed by the
code lines of the legs); the block is opened against that reference (`blockOpen β`: the merges of the
leg lines into the reference, followed by the compression of the frame onto the regular summand), a
coisometry onto the regular summand and the typed leg values (`TypedLegs`). Each letter sits on a word
`letWord a` read through a chart `letChart a`.

An *attachment* (`Attach`) gives the block of every reference of a shape; the physical word of a shape
with an attachment is `physWord`, its opening `opening`.

`PhysHolds T`: for a planar map `T` with `m` free legs and for every attachment of spectator legs to
the references of its source, there is one palette diagram `F` whose opening is a nonzero multiple of
`T̃ ⊗ (identity on the spectators)`, where `T̃` has `P` physical legs of sorts `τ` and vanishes off the
typed leg values, and `T` is a fixed reduction of `T̃` (legs identified and summed: `LegReduction`),
and `F` is rooted (it maps the range of the opening into the range of the opening). The legs never
leave their reference: a reference passes a letter together with its block, and products of
references concatenate their blocks.

`PhysicalClosure` lists the statements for the generators of the record terms that involve the
frame operations, with the adjoints of the generators not closed under adjoints (the mirrors); `TopWiring` is the reduction of a block of legs at the top by the code COPY,
counit and crossings, for reductions identifying legs of one sort only; `topReading` is the fixed
reading at the top.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation}

/-! ## Reductions of legs -/

/-- **A reduction of `P` physical legs to `m` legs**: every physical leg reads a leg or a summed
variable. -/
structure LegReduction (P m : ℕ) where
  vars : ℕ
  read : Fin P → Fin m ⊕ Fin vars

/-- The reduction of a family on `P` legs. -/
def LegReduction.apply {P m q : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (ρ : LegReduction P m) (T : (Fin P → Fin q) → Matrix α β ℂ) : (Fin m → Fin q) → Matrix α β ℂ :=
  fun u => ∑ v : Fin ρ.vars → Fin q, T (fun i => Sum.elim u v (ρ.read i))

/-- The number of values of the summed variables at which the reduction reads the physical leg
values `x` from the leg values `u`. -/
def LegReduction.count {P m q : ℕ} (ρ : LegReduction P m) (u : Fin m → Fin q) (x : Fin P → Fin q) : ℂ :=
  ∑ v : Fin ρ.vars → Fin q, if x = (fun i => Sum.elim u v (ρ.read i)) then 1 else 0

/-- A reduction **identifies legs of one sort only**: two physical legs reading the same leg or the
same summed variable have the same sort. -/
def LegReduction.Sorted {P m : ℕ} {S : Type} (ρ : LegReduction P m) (τ : Fin P → S) : Prop :=
  ∀ i i', ρ.read i = ρ.read i' → τ i = τ i'

/-! ## Typed legs -/

/-- **The leg values of a block of legs of sorts `τ`**: every leg takes a value of its sort. -/
abbrev TypedLegs {q : ℕ} {S : Type} (legSet : S → Finset (Fin q)) {p : ℕ} (τ : Fin p → S) : Type :=
  {u : Fin p → Fin q // ∀ i, u i ∈ legSet (τ i)}

/-- The legs of the first part of a concatenated block. -/
def TypedLegs.left {q : ℕ} {S : Type} {legSet : S → Finset (Fin q)} {k l : ℕ} {τ : Fin k → S}
    {τ' : Fin l → S} (u : TypedLegs legSet (Fin.append τ τ')) : TypedLegs legSet τ :=
  ⟨fun i => u.1 (Fin.castAdd l i), fun i => by simpa using u.2 (Fin.castAdd l i)⟩

/-- The legs of the second part of a concatenated block. -/
def TypedLegs.right {q : ℕ} {S : Type} {legSet : S → Finset (Fin q)} {k l : ℕ} {τ : Fin k → S}
    {τ' : Fin l → S} (u : TypedLegs legSet (Fin.append τ τ')) : TypedLegs legSet τ' :=
  ⟨fun i => u.1 (Fin.natAdd k i), fun i => by simpa using u.2 (Fin.natAdd k i)⟩

/-- The empty block of legs. -/
def TypedLegs.nil {q : ℕ} {S : Type} (legSet : S → Finset (Fin q)) (τ : Fin 0 → S) :
    TypedLegs legSet τ :=
  ⟨Fin.elim0, fun i => i.elim0⟩

/-! ## The physical frame -/

variable (R : RecordDatum L) (q : ℕ)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- **A physical frame of the record datum** in a palette alphabet `B` (Lemmas 13.19 and 13.28): the sorts of
the code legs and the leg values of each sort (the slots of the sort), distinct for distinct sorts;
the placed blocks of legs on a reference (`Block p`: a reference with `p` attached legs, each block
with the sorts of its legs and its word, the reference cable followed by the code lines of the legs
in some bracketing), with one placed block `top τ` for every sequence of sorts; the opening of a
reference with its block; and the words and charts of the letters. -/
structure PhysicalFrame where
  M : Type
  B : Alphabet M
  /-- The sorts of the code legs. -/
  LegSort : Type
  [legSortFintype : Fintype LegSort]
  [legSortDecEq : DecidableEq LegSort]
  /-- The leg values of a leg of each sort. -/
  legSet : LegSort → Finset (Fin q)
  legSet_disjoint : ∀ s s', s ≠ s' → Disjoint (legSet s) (legSet s')
  /-- The placed blocks of `p` legs on a reference. -/
  Block : ℕ → Type
  blockSort : ∀ {p : ℕ}, Block p → Fin p → LegSort
  /-- The word of a reference with its block. -/
  blockWord : ∀ {p : ℕ}, Block p → Word M
  /-- A placed block for every sequence of sorts. -/
  top : ∀ {p : ℕ}, (Fin p → LegSort) → Block p
  blockSort_top : ∀ {p : ℕ} (τ : Fin p → LegSort), blockSort (top τ) = τ
  /-- The opening of a reference with its block: the merges of the legs into the reference and the
  compression onto the regular summand. -/
  blockOpen : ∀ {p : ℕ} (β : Block p), Matrix (R.Reg × TypedLegs legSet (blockSort β))
    (Index B.dim (blockWord β)) ℂ
  letWord : Fin R.letters → Word M
  letChart : (a : Fin R.letters) → Matrix (Fin (R.letterDim a)) (Index B.dim (letWord a)) ℂ
  /-- The opening of a reference with its block is a coisometry onto the regular summand and the
  typed leg values. -/
  blockOpen_coiso : ∀ {p : ℕ} (β : Block p), blockOpen β * (blockOpen β)ᴴ = 1
  /-- The chart of a letter is a coisometry onto the literal coordinates. -/
  letChart_coiso : ∀ a, letChart a * (letChart a)ᴴ = 1

attribute [instance] PhysicalFrame.legSortFintype PhysicalFrame.legSortDecEq

variable {R q} (PF : PhysicalFrame R q)

namespace PhysicalFrame

/-- The leg values of a block of legs of sorts `τ`. -/
abbrev Typed {p : ℕ} (τ : Fin p → PF.LegSort) : Type := TypedLegs PF.legSet τ

/-- **The blocks of legs attached to the references of a shape.** -/
@[reducible] def Attach {n : ℕ} : Shape n → Type
  | .ref => Σ p : ℕ, PF.Block p
  | .word _ => Unit
  | .prod s t => Attach s × Attach t

/-- The number of legs of an attachment. -/
@[reducible] def Attach.legs {n : ℕ} : {s : Shape n} → PF.Attach s → ℕ
  | .ref, a => a.1
  | .word _, _ => 0
  | .prod _ _, (a, b) => Attach.legs a + Attach.legs b

/-- The sorts of the legs of an attachment, from left to right. -/
@[reducible] def Attach.sorts {n : ℕ} : {s : Shape n} → (a : PF.Attach s) → Fin (Attach.legs PF a) → PF.LegSort
  | .ref, a => PF.blockSort a.2
  | .word _, _ => Fin.elim0
  | .prod _ _, (a, b) => Fin.append (Attach.sorts a) (Attach.sorts b)

/-- The physical word of a word of letters. -/
def lettersWord : List (Fin R.letters) → Word PF.M
  | [] => .empty
  | a :: w => .tensor (PF.letWord a) (lettersWord w)

/-- The chart of a word of letters. -/
def lettersChart : (w : List (Fin R.letters)) →
    Matrix (WordIdx R.letterDim w) (Index PF.B.dim (PF.lettersWord w)) ℂ
  | [] => Matrix.of fun _ _ => 1
  | a :: w => PF.letChart a ⊗ₖ lettersChart w

/-- **The physical word of a shape with an attachment.** -/
def physWord : (s : Shape R.letters) → PF.Attach s → Word PF.M
  | .ref, a => PF.blockWord a.2
  | .word w, _ => PF.lettersWord w
  | .prod s t, (a, b) => .tensor (physWord s a) (physWord t b)

/-- **The opening of a shape with an attachment**: every reference with its block opened against it,
every letter read through its chart. -/
def opening : (s : Shape R.letters) → (a : PF.Attach s) →
    Matrix (⟦s⟧ × PF.Typed (Attach.sorts PF a)) (Index PF.B.dim (PF.physWord s a)) ℂ
  | .ref, a => PF.blockOpen a.2
  | .word w, _ => Matrix.of fun x y => PF.lettersChart w x.1 y
  | .prod s t, (a, b) => Matrix.of fun x y =>
      opening s a (x.1.1, x.2.left) y.1 * opening t b (x.1.2, x.2.right) y.2

/-- The range projection of the opening. -/
def rangeProj (s : Shape R.letters) (a : PF.Attach s) :
    Matrix (Index PF.B.dim (PF.physWord s a)) (Index PF.B.dim (PF.physWord s a)) ℂ :=
  (PF.opening s a)ᴴ * PF.opening s a

/-- **A literal map with `P` new legs next to `k` spectator legs**, the spectators passing unchanged,
through a bijection of leg positions. -/
def withSpectators {s t : Shape R.letters} {P k k' : ℕ} {σ : Fin k → PF.LegSort}
    {σ' : Fin k' → PF.LegSort} (e : Fin k' ≃ Fin (P + k)) (T : (Fin P → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) :
    Matrix (⟦t⟧ × PF.Typed σ') (⟦s⟧ × PF.Typed σ) ℂ :=
  Matrix.of fun y x =>
    if (fun i => y.2.1 (e.symm (Fin.natAdd P i))) = x.2.1 then
      T (fun j => y.2.1 (e.symm (Fin.castAdd k j))) y.1 x.1
    else 0

end PhysicalFrame

open PhysicalFrame

/-- **Physical realization of a planar map with free legs** (Lemma 13.19): for every attachment of
spectator legs to the references of the source, one rooted palette diagram whose opening is a nonzero
multiple of a map with physical legs of sorts `τ` next to the spectators (vanishing off the typed leg
values, the spectators keeping their sorts), of which the map is a fixed reduction. -/
def PhysHolds {m : ℕ} {s t : Shape R.letters} (T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K) : Prop :=
  ∀ a : PF.Attach s, ∃ (b : PF.Attach t) (P : ℕ) (τ : Fin P → PF.LegSort)
    (e : Fin (Attach.legs PF b) ≃ Fin (P + Attach.legs PF a)) (ρ : LegReduction P m)
    (T' : (Fin P → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) (F : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b))
    (c : ℂ), c ≠ 0 ∧
    (∀ i, Attach.sorts PF b i = Fin.append τ (Attach.sorts PF a) (e i)) ∧
    (∀ w : Fin P → Fin q, (¬ ∀ j, w j ∈ PF.legSet (τ j)) → T' w = 0) ∧
    PF.opening t b * PF.B.read' F * (PF.opening s a)ᴴ = c • PF.withSpectators e T' ∧
    PF.rangeProj t b * PF.B.read' F * PF.rangeProj s a = PF.rangeProj t b * PF.B.read' F ∧
    (fun u => (T u).map L.complexEmbedding) = ρ.apply T'

variable (laws : R.Laws) (CL : RecordCodeLegs R laws q)

/-- **The physical realization of the generators of the record terms that use the frame
operations** (Section 13): the unit and the product of the references with their blocks, the
passages of a reference with its block through a word, the coupons of the letters, the unit and root
vectors, the labelled resolution and the labelled readers. -/
structure PhysicalClosure : Prop where
  /-- The unit insertion `R → R ⊗ R`: the frame unit (Lemma 13.28). -/
  unit : PhysHolds PF (m := 0) (s := .ref) (t := .prod .ref .ref)
    fun _ => insertUnitLeft (R.regAlgebra laws)
  /-- The product of two references with their blocks: the frame product, the first block passing
  the second reference by code crossings (Lemma 13.28). -/
  mul : PhysHolds PF (m := 0) (s := .prod .ref .ref) (t := .ref) fun _ => (R.regAlgebra laws).mul
  /-- The passage of a reference with its block through a word: the cable passage and the passages of
  the leg lines through the same letters Lemma 13.19. -/
  passage : ∀ w, PhysHolds PF (m := 0) (s := .prod .ref (.word w)) (t := .prod (.word w) .ref)
    fun _ => (wordPassage (R.refPassage laws) w).c
  /-- The inverse passage. -/
  passageInv : ∀ w, PhysHolds PF (m := 0) (s := .prod (.word w) .ref) (t := .prod .ref (.word w))
    fun _ => (wordPassage (R.refPassage laws) w).cinv
  /-- A coupon, a cup or a cap of the letters. -/
  coupon : ∀ k, PhysHolds PF (m := 0) (s := .word (R.signature.input k))
    (t := .word (R.signature.output k)) fun _ => R.signatureMat k
  /-- The unit vector of the reference: the frame unit (Lemma 13.28). -/
  unitVec : PhysHolds PF (m := 0) (s := .word []) (t := .ref)
    fun _ => Matrix.of fun i (_ : Unit) => R.unit i
  /-- The root vector `m^* h` (Section 15). -/
  rootVec : PhysHolds PF (m := 0) (s := .word []) (t := .prod (.prod .ref .ref) (.word []))
    fun _ => Matrix.of fun p (_ : Unit) => (R.comul *ᵥ R.root) p.1
  /-- The labelled resolution: `Π_g` on the two cables, the legs copied from the slot lines of the
  second cable and attached to the first (Lemma 13.27 rule 3). -/
  res : PhysHolds PF (s := .prod .ref .ref) (t := .prod .ref .ref) CL.res
  /-- The labelled reversed resolution: `Π_{g⁻¹}` read on the legs of the block of `g`, the legs attached the
  other way (Lemma 13.27 rule 3). -/
  resRev : PhysHolds PF (s := .prod .ref .ref) (t := .prod .ref .ref) CL.resRev
  /-- The labelled reader of a letter: the point reader with the point copied to the leg, attached
  to the reference (Lemma 13.19). -/
  rd : ∀ a, PhysHolds PF (s := .prod .ref (.word [a])) (t := .prod .ref (.word [a])) (CL.rd a)
  /-- The coproduct of the reference, the adjoint of its product (Lemma 13.28: reflection takes the
  adjoint). -/
  mulAdj : PhysHolds PF (m := 0) (s := .ref) (t := .prod .ref .ref) fun _ => R.adj (R.regAlgebra laws).mul
  /-- The mirror of a coupon, a cup or a cap. -/
  couponAdj : ∀ k, PhysHolds PF (m := 0) (s := .word (R.signature.output k))
    (t := .word (R.signature.input k)) fun _ => R.adj (R.signatureMat k)

/-- **The reduction of a block of legs at the top** by the code COPY, counit and crossings (Lemma 13.28: on the free
legs code COPY, symmetric exchanges and counit are used): for every reduction of `P` legs of
sorts `τ` to `n` legs identifying legs of one sort only, the legs `pos` read by physical legs, of sorts
`τ'`, and one rooted palette diagram on the reference with its block whose opening is a multiple of the
reduction on the typed leg values. -/
def TopWiring : Prop :=
  ∀ (P n : ℕ) (β : PF.Block P) (ρ : LegReduction P n), ρ.Sorted (PF.blockSort β) →
    ∃ (n' : ℕ) (τ' : Fin n' → PF.LegSort) (pos : Fin n' → Fin n)
      (W : Diagram PF.B.Gen (PF.blockWord β) (PF.blockWord (PF.top τ'))) (c : ℂ),
      Function.Injective pos ∧
      (∀ (u : Fin n → Fin q) (x : PF.Typed (PF.blockSort β)),
        (¬ ∀ j, u (pos j) ∈ PF.legSet (PF.blockSort (PF.top τ') j)) → ρ.count u x.1 = 0) ∧
      (∀ (u : Fin n → Fin q) (h : ∀ j, u (pos j) ∈ PF.legSet (PF.blockSort (PF.top τ') j)) (i i' : R.Reg)
        (x : PF.Typed (PF.blockSort β)),
        (if i = i' then ρ.count u x.1 else 0) =
          c * (PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ) (i, ⟨fun j => u (pos j), h⟩) (i', x)) ∧
      (PF.blockOpen (PF.top τ'))ᴴ * PF.blockOpen (PF.top τ') * PF.B.read' W *
          ((PF.blockOpen β)ᴴ * PF.blockOpen β) =
        (PF.blockOpen (PF.top τ'))ᴴ * PF.blockOpen (PF.top τ') * PF.B.read' W

/-- **The fixed reading at the top** (Lemma 17.24): the opening of the reference with a block of legs of
sorts `τ'` reading the legs `pos`, and of the empty word, read at the central character `ζ`; zero at leg
values off the sorts. -/
def topReading {n n' : ℕ} (τ' : Fin n' → PF.LegSort) (pos : Fin n' → Fin n) :
    Mat PF.B.dim (PF.physWord (.word []) ()) (PF.blockWord (PF.top τ')) →ₗ[ℂ] ((Fin n → Fin q) → ℂ) where
  toFun N u := if h : ∀ j, u (pos j) ∈ PF.legSet (PF.blockSort (PF.top τ') j) then
      ∑ i : R.Reg, L.complexEmbedding (R.reading i) *
        (PF.blockOpen (PF.top τ') * N * (PF.opening (.word []) ())ᴴ) (i, ⟨fun j => u (pos j), h⟩)
          ((), TypedLegs.nil PF.legSet Fin.elim0)
    else 0
  map_add' N N' := by
    funext u
    simp only [Pi.add_apply]
    split_ifs
    · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' c N := by
    funext u
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp

end SymPlGH.Evaluation.Odd.Record

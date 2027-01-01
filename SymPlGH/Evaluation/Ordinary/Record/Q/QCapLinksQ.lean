module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupRelValue
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QFibreTuples

/-!
# The links of the prefix witness of a type Q record at the Q tables

See Lemma 17.27.

The links of the prefix witness for the printed templates (`QCapLinks`) at frames of type Q on a support of index
tuples with one bit on every strand (`spQ`), with their letter projections, duality and the frames of the atoms and
of the bent atoms, the blocks of the atoms given by the tables of their matrix and bit parts on a coordinate structure
(`qBfQ`, from `QSplitK`), and the readings of the printed templates: the comparison templates read the labelled
four-copy expressions with the padded blocks of the codes with the relaxed cups (`qReads_cmp`, `qCmpLocal_of`), which
are those with the restricted pure cups (`lvalB_qCmpExpr_relCup`), the test and last templates their expressions
(`qReads_test`, `qReads_cmpLast`, `qReads_testLast`), from the data of every exterior label at the local matrices
(`qCapLinksQ`).

The blocks of type Q are defined on any atoms with a bit split (`qBfQA`); when the family of every atom is the sum of
the families of its indexed atoms, the block of an atom is the sum of the blocks of its indexed atoms (`qBfSum`), which
vanishes off the fibre law, reads the tags through their configuration and through the positions of its references
when the blocks of the indexed atoms do (`qBfSum_eq_zero`, `qBfSum_flag`, `padBlk_qBfSum_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Blocks

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {Kc : KronCoords n J₀} {C : QCoordsK Kc}
  {K : Type} [CommRing K] (κ : K →+* ℂ) {s : Fin n → ℕ} {sd : ℕ} {dQ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)

/-- **The blocks of the atoms of type Q of a bit split**: the sums over the twist of the Kronecker products of the
tables of their matrix parts and bit parts. -/
def qBfQA {A : Type} {inp out : A → List (Fin n)}
    {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ} (S : QSplitK Kc Ψk C) (a : A)
    (p : Path J₀ (inp a)) (q : Path J₀ (out a)) : Matrix (WordIdx dQ (out a)) (WordIdx dQ (inp a)) K :=
  ∑ τ, krW spS (qM₀TableK W₀ κ S a p q τ) (qBitTableK κ S a p q τ)

variable {A : Type} {inp out : A → List (Fin n)} {E : A → Type} [∀ a, Fintype (E a)] {kt D : ℕ}
  {ΨE : (Fin kt → Fin D) → ∀ (pa : Σ a, E a) (_ _ : J₀),
    Matrix (WordIdx Kc.dim (out pa.1)) (WordIdx Kc.dim (inp pa.1)) ℂ}
  (Sq : ∀ t : Fin kt → Fin D,
    QSplitK Kc (inp := fun pa : Σ a, E a => inp pa.1) (out := fun pa => out pa.1) (ΨE t) C)

/-- **The block of type Q of an atom** whose family is the sum of the families of its indexed atoms: the sum of the
blocks of its indexed atoms. -/
def qBfSum (t : Fin kt → Fin D) (a : A) (p : Path J₀ (inp a)) (q : Path J₀ (out a)) :
    Matrix (WordIdx dQ (out a)) (WordIdx dQ (inp a)) K :=
  ∑ ε : E a, qBfQA (inp := fun pa : Σ a, E a => inp pa.1) (out := fun pa => out pa.1) κ spS W₀ (Sq t) ⟨a, ε⟩ p q

/-- **The bit split of a family over the atoms with one index.** -/
def qSplitUnit {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
    (S : QSplitK Kc Ψk C) :
    QSplitK Kc (inp := fun pa : Σ _ : A, Unit => inp pa.1) (out := fun pa => out pa.1) (fun pa => Ψk pa.1) C where
  M₀ pa := S.M₀ pa.1
  Bt pa := S.Bt pa.1
  hpair pa := S.hpair pa.1

/-- **The summed blocks over one index are the blocks of the split.** -/
theorem qBfSum_unit {Ψk : (Fin kt → Fin D) → ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
    (S : ∀ t, QSplitK Kc (Ψk t) C) (t : Fin kt → Fin D) :
    qBfSum (E := fun _ => Unit) κ spS W₀ (fun t => qSplitUnit (S t)) t = qBfQA κ spS W₀ (S t) := by
  funext a p q
  exact Fintype.sum_unique _

end Blocks

section Flags

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {Kc : KronCoords n J₀} {C : QCoordsK Kc}
  {K : Type} [CommRing K] (κ : K →+* ℂ) {s : Fin n → ℕ} {sd : ℕ} {dQ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  {X Y : Type} {inp out : X → List (Fin n)} {E : X → Type} [∀ x, Fintype (E x)] {kt D : ℕ}
  {ΨE : (Fin kt → Fin D) → ∀ (pa : Σ a : X × Y, E a.1) (_ _ : J₀),
    Matrix (WordIdx Kc.dim (out pa.1.1)) (WordIdx Kc.dim (inp pa.1.1)) ℂ}
  (Sq : ∀ t : Fin kt → Fin D,
    QSplitK Kc (inp := fun pa : Σ a : X × Y, E a.1 => inp pa.1.1) (out := fun pa => out pa.1.1) (ΨE t) C)

end Flags

section Links

variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  [NeZero Tb.letters]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin Tb.letters → ι}
  {D : ℕ} [NeZero D] (κ : L.K →+* ℂ) (e : Fin D ≃ Fin Dp)
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {Kc : KronCoords Tb.letters J₀} {C : QCoordsK Kc} (hμ : ∀ x, C.μx x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ sOf ρ x)) (Fin (C.dim₀ x)) ℂ)
  (tagTr : Fin D → Gt) (lineR : LineLetter N → Equiv.Perm J₀) {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) {kt : ℕ}
  {Ψk : (Fin kt → Fin D) → ∀ (a : RefAtom (withReaders Tb.signature)) (_ _ : J₀),
    Matrix (WordIdx Kc.dim ((withReaders Tb.signature).output a.1))
      (WordIdx Kc.dim ((withReaders Tb.signature).input a.1)) ℂ}
  (Sq : ∀ t : Fin kt → Fin D, QSplitK Kc (Ψk t) C)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (sOf ρ x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (sOf ρ x) → Fin k) (b : Fin (C.μx x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))

/-- **The blocks of the atoms of type Q** at a tuple of tags: the sums over the twist of the Kronecker products of the
tables of their matrix parts and bit parts. -/
def qBfQ (t : Fin kt → Fin D) (a : RefAtom (withReaders Tb.signature))
    (p : Path J₀ ((withReaders Tb.signature).input a.1)) (q : Path J₀ ((withReaders Tb.signature).output a.1)) :
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1))
      L.K :=
  ∑ τ, krW spS (qM₀TableK W₀ κ (Sq t) a p q τ) (qBitTableK κ (Sq t) a p q τ)

variable {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1)

end Links

section Witness

open SymPlGH.Geometry


variable {Gt : Type} [CommGroup Gt] [DecidableEq Gt] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  [NeZero Tb.letters]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gt J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin Tb.letters → ι}
  {D : ℕ} [NeZero D] (κ : L.K →+* ℂ) (e : Fin D ≃ Fin Dp)
  (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {Kc : KronCoords Tb.letters J₀} {C : QCoordsK Kc} (hμ : ∀ x, C.μx x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (C.μx x))
  (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ sOf ρ x)) (Fin (C.dim₀ x)) ℂ)
  (tagTr : Fin D → Gt) (lineR : LineLetter N → Equiv.Perm J₀) {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (sOf ρ x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (sOf ρ x) → Fin k) (b : Fin (C.μx x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  (hN : 0 < N) {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  {Ψk : ∀ (G : NonemptyConnectedPublicGraphInput),
    (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → ∀ (a : RefAtom (withReaders Tb.signature))
      (_ _ : J₀), Matrix (WordIdx Kc.dim ((withReaders Tb.signature).output a.1))
        (WordIdx Kc.dim ((withReaders Tb.signature).input a.1)) ℂ}
  (Sq : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D),
    QSplitK Kc (Ψk G t) C)

variable {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1)

end Witness

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinksQW
public import SymPlGH.Paper.Section17RowTestsClifford

/-!
# The row tests of the type Q records at the Q tables (Lemma 17.24)

The data of the cap rule of a type Q record at the Q tables, with the links of the prefix witness at every input, as
row tests (`cliffordRowTestsAt_QTW`): its witness is the witness of `qCapWitnessDataQTW`.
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

section PaddedCupsW

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  [NeZero Tb.letters] {D : ℕ} [NeZero D]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (hs : ∀ x, 0 < s x) {μ : Fin Tb.letters → ℕ} (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {Gs : Type} [_root_.Group Gs] [DecidableEq Gs] {k : ℕ} (crd : Gs × Fin k ↪ Fin sd)
  (spQ : ∀ x (_ _ : J₀), Gs → (Fin (s x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (s x) → Fin k) (b : Fin (μ x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  {K : Type} [Field K]
  (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
    WordIdx (strandDim (d := sd * 2) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → K)
  {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (σ : K →+* K)

end PaddedCupsW

section LabelDataV

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} (nb : Fin n → ℕ)
  {m R D nA nC nJ : ℕ} [NeZero R] [NeZero D] (codeLetter : Fin m → Fin 4 → Fin m)
  (L : PlanarCounting.Statement.ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (sc : Fin n → ℕ) (atomQ : A → List (RefEntryL m R nA nC × Bool)) {Oc : Type} (ocOf : A → Oc)
  (tabQ : Oc → QLocal) (offF : Oc → List (Option (Fin 2))) (pinF : Oc → Option (Fin 2)) (χF : Oc → List (ZMod 2))
  (ι : L.K)

variable {Ob : Type} (ob : BitEncoding Ob) {ocOf' : A → Ob}
  (offF' : Fin nJ × (List (Fin D) × List (Fin D)) → Ob → List (Option (Fin 2)))
  (pinF' : Fin nJ × (List (Fin D) × List (Fin D)) → Ob → Option (Fin 2)) (χF' : Ob → List (ZMod 2))
  (qBitL : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QSkel Ob) (L.K × List (Fin 4))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D)) (qSkelBits ob))
    (prodBitEncoding L.toValueCodecPresentation.bitEncoding qCodesBits))
  (tabQ' : Fin nJ → List (Fin D) × List (Fin D) → Ob → QLocal)

end LabelDataV

section PrintedV

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dB ((withReaders Tb.signature).output a.1)) (WordIdx dB ((withReaders Tb.signature).input a.1)) L.K)
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hMo : ∀ t, Mo t = padBlk emb (Bf t))
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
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
  (ιq : L.K) (hι : ιq ^ 2 = -1) (cfg : ConfigRule N W)

end PrintedV

section ReadsV

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dB ((withReaders Tb.signature).output a.1)) (WordIdx dB ((withReaders Tb.signature).input a.1)) L.K)
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hMo : ∀ t, Mo t = padBlk emb (Bf t))
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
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
  (ιq : L.K) (hι : ιq ^ 2 = -1) (σ : L.K →+* L.K)
  (blkQu : (Fin kt → Fin D) → (Fin kt → Fin D) →
    ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Path J₀ (qInpQ ρ o) →
      Path J₀ (qOutQ ρ o) → Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) L.K)
  (matQ : (Fin kt → Fin D) → (Fin kt → Fin D) → J₀ →
    ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) L.K)

end ReadsV

section LinksW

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

end LinksW

section WitnessW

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

include hinj hs hsdT hι hcollect hcode hgroups hspQ in
/-- **The row tests of a type Q record at the Q tables, from the data of the cap rule** (Lemma 17.19): `qCapWitnessDataQ`
with the links of the prefix witness of `qCapLinksQW` at every input, for the blocks of the atoms given by the tables of
their matrix and bit parts at every input. -/
def cliffordRowTestsAt_QTW {O : CodeOps F} (hO : OpsLiteral Cf O) (x₀ : J₀) (hL : LoopAverage Cf x₀)
    (hfin : (projectiveRay (L.toMatrixValuePresentation D).K ''
      (readingFamily Cf (L.toMatrixValuePresentation D) κ e x₀ O hO).functions (D * D)).Finite)
    (σ : L.K →+* L.K) (hσ : ∀ z, σ (σ z) = z) (hκσ : ∀ z, κ (σ z) = star (κ z))
    (w : ∀ (x : CompiledLetter N) (_ _ : J₀),
      WordIdx (strandDim (d := sd * 2) (sOf ρ)) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] → L.K)
    (hw : ∀ x l m y, σ (w x l m y) * w x l m y = 1) (εS : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2)
    (hwS : ∀ x (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x)))) (e : Fin (dQ (ρ.letter x))),
      grSuppOn (qCrd crd) (sOf ρ) spQ (ρ.letter x) m l (qBitEmbK hμ spS _ e) →
      (spS _ d).1 = relPartner ρ hsd crd x (spS _ e).1 ∧ (spS _ d).2.val = (spS _ e).2.val →
      w x l m (padWordEmb (qBitEmbK hμ spS) _ (d, e, ())) =
        if εS (ρ.letter x) m l (spS _ e).1 = 1 ∧ (spS _ e).2.val = 1 then -1 else 1)
    (hpos : ∀ x, 0 < sOf ρ x)
    (hspDual : ∀ x (m l : J₀) (h : G) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin (k * 2)), spQ (ρ.letter x) m l h ι' →
      spQ (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) hsd x))
    {Wf : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd * 2) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (hP : LetterProj Wf (grSuppOn (qCrd crd) (sOf ρ) spQ))
    (hrun : ∀ G, runLayers ρ.words [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap
      (Group.layers ρ.words)) = some [])
    (FA : ∀ G, AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
      (tagCount (compiledExprOf ρ hN collect (code G)))
      (fun t => padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) t)) Wf)
    (FB : ∀ G, AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sOf ρ) σ
      (qBentSet ρ (compiledGroupsOf hN ρ.words collect (code G))) (tagCount (compiledExprOf ρ hN collect (code G)))
      (fun t => sumMatL (padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) t))
        (fun x p q => pureCupMatLW ρ (sOf ρ) hsd spQ (qCrd crd) w x (p 0) (q 1))) Wf)
    (hsupp : ∀ G t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      qBfQ ρ κ spS W₀ (Sq G) t a p q = 0)
    (hBflag : ∀ G t k (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
        qBfQ ρ κ spS W₀ (Sq G) t (k, r) = qBfQ ρ κ spS W₀ (Sq G) t (k, r'))
    (hMo : ∀ G (z z' : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (a : RefAtomL (withReaders
      Tb.signature) (1 + 2 * N)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
        padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) z) (forgetL a) =
          padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) z') (forgetL a))
    (hguard : ∀ G, firstGuard (compiledGroupsOf hN ρ.words collect (code G)) <
      (compiledGroupsOf hN ρ.words collect (code G)).length)
    (record : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
      → L.K)
    (havg : ∀ G (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) =
        some ⟨[], eb⟩ → ∀ z,
        κ (record G z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) z))
            (decorate (compiledRefs ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (prefixExpr ρ eb) 0 0) (atLabel x, ()) (atLabel x, ())))
    (DtC : ∀ G, ∀ j (g : Group N W), (compiledGroupsOf hN ρ.words collect (code G))[j]? = some g → ∀ (l r : List
      (CompiledLetter N))
      (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter)),
      buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take j).flatMap (Group.layers ρ.words)) =
        some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ a b : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D,
      keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
        collect (code G)) j)) a =
        keyOf (groupKeyPos ρ (stdConfig ρ.words) g (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
          collect (code G)) j)) b →
      ∀ x : J₀, QLabelDataV nb codeLetter L par Tab tabQ s (fun o => qAtomQC qT (id o)) id
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn b)
        (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words
          collect (code G)) j).2.2.1).take
            g.posOf)
          (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect
            (code G)) j).2.2.1).drop g.posOf).take
            g.role.input.length)
          ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
          (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
            (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
              (prefixExpr ρ eb) 0 0)))
        (qMatU ρ roleOf tagTr lineR (qBfQ ρ κ spS W₀ (Sq G)) (hsupp G) σ
          (qRelCupS ρ hsd C.μx spS crd (K := L.K) εS) a b x))
    (DtT : ∀ G, ∀ j (w : List (CompiledLetter N)) (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (w.map ρ.letter)),
      buildLayers ρ [.even] (((compiledGroupsOf hN ρ.words collect (code G)).take (j + 1)).flatMap (Group.layers
        ρ.words)) = some ⟨w, eb⟩ →
      ∀ (a : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s (fun c => qAtomQC qT (qTestOc c))
        qTestOc (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn a)
        (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect
          (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ eb)
            0 0))
          (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code
            G)))
            (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ
              eb) 0 0)))
        (matR dQ σ (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a)
          (qBfQ ρ κ spS W₀ (Sq G) a) (hsupp G a) x)))
    (DtL : ∀ G, ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) = some
        ⟨[], eb⟩ →
      ∀ (a b : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s
        (fun c => qAtomQC qT (qCopyOc c)) qCopyOc
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn b))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn b))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn b)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn b)
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN
          ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ eb)
            0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN
            ρ.words collect (code G)))
            (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) (prefixExpr ρ
              eb) 0 0))))
        (matR dQ σ (fun c : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
          cond c.1 (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (qBfQ ρ κ spS W₀ (Sq G) b)
              (hsupp G b) x c.2)
            (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (qBfQ ρ κ spS W₀ (Sq G) a)
              (hsupp G a) x c.2))))
    (DtTL : ∀ G, ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) = some
        ⟨[], eb⟩ →
      ∀ (a : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀), QLabelDataV nb codeLetter L par
        Tab tabQ s
        (fun c => qAtomQC qT ((false, qLiftAtom c) : QCode _ Tb.letters _)) (fun c => (false, qLiftAtom c))
        (qTabQ (tagSteps tagTr) (codeTrOf lineR) qCellF x (List.ofFn a, List.ofFn a))
        (qOffAt offQ (eJ x) (List.ofFn a, List.ofFn a))
        (qPinAt pinQ (eJ x) (List.ofFn a, List.ofFn a)) (fun o => χK o.1 o.2.1) ιq (eJ x)
        (List.ofFn a, List.ofFn a)
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (compiledReaderRefsL ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
          (prefixExpr ρ eb) 0 0)
        (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (qBfQ ρ κ spS W₀ (Sq G) a)
          (hsupp G a) x))
    (hJ : Nonempty J₀) :
    CliffordRowTestsAt L D (readingFamily Cf (L.toMatrixValuePresentation D) κ e x₀ O hO) hfin where
  Tb := Tb
  N := N
  W := W
  ρ := ρ
  hN := hN
  M := M
  roleCode := roleCode
  collect := collect
  hcollect := hcollect
  code := code
  hcode := hcode
  groupsP := groupsP
  hgroups := hgroups
  sd := sd * 2
  Λ := J₀
  σ := σ
  m := m
  R := R
  nA := (withReaders Tb.signature).coupons + Tb.letters
  nC := 1 + 2 * N
  nJ := nJ
  codeLetter := codeLetter
  sdT := sdT
  par := par
  Tab := Tab
  Bq := QSkel (QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
  bq := qSkelBits (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
  tabP := tabQ
  qBitL := qBitQOf tagTr lineR eJ qCellF offQ pinQ χK ιq
  κ := κ
  F := fun G => qKerL (N := N) (sOf ρ) (fun t => padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) t))
  cmpT := fun G => qCmpTOf ρ s nb qT (compiledGroupsOf hN ρ.words collect (code G))
  testT := fun G => qTestTOf ρ s nb qT (compiledGroupsOf hN ρ.words collect (code G))
  cmp0 := fun _ => qTmpl ρ s nb qT []
  cmpLast := fun G => qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
    (compiledGroupsOf hN ρ.words collect (code G)).length))
  testLast := fun G => qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s (compiledGroupsOf hN ρ.words collect (code G))
    (compiledGroupsOf hN ρ.words collect (code G)).length))
  record := record
  stepsP := qStepsProgram ρ roleCode groupsP s nb qT
  hstepsP := qStepsProgram_run ρ hN roleCode collect code groupsP hgroups s nb qT
  hκσ := hκσ
  hσ := hσ
  hJ := hJ
  hF := fun G => readsRefs_qKerL (N := N) (sOf ρ) (fun t => padBlk (qBitEmbK hμ spS) (qBfQ ρ κ spS W₀ (Sq G) t))
    (hMo G)
  hguard := hguard
  hlinks := fun G => qCapLinksQBW (Bf := qBfQ ρ κ spS W₀ (Sq G)) (ρ := ρ) (roleOf := roleOf) (hinj := hinj) (Cf := Cf)
      (κ := κ) (e := e)
      (hsd := hsd) (crd := crd) (hμ := hμ) (spS := spS) (tagTr := tagTr) (lineR := lineR) (eJ := eJ)
      (spQ := spQ) (hspQ := hspQ) (codeLetter := codeLetter) (par := par) (Tab := Tab) (s := s)
      (nb := nb) (hs := hs) (hsdT := hsdT) (qT := qT) (tabQ := tabQ) (qCellF := qCellF) (offQ := offQ) (pinQ := pinQ)
      (χK := χK) (ιq := ιq) (hι := hι) hO x₀ hL σ hσ hpos w hw εS hwS hspDual hP _ (hrun G) (FA G) (FB G) (hsupp G)
      (hBflag G)
      (record G) (havg G) (DtC G) (DtT G) (DtL G) (DtTL G)


end WitnessW

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord

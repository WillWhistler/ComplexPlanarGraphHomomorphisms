module

public import SymPlGH.Paper.Section14PlusC1BankFm
public import SymPlGH.Paper.Section14PlusC1ArrMachine
public import SymPlGH.Paper.Section14PlusDiscC1CondReduced
public import SymPlGH.Paper.Section14PlusDiscC1PlusVal

/-!
# The shape of an entry of Rule 1 of `D⁺` and its tables (proof of Lemma 14.36)

The shape of an entry of Rule 1 is its arrangement code cut at bounded words, a member of the family of local matrices
for every local label, a right lift and a station (`C1Code`, a finite type). At a shape the symbolic pieces are those
of the key of Rule 1 at the local matrices of the members (`c1Tab`), and the code of the line computed by the chain
from the codes of the candidate keys, in the order hole by hole and station by station, is `c1Out`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite

/-! ## The codes of the shapes -/

section Code

variable (n N Dn r nb blocks : ℕ) (V : Type) [Fintype V] [DecidableEq V] (Ex : Type) [Fintype Ex] [DecidableEq Ex]

/-- **The shape of an entry of Rule 1**: the cut items of its arrangement with further finite data of its key, a member
of the family of local matrices for every local label, a right lift and a station. -/
abbrev C1Code : Type := (ArrBItems n N Dn × Ex) × (Fin r → Fin nb) × Equiv.Perm V × Fin blocks

variable {n N Dn r nb blocks V Ex}

/-- The arrangement code of cut items (the code of no items where the items are missing). -/
def c1ArrOf (i : ArrBItems n N Dn) : ArrCode n := ((i.map fun L => L.1.map Subtype.val).getD [], [[]])

end Code

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The right lifts. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The letters of the expansion. -/
local notation "𝐧" => (plusRD X R ex).letters
/-- The items of the reduced arrangements. -/
local notation "𝐈" => C1RItem (plusRD X R ex).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝) (Equiv.Perm 𝐕)
  (plusML X R ex).blocks
/-- The tails of the reduced arrangements. -/
local notation "𝐓𝐥" => C1RTail (plusRD X R ex).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)

variable {N Dn r nb : ℕ} {Ex : Type} [Fintype Ex] [DecidableEq Ex] (dir : Fin r → (plusML X R ex).PRow) (topC : Fin r → (plusTDatum X R ex).Perms)
  (brep : Fin nb → (plusML X R ex).LMat)
  (itemsF : ArrCode 𝐧 → Ex → Equiv.Perm 𝐕 → Fin r → List 𝐈) (tailF : ArrCode 𝐧 → Ex → Equiv.Perm 𝐕 → Fin r → 𝐓𝐥)

/-- The shapes of the entries of Rule 1 of `D⁺`. -/
abbrev PlusC1Code := C1Code 𝐧 N Dn r nb (plusML X R ex).blocks 𝐕 Ex

/-- **The symbolic pieces at a shape**: those of the key of Rule 1 at the arrangement code, the right lift and the
station of the shape, the local matrices of the members of the shape, the items and tails of the local labels, and the
reduced condition. -/
def c1Tab (s : PlusC1Code X R ex (N := N) (Dn := Dn) (r := r) (nb := nb) (Ex := Ex)) : List C1SymPiece :=
  c1KeySymM (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐡𝐫) (plusAct X R ex) dir topC s.2.2.1 s.2.2.2
    (c1ArrOf s.1.1).1 (c1ArrOf s.1.1).2 (itemsF (c1ArrOf s.1.1) s.1.2 s.2.2.1) (tailF (c1ArrOf s.1.1) s.1.2 s.2.2.1)
    (fun l _ => c1CondOfR (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (plusAct X R ex) s.2.2.1
      (itemsF (c1ArrOf s.1.1) s.1.2 s.2.2.1) (tailF (c1ArrOf s.1.1) s.1.2 s.2.2.1) l)
    (fun l => brep (s.2.1 l)) Fin.val

variable [NeZero r] (Hb : ℕ)

/-- **The code of the line at a shape**, a local label and the codes of the candidate keys (hole by hole, station by
station), `0` past `Hb` codes. -/
def c1Out (s : PlusC1Code X R ex (N := N) (Dn := Dn) (r := r) (nb := nb) (Ex := Ex)) (l : Fin r) (cs : List (Fin r)) : Fin r :=
  if cs.length ≤ Hb then
    c1ChainLineM (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐡𝐫) (plusAct X R ex) dir topC s.2.2.1 s.2.2.2
      (c1ArrOf s.1.1).1 (c1ArrOf s.1.1).2 (itemsF (c1ArrOf s.1.1) s.1.2 s.2.2.1) (tailF (c1ArrOf s.1.1) s.1.2 s.2.2.1)
      (fun l _ => c1CondOfR (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (plusAct X R ex) s.2.2.1
        (itemsF (c1ArrOf s.1.1) s.1.2 s.2.2.1) (tailF (c1ArrOf s.1.1) s.1.2 s.2.2.1) l)
      (fun l => brep (s.2.1 l)) l fun j b => cs.getD (j * (plusML X R ex).blocks + b) 0
  else 0

omit [Fintype Ex] [DecidableEq Ex] in
theorem c1Out_long (s : PlusC1Code X R ex (N := N) (Dn := Dn) (r := r) (nb := nb) (Ex := Ex)) (l : Fin r) (cs : List (Fin r))
    (h : Hb < cs.length) : c1Out X R ex dir topC brep itemsF tailF Hb s l cs = 0 := by
  simp [c1Out, show ¬ cs.length ≤ Hb by omega]

end SymPlGH.Paper.Section14Record

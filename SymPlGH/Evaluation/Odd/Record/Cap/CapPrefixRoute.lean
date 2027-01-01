module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixProgram
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReadingPrefix
public import SymPlGH.Evaluation.Odd.Record.ParityPairProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwistProgram
public import SymPlGH.Complexity.Structured.FramedListAppend

@[expose] public section

attribute [local simp] Function.swap

/-!
# The data of the prefix test at an atom, from a reading at the atom

See Section 15.

A lawful reading at an atom reads the prefix structure (`WholeLifts.prefixReading_of_atomReading`: the middle trace as
the graded middle partial trace, the states as even operators) and is faithful on the neutral states at the atom
(`WholeLifts.op_eq_zero_iff_of_atomReading`). With the reading of the data of the prefix test taken to be the
reading at the atom, the data of the prefix test at the atom are the tree and cap blocks with their printers, the zero
test of the tree state, and the facts about them read in that reading (`WholeLifts.atomPrefixData_route`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (IsFlatTreeState readAll)

local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "NB" => natBitEncoding

/-! ### One available support at every gap -/

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end VerificationData

namespace RecordDatum

namespace WholeLifts

section Reading

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {p : ℕ}
  {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {e : W.Atom}

/-- The zero state reads as the zero operator. -/
theorem AtomReading.op_zero (ρ : W.AtomReading ty sp par e) (U : List (Fin p)) : ρ.op U 0 = 0 := by
  have hc : cplx (0 : R.OMap [] (W.wword (U.map ty))) = 0 := Matrix.map_zero _ (map_zero _)
  have h : ρ.omega [] U (cplx (0 : R.OMap [] (W.wword (U.map ty)))) = 0 :=
    (congrArg (ρ.omega [] U) hc).trans (map_zero _)
  show opOf U (ρ.omega [] U (cplx (0 : R.OMap [] (W.wword (U.map ty))))) = 0
  rw [h]
  ext s s'
  simp [opOf]

/-- **A lawful reading at an atom is faithful on the neutral states at the atom.** -/
theorem op_eq_zero_iff_of_atomReading {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) (U : List (Fin p))
    (x : R.OMap [] (W.wword (U.map ty))) (hx : W.NeutralAt e (U := []) x) : ρ.op U x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact AtomReading.op_injective hρ U hx ⟨neutralMap_zero, ocut_zero _⟩ (h.trans (ρ.op_zero U).symm)
  · rintro rfl
    exact ρ.op_zero U

end Reading

section Prefix

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **A lawful reading at an atom reads the prefix structure** (Section 15): the middle trace as the graded
middle partial trace, and the states as even operators. -/
theorem prefixReading_of_atomReading (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading Ch.ty V.spin V.parity e}
    (hρ : ρ.Laws) : PrefixReading Ch e ρ.op :=
  ⟨fun Lw M Rw _ _ hy hx => AtomReading.op_midTraceP hW hρ Lw M Rw hy hx, fun U _ hx => AtomReading.op_even hρ U hx⟩

end Prefix

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters) (laws : R.Laws) (hWl : W.Laws)
  (P : Fin R.signature.coupons → Prop) {Wh : (R.adjoinWire W).WholeLifts (adjoinWire_laws laws hWl)}
  {V : VerShared (R.adjoinWire W) (adjoinWire_laws laws hWl)}
  {rd : (R.adjoinWire W).PieceReaders V.base} {Ch : Wh.LocalCharts rd}

omit W laws hWl P in
/-- An indexed map of the first components is the indexed map of the pairs through the first
    component. -/
theorem mapIdx_map_fst {α β γ : Type} (l : List (α × β)) (f : ℕ → α → γ) :
    (l.map Prod.fst).mapIdx f = l.mapIdx fun i x => f i x.1 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- **The data of the prefix test at an atom from a reading at the atom** (Section 15): at an atom
`e`, with the reading of the data the lawful reading `ρ` at `e`: the tree and cap blocks with their printers, the zero
test of the tree state, the reading of a tree nonzero at `e` as the product of its marginals, the local tests and the
data of the caps, and the inputs of the zero test of the pair cut after the caps at a member with a diagram system,
all read in `ρ`. -/
def atomPrefixData_route (hW : Wh.Laws) {d : ℕ} (code : R.Perms ↪ Fin d)
    (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d)
    (pa : (b : Fin (R.letters + 2)) → Option (Fin ((R.adjoinWire W).readerCount b)) → Fin V.pieces) (e : Wh.Atom)
    (ρ : Wh.AtomReading Ch.ty V.spin V.parity e) (hρ : ρ.Laws)
    (treeB : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w),
      Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (readAll t) → List (Fin V.blockCount × List ℕ))
    (capB : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []),
      Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c) → ℕ → Fin V.blockCount)
    (trProgram cpP : Program (List ExprToken × List (Fin d)) (List (Fin V.blockCount × List ℕ))
      (prodBitEncoding TKL (listBitEncoding (finBitEncoding d))) (listBitEncoding (blockBits V.blockCount)))
    (htrP : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
        trProgram.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ) = treeB t ℓ.2.1)
    (hcpP : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
        cpP.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ) =
          (capVertices c ℓ.2.2 (List.range w.length)).mapIdx fun i y => (capB t c ℓ i, y.positions))
    (tzP : Program (List ExprToken × List (Fin d)) Bool (prodBitEncoding TKL (listBitEncoding (finBitEncoding d)))
      boolBitEncoding)
    (htzP : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
        (R.adjoinWire W).topLabel _ ℓ = 1 → (R.adjoinWire W).topLabel c ℓ.2.2 = 1 →
        (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
        (tzP.run ((Expr.comp (readAll t) c).tokens, Expr.encode code hr _ ℓ) = true ↔
          ∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
            ((R.adjoinWire W).cutStart e.1 s) 1))
    (h17 : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
        (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
        (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
          ((R.adjoinWire W).cutStart e.1 s) 1) →
        ∃ (hU₀ : (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1).map
            V.base = w)
          (x₀ : (R.adjoinWire W).OMap [] (Wh.wword ((treeSel (R.adjoinWire W).slotAct
            ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1).map Ch.ty))) (c₀ : L.K),
          Wh.NeutralAt e (U := []) x₀ ∧ (∃ r : ℝ, 0 < r ∧ L.complexEmbedding c₀ = r) ∧
          ocut (R.adjoinWire W) e.1 (ocast (R.adjoinWire W) hU₀.symm hU₀.symm
              (ocomp (adjoinWire_laws laws hWl) (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hWl)
                (readAll t) ℓ.2.1) (oadj (adjoinWire_laws laws hWl) (Record.termOf (R.adjoinWire W)
                  (adjoinWire_laws laws hWl) (readAll t) ℓ.2.1)))) =
            c₀ • ocut (R.adjoinWire W) e.1 (Wh.act Ch (treeSel (R.adjoinWire W).slotAct
              ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) x₀) ∧
          ρ.op (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) x₀ =
            Matrix.vecMulVec
              (V.blockVec (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t)
                ℓ.2.1) (productValueC V.blockCoeff (treeB t ℓ.2.1)) [] (List.range w.length)
                (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1))
              (Star.star (V.blockVec (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa)
                  (readAll t) ℓ.2.1)
                (productValueC V.blockCoeff (treeB t ℓ.2.1)) [] (List.range w.length)
                (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1))))
    (hliveOf : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
        (R.adjoinWire W).topLabel _ ℓ = 1 → (R.adjoinWire W).lastLab (Expr.comp (readAll t) c) ℓ (n + 1) = 1 →
        (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
          ((R.adjoinWire W).cutStart e.1 s) 1) →
        (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
          ((R.adjoinWire W).cutStart e.1 s) (n + 1)) →
        CapLiveAt rd e c ℓ.2.2
          (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) n)
    (hchainOf : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
        (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
          ((R.adjoinWire W).cutStart e.1 s) 1) →
        CapLiveAt rd e c ℓ.2.2
          (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) n →
        CapChainAt Ch e ρ.op (capB t c ℓ) c ℓ.2.2
          (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) n)
    (act : PhaseAction V) (mem : PhaseComp act) (dsys : mem.DiagramSystem)
    (A : Fin V.blockCount → Prop) (hA : ∀ k, A k → mem.DiagramBlock dsys k)
    (hvalid : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c),
        (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
        (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
          ((R.adjoinWire W).cutStart e.1 s) 1) →
        ∀ {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K),
          Overlap.OverlapValid (V.blockSpinors coeff)
            (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1,
              (treeB t ℓ.2.1, (capVertices c ℓ.2.2 (List.range w.length)).mapIdx
                fun i y => (capB t c ℓ i, y.positions))))
    (hliveWord : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
        (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
        (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
          ((R.adjoinWire W).cutStart e.1 s) 1) →
        (R.adjoinWire W).LayersOne c ℓ.2.2 n →
        CapLiveAt rd e c ℓ.2.2
          (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) n →
        mem.LiveWord (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1))
    (hblocksA : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c)) (n : ℕ),
        (R.adjoinWire W).topLabel (readAll t) ℓ.2.1 = 1 →
        (∃ s, (R.adjoinWire W).spineNZ (adjoinWire_laws laws hWl) (Expr.comp (readAll t) c) ℓ
          ((R.adjoinWire W).cutStart e.1 s) 1) →
        (R.adjoinWire W).LayersOne c ℓ.2.2 n →
        CapLiveAt rd e c ℓ.2.2
          (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1) n →
        ∀ b ∈ treeB t ℓ.2.1 ++ ((capVertices c ℓ.2.2 (List.range w.length)).take n).mapIdx
          (fun i y => (capB t c ℓ i, y.positions)), A b.1)
    {z : (R.adjoinWire W).Reg → L.K} (hzC : (R.adjoinWire W).IsCentral z) (hzs : (R.adjoinWire W).star z = z)
    (hzz : (R.adjoinWire W).prod z z = z) (hez : (R.adjoinWire W).prod e.1 z = e.1)
    (hfix : ∀ {w : List (Fin (R.letters + 2))} (t : Expr (R.adjoinWire W).signature [] w)
      (c : Expr (R.adjoinWire W).signature w []), WembDom W laws P t c →
      ∀ (ℓ : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (readAll t) c))
        (hU : (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1).map
          V.base = w),
        ocomp (adjoinWire_laws laws hWl) (readerWord (adjoinWire_laws laws hWl) rd
            (treeSel (R.adjoinWire W).slotAct ((R.adjoinWire W).pieceOfTable pa) (readAll t) ℓ.2.1))
          (ocast (R.adjoinWire W) rfl hU.symm (ocut (R.adjoinWire W) z
            (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hWl) (readAll t) ℓ.2.1))) =
        ocast (R.adjoinWire W) rfl hU.symm (ocut (R.adjoinWire W) z
          (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hWl) (readAll t) ℓ.2.1))) :
    AtomPrefixData W laws hWl P Ch code hr pa e z where
  op := ρ.op
  hop := prefixReading_of_atomReading hW hρ
  hfaith := fun U x hx => op_eq_zero_iff_of_atomReading hρ U x hx
  treeB := treeB
  capB := capB
  trProgram := trProgram
  cpP := cpP
  htrP := htrP
  hcpP := hcpP
  tzP := tzP
  htzP := htzP
  h17 := h17
  hliveOf := hliveOf
  hchainOf := hchainOf
  act := act
  mem := mem
  dsys := dsys
  A := A
  hA := hA
  hvalid := hvalid
  hliveWord := hliveWord
  hblocksA := hblocksA
  hzC := hzC
  hzs := hzs
  hzz := hzz
  hez := hez
  hfix := hfix

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

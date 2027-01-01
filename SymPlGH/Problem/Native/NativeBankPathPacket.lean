module

public import SymPlGH.Problem.Native.NativeSelectedBankPacket
public import SymPlGH.Problem.Native.NativeIdentityBankLabel
public import SymPlGH.Problem.NativeSource.NativeSourcePathIdentity

/-!
# A bank current on a source path between two sources

Section 14. A selected current of a bank
carries the own passage of its shore and the opposite passage read between two original source
crossings `a` and `b`; the two passages satisfy the source cube `s_a → s_b`. For the identity
current these are the pads `N_t[a → b]` of the encoding of Lemma 14.20; the bank `Bank_L` gives the
pads on the shore L.

* `SelectedBankPathPacket`: the two passages on the selected chart with the cube `s_a → s_b`.
* `exists_selectedBankPathPacket`.
* `SelectedBankPathPacket.onLeft`: a current of `Bank_L` as a marked source packet on the path `a → b`.
* `leftIdentitySourcePath`: the identity current of `Bank_L` on the path `a → b`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)
  (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)

local notation "host" => neutralChannelWord side
local notation "Atom" => Fin C.split.blockCount
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "cross[" p "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix p)
local notation "bank[" x
    "]" => C.carriedAtomProbeChart (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected x)) D.root
local notation "own[" x "]" => checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) bank[x]
local notation "other[" x "," s "," t "]" => restrictProbePassage bank[x] (mixedProbePassage cross[s] cross[t])

/-- **A current of the bank on a source path** (for Lemma 14.20): the own passage and the opposite
passage between the sources `a` and `b`, on the selected chart, with the source cube `s_a → s_b`. -/
structure SelectedBankPathPacket (x : D.Label) (a b : Source) where
  own : NativePacketPassage (D.labelPacketCut x) side colour
  opposite : NativePacketPassage (D.labelPacketCut x) oppositeSide oppositeColour
  ownRead : own.operator = own[x]
  oppositeRead : opposite.operator = other[x,a,b]
  cube : NativeSourceCube cross[a] cross[b] own.operator opposite.operator

private theorem append_zero' (m n : ℕ) :
    Fin.append (0 : Fin m → R.PortCurrent) (0 : Fin n → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private def passageOfReverse {s : Bool} {c : I ↪ Fin l ⊕ Fin r}
    (control : CheckerboardEncoderControl R s c embed) (x : D.Label)
    (op : Matrix (Atom × I) (I × Atom) ℂ) (blocks : CheckerboardBlockProjections op)
    (G : MarkedRectangularOperator R (Fin.append host (fun _ : Fin 1 => s))
      (Fin.append (fun _ : Fin 1 => s) host) 0 0) (scale : P.field.Kˣ)
    (read : let H := physicalPinChart (singleHostNumbering c)
      let J := C.physicalCarriedAtomChart x.selected.representative D.root
      G.table.map embed = embed (scale : P.field.K) • (orderedProductChart H J * opᴴ * (orderedProductChart J H)ᴴ)) :
    NativePacketPassage (D.labelPacketCut x) s c := by
  let turned := G.castWordsAndCurrents rfl rfl (append_zero' (R := R) 2 1).symm (append_zero' (R := R) 1 2).symm
  exact NativePacketPassage.ofReverse control (D.labelPacketCut x) op blocks turned scale (by
    rw [show turned.table = G.table from table_castWordsAndCurrents _ _ _ _ _, D.labelPacketCut_chart]
    exact read)

include probe in
/-- **The two passages of a selected current between two sources** (for Lemma 14.20): the own passage of the
bank and the opposite passage read between the crossings at `a` and `b`, with their cube. -/
theorem exists_selectedBankPathPacket (x : D.Label) (a b : Source) :
    Nonempty (D.SelectedBankPathPacket x a b) := by
  let M := x.selected
  have line : C.split.codeAtom D.root *ᵥ (1 : I → ℂ) = 1 := (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨p,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost D.root line M
  have blockOwn := (C.carriedAtomProbeChart_ownPassage_of_components D.root D.finiteSite
    M.representative M.iso p atoms D.classes D.size D.sizeLive D.sizes D.average
    M.componentPermutation M.components).2.2.2
  obtain ⟨G,g,readG⟩ := C.exists_markedBankOwnPassage D.control M
  obtain ⟨old,oldChart,old_read,cube,blockOpposite⟩ := C.exists_bankCurrent_asOldPassage_withBlocks
    D.control probe.complete D.finiteHost D.finiteSite D.size D.sizeLive D.sizes D.average
    M p atoms a b probe.wire probe.wireScale probe.table_map_wireProjection
  let A := D.passageOfReverse D.control x own[x] blockOwn G g readG
  have marked := old.passageRead
  rw [oldChart,old_read] at marked
  let B := D.passageOfReverse probe x other[x,a,b] blockOpposite old.placed old.passageScale marked
  have mirrorsA : cross[a.mirrorSource D.control] = cross[a]ᴴ := checkerboardSourceCrossing_conjTranspose a.matrix
  have mirrorsB : cross[b.mirrorSource D.control] = cross[b]ᴴ := checkerboardSourceCrossing_conjTranspose b.matrix
  change NativeSourceCube cross[a.mirrorSource D.control] cross[b.mirrorSource D.control]
    old.passageᴴ own[x] at cube
  rw [old_read,Matrix.conjTranspose_conjTranspose,mirrorsA,mirrorsB] at cube
  have unitaryA := checkerboardSourceCrossing_unitary a.hadamard
  have unitaryB := checkerboardSourceCrossing_unitary b.hadamard
  have backward := cube.adjoint_sources (by rw [Matrix.conjTranspose_conjTranspose]; exact unitaryA.1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact unitaryB.2)
  refine ⟨⟨A,B,rfl,rfl,?_⟩⟩
  change NativeSourceCube cross[a] cross[b] own[x] other[x,a,b]
  simpa only [Matrix.conjTranspose_conjTranspose] using backward

/-- Choose the two passages of a selected current between two sources. -/
def selectedBankPathPacket (x : D.Label) (a b : Source) : D.SelectedBankPathPacket x a b :=
  Classical.choice (D.exists_selectedBankPathPacket probe x a b)

local notation "E[" root "]" => (Matrix.of fun a (_ : Unit) => (Pi.single root 1 : Atom → ℂ) a)

include probe in
/-- **The vacuum of the identity current is transparent between two sources** (Section 14): the opposite
passage of the identity current, read between the crossings at `a` and `b`, fixes its root vacuum
at equal colours and kills it otherwise. -/
theorem identityPath_vacuum_transparent (a b : Source) (j i : I) :
    passageBlock other[D.identityBankLabel,a,b] j i * E[D.root] = if j = i then E[D.root] else 0 := by
  let T := other[D.identityBankLabel,a,b]
  let M := D.identityBankLabel.selected
  let J := C.carriedAtomProbeChart M.representative D.root
  let F := leftKrausFactor M.representative (C.codeAtomMatrix.submatrix Prod.swap id)
  obtain ⟨lift,blocks,_⟩ := C.checkerboard_mixed_source_restriction D.control a.hadamard b.hadamard
    D.finiteHost F Nat.one_pos M.channel (C.carriedCurrent_absorption M.representative)
    J (C.carriedAtomProbeChart_isometry _ M.iso M.coiso _) (C.carriedCurrent_fullRank D.root _ M.iso M.coiso).2
    a.placed b.placed probe.wire M.projector a.scale b.scale probe.wireScale M.projectorScale
    a.read b.read probe.table_map_wireProjection M.projectorRead
  have anchor (j i : I) := checkerboardCodeAnchor_mixedPassage a.hadamard b.hadamard J T
    (fun z y => (lift z y).symm) j i
  let A := checkerboardCodeAnchor J
  let c := (C.codeAtomLength D.root)⁻¹
  have live : c ≠ 0 := inv_ne_zero (C.atomChartLength_live D.root)
  have entry (k : Atom) : A () k = if k = D.root then c else 0 := by
    have qLive : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [A, J, checkerboardCodeAnchor, checkerboardHostCounit, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, one_mul,
      C.carriedCurrent_rowSum D.root M.representative M.unit D.line]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ qLive, one_mul]
  have marked (j i : I) : T (D.root,j) (i,D.root) = if j = i then 1 else 0 := by
    have h := congrArg (fun H : Matrix Unit Atom ℂ => H () D.root) (anchor j i)
    change (A * passageBlock T j i) () D.root = ((if j = i then A else 0) : Matrix Unit Atom ℂ) () D.root at h
    rw [Matrix.mul_apply, Finset.sum_eq_single D.root] at h
    · apply mul_left_cancel₀ live
      simpa only [entry, ite_true, Matrix.ite_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero,
        passageBlock, Matrix.submatrix_apply] using h
    · intro k _ away
      simp [entry, away]
    · simp
  have forward := currentTransport_vacuum T D.root D.root blocks.unitary.1 marked
  ext k ⟨⟩
  have h := congrArg (fun M : Matrix (Atom × I) I ℂ => M (k,j) i) forward
  have sourceEntry (x : I × Atom) :
      cornerRegisterEmbedding (F := ℂ) (sourceVacuum (X := I) D.root) x i =
        if x = (i,D.root) then 1 else 0 := rfl
  have targetEntry : cornerRegisterEmbedding (F := ℂ) (targetVacuum (X := I) D.root) (k,j) i =
      if k = D.root ∧ j = i then 1 else 0 := by
    change (if (k,j) = (D.root,i) then (1 : ℂ) else 0) = _
    simp only [Prod.mk.injEq]
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, D.root)] at h
  · rw [sourceEntry, ite_eq_left rfl, mul_one, targetEntry] at h
    rw [Matrix.mul_apply, Finset.sum_eq_single D.root]
    · rw [show E[D.root] D.root () = 1 from Pi.single_eq_same _ _, mul_one]
      change T (k,j) (i,D.root) = _
      rw [h]
      by_cases same : j = i <;> simp [same, Pi.single_apply]
    · intro j _ away
      simp [Pi.single_eq_of_ne away]
    · simp
  · intro k _ away
    rw [sourceEntry, ite_eq_right away, mul_zero]
  · simp

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.TwoSorted.NativeBankShoreData.SelectedBankPathPacket

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {L : NativeUniformCodeModel R false lc embed} {DL : NativeBankShoreData L}
  {source : U → PlacedCheckerboardSource R false true lc rc embed}

/-- **A current of `Bank_L` on the source path `a → b`** (Lemma 14.20): the own passage is that of `A_L`,
the opposite passage that of `A_R` between the global crossings at `a` and `b`. -/
def onLeft {x : DL.Label} {a b : U} (A : DL.SelectedBankPathPacket x (source a) (source b)) :
    NativeMarkedSourcePacket source a b (neutralChannelWord false) 0 (Fin L.split.blockCount) where
  cut := DL.labelPacketCut x
  left := A.own
  right := A.opposite
  cube := A.cube

end SymPlGH.TwoSorted.NativeBankShoreData.SelectedBankPathPacket

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {L : NativeUniformCodeModel R false lc embed} (DL : NativeBankShoreData L)
  (rightControl : CheckerboardEncoderControl R true rc embed)

/-- **The pad `N_L[a → b]`** (for Lemma 14.20): the identity current of `Bank_L` on the source path
`a → b`, a marked source packet of the global sources. -/
def leftIdentitySourcePath (source : U → PlacedCheckerboardSource R false true lc rc embed) (a b : U) :
    NativeMarkedSourcePacket source a b (neutralChannelWord false) 0 (Fin L.split.blockCount) :=
  (DL.selectedBankPathPacket rightControl DL.identityBankLabel (source a) (source b)).onLeft

end SymPlGH.TwoSorted.NativeBankShoreData

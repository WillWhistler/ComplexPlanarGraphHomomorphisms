module

public import SymPlGH.Even.Direct.RowDatum
public import SymPlGH.Even.Direct.RowStringRead
public import SymPlGH.Even.Direct.VertexState

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vertex state of a row vertex as a paid state

Lemma 14.21 (`beta_v = a_(r,0)^* f = (I ⊗ k_f)(coev ⊗ f)`), Lemmas 14.13 and 14.21. At a row vertex
of grade `g` the decoder
reads its input word `Z_in`: `g` letters `W` of power one from the source one and the field current at the reached
source. The stored row string of degree `g` is read into `Z_in` by a paid map `φ`: its pads are capped by their vacua,
its letters `W` are carried to the letters of the decoder (all carries of power one share one cut), and its closing pad
is capped and replaced by the field state on the current. The vertex state is the bend of `φ`: the genuine cup of the
cut of `Z_in`, its dual leg read through the dual of `φ`, an actual state on the word `E_g^v Z_in`, `E_g` the stored
string. Read through the decoder, it is the field value times the string read: the costates of the pad vacua and, at
each letter, the row of the colour of the reading `Λ`.

* `EvenTableLetters.rowStateMap`, `rowStateMap_read`: the read of the stored string.
* `EvenTableLetters.rowVertexPacket`, `rowVertexState`, `rowVertex_decoderSum`: the vertex state and its value.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false



namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

/-- **The letter `W` of the stored string carried to a letter of the decoder** (Lemma 14.13): every carry of power
one has
the cut of the power one, so the stored letter and the letter of the decoder from the source `s` share their cut. -/
def rowLetterTransport (s : NativeSourceUnit period phasePeriod) :
    (C.packetAt DL.control (rowLetter C divides twoPower)).val.cut.PaidMap
      (C.packetAt DL.control (carryFrom divides twoPower s 1)).val.cut (1 : Matrix Fine Fine ℂ) :=
  NativePacketCut.PaidMap.ofCutEq ((C.packetAt DL.control (rowLetter C divides twoPower)).property.trans
    (C.packetAt DL.control (carryFrom divides twoPower s 1)).property.symm)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The read of the stored row string into the input word of the decoder** (Lemmas 14.13 and 14.21): from the
source `s`, the pads of the stored string of degree `g` are capped by their vacua, its letters `W` are carried to the
letters of the decoder, and its closing pad is capped and replaced by the field state `F` on the field current at the
reached source. The paid map comes with its matrix. -/
def rowStateMap (y : DR.Label) {fv : Fin T.split.blockCount → ℂ} :
    (g : ℕ) → (s : NativeSourceUnit period phasePeriod) →
    (NativePacketCut.empty D.residuePalette embed).PaidMap
        (E.rowFieldLetter y (rowFinalUnit divides twoPower g s)).packet.cut (Matrix.of fun z (_ : Unit) => fv z) →
      Σ f : Matrix (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).Index
          (E.rowStringChain divides twoPower g).Index ℂ,
        (E.rowStringChain divides twoPower g).packet.cut.PaidMap
          (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g s).packet.cut f
  | 0, _, field => ⟨_, (padLastR D DL DR C (rowLetter C divides twoPower)).capPaid.series field⟩
  | g + 1, s, field =>
      let rest := rowStateMap y g (carryFrom divides twoPower s 1).finish field
      let F := (padFirstR D DL DR C (rowLetter C divides twoPower)).capPaid.tensor
        ((rowLetterTransport divides twoPower s).tensor rest.2)
      ⟨_, (NativeBodyPort.Reindex.leftUnit (NativeBodyPort.ofPacket (I := Fin q)
        (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (g + 1) s).packet)).chart.output F⟩

/-- The matrix of the read of the stored string of degree `g + 1`: the costate of the first pad, the identity of the
carried letter, and the read of the rest of the string. -/
theorem rowStateMap_succ_apply (y : DR.Label) {fv : Fin T.split.blockCount → ℂ} (g : ℕ)
    (s : NativeSourceUnit period phasePeriod)
    (field : (NativePacketCut.empty D.residuePalette embed).PaidMap
      (E.rowFieldLetter y (rowFinalUnit divides twoPower (g + 1) s)).packet.cut (Matrix.of fun z (_ : Unit) => fv z))
    (w : (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (g + 1) s).Index)
    (a : (E.rowStringChain divides twoPower (g + 1)).Index) :
    (E.rowStateMap divides twoPower y (g + 1) s field).1 w a =
      star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a.1 ()) *
        ((1 : Matrix Fine Fine ℂ) w.1 a.2.1 *
          (E.rowStateMap divides twoPower y g (carryFrom divides twoPower s 1).finish field).1 w.2 a.2.2) := by
  change ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuumᴴ ⊗ₖ ((1 : Matrix Fine Fine ℂ) ⊗ₖ
    (E.rowStateMap divides twoPower y g (carryFrom divides twoPower s 1).finish field).1)) ((), w) a = _
  simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]

/-- **The read of the stored string through the decoder** (Section 14): the decoder rows at the colour `x` applied to
the read `φ` of the stored string are the value `κ(x) · F` of the field reading on the field state times the string
read. -/
theorem rowStateMap_read (y : DR.Label) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    {fv : Fin T.split.blockCount → ℂ} (x : Fin q) :
    ∀ (g : ℕ) (s : NativeSourceUnit period phasePeriod)
      (field : (NativePacketCut.empty D.residuePalette embed).PaidMap
        (E.rowFieldLetter y (rowFinalUnit divides twoPower g s)).packet.cut (Matrix.of fun z (_ : Unit) => fv z)),
      E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) g s x ᵥ*
          (E.rowStateMap divides twoPower y g s field).1 =
        (κ x ⬝ᵥ fv) • E.rowStringRead divides twoPower x g
  | 0, s, field => by
      funext a
      change ∑ z, κ x z * ((Matrix.of fun z (_ : Unit) => fv z) *
        (padLastR D DL DR C (rowLetter C divides twoPower)).vacuumᴴ) z a = _
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_unique, Pi.smul_apply,
        smul_eq_mul, dotProduct, rowStringRead, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
  | g + 1, s, field => by
      funext a
      have ih := congrFun (rowStateMap_read y κ x g (carryFrom divides twoPower s 1).finish field) a.2.2
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at ih ⊢
      change ∑ w : Fine × (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
          (carryFrom divides twoPower s 1).finish).Index,
          E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) (g + 1) s x w *
            (E.rowStateMap divides twoPower y (g + 1) s field).1 w a = _
      rw [Fintype.sum_prod_type]
      simp only [E.rowStateMap_succ_apply divides twoPower y g s field]
      change ∑ d, ∑ z, rowReading C x d * E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y)
        (fun _ => κ) g (carryFrom divides twoPower s 1).finish x z *
          (star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a.1 ()) *
            ((1 : Matrix Fine Fine ℂ) d a.2.1 *
              (E.rowStateMap divides twoPower y g (carryFrom divides twoPower s 1).finish field).1 z a.2.2)) =
        (κ x ⬝ᵥ fv) * (star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a.1 ()) *
          (rowReading C x a.2.1 * E.rowStringRead divides twoPower x g a.2.2))
      have collapse : ∀ d : Fine, ∑ z, rowReading C x d * E.rowDecoderRows divides twoPower (E.rowFieldIndex y)
          (E.rowFieldChain y) (fun _ => κ) g (carryFrom divides twoPower s 1).finish x z *
            (star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a.1 ()) *
              ((1 : Matrix Fine Fine ℂ) d a.2.1 *
                (E.rowStateMap divides twoPower y g (carryFrom divides twoPower s 1).finish field).1 z a.2.2)) =
          (1 : Matrix Fine Fine ℂ) d a.2.1 * (rowReading C x d *
            star ((padFirstR D DL DR C (rowLetter C divides twoPower)).vacuum a.1 ()) *
              ∑ z, E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) g
                (carryFrom divides twoPower s 1).finish x z *
                (E.rowStateMap divides twoPower y g (carryFrom divides twoPower s 1).finish field).1 z a.2.2) := by
        intro d
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
      rw [Finset.sum_congr rfl fun d _ => collapse d, ih]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [dotProduct]
      ring

/-- **The word packet of the row vertex state** (Lemma 14.20): the dual of the stored row string of degree `g`, followed
by the input word of the decoder from the source one. -/
def rowVertexPacket (y : DR.Label) (g : ℕ) :=
  E.appendChain (WordChain.dual (E.rowStringWord_old divides twoPower g) (E.rowStringChain divides twoPower g))
    (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g (nativeSourceOne C.large))

/-- **The row vertex state** (Section 14): the genuine cup of the cut of the input word of the
decoder, its dual leg read through the dual of the read `φ` of the stored string, an actual state on the cut of the word
of the row vertex state with the vector `φ(z, a)`. -/
def rowVertexState (y : DR.Label) (g : ℕ) {fv : Fin T.split.blockCount → ℂ}
    (field : (NativePacketCut.empty D.residuePalette embed).PaidMap
      (E.rowFieldLetter y (rowFinalUnit divides twoPower g (nativeSourceOne C.large))).packet.cut
      (Matrix.of fun z (_ : Unit) => fv z)) :
    (NativePacketCut.empty D.residuePalette embed).PaidMap (E.rowVertexPacket divides twoPower y g).packet.cut
      (Matrix.of fun w (_ : Unit) =>
        (E.rowStateMap divides twoPower y g (nativeSourceOne C.large) field).1 w.2 w.1) := by
  let φ := E.rowStateMap divides twoPower y g (nativeSourceOne C.large) field
  let Z := (E.rowDecoderChain divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) g
    (nativeSourceOne C.large)).packet.cut
  refine ((Z.oppositeGenuineCup DL.control).series
    (φ.2.dualTranspose.tensor (NativePacketCut.PaidMap.identity Z))).castMatrix ?_
  ext ⟨a, z⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    pairingRow, Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply]
  rw [Finset.sum_eq_single z]
  · simp [φ]
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

/-- **The row vertex state read through the decoder** (Section 14): summed against the decoder entry over
the assignments of `Z_in`, the compressed row vertex state at the assignment `t` of the dual of the stored string and
the
colour `x` is its payment times the value `κ(x) · F` of the field reading on the field state times the string read in
the conjugate coordinates of the string. -/
theorem rowVertex_decoderSum (y : DR.Label) (g : ℕ) (κ : Matrix (Fin q) (Fin T.split.blockCount) ℂ)
    (ρ : Fin q → (Fin 2 → Fin q ⊕ Fin q) → D.presentation.field.K)
    (hρ : ∀ u x z, embed (ρ x z) = (κ * (E.rowFieldLetter y u).packet.cut.chartᴴ) x z)
    {fv : Fin T.split.blockCount → ℂ}
    (field : (NativePacketCut.empty D.residuePalette embed).PaidMap
      (E.rowFieldLetter y (rowFinalUnit divides twoPower g (nativeSourceOne C.large))).packet.cut
      (Matrix.of fun z (_ : Unit) => fv z))
    (tS : WordAssign E.dim (WordNode.dualWord (rowStringWord D DL DR C divides twoPower g))) (x : Fin q) :
    ∑ tZ : WordAssign E.dim (rowDecoderWord D DL DR divides twoPower (E.rowFieldIndex y) g (nativeSourceOne C.large)),
      E.K.complexEmbedding ((E.rowVertexPacket divides twoPower y g).stateEntry
          (E.rowVertexState divides twoPower y g field)
          (WordAssign.toList _ ((assignAppend _ _).symm (tS, tZ)))) *
        E.K.complexEmbedding ((E.rowDatum divides twoPower y g κ ρ hρ).entry
          ((WordAssign.toList _ tZ).reverse ++ [x.val])) =
      (NativePacketCut.empty D.residuePalette embed).multiplier (E.rowVertexPacket divides twoPower y g).packet.cut
          (E.rowVertexState divides twoPower y g field).scale *
        (κ x ⬝ᵥ fv) *
        ∑ a, star ((E.rowStringChain divides twoPower g).coord (WordAssign.dualEquiv _ tS) a) *
          E.rowStringRead divides twoPower x g a := by
  let dd := E.rowDatum divides twoPower y g κ ρ hρ
  let st := E.rowVertexState divides twoPower y g field
  let mult := (NativePacketCut.empty D.residuePalette embed).multiplier
    (E.rowVertexPacket divides twoPower y g).packet.cut st.scale
  let φ := (E.rowStateMap divides twoPower y g (nativeSourceOne C.large) field).1
  let strC := (E.rowStringChain divides twoPower g).coord
  have hA : ∀ tZ, E.K.complexEmbedding ((E.rowVertexPacket divides twoPower y g).stateEntry st
      (WordAssign.toList _ ((assignAppend _ _).symm (tS, tZ)))) =
      mult * ∑ a, star (strC (WordAssign.dualEquiv _ tS) a) * (dd.packet.coord *ᵥ fun z => φ z a) tZ := by
    intro tZ
    refine (WordChain.stateEntry_read (E.rowVertexPacket divides twoPower y g) st
      ((assignAppend _ _).symm (tS, tZ))).trans ?_
    congr 1
    change ∑ w : (E.rowStringChain divides twoPower g).Index × dd.packet.Index,
      ((WordChain.dual (E.rowStringWord_old divides twoPower g) (E.rowStringChain divides twoPower g)).coord ⊗ₖ
        dd.packet.coord) ((assignAppend _ _) ((assignAppend _ _).symm (tS, tZ))) w * φ w.2 w.1 = _
    simp only [Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, WordChain.dual_coord, Fintype.sum_prod_type,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  have hB : ∀ tZ, E.K.complexEmbedding (dd.entry ((WordAssign.toList _ tZ).reverse ++ [x.val])) =
      (dd.decoder x ᵥ* dd.packet.coordᴴ) tZ := fun tZ => dd.read tZ x
  refine (Finset.sum_congr rfl fun tZ _ => congrArg₂ (· * ·) (hA tZ) (hB tZ)).trans ?_
  have iso : dd.packet.coordᴴ * dd.packet.coord = 1 := (dd.packet.transport true).iso
  have inner : ∀ a, ∑ tZ, (dd.packet.coord *ᵥ fun z => φ z a) tZ * (dd.decoder x ᵥ* dd.packet.coordᴴ) tZ =
      (dd.decoder x ᵥ* φ) a := by
    intro a
    have swap : ∑ tZ, (dd.packet.coord *ᵥ fun z => φ z a) tZ * (dd.decoder x ᵥ* dd.packet.coordᴴ) tZ =
        (dd.decoder x ᵥ* dd.packet.coordᴴ) ⬝ᵥ (dd.packet.coord *ᵥ fun z => φ z a) := by
      rw [dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [swap, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, iso, Matrix.vecMul_one]
    simp only [dotProduct, Matrix.vecMul]
  have read := E.rowStateMap_read divides twoPower y κ x g (nativeSourceOne C.large) field
  calc ∑ tZ, mult * (∑ a, star (strC (WordAssign.dualEquiv _ tS) a) * (dd.packet.coord *ᵥ fun z => φ z a) tZ) *
        (dd.decoder x ᵥ* dd.packet.coordᴴ) tZ
      = mult * ∑ a, star (strC (WordAssign.dualEquiv _ tS) a) * ∑ tZ, (dd.packet.coord *ᵥ fun z => φ z a) tZ *
          (dd.decoder x ᵥ* dd.packet.coordᴴ) tZ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun tZ _ => ?_
        ring
    _ = mult * ∑ a, star (strC (WordAssign.dualEquiv _ tS) a) * (dd.decoder x ᵥ* φ) a := by
        simp only [inner]
    _ = _ := by
        change mult * ∑ a, star (strC (WordAssign.dualEquiv _ tS) a) *
          (E.rowDecoderRows divides twoPower (E.rowFieldIndex y) (E.rowFieldChain y) (fun _ => κ) g
            (nativeSourceOne C.large) x ᵥ* φ) a = _
        rw [read]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

end EvenTableLetters

end SymPlGH.Record.Direct

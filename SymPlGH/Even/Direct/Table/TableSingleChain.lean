module

public import SymPlGH.Even.Direct.Table.TableWordPacket

/-!
# A packet ending at the source one, read as a one-letter word

See Section 14. A packet whose path ends
at the source one, with a transport of its passages to the blocks of an oriented letter and its chart read in the
coordinates of that letter, is that letter read as a one-letter word, with no empty packet after it: its cut, its
passages and its index set are those of the packet.

* `EvenTableLetters.singleChain`: the packet read as a one-letter word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **A packet ending at the source one, read as a one-letter word** (Theorem 14.1): its passages are transported
by `T` to the blocks of the oriented letter `x`, and its chart, changed by `T`, is the coordinates of `x`. -/
def singleChain (x : Letter) {a : NativeSourceUnit period phasePeriod} {n : ℕ} {w : Fin n → Bool}
    {p : Fin n → D.residuePalette.PortCurrent} {X : Type} [Fintype X] [DecidableEq X]
    (A : NativeMarkedSourcePacket (C.source DL.control) a (nativeSourceOne C.large) w p X)
    (T : Matrix (Fin (E.dim x.1)) X ℂ)
    (transport : ∀ s, IsBlockTransport (E.passMatrix s x) (packetPassage A s).operator T)
    (embedRead : ∀ (b : Fin (E.dim x.1)) (y : Fin n → Fin q ⊕ Fin q),
      E.K.complexEmbedding (orEmbed E.embed x b.val (List.ofFn y)) = (A.cut.chart * Tᴴ) y b)
    (fine : List.ofFn w = orFine E.fine x) (current : List.ofFn p = orCurrent D.residuePalette E.current x) :
    E.WordChain [x] a where
  arity := n
  word := w
  currents := p
  Index := X
  packet := A
  coord := Matrix.of fun (t : WordAssign E.dim [x]) z => T t.1 z
  fine := by
    rw [fine]
    simp [wordFine]
  current := by
    rw [current]
    simp [wordCurrent]
  transport s := isBlockTransport_single _ (transport s)
  embedRead t y := by
    have len : (orFine E.fine x).length = (List.ofFn y).length := by
      rw [← fine, List.length_ofFn, List.length_ofFn]
    change E.K.complexEmbedding (wordEmbed E.fine E.embed [x] [t.1.val] (List.ofFn y)) = _
    simp only [wordEmbed, len, List.take_length, List.drop_length, mul_one]
    rw [embedRead t.1 y]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]

end EvenTableLetters

end SymPlGH.Record.Direct

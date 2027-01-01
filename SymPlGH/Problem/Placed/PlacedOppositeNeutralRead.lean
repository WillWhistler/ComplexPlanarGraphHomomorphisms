module

public import SymPlGH.Problem.Placed.PlacedClassSourceTransport
public import SymPlGH.Problem.Marked.MarkedNeutralCarrierRead
public import SymPlGH.Problem.Cyclic.CyclicFineWire

/-!
# The placed neutral passage across the source

The old code remains on its original right shore. It crosses the
opposite carrier by the charged source transport, the exact signed
left equality wires and their neutral two-rail cable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding leftColourEmbedding_complete)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "Colour" => Fin q ⊕ Fin q
local notation "read" => P.field.complexEmbedding
local notation "H₀" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "current[" z "]" => (fun _ : Fin 1 => z)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "L" => physicalPinChart (leftColourEmbedding q q)

private abbrev leftColour : Fin q ↪ Colour := ⟨Sum.inl,Sum.inl_injective⟩

private def leftSignedWire (common : R.rightOrder = R.leftOrder) (n : ℕ) (d : R.PortCurrent)
    (grade : (n : ZMod R.leftOrder) = d.1) :
    MarkedRectangularOperator R leftSite leftSite current[d] current[d] where
  gadget := (cyclicLeftFineWire R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _) n).gadget
  entry i := by
    have legal := (cyclicLeftFineWire R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _) n).entry i
    change (_ : ZMod R.leftOrder) + (n : ZMod R.leftOrder) = 0 at legal
    change (_ : ZMod R.leftOrder) + d.1 = 0
    rwa [grade] at legal
  exit i := by
    have legal := (cyclicLeftFineWire R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _) n).exit i
    change (_ : ZMod R.leftOrder) - (n : ZMod R.leftOrder) = 0 at legal
    change (_ : ZMod R.leftOrder) - d.1 = 0
    rwa [grade] at legal

private theorem leftSignedWire_table
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard H₀) (n : ℕ) (d : R.PortCurrent)
    (grade : (n : ZMod R.leftOrder) = d.1) (y x : Colour) :
    (leftSignedWire common n d grade).table (onePins y) (onePins x) =
      if y = x ∧ shoreSide x = false then cyclicFineWireScale (P := P) R.leftOrder 1 n else 0 :=
  cyclicLeftFineWire_table (H := P) R R.leftOrder R.leftPositive (dvd_refl _) (common ▸ dvd_refl _)
    (RingHom.id _) 1 (fun _ _ => by simp) periodic hadamard n y x

private theorem displayed_opposite_input : Fin.append rightSite leftSite = (![true,false] : Fin 2 → Bool) := by
  funext i
  fin_cases i <;> rfl

private theorem displayed_opposite_output : Fin.append leftSite rightSite = (![false,true] : Fin 2 → Bool) := by
  funext i
  fin_cases i <;> rfl

private theorem displayed_opposite_charge : Fin.append current[0] current[((1,0) : R.PortCurrent)] =
    (![0,(1,0)] : Fin 2 → R.PortCurrent) := by
  funext i
  fin_cases i <;> rfl

private theorem displayed_opposite_return : Fin.append current[((1,0) : R.PortCurrent)] current[0] =
    (![(1,0),0] : Fin 2 → R.PortCurrent) := by
  funext i
  fin_cases i <;> rfl

private def displayedOpposite (G : PlacedChargedClassCorrelation R read S) (A : PlacedClassMean R read S)
    (M : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R ![true,false] ![false,true] ![0,(1,0)] ![(1,0),0] :=
  (G.onOppositeShore A M).castWordsAndCurrents displayed_opposite_input displayed_opposite_output
    displayed_opposite_charge displayed_opposite_return

/-- The opposite-shore neutral code has an original two-rail placement.
The reduced table retains the real class chart and its exact nonzero
number-field coefficient on the uncompressed left carrier. -/
theorem exists_neutralOnOppositeShoreRead (G : PlacedChargedClassCorrelation R read S)
    (A : PlacedClassMean R read S) (C : MaskedHadamardClassNumbering H₀ S)
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H₀)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ x y, P.block x y ^ R.leftOrder = 1)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, read (P.block x y ^ (M.period - 1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y))) :
    ∃ N : MarkedRectangularOperator R ![true,false] ![false,true] 0 0,
      ∃ s : P.field.K, s ≠ 0 ∧ ∀ (a b : Fin q) (i j : Colour),
        read (N.table ![.inl a,j] ![i,.inl b]) = read s *
          ((K * C.classInclusion) * carrierCodePassageBlock
            (neutralCodePassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H₀)
              C.chargedPassage)) a b * (K * C.classInclusion)ᴴ) (onePins j) (onePins i) := by
  let m := cyclicFineWireScale (P := P) R.leftOrder 1 1
  let p := cyclicFineWireScale (P := P) R.leftOrder 1 (R.leftOrder-1)
  let s := G.oppositeShoreScale A
  let J := K * C.classInclusion
  let U := MaskedDoubleHadamardForm.normalizedSource H₀
  let B := transportCodePassage U C.chargedPassage
  have opposite : ((R.leftOrder - 1 : ℕ) : ZMod R.leftOrder) = (-((1,0) : R.PortCurrent)).1 := by
    change ((R.leftOrder - 1 : ℕ) : ZMod R.leftOrder) = -1
    rw [Nat.cast_sub (Nat.succ_le_of_lt R.leftPositive), ZMod.natCast_self,Nat.cast_one,zero_sub]
  let first := leftSignedWire common 1 (1,0) Nat.cast_one
  let second := leftSignedWire common (R.leftOrder-1) (-((1,0) : R.PortCurrent)) opposite
  let N := (G.displayedOpposite A M).neutralCarrierCable first second
  have positive : 0 < q := Fin.pos C.anchor.val
  have live : s ≠ 0 := G.oppositeShoreScale_ne_zero A ⟨C.anchor.val,C.anchor.property⟩
  have mLive : m ≠ 0 := cyclicFineWireScale_ne_zero (P := P) R.leftOrder 1 positive one_ne_zero _
  have pLive : p ≠ 0 := cyclicFineWireScale_ne_zero (P := P) R.leftOrder 1 positive one_ne_zero _
  refine ⟨N,(m*p)*s^2,mul_ne_zero (mul_ne_zero mLive pLive) (pow_ne_zero _ live),?_⟩
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have jIso : Jᴴ * J = 1 := by
    rw [show J = K * C.classInclusion from rfl, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, kIso, Matrix.one_mul, C.classInclusion_isometry]
  have jReal (x : Fin 1 → Colour) (i : Fin (Fintype.card (Fin q) / S.card)) : star (J x i) = J x i := by
    have kReal (v : Fin q) : star (K x v) = K x v := by simp [physicalPinChart,apply_ite]
    have rangeReal (v : Fin q) : star (C.classInclusion v i) = C.classInclusion v i := by
      rw [C.classInclusion_apply]
      split
      · exact hadamardClassScale_adjoint
      · exact star_zero _
    change star ((K * C.classInclusion) x i) = (K * C.classInclusion) x i
    simp only [Matrix.mul_apply,star_sum,star_mul,kReal,rangeReal,mul_comm]
  have hermitian (i j : Fin (Fintype.card (Fin q) / S.card)) : (passageBlock B j i).IsHermitian := by
    change (passageBlock (transportCodePassage U C.chargedPassage) j i).IsHermitian
    rw [transportCodePassage_block,Matrix.IsHermitian,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,C.chargedPassage_block_hermitian F hadamard i j,Matrix.mul_assoc]
  have readG : (G.displayedOpposite A M).table.map read = read s •
      (orderedProductChart L J * B * (orderedProductChart J L)ᴴ) := by
    rw [displayedOpposite,table_castWordsAndCurrents]
    exact G.onOppositeShore_table A C F hadamard M edge left right
  have firstRead (y x : Colour) : first.table (onePins y) (onePins x) =
      if y = x ∧ shoreSide y = false then m else 0 := by
    have value := leftSignedWire_table common periodic hadamard 1 (1,0) Nat.cast_one y x
    by_cases same : y = x
    · subst x
      exact value
    · simpa only [same,false_and,ite_false] using value
  have secondRead (y x : Colour) : second.table (onePins y) (onePins x) =
      if y = x ∧ shoreSide x = false then p else 0 :=
    leftSignedWire_table common periodic hadamard (R.leftOrder-1) (-((1,0) : R.PortCurrent)) opposite y x
  intro a b i j
  exact neutralCarrierCable_read (G.displayedOpposite A M) first second read leftColour
    (fun _ => rfl) J jReal jIso B hermitian s m p readG firstRead secondRead a b i j

/-- The full placed neutral cable is supported on the left
carrier chart and on the old right class code. -/
theorem exists_neutralOnOppositeShore (G : PlacedChargedClassCorrelation R read S)
    (A : PlacedClassMean R read S) (C : MaskedHadamardClassNumbering H₀ S)
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H₀)
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ x y, P.block x y ^ R.leftOrder = 1)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, read (P.block x y ^ (M.period - 1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y))) :
    ∃ N : MarkedRectangularOperator R ![true,false] ![false,true] 0 0,
      ∃ s : P.field.K, s ≠ 0 ∧ N.table.map read = read s •
        (orderedProductChart L (K * C.classInclusion) *
          neutralCodePassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H₀)
            C.chargedPassage) * (orderedProductChart (K * C.classInclusion) L)ᴴ) := by
  obtain ⟨N,s,live,entries⟩ := G.exists_neutralOnOppositeShoreRead A C F hadamard common periodic M edge left right
  exact ⟨N,s,live,table_map_numberedCarrierSlices N read leftColour leftColourEmbedding_complete
    (K * C.classInclusion) _ s entries⟩

end SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation
